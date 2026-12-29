import ShrincsGolfCandidate.Match.Machine.FtsSignAll
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
namespace ShrincsGolfCandidate.S2769.Machine.Mid.Sign
open PairedVerify (Item signRounds)
open FtsSignP (getMem_frame node_frame frame_of_eq frame_sub cost_add cost_steps cost_mono
    gSlot eEnd eEnd_eq eEnd_le eEnd_succ uLog_mem nCap nOwners_cap)
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
def prepScale : List (BitVec 32) := [0x026505b3#32, 0x02653633#32, 0x40700333#32, 0x007596b3#32, 0x0065d733#32, 0x007617b3#32, 0x00f76733#32, 0x006657b3#32,
  0x01128333#32, 0x10033503#32, 0x7480006f#32]
def prepScaleEnd : List (BitVec 32) := [0x10833583#32, 0x06500f6f#32, 0x011f8333#32, 0x00033503#32, 0x00833583#32, 0x01033603#32, 0x04d00f6f#32, 0x000eb503#32,
  0x008eb583#32, 0x010eb603#32, 0x03d00f6f#32, 0x55d0106f#32]
def prepInitB : List (BitVec 32) := [
  0x0000e737#32, 0x10170713#32, 0x03f00693#32, 0x000012b7#32, 0x0e02b803#32,
  0x9f0fd0ef#32, 0x00060693#32, 0x00040537#32, 0x00050593#32, 0x2640006f#32]
def prepRowHead : List (BitVec 32) := [
  0x002b3293#32, 0x005a91b3#32, 0x000b0fb7#32, 0xb70fe06f#32]
def prepSharedPrf : List (BitVec 32) := [
  0x00001537#32, 0x00040637#32, 0x000107b7#32, 0x04000593#32, 0x01053423#32,
  0x01003303#32, 0x01803383#32, 0x00653823#32, 0x00753c23#32, 0x02053023#32,
  0x02053423#32, 0x02053823#32, 0x02053c23#32, 0x00000293#32, 0x00e53023#32,
  0x00000073#32, 0x02060613#32, 0x00f70733#32, 0xfff68693#32, 0xfe0696e3#32]
def prepRet : List (BitVec 32) := [0x00008067#32]
def prepExit : List (BitVec 32) := [0x00000a13#32, 0x9bdfd06f#32]
def prepML3Tail : List (BitVec 32) := [
  0x0078d893#32, 0x03961293#32, 0x0058e8b3#32, 0x00765613#32, 0x011fb423#32, 0x00cfb823#32, 0x0ffff293#32, 0x00040337#32,
  0x006282b3#32, 0x00a2b023#32, 0x00e2b423#32, 0x01ee8eb3#32, 0x020f8f93#32, 0x0ffff293#32, 0x9a0290e3#32, 0xda4fe06f#32
]
def prepSeedB : List (BitVec 32) := [
  0x00053703#32, 0x00853783#32, 0xf6173813#32, 0xfff7b893#32, 0x01186833#32, 0x00481813#32, 0x00e5b023#32, 0x00f5b423#32,
  0x010585b3#32, 0x01050513#32, 0xfcd51ce3#32, 0x1b80006f#32]
def prepSeedPad : List (BitVec 32) := [
  0x54d58c63#32, 0x0005b023#32, 0x00858593#32, 0xff5ff06f#32
]
def prepHoleCarry : List (BitVec 32) := [
  0x0482b883#32, 0x0502b803#32, 0x0582b583#32, 0x00afb023#32, 0x000e0793#32, 0x03985513#32, 0x00759293#32, 0x00556533#32,
  0x0395d593#32, 0x08700613#32, 0x1540006f#32]
def prepHoleS2 : List (BitVec 32) := [
  0xb29fc0ef#32, 0x00050713#32, 0x00060593#32, 0x0398d513#32, 0x00781293#32, 0x00556533#32, 0x08700613#32, 0xb0dfc0ef#32,
  0x00078e13#32, 0x00789893#32, 0x8c9ff06f#32]
def prepEmitMask0 : List (BitVec 32) := [
  0xff068593#32, 0x00050637#32, 0x000586b7#32, 0x00040537#32, 0x00053703#32, 0x00853783#32, 0x00e63023#32, 0x00f63423#32,
  0x01060613#32, 0xf2d60663#32, 0xfc1fd06f#32, 0x3f1802b7#32, 0x003b3313#32, 0xce030e63#32, 0xce8ff06f#32
]
def prepMask1 : List (BitVec 32) := [
  0x1183b383#32, 0xffc38393#32, 0x00038463#32, 0x3fd782b7#32, 0x8c8ff06f#32
]
def prepMask2 : List (BitVec 32) := [
  0xfff28293#32, 0x003b1313#32, 0xedcff06f#32
]
def prepMask3 : List (BitVec 32) := [
  0x0062d23b#32, 0x7200006f#32
]
def prepareCode : List (BitVec 32) := [
  0x00100f13#32, 0x036f1f13#32, 0x007a7313#32, 0x003a5393#32, 0x01518e63#32, 0x001f5f13#32, 0x00fa7313#32, 0x0013d393#32,
  0x200a3293#32, 0x00029463#32, 0x0e038393#32, 0x00cb1e13#32, 0x400e0e13#32, 0x01031313#32, 0x006e6e33#32, 0x03039393#32,
  0x000012b7#32, 0x0e02be83#32, 0x007eeeb3#32, 0x00600393#32, 0x007a52b3#32, 0x0072f293#32, 0x0032b293#32, 0x00131313#32,
  0x00536333#32, 0xffd38393#32, 0xfe03d4e3#32, 0x00625333#32, 0x00137313#32, 0x00030463#32, 0x0490106f#32, 0x0040006f#32
]
def prepTail : List (BitVec 32) := [
  0x000402b7#32, 0xf00f8813#32, 0xf60f8e93#32, 0x0602b503#32, 0x08700313#32, 0x03900393#32, 0xf8000893#32,
  0xb05ff0ef#32, 0xf20f8813#32, 0xf60f8e93#32, 0x5880006f#32]
def prepW : List (BitVec 32) := [0x0682b503#32,0x00004337#32,0x73130313#32,0x03200393#32,0xfa000893#32,
  0xd5cff0ef#32,0xf40f8813#32,0xfc0f8e93#32,0x0c02b503#32,0x08700313#32,0x03900393#32,0x3710006f#32]
def prepH3 : List (BitVec 32) := [0xfe000893#32,0x9d1fe0ef#32,0xd40fd06f#32]
def prepAdd : List (BitVec 32) := [
  0x00c787b3#32, 0x00a686b3#32, 0x00a6b333#32, 0x00b70733#32, 0x00b733b3#32, 0x00670733#32, 0x00673333#32, 0x007787b3#32,
  0x006787b3#32, 0x000f0067#32]
def prepBodyD : List (BitVec 32) := [
  0x03975313#32, 0x00779793#32, 0x0067e7b3#32, 0x08700393#32, 0x0277f7b3#32, 0x00771713#32, 0x00775713#32, 0x03979313#32,
  0x00676733#32, 0x0077d793#32, 0x00d83023#32, 0x00e83423#32, 0x00f83823#32, 0x00008067#32]
def prepLCall : List (BitVec 32) := [
  0x1ffa7293#32, 0x00629293#32, 0x005402b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32,
  0x0302b883#32, 0x000e0513#32, 0x000e8593#32, 0xbddfe06f#32]
def prepRawLoop : List (BitVec 32) := [
  0x4b0020ef#32, 0x08700693#32, 0x574020ef#32, 0x00afb023#32, 0x00bfb423#32, 0x00cfb823#32, 0x01ee8eb3#32, 0x020f8f93#32,
  0x0ffff293#32, 0xfc029ee3#32, 0x001a0a13#32, 0xf43a6ae3#32, 0x7210206f#32
]
def prepHolePath : List (BitVec 32) := [
  0x00053703#32, 0x00853783#32, 0x01053803#32, 0x01853883#32, 0x09f70293#32, 0x09f2b313#32, 0x00678eb3#32, 0x010282b3#32,
  0x0102b333#32, 0x011e83b3#32, 0x00638eb3#32, 0x0113ea63#32, 0x007ee863#32, 0x09f2b313#32, 0xf6128293#32, 0x406e8eb3#32,
  0x00553023#32, 0x01d53423#32, 0x01050513#32, 0xfab51ae3#32, 0x7d50106f#32, 0x001f1293#32, 0x01e282b3#32, 0x53c0106f#32
]
def prepHoleCache : List (BitVec 32) := [
  0x005e8eb3#32, 0x060f8f93#32, 0xf24ff0ef#32, 0x000012b7#32, 0x0402b503#32, 0x3b10006f#32
]
theorem prepare_length : prepareCode.length = 32 := rfl
theorem prepare_fits : prepareCode.length ≤ 32 := prepare_length.le
namespace RvsPrep
variable {im : Image}
abbrev Pa (im : Image) :=
  (CodeAt im 0x1328 prepareCode ∧ CodeAt im 0x3830 prepAdd ∧ CodeAt im 0x285c prepScale ∧ CodeAt im 0x2fcc prepScaleEnd ∧ CodeAt im 0x41e8 prepInitB ∧ CodeAt im 0x2fac prepRowHead ∧ CodeAt im 0x475c prepML3Tail ∧ CodeAt im 0x13ec prepSharedPrf ∧ CodeAt im 0x4470 prepSeedB ∧ CodeAt im 0x4654 prepSeedPad ∧ CodeAt im 0x4cf0 prepHoleCarry ∧ CodeAt im 0x4e6c prepHoleS2 ∧ CodeAt im 0x2b94 prepHolePath ∧ CodeAt im 0x412c prepHoleCache ∧ CodeAt im 0x143c prepRet ∧ CodeAt im 0x42f8 prepExit) ∧ CodeAt im 0x2460 CODE_hash_merge_m ∧ CodeAt im 0x3924 CODE_hout_node_c1 ∧
  CodeAt im 0x4d54 prepBodyD ∧ CodeAt im 0x3858 prepLCall ∧ CodeAt im 0x13a8 prepRawLoop ∧
  CodeAt im 0x2d3c prepTail ∧ CodeAt im 0x32ec prepW ∧ CodeAt im 0x3e88 prepH3 ∧ CodeAt im 0x1994 CODE_divmod_128_64 ∧
  CodeAt im 0x4bac prepEmitMask0 ∧ CodeAt im 0x40cc prepMask1 ∧ CodeAt im 0x31a4 prepMask2 ∧ CodeAt im 0x2888 prepMask3
abbrev pcP (i : Nat) : Word :=
  if 585 ≤ i then 0x13d8 + BitVec.ofNat 64 (4 * (i - 585)) else
  if 584 ≤ i then 0x143c + BitVec.ofNat 64 (4 * (i - 584)) else
  if 580 ≤ i then 0x2fac + BitVec.ofNat 64 (4 * (i - 580)) else
  if 560 ≤ i then 0x13ec + BitVec.ofNat 64 (4 * (i - 560)) else
  if 554 ≤ i then 0x412c + BitVec.ofNat 64 (4 * (i - 554)) else
  if 530 ≤ i then 0x2b94 + BitVec.ofNat 64 (4 * (i - 530)) else
  if 511 ≤ i then 0x4e6c + BitVec.ofNat 64 (4 * (i - 511)) else
  if 500 ≤ i then 0x4cf0 + BitVec.ofNat 64 (4 * (i - 500)) else
  if 496 ≤ i then 0x4654 + BitVec.ofNat 64 (4 * (i - 496)) else
  if 470 ≤ i then 0x475c + BitVec.ofNat 64 (4 * (i - 470)) else
  if 450 ≤ i then 0x41e8 + BitVec.ofNat 64 (4 * (i - 450)) else
  if 420 ≤ i then (if i < 431 then 0x2d3c + BitVec.ofNat 64 (4 * (i - 420)) else if i < 443 then
    0x32ec + BitVec.ofNat 64 (4 * (i - 431)) else 0x3e88 + BitVec.ofNat 64 (4 * (i - 443))) else
  if i < 280 then (if i < 39 then 0x4470 + BitVec.ofNat 64 (4 * (i - 24))
    else if i < 50 then 0x4bac + BitVec.ofNat 64 (4 * (i - 39))
    else if i < 55 then 0x40cc + BitVec.ofNat 64 (4 * (i - 50))
    else if i < 58 then 0x31a4 + BitVec.ofNat 64 (4 * (i - 55))
    else if i < 60 then 0x2888 + BitVec.ofNat 64 (4 * (i - 58))
    else if i < 77 then 0x4bd8 + BitVec.ofNat 64 (4 * (i - 73))
    else if i < 118 then 0x1328 + BitVec.ofNat 64 (4 * (i - 86))
    else if i < 258 then 0x285c + BitVec.ofNat 64 (4 * (i - 248))
    else if i < 270 then 0x2fcc + BitVec.ofNat 64 (4 * (i - 258)) else 0x3830 + BitVec.ofNat 64 (4 * (i - 270)))
  else if i < 381 then 0x13a8 + BitVec.ofNat 64 (4 * (i - 369))
  else if i < 383 then 0x42f8 + BitVec.ofNat 64 (4 * (i - 381))
  else if i < 395 then 0x3858 + BitVec.ofNat 64 (4 * (i - 383))
  else 0x4d54 + BitVec.ofNat 64 (4 * (i - 395))
abbrev cutP (i n : Nat) :=
  if 585 ≤ i then (prepRawLoop.drop (12 + (i - 585))).take n else
  if 584 ≤ i then (prepRet.drop (i - 584)).take n else
  if 580 ≤ i then (prepRowHead.drop (i - 580)).take n else
  if 560 ≤ i then (prepSharedPrf.drop (i - 560)).take n else
  if 554 ≤ i then (prepHoleCache.drop (i - 554)).take n else
  if 530 ≤ i then (prepHolePath.drop (i - 530)).take n else
  if 511 ≤ i then (prepHoleS2.drop (i - 511)).take n else
  if 500 ≤ i then (prepHoleCarry.drop (i - 500)).take n else
  if 496 ≤ i then (prepSeedPad.drop (i - 496)).take n else
  if 470 ≤ i then (prepML3Tail.drop (i - 470)).take n else
  if 450 ≤ i then (prepInitB.drop (i - 450)).take n else
  if 420 ≤ i then (if i < 431 then (prepTail.drop (i - 420)).take n else if i < 443 then
    (prepW.drop (i - 431)).take n else (prepH3.drop (i - 443)).take n) else
  if i < 280 then (if i < 39 then (prepSeedB.drop (i - 24)).take n
    else if i < 50 then (prepEmitMask0.drop (i - 39)).take n
    else if i < 55 then (prepMask1.drop (i - 50)).take n
    else if i < 58 then (prepMask2.drop (i - 55)).take n
    else if i < 60 then (prepMask3.drop (i - 58)).take n
    else if i < 77 then (prepEmitMask0.drop (i - 62)).take n
    else if i < 118 then (prepareCode.drop (i - 86)).take n
    else if i < 258 then (prepScale.drop (i - 248)).take n
    else if i < 270 then (prepScaleEnd.drop (i - 258)).take n else (prepAdd.drop (i - 270)).take n)
  else if i < 381 then (prepRawLoop.drop (i - 369)).take n
  else if i < 383 then (prepExit.drop (i - 381)).take n
  else if i < 395 then (prepLCall.drop (i - 383)).take n
  else (prepBodyD.drop (i - 395)).take n
def paOk (i n : Nat) : Bool :=
  (decide (24 ≤ i) && decide (i < 36) && decide (i + n ≤ 36)) ||
  (decide (39 ≤ i) && decide (i < 50) && decide (i + n ≤ 50)) ||
  (decide (50 ≤ i) && decide (i < 55) && decide (i + n ≤ 55)) ||
  (decide (55 ≤ i) && decide (i < 58) && decide (i + n ≤ 58)) ||
  (decide (58 ≤ i) && decide (i < 60) && decide (i + n ≤ 60)) ||
  (decide (73 ≤ i) && decide (i < 77) && decide (i + n ≤ 77)) ||
  (decide (86 ≤ i) && decide (i < 118) && decide (i + n ≤ 118)) ||
  (decide (248 ≤ i) && decide (i < 258) && decide (i + n ≤ 259)) ||
  (decide (258 ≤ i) && decide (i < 270) && decide (i + n ≤ 270)) ||
  (decide (270 ≤ i) && decide (i < 280) && decide (i + n ≤ 280)) ||
  (decide (369 ≤ i) && decide (i < 381) && decide (i + n ≤ 381)) ||
  (decide (381 ≤ i) && decide (i < 383) && decide (i + n ≤ 383)) ||
  (decide (383 ≤ i) && decide (i < 395) && decide (i + n ≤ 395)) ||
  (decide (395 ≤ i) && decide (i < 409) && decide (i + n ≤ 409)) ||
  (decide (420 ≤ i) && decide (i < 431) && decide (i + n ≤ 431)) ||
  (decide (431 ≤ i) && decide (i < 443) && decide (i + n ≤ 443)) ||
  (decide (443 ≤ i) && decide (i < 446) && decide (i + n ≤ 446)) ||
  (decide (450 ≤ i) && decide (i < 460) && decide (i + n ≤ 460)) ||
  (decide (470 ≤ i) && decide (i < 486) && decide (i + n ≤ 486)) ||
  (decide (496 ≤ i) && decide (i < 500) && decide (i + n ≤ 500)) ||
  (decide (500 ≤ i) && decide (i < 511) && decide (i + n ≤ 511)) ||
  (decide (511 ≤ i) && decide (i < 522) && decide (i + n ≤ 522)) ||
  (decide (530 ≤ i) && decide (i < 554) && decide (i + n ≤ 554)) ||
  (decide (554 ≤ i) && decide (i < 560) && decide (i + n ≤ 560)) ||
  (decide (560 ≤ i) && decide (i < 580) && decide (i + n ≤ 580)) ||
  (decide (580 ≤ i) && decide (i < 584) && decide (i + n ≤ 584)) ||
  (decide (584 ≤ i) && decide (i < 585) && decide (i + n ≤ 585)) ||
  (decide (585 ≤ i) && decide (i < 586) && decide (i + n ≤ 586))
theorem Pa.sub (h : Pa im) (i n : Nat) (hn : paOk i n = true := by decide) :
    CodeAt im (pcP i) (cutP i n) := by
  unfold paOk at hn
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc] at hn
  rcases hn with ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩ | ⟨⟨h1, h0⟩, h2⟩
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show ¬ 420 ≤ i by omega, show i < 280 by omega, show i < 39 by omega, ite_true, ite_false]
    exact CodeAt.sub h.1.2.2.2.2.2.2.2.2.1 (i - 24) n (by change _ ≤ 12; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show ¬ 420 ≤ i by omega, show i < 280 by omega, show ¬ i < 39 by omega, h0, ite_true, ite_false]
    exact CodeAt.sub h.2.2.2.2.2.2.2.2.2.2.1 (i - 39) n (by change _ ≤ 15; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show ¬ 420 ≤ i by omega, show i < 280 by omega, show ¬ i < 39 by omega, show ¬ i < 50 by omega, h0, ite_true, ite_false]
    exact CodeAt.sub h.2.2.2.2.2.2.2.2.2.2.2.1 (i - 50) n (by change _ ≤ 5; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show ¬ 420 ≤ i by omega, show i < 280 by omega, show ¬ i < 39 by omega, show ¬ i < 50 by omega, show ¬ i < 55 by omega, h0, ite_true, ite_false]
    exact CodeAt.sub h.2.2.2.2.2.2.2.2.2.2.2.2.1 (i - 55) n (by change _ ≤ 3; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show ¬ 420 ≤ i by omega, show i < 280 by omega, show ¬ i < 39 by omega, show ¬ i < 50 by omega, show ¬ i < 55 by omega, show ¬ i < 58 by omega, h0, ite_true, ite_false]
    exact CodeAt.sub h.2.2.2.2.2.2.2.2.2.2.2.2.2 (i - 58) n (by change _ ≤ 2; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show ¬ 420 ≤ i by omega, show i < 280 by omega, show ¬ i < 39 by omega, show ¬ i < 50 by omega, show ¬ i < 55 by omega, show ¬ i < 58 by omega, show ¬ i < 60 by omega, h0, ite_true, ite_false]
    have hsub := CodeAt.sub h.2.2.2.2.2.2.2.2.2.2.1 (i - 62) n (by change _ ≤ 15; omega)
    have hpc : (0x4bac : Word) + BitVec.ofNat 64 (4 * (i - 62)) = 0x4bd8 + BitVec.ofNat 64 (4 * (i - 73)) := by
      change BitVec.ofNat 64 0x4bac + BitVec.ofNat 64 (4 * (i - 62)) = BitVec.ofNat 64 0x4bd8 + BitVec.ofNat 64 (4 * (i - 73))
      rw [bv_ofNat_add, bv_ofNat_add]; apply congrArg (BitVec.ofNat 64); omega
    rwa [hpc] at hsub
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show ¬ 420 ≤ i by omega, show i < 280 by omega, show ¬ i < 39 by omega, show ¬ i < 50 by omega, show ¬ i < 55 by omega, show ¬ i < 58 by omega, show ¬ i < 60 by omega, show ¬ i < 77 by omega, h0, ite_true, ite_false]
    exact CodeAt.sub h.1.1 (i - 86) n (by rw [prepare_length]; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show ¬ 420 ≤ i by omega, show i < 280 by omega, show ¬ i < 39 by omega, show ¬ i < 50 by omega, show ¬ i < 55 by omega, show ¬ i < 58 by omega, show ¬ i < 60 by omega, show ¬ i < 77 by omega, show ¬ i < 118 by omega, h0, ite_true, ite_false]
    exact CodeAt.sub h.1.2.2.1 (i - 248) n (by change _ ≤ 11; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show ¬ 420 ≤ i by omega, show i < 280 by omega, show ¬ i < 39 by omega, show ¬ i < 50 by omega, show ¬ i < 55 by omega, show ¬ i < 58 by omega, show ¬ i < 60 by omega, show ¬ i < 77 by omega, show ¬ i < 118 by omega, show ¬ i < 258 by omega, h0, ite_true, ite_false]
    exact CodeAt.sub h.1.2.2.2.1 (i - 258) n (by change _ ≤ 12; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show ¬ 420 ≤ i by omega, show i < 280 by omega, show ¬ i < 39 by omega, show ¬ i < 50 by omega, show ¬ i < 55 by omega, show ¬ i < 58 by omega, show ¬ i < 60 by omega, show ¬ i < 77 by omega, show ¬ i < 118 by omega, show ¬ i < 258 by omega, show ¬ i < 270 by omega, ite_true, ite_false]
    exact CodeAt.sub h.1.2.1 (i - 270) n (by change _ ≤ 10; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show ¬ 420 ≤ i by omega, show ¬ i < 280 by omega, h0, ite_true, ite_false]
    exact CodeAt.sub h.2.2.2.2.2.1 (i - 369) n (by change _ ≤ 13; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show ¬ 420 ≤ i by omega, show ¬ i < 280 by omega, show ¬ i < 381 by omega, h0, ite_true, ite_false]
    exact CodeAt.sub h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (i - 381) n (by change _ ≤ 2; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show ¬ 420 ≤ i by omega, show ¬ i < 280 by omega, show ¬ i < 381 by omega, show ¬ i < 383 by omega, h0, ite_true, ite_false]
    exact CodeAt.sub h.2.2.2.2.1 (i - 383) n (by change _ ≤ 12; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show ¬ 420 ≤ i by omega, show ¬ i < 280 by omega, show ¬ i < 381 by omega, show ¬ i < 383 by omega, show ¬ i < 395 by omega, ite_false]
    exact CodeAt.sub h.2.2.2.1 (i - 395) n (by change _ ≤ 14; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, h1, h0, ite_true, ite_false]
    exact CodeAt.sub h.2.2.2.2.2.2.1 (i - 420) n (by change _ ≤ 11; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show 420 ≤ i by omega, show ¬ i < 431 by omega, h0, ite_true, ite_false]
    exact CodeAt.sub h.2.2.2.2.2.2.2.1 (i - 431) n (by change _ ≤ 12; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, show ¬ 450 ≤ i by omega, show 420 ≤ i by omega, show ¬ i < 431 by omega, show ¬ i < 443 by omega, ite_true, ite_false]
    exact CodeAt.sub h.2.2.2.2.2.2.2.2.1 (i - 443) n (by change _ ≤ 3; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, show ¬ 470 ≤ i by omega, h1, ite_true, ite_false]
    exact CodeAt.sub h.1.2.2.2.2.1 (i - 450) n (by change _ ≤ 10; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, show ¬ 496 ≤ i by omega, h1, ite_true, ite_false]
    exact CodeAt.sub h.1.2.2.2.2.2.2.1 (i - 470) n (by change _ ≤ 16; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, show ¬ 500 ≤ i by omega, h1, ite_true, ite_false]
    exact CodeAt.sub h.1.2.2.2.2.2.2.2.2.2.1 (i - 496) n (by change _ ≤ 4; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, show ¬ 511 ≤ i by omega, h1, ite_true, ite_false]
    exact CodeAt.sub h.1.2.2.2.2.2.2.2.2.2.2.1 (i - 500) n (by change _ ≤ 11; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, show ¬ 530 ≤ i by omega, h1, ite_true, ite_false]
    exact CodeAt.sub h.1.2.2.2.2.2.2.2.2.2.2.2.1 (i - 511) n (by change _ ≤ 11; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, show ¬ 554 ≤ i by omega, h1, ite_true, ite_false]
    exact CodeAt.sub h.1.2.2.2.2.2.2.2.2.2.2.2.2.1 (i - 530) n (by change _ ≤ 24; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, show ¬ 560 ≤ i by omega, h1, ite_true, ite_false]
    exact CodeAt.sub h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (i - 554) n (by change _ ≤ 6; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, show ¬ 580 ≤ i by omega, h1, ite_true, ite_false]
    exact CodeAt.sub h.1.2.2.2.2.2.2.2.1 (i - 560) n (by change _ ≤ 20; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, show ¬ 584 ≤ i by omega, h1, ite_true, ite_false]
    exact CodeAt.sub h.1.2.2.2.2.2.1 (i - 580) n (by change _ ≤ 4; omega)
  · simp only [pcP, cutP, show ¬ 585 ≤ i by omega, h1, ite_true, ite_false]
    exact CodeAt.sub h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (i - 584) n (by change _ ≤ 1; omega)
  · simp only [pcP, cutP, h1, ite_true]
    have hsub := CodeAt.sub h.2.2.2.2.2.1 (12 + (i - 585)) n (by change _ ≤ 13; omega)
    have hpc : (0x13a8 : Word) + BitVec.ofNat 64 (4 * (12 + (i - 585))) = 0x13d8 + BitVec.ofNat 64 (4 * (i - 585)) := by
      change BitVec.ofNat 64 0x13a8 + BitVec.ofNat 64 (4 * (12 + (i - 585))) = BitVec.ofNat 64 0x13d8 + BitVec.ofNat 64 (4 * (i - 585))
      rw [bv_ofNat_add, bv_ofNat_add]; apply congrArg (BitVec.ofNat 64); omega
    rwa [hpc] at hsub
macro "pblock " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun {} (cutP $i $k) (pcP $i) $k)
theorem pblk {cfg : Config} {i k f : Nat} {r : Result} (hr : symRun cfg (cutP i k) (pcP i) f = some r)
    (hc : Pa im)
    (hk : paOk i k = true := by decide)
    {s : MachineState} (hpc : s.pc = pcP i) (ho : r.obligs s) :
    Steps im s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (hc.sub i k hk) s hpc ho
def PRun (im : Image) (s : MachineState) {α : Type} (p : OracleComp HashSpec α) (K B : Nat)
    (P : MachineState → α → Prop) : Prop :=
  SimRun im s p K (fun t a c => P t a ∧ Cost c K B)
section Runs
variable {α β : Type} {s t : MachineState} {K K' B B' : Nat}
theorem PRun.mono {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} (h : PRun im s p K B P)
    (hK : K ≤ K') (hB : B ≤ B') (hP : ∀ t a, P t a → Q t a) : PRun im s p K' B' Q :=
  SimRun.conseq h hK fun t a c hc _ => ⟨hP t a hc.1, by simp only [Cost] at *; omega, by simp only [Cost] at *; omega⟩
theorem PRun.ret {a : α} {P : MachineState → α → Prop} (h : P s a) : PRun im s (pure a) 0 0 P :=
  (SimRun.of_steps_val a (Steps.refl s)).conseq le_rfl fun t b c hc _ => by
    obtain ⟨rfl, rfl, rfl⟩ := hc; exact ⟨h, by simp only [Cost]; omega, le_rfl⟩
theorem PRun.steps {p : OracleComp HashSpec α} {P : MachineState → α → Prop} {k c : Nat}
    (hs : Steps im s k c t) (hk : k ≤ c) (h : PRun im t p K B P) : PRun im s p (c + K) B P :=
  (SimRun.steps_then hs h).conseq (by omega) fun u a c' hc _ => by
    obtain ⟨c1, ⟨h1, h2, h3⟩, _, rfl⟩ := hc
    exact ⟨h1, by simp only [ExecCost.add, Nat.zero_add]; omega, by simp only [ExecCost.add, Nat.zero_add]; omega⟩
theorem PRun.bind {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {P : MachineState → α → Prop}
    {Q : MachineState → β → Prop} (h : PRun im s p K B P) (h' : ∀ t a, P t a → PRun im t (f a) K' B' Q) :
    PRun im s (p >>= f) (K + K') (B + B') Q :=
  (SimRun.bind h (P₂ := fun _ _ _ t a c => Q t a ∧ Cost c K' B')
    fun t a _ hc _ => h' t a hc.1).conseq le_rfl fun u b c hc _ => by
    obtain ⟨_, _, c1, c2, ⟨_, h2, h3⟩, _, ⟨h4, h5, h6⟩, _, rfl⟩ := hc
    exact ⟨h4, by simp only [ExecCost.add, Nat.mul_add]; omega, by simp only [ExecCost.add]; omega⟩
theorem PRun.andThen {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} {c : Nat}
    (h : PRun im s p K B P) (h' : ∀ t a, P t a → ∃ u k, k ≤ c ∧ Steps im t k c u ∧ Q u a) :
    PRun im s p (K + c) B Q := by
  have h2 : PRun im s (p >>= pure) (K + c) (B + 0) Q := PRun.bind h fun t a ha => by
    obtain ⟨u, k, hk, hs, hq⟩ := h' t a ha
    simpa using PRun.steps hs hk (PRun.ret (im := im) hq)
  rwa [bind_pure] at h2
theorem PRun.andThenLe {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} {cmax : Nat}
    (h : PRun im s p K B P) (h' : ∀ t a, P t a → ∃ u k c, k ≤ cmax ∧ c ≤ cmax ∧ Steps im t k c u ∧ Q u a) :
    PRun im s p (K + cmax) B Q := by
  have h2 : PRun im s (p >>= pure) (K + cmax) (B + 0) Q := PRun.bind h fun t a ha => by
    obtain ⟨u, k, c, hk, hc, hs, hq⟩ := h' t a ha
    exact (SimRun.steps_then hs (PRun.ret (im := im) hq)).conseq (by omega) fun u' b c' hc' _ => by
      obtain ⟨c1, ⟨h1, h2, h3⟩, _, rfl⟩ := hc'
      exact ⟨h1, by simp only [ExecCost.add, Nat.zero_add]; omega, by simp only [ExecCost.add, Nat.zero_add]; omega⟩
  rwa [bind_pure] at h2
theorem PRun.map {p : OracleComp HashSpec α} {P : MachineState → α → Prop} (f : α → β)
    (h : PRun im s p K B P) : PRun im s (f <$> p) K B (fun t b => ∃ a, P t a ∧ b = f a) :=
  (SimRun.map f h).conseq le_rfl fun _ _ _ ⟨a, ⟨h1, h2⟩, h3⟩ _ => ⟨⟨a, h1, h3⟩, h2⟩
theorem PRun.seqFrom {f : Nat → OracleComp HashSpec α} {n i0 : Nat} (Inv : Nat → List α → MachineState → Prop)
    (h : ∀ i as u, i0 ≤ i → i < i0 + n → as.length = i - i0 → Inv i as u →
      PRun im u (f i) K B fun t a => Inv (i + 1) (as ++ [a]) t) (h0 : Inv i0 [] s) :
    PRun im s (seqM f n i0) (n * K) (n * B) fun t as => as.length = n ∧ Inv (i0 + n) as t := by
  have key : ∀ m i as u, i + m = i0 + n → i0 ≤ i → as.length = i - i0 → Inv i as u →
      PRun im u (seqM f m i) (m * K) (m * B) fun t bs => (as ++ bs).length = n ∧ Inv (i0 + n) (as ++ bs) t := by
    intro m
    induction m with
    | zero =>
      intro i as u hi hi0 hl hI
      obtain rfl : i = i0 + n := by omega
      simp only [Nat.zero_mul]
      exact PRun.ret (by simp only [List.append_nil]; exact ⟨by omega, hI⟩)
    | succ m ih =>
      intro i as u hi hi0 hl hI
      have h1 := PRun.bind (h i as u hi0 (by omega) hl hI) (f := fun a => seqM f m (i + 1) >>= fun bs => pure (a :: bs))
        (K' := m * K) (B' := m * B)
        (Q := fun t bs => (as ++ bs).length = n ∧ Inv (i0 + n) (as ++ bs) t) fun t a ha => by
          have h2 := PRun.bind (ih (i + 1) (as ++ [a]) t (by omega) (by omega) (by simp [hl]; omega) ha)
            (f := fun bs => pure (a :: bs)) (K' := 0) (B' := 0)
            (Q := fun t bs => (as ++ bs).length = n ∧ Inv (i0 + n) (as ++ bs) t) fun t bs hb =>
              PRun.ret (by simpa using hb)
          simpa only [Nat.add_zero] using h2
      exact h1.mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega) fun _ _ h => h
  simpa using key n i0 [] s (by omega) le_rfl (by simp) h0
end Runs
section Tools
variable {s t u : MachineState}
def prepClob : List Reg := .x3 :: .x4 :: .x20 :: callerClob
theorem args_of_prepClob {gd : Item} {r src dst : Nat}
    (a : Args s gd r src dst) (h : RegsPreserved prepClob s t) : Args t gd r src dst := by
  constructor
  all_goals intros; rw [h _ (by decide)]
  exacts [a.sp, a.h8, a.h9, a.h18, a.h19, a.h21, a.h22, a.h23, a.h24, a.h25, a.h26, a.h27]
def PFr (cl : List Reg) (rs : List (Nat × Nat)) (s t : MachineState) : Prop := RegsPreserved cl s t ∧ MemEqOutside rs s t
theorem PFr.refl (cl : List Reg) (rs : List (Nat × Nat)) (s : MachineState) : PFr cl rs s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
def PSub (rs rs' : List (Nat × Nat)) : Prop := ∀ r ∈ rs, ∃ r' ∈ rs', r'.1 ≤ r.1 ∧ r.2 ≤ r'.2
theorem PFr.weaken {cl cl' : List Reg} {rs rs' : List (Nat × Nat)} (h : PFr cl rs s t) (hc : ∀ r ∈ cl, r ∈ cl')
    (hr : PSub rs rs') : PFr cl' rs' s t :=
  ⟨h.1.mono hc, h.2.mono fun a ha r hr' => by obtain ⟨r', h1, h2, h3⟩ := hr r hr'; have := ha r' h1; omega⟩
theorem PFr.trans {cl : List Reg} {rs : List (Nat × Nat)} (h : PFr cl rs s t) (h' : PFr cl rs t u) : PFr cl rs s u :=
  ⟨h.1.trans h'.1 (fun _ h => h) fun _ h => h, h.2.trans h'.2⟩
theorem pfrR {r : Result} {cl : List Reg} (h : regFilePreserved cl r.st.regs = true) (hm : r.st.mem = [])
    (rs : List (Nat × Nat)) : PFr cl rs s (r.toState s) :=
  ⟨SymState.regsPreserved h s _, fun a _ => SymState.memEq_of_nil hm s _ a⟩
theorem pshl (a k : Nat) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
theorem pshr {a : Nat} (k : Nat) (h : a < 2 ^ 64) : BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  have : a / 2 ^ k ≤ a := Nat.div_le_self _ _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt h, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]
theorem pinj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this,
    fun h => by rw [h]⟩
theorem pne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = !decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h ((pinj ha hb).1 e)
    simp [this, h]
theorem pult {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]
theorem pav {a : Nat} (h8 : a % 8 = 0) (h : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)
theorem pand {a : Nat} (k : Nat) (ha : a < 2 ^ 64) (hk : k < 64) :
    BitVec.ofNat 64 a &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (a % 2 ^ k) := by
  have h := bv_and_mask_eq (BitVec.ofNat 64 a) k hk
  rw [bv_ofNat_toNat_of_lt ha] at h
  exact h
theorem pand1 {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a &&& 1#64 = BitVec.ofNat 64 (a % 2) := pand 1 ha (by decide)
theorem pand3 {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a &&& 7#64 = BitVec.ofNat 64 (a % 8) := pand 3 ha (by decide)
theorem pand4 {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a &&& 15#64 = BitVec.ofNat 64 (a % 16) := pand 4 ha (by decide)
theorem pand8 {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a &&& 255#64 = BitVec.ofNat 64 (a % 256) := pand 8 ha (by decide)
theorem pand9 {a : Nat} (ha : a < 2 ^ 64) : BitVec.ofNat 64 a &&& 511#64 = BitVec.ofNat 64 (a % 512) := pand 9 ha (by decide)
theorem psub_imm {a k : Nat} (hk : k ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - k) = BitVec.ofNat 64 (a - k) := by
  rw [bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [show a + (2 ^ 64 - k) = (a - k) + 2 ^ 64 by omega, Nat.add_mod_right]
theorem synNeg {g : Nat} (hg : g < 1024) (n : Nat) (hn : 2 ^ 64 - 256 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 (0xb0000 + 256 * (g + 1)) + BitVec.ofNat 64 n =
      BitVec.ofNat 64 (0xb0000 + 256 * g + (n - (2 ^ 64 - 256))) := by
  have h : n = 2 ^ 64 - (2 ^ 64 - n) := by omega
  rw [h, psub_imm (by omega) (by omega)]
  apply congrArg (BitVec.ofNat 64); omega
theorem pmem {rs : List (Nat × Nat)} (h : MemEqOutside rs s t) {a : Nat} (ha : a < 2 ^ 64)
    (hr : ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a) : t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) :=
  h _ (by rwa [bv_ofNat_toNat_of_lt ha])
def PNd (s : MachineState) (a : Nat) (nd : Node) : Prop :=
  s.getMem (BitVec.ofNat 64 a) = nodeLo0 nd ∧ s.getMem (BitVec.ofNat 64 (a + 8)) = nodeLo1 nd ∧
    s.getMem (BitVec.ofNat 64 (a + 16)) = BitVec.ofNat 64 (nodeHiBit nd)
theorem pnd_iff {a : Nat} {nd : Node} : NodeAt s (BitVec.ofNat 64 a) nd ↔ PNd s a nd := by
  simp only [NodeAt, PNd, bv_ofNat_add]
theorem PNd.frame {rs : List (Nat × Nat)} {a : Nat} {nd : Node} (h : PNd s a nd) (hm : MemEqOutside rs s t)
    (ha : a + 24 ≤ 2 ^ 64) (hr : ∀ r ∈ rs, a + 24 ≤ r.1 ∨ r.2 ≤ a) : PNd t a nd :=
  ⟨(pmem hm (by omega) fun r h => by have := hr r h; omega).trans h.1,
    (pmem hm (by omega) fun r h => by have := hr r h; omega).trans h.2.1,
    (pmem hm (by omega) fun r h => by have := hr r h; omega).trans h.2.2⟩
theorem store3 {k0 k1 k2 : Addr} {v0 v1 v2 : E} {a : Nat} {nd : Node}
    (ht : ∀ x, t.getMem x = memEval s [(k2, v2), (k1, v1), (k0, v0)] x)
    (ha : a + 24 ≤ 2 ^ 64) (h0 : k0.eval s = BitVec.ofNat 64 a) (h1 : k1.eval s = BitVec.ofNat 64 (a + 8))
    (h2 : k2.eval s = BitVec.ofNat 64 (a + 16))
    (e0 : v0.eval s = nodeLo0 nd) (e1 : v1.eval s = nodeLo1 nd) (e2 : v2.eval s = BitVec.ofNat 64 (nodeHiBit nd)) :
    PNd t a nd ∧ MemEqOutside [(a, a + 24)] s t := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  · rw [ht]; simp only [memEval, h0, h1, h2, e0]
    rw [if_neg (by rw [pinj (by omega) (by omega)]; omega),
      if_neg (by rw [pinj (by omega) (by omega)]; omega), if_true]
  · rw [ht]; simp only [memEval, h0, h1, h2, e1]
    rw [if_neg (by rw [pinj (by omega) (by omega)]; omega), if_true]
  · rw [ht]; simp only [memEval, h0, h1, h2, e2, if_true]
  · have hx := hx _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 24 → x ≠ BitVec.ofNat 64 (a + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega
    rw [ht]; simp only [memEval, h0, h1, h2]
    rw [if_neg (hn 16 (by omega)), if_neg (hn 8 (by omega)), if_neg (by simpa using hn 0 (by omega))]
theorem htPos_lt (p : HTPos) : p.nat < 2 ^ 40 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 992 := p.lf1.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 412 := p.lf3.isLt
  unfold HTPos.nat; omega
open Lean.Parser.Tactic in
macro "pev " "[" xs:simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval,
    E.eval, BinOp.eval, CmpOp.eval, RegFile.get, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, $xs,*])
end Tools
section Seeds
abbrev Pair := Word × Word
def valP (p : Pair) : Nat := p.1.toNat + 2 ^ 64 * p.2.toNat
theorem valP_lt (p : Pair) : valP p < 2 ^ 128 := by have := p.1.isLt; have := p.2.isLt; unfold valP; omega
def keepP (p : Pair) : Bool := decide (valP p < P_D)
def ltBit (x y : Word) : Word := if x.ult y then 1#64 else 0#64
def carryL (x y : Word) : Word := if (x + y).ult x then 1#64 else 0#64
def flagP (lo hi : Word) : Word := ltBit lo 0xffffffffffffff61#64 ||| ltBit hi 0xffffffffffffffff#64
theorem flagP_eq (lo hi : Word) : flagP lo hi = if keepP (lo, hi) then 1#64 else 0#64 := by
  have h1 := lo.isLt; have h2 := hi.isLt
  have hiff : (lo.toNat < 18446744073709551457 ∨ hi.toNat < 18446744073709551615) ↔ valP (lo, hi) < P_D := by
    simp only [valP, P_D]; omega
  simp only [flagP, ltBit, keepP, BitVec.ult, BitVec.reduceToNat, decide_eq_true_eq]
  by_cases a : lo.toNat < 18446744073709551457 <;> by_cases b : hi.toNat < 18446744073709551615
  · simp [a, b, hiff.1 (Or.inl a)]
  · simp [a, b, hiff.1 (Or.inl a)]
  · simp [a, b, hiff.1 (Or.inr b)]
  · have hno : ¬ valP (lo, hi) < P_D := fun h => by rcases hiff.2 h with h | h <;> contradiction
    simp [a, b, hno]
theorem carryL_val (x y : Word) : (x + y).toNat + 2 ^ 64 * (carryL x y).toNat = x.toNat + y.toNat := by
  have := x.isLt; have := y.isLt
  simp only [carryL, BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
  split <;> simp only [BitVec.reduceToNat] <;> omega
def rawAddP (p q : Pair) : Pair :=
  let lo := p.1 + q.1
  let c0 := carryL p.1 q.1
  let u := p.2 + q.2
  let c1 := carryL p.2 q.2
  let hi := u + c0
  let c2 := carryL u c0
  let lo2 := lo + 159#64
  let c3 := if lo2.ult 159#64 then 1#64 else 0#64
  let hi2 := hi + c3
  let c4 := if hi2.ult hi then 1#64 else 0#64
  if ((c1 ||| c2) ||| c4) = 0#64 then (lo, hi) else (lo2, hi2)
theorem rawAddP_val {p q : Pair} (hp : valP p < P_D) (hq : valP q < P_D) :
    valP (rawAddP p q) = (valP p + valP q) % P_D := by
  have h0 := carryL_val p.1 q.1
  have h1 := carryL_val p.2 q.2
  have h2 := carryL_val (p.2 + q.2) (carryL p.1 q.1)
  have hc0 : carryL p.1 q.1 = 0#64 ∨ carryL p.1 q.1 = 1#64 := by unfold carryL; split <;> simp
  have hc1 : carryL p.2 q.2 = 0#64 ∨ carryL p.2 q.2 = 1#64 := by unfold carryL; split <;> simp
  have hc2 : carryL (p.2 + q.2) (carryL p.1 q.1) = 0#64 ∨ carryL (p.2 + q.2) (carryL p.1 q.1) = 1#64 := by
    unfold carryL; split <;> simp
  have hlo := (p.1 + q.1).isLt; have hu := (p.2 + q.2).isLt; have hhi := (p.2 + q.2 + carryL p.1 q.1).isLt
  have hp1 := p.1.isLt; have hp2 := p.2.isLt; have hq1 := q.1.isLt; have hq2 := q.2.isLt
  have hsum : (p.1 + q.1).toNat + 2 ^ 64 * (p.2 + q.2 + carryL p.1 q.1).toNat +
      2 ^ 128 * ((carryL p.2 q.2).toNat + (carryL (p.2 + q.2) (carryL p.1 q.1)).toNat) = valP p + valP q := by
    unfold valP; omega
  set lo := p.1 + q.1
  set hi := p.2 + q.2 + carryL p.1 q.1
  set c3 : Word := if (lo + 159#64).ult 159#64 then 1#64 else 0#64
  set c4 : Word := if (hi + c3).ult hi then 1#64 else 0#64
  have hc3_val : (lo + 159#64).toNat + 2 ^ 64 * c3.toNat = lo.toNat + 159 := by
    change (lo + 159#64).toNat + 2 ^ 64 * (if (lo + 159#64).ult 159#64 then (1#64 : Word) else 0#64).toNat = lo.toNat + 159
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.reduceToNat]
    split <;> simp only [BitVec.reduceToNat] <;> omega
  have hc3_b : c3 = 0#64 ∨ c3 = 1#64 := by
    dsimp only [c3]; split <;> simp
  have hc4_val : (hi + c3).toNat + 2 ^ 64 * c4.toNat = hi.toNat + c3.toNat := by
    change (hi + c3).toNat + 2 ^ 64 * (if (hi + c3).ult hi then (1#64 : Word) else 0#64).toNat = hi.toNat + c3.toNat
    have := c3.isLt
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
    split <;> simp only [BitVec.reduceToNat] <;> omega
  have hc4_b : c4 = 0#64 ∨ c4 = 1#64 := by
    dsimp only [c4]; split <;> simp
  have h159 : (lo + 159#64).toNat + 2 ^ 64 * (hi + c3).toNat + 2 ^ 128 * c4.toNat = lo.toNat + 2 ^ 64 * hi.toNat + 159 := by
    omega
  have hlo2_lt := (lo + 159#64).isLt
  have hhi2_lt := (hi + c3).isLt
  unfold rawAddP; dsimp only
  change valP (if ((carryL p.2 q.2 ||| carryL (p.2 + q.2) (carryL p.1 q.1)) ||| c4) = 0#64 then (lo, hi) else (lo + 159#64, hi + c3)) = _
  rcases hc1 with e1 | e1 <;> rcases hc2 with e2 | e2 <;> rcases hc4_b with e4 | e4 <;>
    simp only [e1, e2, e4, BitVec.reduceOr, show (1#64 : Word) ≠ 0#64 by decide, ite_true, ite_false] <;>
    simp only [e1, e2, e4, BitVec.reduceToNat] at hsum h159 <;>
    simp only [valP, P_D] at hp hq hsum h159 ⊢ <;> omega
def updateP : List Pair → List Pair
  | [] => []
  | [x] => [x]
  | x :: y :: xs => rawAddP x y :: updateP (y :: xs)
theorem updateP_length : ∀ ps : List Pair, (updateP ps).length = ps.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: xs => by rw [updateP, List.length_cons, updateP_length (y :: xs)]; rfl
theorem updateP_ok : ∀ {ps : List Pair}, (∀ p ∈ ps, valP p < P_D) →
    (updateP ps).map valP = diffStep (ps.map valP) ∧ ∀ p ∈ updateP ps, valP p < P_D
  | [], _ => ⟨rfl, fun _ h => by simp [updateP] at h⟩
  | [x], h => ⟨rfl, fun p hp => by simp [updateP] at hp; subst hp; exact h _ (by simp)⟩
  | x :: y :: xs, h => by
    have hx : valP x < P_D := h _ (by simp)
    have hy : valP y < P_D := h _ (by simp)
    have ⟨h1, h2⟩ := updateP_ok (ps := y :: xs) fun p hp => h _ (by simp [hp])
    refine ⟨?_, ?_⟩
    · simp only [updateP, List.map_cons, diffStep, rawAddP_val hx hy, h1]
    · intro p hp
      simp only [updateP, List.mem_cons] at hp
      rcases hp with rfl | hp
      · rw [rawAddP_val hx hy]; exact Nat.mod_lt _ (by decide)
      · exact h2 p hp
def pairNode (p : Pair) : Node := seedNode (BitVec.ofNat 128 (valP p))
def outputsP : Nat → List Pair → List Node
  | 0, _ => []
  | 1, ps => [pairNode (ps.headD (0#64, 0#64))]
  | n + 2, ps => pairNode (ps.headD (0#64, 0#64)) :: outputsP (n + 1) (updateP ps)
theorem outputsP_eq : ∀ (n : Nat) (ps : List Pair), (∀ p ∈ ps, valP p < P_D) →
    outputsP n ps = seedRow n (ps.map valP)
  | 0, _, _ => rfl
  | 1, ps, _ => by
    cases ps <;> simp [outputsP, seedRow, pairNode, valP]
  | n + 2, ps, h => by
    have ⟨h1, h2⟩ := updateP_ok h
    have hhd : valP (ps.headD (0#64, 0#64)) = (ps.map valP).headD 0 := by cases ps <;> simp [valP]
    rw [outputsP, seedRow, pairNode, hhd, outputsP_eq (n + 1) (updateP ps) h2, h1]
def limbs2 (a : BitVec 256) : Pair × Pair :=
  ((a.extractLsb' 0 64, a.extractLsb' 64 64), (a.extractLsb' 128 64, a.extractLsb' 192 64))
def halves (xs : List (BitVec 256)) : List Pair :=
  xs.flatMap fun a => [(limbs2 a).1, (limbs2 a).2]
theorem halves_length (xs : List (BitVec 256)) : (halves xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [halves, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢; omega
theorem halves_val (xs : List (BitVec 256)) :
    (halves xs).map valP = xs.flatMap fun a => [(a.extractLsb' 0 128).toNat, (a.extractLsb' 128 128).toNat] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [halves, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, ih]
    congr 1; congr 1
    · simp only [limbs2, valP, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
    · congr 1; simp only [limbs2, valP, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
def compactP (xs : List (BitVec 256)) : List Pair :=
  let ds := (halves xs).filter keepP
  ds ++ List.replicate (2 * D_CALLS - ds.length) (0#64, 0#64)
theorem compactP_spec (xs : List (BitVec 256)) (hx : xs.length = D_CALLS) :
    (compactP xs).length = 126 ∧ (compactP xs).map valP = seedDiffs xs ∧
      ∀ p ∈ compactP xs, valP p < P_D := by
  have hl : (halves xs).length = 2 * D_CALLS := by rw [halves_length, hx]
  have hf : ((halves xs).filter keepP).length ≤ 2 * D_CALLS := hl ▸ List.length_filter_le keepP (halves xs)
  have hmap : ((halves xs).filter keepP).map valP =
      ((halves xs).map valP).filter (· < P_D) := by
    induction (halves xs) with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.filter_cons, List.map_cons, keepP]
      by_cases h : valP p < P_D <;> simp [h, ih]
  refine ⟨?_, ?_, ?_⟩
  · simp only [compactP, List.length_append, List.length_replicate, D_CALLS] at hf ⊢; omega
  · simp only [compactP, seedDiffs, List.map_append, hmap, halves_val, List.map_replicate,
      show valP (0#64, 0#64) = 0 from rfl]
    rw [← List.length_map (f := valP), hmap, halves_val]
  · intro p hp
    simp only [compactP, List.mem_append, List.mem_filter, List.mem_replicate] at hp
    rcases hp with ⟨_, h⟩ | ⟨_, rfl⟩
    · simpa [keepP] using h
    · simp [valP, P_D]
def readPair (s : MachineState) (a : Word) : Pair := (s.getMem a, s.getMem (a + 8#64))
def storePair (s t : MachineState) (a : Word) (p : Pair) : Prop :=
  ∀ x, t.getMem x = if x = a + 8#64 then p.2 else if x = a then p.1 else s.getMem x
def Cells (s : MachineState) (a : Nat) : List Pair → Prop
  | [] => True
  | p :: ps => readPair s (W a) = p ∧ Cells s (a + 16) ps
def Nodes (s : MachineState) (a : Nat) : List Node → Prop
  | [] => True
  | nd :: ns => pairNode (readPair s (W a)) = nd ∧ Nodes s (a + 16) ns
theorem Cells.frame {s t : MachineState} {ps : List Pair} {a : Nat}
    (h : Cells s a ps) (hl : a + 16 * ps.length ≤ 0x1000000)
    (he : ∀ x : Word, a ≤ x.toNat → x.toNat < a + 16 * ps.length → t.getMem x = s.getMem x) :
    Cells t a ps := by
  induction ps generalizing a with
  | nil => trivial
  | cons p ps ih =>
    rw [Cells] at h ⊢
    rw [List.length_cons] at hl he
    have e0 : (W a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
    have e8 : (W a + 8#64).toNat = a + 8 := by rw [bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by omega)
    exact ⟨by unfold readPair; rw [he _ (by omega) (by omega), he (W a + 8#64) (by omega) (by omega)]; exact h.1,
      ih h.2 (by omega) fun x l u => he x (by omega) (by omega)⟩
theorem storePair_out {s t : MachineState} {p : Pair} {a : Nat}
    (h : storePair s t (W a) p) (ha : a + 16 ≤ 0x1000000) :
    readPair t (W a) = p ∧ MemEqOutside [(a, a + 16)] s t := by
  have e0 : (W a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
  have e8 : (W a + 8#64).toNat = a + 8 := by rw [bv_ofNat_add]; exact bv_ofNat_toNat_of_lt (by omega)
  have ne : W a ≠ W a + 8#64 := by intro e; rw [e] at e0; omega
  refine ⟨by unfold readPair; rw [h, h, if_neg ne, if_pos rfl, if_pos rfl], fun x hx => ?_⟩
  have hx := hx _ (List.mem_singleton.mpr rfl)
  rw [h, if_neg (show x ≠ W a + 8#64 by rintro rfl; omega),
    if_neg (show x ≠ W a by rintro rfl; omega)]
theorem readPair_frame {rs : List (Nat × Nat)} {s t : MachineState} {a : Nat} (hm : MemEqOutside rs s t)
    (ha : a + 16 ≤ 2 ^ 64) (hr : ∀ r ∈ rs, a + 16 ≤ r.1 ∨ r.2 ≤ a) :
    readPair t (W a) = readPair s (W a) := by
  unfold readPair
  have h0 := pmem hm (a := a) (by omega) fun r h => by have := hr r h; omega
  have h8 := pmem hm (a := a + 8) (by omega) fun r h => by have := hr r h; omega
  rw [bv_ofNat_add]
  exact Prod.ext h0 h8
theorem cells_push {s : MachineState} {a : Nat} {ps qs : List Pair}
    (h1 : Cells s a ps) (h2 : Cells s (a + 16 * ps.length) qs) : Cells s a (ps ++ qs) := by
  induction ps generalizing a with
  | nil => simpa using h2
  | cons p ps ih =>
    rw [List.cons_append, Cells]
    exact ⟨h1.1, ih h1.2 (by rw [List.length_cons] at h2; convert h2 using 1; omega)⟩
theorem dNodes {s : MachineState} {ns : List Node} {a i : Nat} (h : Nodes s a ns) (hi : i < ns.length) :
    W2At s (W (a + 16 * i)) (ns.getD i 0).toNat ∧ (ns.getD i 0).toNat < 2 ^ 128 := by
  induction ns generalizing i a with
  | nil => simp at hi
  | cons n ns ih =>
    rw [Nodes] at h
    cases i with
    | zero =>
      have hv := valP_lt (readPair s (W a))
      rw [List.getD_cons_zero, ← h.1, Nat.mul_zero, Nat.add_zero, pairNode, seedNode,
        BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv,
        Nat.mod_eq_of_lt (by omega)]
      refine ⟨⟨?_, ?_⟩, hv⟩
      · apply BitVec.eq_of_toNat_eq
        have := (s.getMem (W a)).isLt
        simp only [BitVec.toNat_ofNat, valP, readPair]; omega
      · rw [bv_ofNat_add]
        apply BitVec.eq_of_toNat_eq
        have := (s.getMem (W a)).isLt; have := (s.getMem (W a + 8#64)).isLt
        simp only [BitVec.toNat_ofNat, valP, readPair, bv_ofNat_add]; omega
    | succ i =>
      rw [List.getD_cons_succ, show a + 16 * (i + 1) = a + 16 + 16 * i by omega]
      exact ih h.2 (by simp at hi; omega)
theorem seedRow_length (n : Nat) (ds : List Nat) : (seedRow n ds).length = n := by
  induction n generalizing ds with
  | zero => rfl
  | succ n ih => cases n with
    | zero => rfl
    | succ n => rw [seedRow, List.length_cons, ih]
pblock bSInitB 450 6
pblock bSInitPrf 560 14
pblock bSStore 574 1
pblock bSBack 576 4
pblock bSRet 584 1
pblock bSCmpStart 456 4
pblock bSCmp 24 11
pblock bSCmpJump 35 1
pblock bSPadChk 496 1
pblock bSPad 497 3
pblock bSEmitInit 39 3
pblock bSEmit 42 7
pblock bSEmitJump 49 1
pblock bSEmitTramp 382 1
pblock bSRead 530 4
pblock bSAddA 534 8
pblock bSAddB 542 1
pblock bSAddC 543 3
pblock bSStoreU 546 4
pblock bSBackE 550 1
abbrev seedR : List (Nat × Nat) := [(0x1000, 0x1060), (0x40000, 0x60000)]
def sPtr (i : Nat) : Nat := 0x40000 + 32 * i
def sHdr (i : Nat) : Word := packHdr0 TAG_PRF 1 14 i 0 0 0
structure SPrfSt (u : MachineState) (seed : BitVec 128) (pos i : Nat) : Prop where
  pc : u.pc = pcP (if i < D_CALLS then 574 else 584)
  x1 : u.getReg .x1 = 0x4200#64
  x5 : u.getReg .x5 = 0#64
  x10 : u.getReg .x10 = 0x1000#64
  x11 : u.getReg .x11 = 64#64
  x12 : u.getReg .x12 = W (sPtr i)
  x13 : u.getReg .x13 = W (D_CALLS - i)
  x14 : u.getReg .x14 = sHdr i
  x15 : u.getReg .x15 = 0x10000#64
  w1 : u.getMem 0x1008#64 = W pos
  w2 : u.getMem 0x1010#64 = seed.extractLsb' 0 64
  w3 : u.getMem 0x1018#64 = seed.extractLsb' 64 64
  pad : u.getMem 0x1020#64 = 0#64 ∧ u.getMem 0x1028#64 = 0#64 ∧
        u.getMem 0x1030#64 = 0#64 ∧ u.getMem 0x1038#64 = 0#64
theorem sInit_run (hc : Pa im) {s : MachineState} {seed : BitVec 128} {pos : Nat}
    (hpc : s.pc = pcP 450) (_h5 : s.getReg .x5 = 0#64) (hpos : s.getMem 0x10e0#64 = W pos) (hsk : SkSeedInMem s seed) :
    ∃ u, Steps im s 20 20 u ∧ SPrfSt u seed pos 0 ∧ PFr callerClob seedR s u := by
  have st1 := pblk bSInitB hc (by decide) hpc (by pev [bSInitB.res])
  let u1 := bSInitB.res.toState s
  have r1 : RegsPreserved [.x1, .x5, .x13, .x14, .x16] s u1 := SymState.regsPreserved rfl s _
  have hm1 : ∀ x, u1.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have u1_16 : u1.getReg .x16 = W pos := by pev [u1, bSInitB.res, hpos]
  have st2 := pblk bSInitPrf hc (by decide) (s := u1) rfl (by pev [bSInitPrf.res])
  let u := bSInitPrf.res.toState u1
  have r2 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x15] u1 u := SymState.regsPreserved rfl u1 _
  have hm2 : ∀ x, u.getMem x = memEval u1 bSInitPrf.res.st.mem x := fun _ => rfl
  have rAll : RegsPreserved callerClob s u := by
    intro q hq
    exact (r2 q (by intro h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hq (by decide))).trans
      (r1 q (by intro h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> exact hq (by decide)))
  refine ⟨u, st1.trans st2,
    ⟨rfl, (r2 .x1 (by decide)).trans rfl, rfl, rfl, rfl, rfl,
      (r2 .x13 (by decide)).trans rfl, (r2 .x14 (by decide)).trans rfl, rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    rAll, fun x hx => ?_⟩
  · rw [hm2]; simp [bSInitPrf.res, memEval, Addr.eval, E.eval, u1_16]
  · rw [hm2]; simp [bSInitPrf.res, memEval, Addr.eval, E.eval, hm1, hsk.1]
  · rw [hm2]; simp [bSInitPrf.res, memEval, Addr.eval, E.eval, hm1, hsk.2]
  · rw [hm2]; simp [bSInitPrf.res, memEval, Addr.eval, E.eval]
  · rw [hm2]; simp [bSInitPrf.res, memEval, Addr.eval, E.eval]
  · rw [hm2]; simp [bSInitPrf.res, memEval, Addr.eval, E.eval]
  · rw [hm2]; simp [bSInitPrf.res, memEval, Addr.eval, E.eval]
  · have h0 := hx (0x1000, 0x1060) (by simp [seedR])
    rw [hm2, ← hm1 x]
    exact memEval_eq_of_ne _ _ _ fun kv hkv => by
      simp only [bSInitPrf.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [Addr.eval, E.eval]; rintro rfl; revert h0; decide)
structure SPrfLoop (s : MachineState) (seed : BitVec 128) (pos i : Nat) (xs : List (BitVec 256)) (u : MachineState) : Prop where
  st : SPrfSt u seed pos i
  cells : Cells u 0x40000 (halves xs)
  fr : PFr callerClob seedR s u
theorem sPrf_turn (hc : Pa im) {s u : MachineState} {seed : BitVec 128} {pos i : Nat} {xs : List (BitVec 256)}
    (hp : pos < 2 ^ 40) (hi : i < D_CALLS) (hlen : xs.length = i) (inv : SPrfLoop s seed pos i xs u) :
    PRun im u (hQuery (wireBgsPrf pos 14 0 i seed)) 6 1 fun t a => SPrfLoop s seed pos (i + 1) (xs ++ [a]) t := by
  have g := inv.st
  have hpc := g.pc; rw [if_pos hi] at hpc
  have st1 := pblk bSStore hc (by decide) hpc (by pev [bSStore.res, g.x10]; decide)
  let v := bSStore.res.toState u
  have vp : v.pc = pcP 575 := rfl
  have vf : fetch im v = some (.base .ECALL) :=
    (CodeAt.fetch_at hc.1.2.2.2.2.2.2.2.1 15 0x00000073#32 rfl v vp).trans decode_ecall
  have vm : ∀ x, x ≠ 0x1000#64 → v.getMem x = u.getMem x := fun x hx => by
    simp [v, Result.toState_getMem, bSStore.res, memEval, Addr.eval, E.eval, g.x10, hx, Ne.symm hx]
  have v0 : v.getMem 0x1000#64 = sHdr i := by
    simp [v, Result.toState_getMem, bSStore.res, memEval, Addr.eval, E.eval, g.x10, g.x14]
  have v12 : v.getReg .x12 = W (sPtr i) := g.x12
  have hbnd : sPtr i + 32 ≤ 0x407e0 := by unfold D_CALLS at hi; unfold sPtr; omega
  have va := hashArgumentsValid_of v 0x1000#64 _ 1 g.x10 g.x11 v12 le_rfl (by decide) (by decide)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold sPtr; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
  have hq : hashInput v = wireBgsPrf pos 14 0 i seed := by
    unfold wireBgsPrf wirePrf
    rw [show bgsWord1 pos 0 0 = pos by simp [bgsWord1]; exact hp]
    apply hashInput_eq_mkQuery v 0x1000#64 1 le_rfl _ g.x10 g.x11 (by decide) (by decide)
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact v0
    · exact (vm _ (by decide)).trans g.w1
    · exact (vm _ (by decide)).trans g.w2
    · exact (vm _ (by decide)).trans g.w3
    · exact (vm _ (by decide)).trans g.pad.1
    · exact (vm _ (by decide)).trans g.pad.2.1
    · exact (vm _ (by decide)).trans g.pad.2.2.1
    · exact (vm _ (by decide)).trans g.pad.2.2.2
  have hrun : PRun im v (hQuery (wireBgsPrf pos 14 0 i seed)) 1 1 fun z a => z = writeHash v a :=
    (SimRun.of_hash vf g.x5 va hq).conseq le_rfl fun _ _ _ ⟨eq, hcost⟩ _ =>
      ⟨eq, by rw [hcost]; simp only [Cost, wireBgsPrf, wirePrf, mkQuery_blocks]; omega⟩
  refine PRun.steps st1 le_rfl (PRun.andThen (c := 4) hrun ?_)
  rintro _ a rfl
  let z := writeHash v a
  have zp : z.pc = pcP 576 := by rw [show z = _ from rfl, writeHash_pc, vp]; rfl
  have rz : ∀ r, z.getReg r = u.getReg r := fun r =>
    (writeHash_getReg v a r).trans (SymState.regsPreserved (clob := []) rfl u _ r (by simp))
  have st2 := pblk bSBack hc (by decide) zp trivial
  let t := bSBack.res.toState z
  have tm : ∀ x, t.getMem x = z.getMem x := SymState.memEq_of_nil rfl z _
  have tmem : ∀ x : Word, x ≠ 0x1000#64 → (x.toNat < sPtr i ∨ sPtr i + 32 ≤ x.toNat) → t.getMem x = u.getMem x := by
    intro x hx hn
    rw [tm, ← vm x hx]
    apply writeHash_getMem_ne
    all_goals rw [v12]; rintro rfl
    all_goals simp only [W, bv_ofNat_add, bv_ofNat_toNat_of_lt (show sPtr i < 2 ^ 64 by omega)] at hn
    all_goals try rw [bv_ofNat_toNat_of_lt (by omega)] at hn
    all_goals omega
  have buf : ∀ x : Word, 0x1008 ≤ x.toNat → x.toNat < 0x1040 → t.getMem x = u.getMem x :=
    fun x h1 h2 => tmem x (by rintro rfl; revert h1; decide) (by unfold sPtr; omega)
  have h14 : sHdr i + 0x10000#64 = sHdr (i + 1) := by
    clear * - hi; unfold sHdr D_CALLS at *; revert i; decide +kernel
  refine ⟨t, 4, le_rfl, st2, ⟨⟨?_, (rz _).trans g.x1, (rz _).trans g.x5, (rz _).trans g.x10, (rz _).trans g.x11, ?_,
    ?_, ?_, (rz _).trans g.x15,
    (buf _ (by decide) (by decide)).trans g.w1, (buf _ (by decide) (by decide)).trans g.w2,
    (buf _ (by decide) (by decide)).trans g.w3,
    ⟨(buf _ (by decide) (by decide)).trans g.pad.1, (buf _ (by decide) (by decide)).trans g.pad.2.1,
     (buf _ (by decide) (by decide)).trans g.pad.2.2.1, (buf _ (by decide) (by decide)).trans g.pad.2.2.2⟩⟩,
    ?_, ?_, ?_⟩⟩
  · pev [t, bSBack.res, rz, g.x13, bv_ofNat_add, D_CALLS]
    clear * - hi; revert i; decide +kernel
  · pev [t, bSBack.res, rz, g.x12, bv_ofNat_add]; apply congrArg W; unfold sPtr; omega
  · pev [t, bSBack.res, rz, g.x13, bv_ofNat_add, D_CALLS]
    clear * - hi; revert i; decide +kernel
  · pev [t, bSBack.res, rz, g.x14, g.x15]; exact h14
  · rw [show halves (xs ++ [a]) = halves xs ++ halves [a] by simp [halves]]
    refine cells_push (inv.cells.frame (by rw [halves_length, hlen]; unfold D_CALLS at hi; omega) fun x h1 h2 =>
      tmem x (by rintro rfl; revert h1; decide) (by rw [halves_length, hlen] at h2; unfold sPtr; omega)) ?_
    rw [halves_length, hlen, show 0x40000 + 16 * (2 * i) = sPtr i by unfold sPtr; omega]
    have hw := writeHash_getMem_words v a
    rw [v12] at hw
    have ha16 : W (sPtr i + 16) = W (sPtr i) + 16#64 := (bv_ofNat_add _ 16).symm
    have ha24 : W (sPtr i) + 16#64 + 8#64 = W (sPtr i) + 24#64 := by rw [BitVec.add_assoc]; rfl
    change readPair t (W (sPtr i)) = _ ∧ readPair t (W (sPtr i + 16)) = _ ∧ True
    simp only [readPair, tm, z, ha16, ha24, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2, limbs2, and_true]
  · intro r hr
    exact (SymState.regsPreserved (clob := callerClob) rfl z _ r hr).trans ((rz r).trans (inv.fr.1 r hr))
  · intro x hx
    have h1 := hx (0x1000, 0x1060) (by simp [seedR])
    have h2 := hx (0x40000, 0x60000) (by simp [seedR])
    exact (tmem x (by rintro rfl; revert h1; decide) (by unfold sPtr at *; omega)).trans (inv.fr.2 x hx)
theorem sCmp_step (hc : Pa im) {s : MachineState} (hpc : s.pc = pcP 24) {a b : Nat}
    (h10 : s.getReg .x10 = W a) (h11 : s.getReg .x11 = W b)
    (ha8 : a % 8 = 0) (hb8 : b % 8 = 0) (ha : a + 16 ≤ 0x1000000) (hb : b + 16 ≤ 0x1000000) :
    ∃ t, Steps im s 11 11 t ∧
      t.pc = (if W (a + 16) = s.getReg .x13 then pcP 35 else pcP 24) ∧
      t.getReg .x10 = W (a + 16) ∧
      t.getReg .x11 = W (b + if keepP (readPair s (W a)) then 16 else 0) ∧
      storePair s t (W b) (readPair s (W a)) ∧ RegsPreserved [.x10, .x11, .x14, .x15, .x16, .x17] s t := by
  have st := pblk bSCmp hc (by decide) hpc (by
    pev [bSCmp.res, h10, h11, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav hb8 (by omega), pav (by omega) (by omega), pav ha8 (by omega)⟩)
  let t := bSCmp.res.toState s
  refine ⟨t, st, ?_, ?_, ?_, fun x => ?_, SymState.regsPreserved rfl s _⟩
  · pev [t, bSCmp.res, h10, bv_ofNat_add]
    by_cases e : W (a + 16) = s.getReg .x13 <;> simp [e] <;> rfl
  · pev [t, bSCmp.res, h10, bv_ofNat_add]
  · have hfl : ((if (s.getMem (W a)).ult 18446744073709551457#64 then (1 : Word) else 0) |||
        (if (s.getMem (W a + 8#64)).ult 18446744073709551615#64 then (1 : Word) else 0)) <<< 4 =
        W (if keepP (readPair s (W a)) then 16 else 0) := by
      have := flagP_eq (s.getMem (W a)) (s.getMem (W a + 8#64))
      unfold flagP ltBit at this
      rw [show (1 : Word) = 1#64 from rfl, show (0 : Word) = 0#64 from rfl, this]
      unfold readPair; split <;> rfl
    pev [t, bSCmp.res, h10, h11]
    rw [hfl, bv_ofNat_add]
  · simp only [t, Result.toState_getMem, bSCmp.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h11, readPair, BitVec.add_zero]
theorem sPad_loop (hc : Pa im) : ∀ (n : Nat) {s : MachineState} {b : Nat},
    s.pc = pcP 496 → s.getReg .x11 = W b → s.getReg .x13 = W (b + 16 * n) →
    b % 8 = 0 → b + 16 * n ≤ 0x1000000 →
    ∃ t, Steps im s (8 * n + 1) (8 * n + 1) t ∧ t.pc = pcP 39 ∧
      Cells t b (List.replicate n (0#64, 0#64)) ∧
      PFr [.x10, .x11, .x14, .x15, .x16, .x17] [(b, b + 16 * n)] s t
  | 0, s, b, hpc, h11, h13, _, _ => by
    have st := pblk bSPadChk hc (by decide) hpc trivial
    let u := bSPadChk.res.toState s
    refine ⟨u, st, ?_, trivial, pfrR rfl rfl _⟩
    pev [u, bSPadChk.res, h11, h13]; simp; rfl
  | n + 1, s, b, hpc, h11, h13, hb8, hb => by
    have stc1 := pblk bSPadChk hc (by decide) hpc trivial
    let c1 := bSPadChk.res.toState s
    have fc1 : PFr [] [] s c1 := pfrR rfl rfl _
    have c1_p : c1.pc = pcP 497 := by
      pev [c1, bSPadChk.res, h11, h13]
      rw [if_neg (by rw [beq_iff_eq, pinj (by omega) (by omega)]; omega)]; rfl
    have c1_11 : c1.getReg .x11 = W b := (fc1.1 .x11 (by decide)).trans h11
    have c1_13 : c1.getReg .x13 = W (b + 16 * (n + 1)) := (fc1.1 .x13 (by decide)).trans h13
    have st1 := pblk bSPad hc (by decide) c1_p (by
      pev [bSPad.res, c1_11, BitVec.add_zero]; exact pav hb8 (by omega))
    let u1 := bSPad.res.toState c1
    have ru1 : RegsPreserved [.x11] c1 u1 := SymState.regsPreserved rfl c1 _
    have u1_p : u1.pc = pcP 496 := rfl
    have u1_11 : u1.getReg .x11 = W (b + 8) := by pev [u1, bSPad.res, c1_11, bv_ofNat_add]
    have u1_13 : u1.getReg .x13 = W (b + 16 * (n + 1)) := (ru1 .x13 (by decide)).trans c1_13
    have stc2 := pblk bSPadChk hc (by decide) u1_p trivial
    let c2 := bSPadChk.res.toState u1
    have fc2 : PFr [] [] u1 c2 := pfrR rfl rfl _
    have c2_p : c2.pc = pcP 497 := by
      pev [c2, bSPadChk.res, u1_11, u1_13]
      rw [if_neg (by rw [beq_iff_eq, pinj (by omega) (by omega)]; omega)]; rfl
    have c2_11 : c2.getReg .x11 = W (b + 8) := (fc2.1 .x11 (by decide)).trans u1_11
    have c2_13 : c2.getReg .x13 = W (b + 16 * (n + 1)) := (fc2.1 .x13 (by decide)).trans u1_13
    have st2 := pblk bSPad hc (by decide) c2_p (by
      pev [bSPad.res, c2_11, BitVec.add_zero]; exact pav (by omega) (by omega))
    let u := bSPad.res.toState c2
    have ru : RegsPreserved [.x11] s u :=
      (fc1.1.trans ru1 (by decide) (by decide)).trans
        (fc2.1.trans (SymState.regsPreserved (clob := [.x11]) rfl c2 _) (by decide) (by decide))
        (fun _ h => h) (fun _ h => h)
    have hsp : storePair s u (W b) (0#64, 0#64) := fun x => by
      have hc2m : ∀ y, c2.getMem y = u1.getMem y := fun y => fc2.2 y (by simp)
      have hc1m : ∀ y, c1.getMem y = s.getMem y := fun y => fc1.2 y (by simp)
      simp only [u, Result.toState_getMem, bSPad.res, memEval, Addr.eval, E.eval, c2_11, BitVec.add_zero, hc2m]
      simp only [u1, Result.toState_getMem, bSPad.res, memEval, Addr.eval, E.eval, c1_11, BitVec.add_zero, bv_ofNat_add, hc1m]
    obtain ⟨hr, hm⟩ := storePair_out hsp (by omega)
    have up : u.pc = pcP 496 := rfl
    have u11 : u.getReg .x11 = W (b + 16) := by pev [u, bSPad.res, c2_11, bv_ofNat_add]
    have u13 : u.getReg .x13 = W (b + 16 + 16 * n) := by
      rw [ru .x13 (by decide), h13]; congr 1; omega
    obtain ⟨t, st3, tp, tc, tf⟩ := sPad_loop hc n up u11 u13 (by omega) (by omega)
    have hsteps := (((stc1.trans st1).trans stc2).trans st2).trans st3
    change Steps im s (8 + (8 * n + 1)) (8 + (8 * n + 1)) t at hsteps
    rw [show 8 + (8 * n + 1) = 8 * (n + 1) + 1 by omega] at hsteps
    refine ⟨t, hsteps, tp, ?_, ?_⟩
    · rw [List.replicate_succ, Cells]
      refine ⟨?_, tc⟩
      unfold readPair
      rw [pmem tf.2 (by omega) (by simp), bv_ofNat_add, pmem tf.2 (by omega) (by simp), ← bv_ofNat_add]
      exact hr
    · exact (PFr.weaken ⟨ru, hm⟩ (by decide)
        (by intro r hr'; simp at hr'; subst hr'; exact ⟨(b, b + 16 * (n + 1)), by simp, le_rfl, by omega⟩)).trans
        (tf.weaken (fun _ h => h) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(b, b + 16 * (n + 1)), by simp, by omega, by omega⟩))
theorem sCompact_loop (hc : Pa im) : ∀ (ps : List Pair) {s : MachineState} {a b n : Nat},
    s.pc = pcP (if ps = [] then 35 else 24) → s.getReg .x10 = W a → s.getReg .x11 = W b →
    s.getReg .x13 = W (b + 16 * n) → a % 8 = 0 → b % 8 = 0 → b ≤ a →
    a + 16 * ps.length = b + 16 * n → b + 16 * n ≤ 0x1000000 → Cells s a ps →
    ∃ t k, k ≤ 11 * ps.length + 2 + 8 * (n - (ps.filter keepP).length) ∧
      Steps im s k k t ∧ t.pc = pcP 39 ∧
      Cells t b (ps.filter keepP ++ List.replicate (n - (ps.filter keepP).length) (0#64, 0#64)) ∧
      PFr [.x10, .x11, .x14, .x15, .x16, .x17] [(b, b + 16 * n)] s t
  | [], s, a, b, n, hpc, _, h11, h13, _, hb8, _, _, hb, _ => by
    simp only [if_true] at hpc
    have stj := pblk bSCmpJump hc (by decide) hpc trivial
    let u := bSCmpJump.res.toState s
    have fu : PFr [.x10, .x11, .x14, .x15, .x16, .x17] [(b, b + 16 * n)] s u := pfrR rfl rfl _
    obtain ⟨t, st2, tp, tc, tf⟩ := sPad_loop hc n (s := u) rfl h11 h13 hb8 hb
    exact ⟨t, 1 + (8 * n + 1), by simp; omega, stj.trans st2, tp, by simpa using tc, fu.trans tf⟩
  | p :: ps, s, a, b, n, hpc, h10, h11, h13, ha8, hb8, hba, heq, hb, hcs => by
    simp only [List.cons_ne_nil, if_false] at hpc
    simp only [List.length_cons] at heq
    obtain ⟨u, st1, up, u10, u11, usp, urg⟩ := sCmp_step hc hpc h10 h11 ha8 hb8 (by omega) (by omega)
    rw [Cells] at hcs
    rw [hcs.1] at u11 usp
    obtain ⟨hr, hm⟩ := storePair_out usp (by omega)
    have tail := hcs.2.frame (by omega) fun x l _ => hm x (by simp; omega)
    have up' : u.pc = pcP (if ps = [] then 35 else 24) := by
      rw [up, h13]
      by_cases e : ps = []
      · subst ps; simp only [List.length_nil] at heq
        rw [show b + 16 * n = a + 16 by omega, if_pos rfl, if_pos rfl]
      · have := List.length_pos_iff.mpr e
        rw [if_neg (by rw [pinj (by omega) (by omega)]; omega), if_neg e]
    have hfl := List.length_filter_le keepP ps
    have fu : PFr [.x10, .x11, .x14, .x15, .x16, .x17] [(b, b + 16 * n)] s u :=
      PFr.weaken ⟨urg, hm⟩ (by decide) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(b, b + 16 * n), by simp, le_rfl, by omega⟩)
    cases hk : keepP p with
    | false =>
      simp only [hk, Bool.false_eq_true, if_false, Nat.add_zero] at u11
      obtain ⟨t, k, hk', st2, tp, tc, tf⟩ :=
        sCompact_loop hc ps up' u10 u11 ((urg .x13 (by decide)).trans h13) (by omega) hb8 (by omega) (by omega) hb tail
      simp only [List.filter_cons, hk, Bool.false_eq_true, if_false]
      exact ⟨t, 11 + k, by simp only [List.length_cons]; omega, st1.trans st2, tp, tc, fu.trans tf⟩
    | true =>
      simp only [hk, if_true] at u11
      have en : b + 16 * n = b + 16 + 16 * (n - 1) := by omega
      obtain ⟨t, k, hk', st2, tp, tc, tf⟩ :=
        sCompact_loop hc ps (n := n - 1) up' u10 u11 (by rw [urg .x13 (by decide), h13, ← en])
          (by omega) (by omega) (by omega) (by omega) (by omega) tail
      simp only [List.filter_cons, hk, if_true, List.length_cons, List.cons_append]
      rw [show n - ((ps.filter keepP).length + 1) = n - 1 - (ps.filter keepP).length by omega]
      refine ⟨t, 11 + k, by omega, st1.trans st2, tp, ⟨?_, tc⟩,
        fu.trans (tf.weaken (fun _ h => h) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(b, b + 16 * n), by simp, by omega, by omega⟩))⟩
      unfold readPair
      rw [pmem tf.2 (by omega) (by simp), bv_ofNat_add, pmem tf.2 (by omega) (by simp), ← bv_ofNat_add]
      exact hr
private theorem valP_inj_pre {a b : Pair} (h : valP a = valP b) : a = b := by
  have ha1 := a.1.isLt; have hb1 := b.1.isLt
  unfold valP at h
  exact Prod.ext (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega))

private theorem add_carry64 (x y : Word) :
    (x + y).toNat + 2^64 * (if (x + y).ult y then (1#64 : Word) else 0#64).toNat = x.toNat + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
  split
  · rw [show (1#64 : Word).toNat = 1 from rfl]; omega
  · rw [show (0#64 : Word).toNat = 0 from rfl]; omega

private theorem add_carry64_nat (x y : Word) :
    (x + y).toNat + 2^64 * (if (x + y).ult y then 1 else 0) = x.toNat + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
  split <;> omega

private theorem sub159_lo (x : Word) :
    (x + 18446744073709551457#64).toNat =
      x.toNat + 2^64 * (if x.ult 159#64 then (1#64 : Word) else 0#64).toNat - 159 := by
  have hx := x.isLt
  rw [BitVec.toNat_add, show (18446744073709551457#64 : Word).toNat = 18446744073709551457 from rfl]
  simp only [BitVec.ult, show (159#64 : Word).toNat = 159 from rfl, decide_eq_true_eq]
  split
  · rw [show (1#64 : Word).toNat = 1 from rfl]; omega
  · rw [show (0#64 : Word).toNat = 0 from rfl]; omega

private theorem prebias_sum {B p0 p1 q0 q1 a0 c0 a1 lo c1 hi0 hi o1 o2 : Nat}
    (hc0 : a0 + B * c0 = p0 + 159) (ha1 : a1 = p1 + c0)
    (hc1 : lo + B * c1 = a0 + q0)
    (ho1 : hi0 + B * o1 = a1 + q1) (ho2 : hi + B * o2 = hi0 + c1) :
    lo + B * hi + B * B * (o1 + o2) = (p0 + B * p1) + (q0 + B * q1) + 159 := by
  calc lo + B * hi + B * B * (o1 + o2)
      = lo + B * (hi + B * o2) + B * (B * o1) := by ring
    _ = lo + B * (hi0 + c1) + B * (B * o1) := by rw [ho2]
    _ = (lo + B * c1) + B * (hi0 + B * o1) := by ring
    _ = (a0 + q0) + B * (a1 + q1) := by rw [hc1, ho1]
    _ = (a0 + q0) + B * ((p1 + c0) + q1) := by rw [ha1]
    _ = (a0 + B * c0) + B * p1 + (q0 + B * q1) := by ring
    _ = (p0 + 159) + B * p1 + (q0 + B * q1) := by rw [hc0]
    _ = (p0 + B * p1) + (q0 + B * q1) + 159 := by ring

private theorem prebias_ov_mod {lo hi S : Nat}
    (ht : lo + 2^64 * hi + 2^128 = S + 159) (hS : S < 2 * P_D) :
    lo + 2^64 * hi = S % P_D := by
  have hge : P_D ≤ S := by unfold P_D; omega
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; unfold P_D; omega

private theorem prebias_modadd {p q : Pair} (hp : valP p < P_D) (hq : valP q < P_D) :
    let a0 := p.1 + 159#64
    let c0 : Word := if a0.ult 159#64 then 1#64 else 0#64
    let a1 := p.2 + c0
    let lo := a0 + q.1
    let c1 : Word := if lo.ult q.1 then 1#64 else 0#64
    let hi0 := a1 + q.2
    let hi := hi0 + c1
    let ov := hi0.ult q.2 || hi.ult hi0
    let b : Word := if lo.ult 159#64 then 1#64 else 0#64
    (if ov then (lo, hi) else (lo + 18446744073709551457#64, hi - b)) = rawAddP p q := by
  intro a0 c0 a1 lo c1 hi0 hi ov b
  have hc0 : a0.toNat + 2^64 * c0.toNat = p.1.toNat + 159 := add_carry64 p.1 159#64
  have hc0_le : c0.toNat ≤ 1 := by dsimp only [c0]; split <;> decide
  have ha1 : a1.toNat = p.2.toNat + c0.toNat := by
    have hp2 : p.2.toNat + c0.toNat < 2^64 := by unfold valP P_D at hp; omega
    exact (BitVec.toNat_add p.2 c0).trans (Nat.mod_eq_of_lt hp2)
  have hc1 : lo.toNat + 2^64 * c1.toNat = a0.toNat + q.1.toNat := add_carry64 a0 q.1
  have ho1 : hi0.toNat + 2^64 * (if hi0.ult q.2 then 1 else 0) = a1.toNat + q.2.toNat := add_carry64_nat a1 q.2
  have ho2 : hi.toNat + 2^64 * (if hi.ult hi0 then 1 else 0) = hi0.toNat + c1.toNat := by
    have h := add_carry64_nat c1 hi0
    have hcomm : c1 + hi0 = hi := BitVec.add_comm c1 hi0
    rw [hcomm, Nat.add_comm c1.toNat hi0.toNat] at h; exact h
  have htot : lo.toNat + 2^64 * hi.toNat +
      2^128 * ((if hi0.ult q.2 then 1 else 0) + (if hi.ult hi0 then 1 else 0)) =
      valP p + valP q + 159 := by
    have h := prebias_sum hc0 ha1 hc1 ho1 ho2
    rw [show (2^64 : Nat) * 2^64 = 2^128 by decide] at h
    exact h
  apply valP_inj_pre
  rw [rawAddP_val hp hq]
  cases h1 : hi0.ult q.2 <;> cases h2 : hi.ult hi0
  · simp only [ov, h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero] at htot ⊢
    have hsub_lo : (lo + 18446744073709551457#64).toNat = lo.toNat + 2^64 * b.toNat - 159 := sub159_lo lo
    have hlo_lt := lo.isLt; have hhi_lt := hi.isLt
    have hlt_PD : valP p + valP q < P_D := by
      have : lo.toNat + 2^64 * hi.toNat < 2^128 := by
        have h1' : lo.toNat < 2^64 := hlo_lt
        have h2' : hi.toNat + 1 ≤ 2^64 := hhi_lt
        have := Nat.mul_le_mul_left (2^64) h2'
        rw [Nat.mul_add, Nat.mul_one, show (2^64 : Nat) * 2^64 = 2^128 by decide] at this
        omega
      unfold P_D; omega
    rw [Nat.mod_eq_of_lt hlt_PD]
    change (lo + 18446744073709551457#64).toNat + 2^64 * (hi - b).toNat = valP p + valP q
    rw [hsub_lo]
    cases hlt : lo.ult 159#64
    · have hlo_ge : 159 ≤ lo.toNat := by
        simp only [BitVec.ult, show (159#64 : Word).toNat = 159 from rfl, decide_eq_false_iff_not, Nat.not_lt] at hlt; exact hlt
      have hb0 : b = 0#64 := by simp [b, hlt]
      rw [hb0, BitVec.sub_zero, show (0#64 : Word).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
      exact (Nat.sub_add_comm hlo_ge).symm.trans (by rw [htot, Nat.add_sub_cancel])
    · have hlo_small : lo.toNat < 159 := by
        simp only [BitVec.ult, show (159#64 : Word).toNat = 159 from rfl, decide_eq_true_eq] at hlt; exact hlt
      have hb1 : b = 1#64 := by simp [b, hlt]
      have hhi_pos : 1 ≤ hi.toNat := by
        by_contra h0; have hz : hi.toNat = 0 := Nat.eq_zero_of_not_pos h0
        rw [hz, Nat.mul_zero, Nat.add_zero] at htot
        have : lo.toNat < valP p + valP q + 159 := Nat.lt_of_lt_of_le hlo_small (Nat.le_add_left _ _)
        exact Nat.ne_of_lt this htot
      have hsub_hi : (hi - 1#64).toNat = hi.toNat - 1 := by
        rw [BitVec.toNat_sub, show (1#64 : Word).toNat = 1 from rfl]
        have h1 : 2^64 - 1 + hi.toNat = 2^64 + (hi.toNat - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hb1, hsub_hi, show (1#64 : Word).toNat = 1 from rfl, Nat.mul_one]
      have hdist : 2^64 * (hi.toNat - 1) = 2^64 * hi.toNat - 2^64 := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hgeB : 2^64 ≤ 2^64 * hi.toNat := Nat.le_mul_of_pos_right _ hhi_pos
      have hge159 : 159 ≤ lo.toNat + 2^64 := Nat.le_add_left_of_le (by decide)
      rw [hdist, ← Nat.sub_add_comm hge159, Nat.add_assoc, Nat.add_sub_cancel' hgeB, htot, Nat.add_sub_cancel]
  · simp only [ov, h1, h2, Bool.false_or, ↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.mul_one] at htot ⊢
    exact prebias_ov_mod htot (Nat.add_lt_add hp hq |> fun h => by rw [Nat.two_mul]; exact h)
  · simp only [ov, h1, h2, Bool.true_or, ↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.mul_one] at htot ⊢
    exact prebias_ov_mod htot (Nat.add_lt_add hp hq |> fun h => by rw [Nat.two_mul]; exact h)
  · exfalso
    simp only [h1, h2, ↓reduceIte] at htot
    have h2pd : valP p + valP q + 159 < 2^128 * 2 := by
      have := Nat.add_lt_add hp hq
      unfold P_D at this; omega
    have hge2 : 2^128 * 2 ≤ lo.toNat + 2^64 * hi.toNat + 2^128 * (1 + 1) := Nat.le_add_left _ _
    exact Nat.not_lt_of_ge hge2 (htot ▸ h2pd)

theorem sPair_step (hc : Pa im) {s : MachineState} (hpc : s.pc = pcP 530) {a : Nat}
    (h10 : s.getReg .x10 = W a) (ha8 : a % 8 = 0) (ha : a + 32 ≤ 0x1000000)
    (hp : valP (readPair s (W a)) < P_D) (hq : valP (readPair s (W (a + 16))) < P_D) :
    ∃ t k, k ≤ 20 ∧ Steps im s k k t ∧
      t.pc = (if W (a + 16) = s.getReg .x11 then pcP 550 else pcP 530) ∧
      t.getReg .x10 = W (a + 16) ∧
      storePair s t (W a) (rawAddP (readPair s (W a)) (readPair s (W (a + 16)))) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30] s t := by
  have st1 := pblk bSRead hc (by decide) hpc (by
    pev [bSRead.res, h10, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega), pav ha8 (by omega)⟩)
  let u := bSRead.res.toState s
  have ru : RegsPreserved [.x14, .x15, .x16, .x17] s u := SymState.regsPreserved rfl s _
  have st2 := pblk bSAddA hc (by decide) (s := u) rfl trivial
  let v1 := bSAddA.res.toState u
  have rv1 : RegsPreserved [.x5, .x6, .x7, .x29] u v1 := SymState.regsPreserved rfl u _
  have hu14 : u.getReg .x14 = s.getMem (W a) := by pev [u, bSRead.res, h10]
  have hu15 : u.getReg .x15 = s.getMem (W a + 8#64) := by pev [u, bSRead.res, h10]
  have hu16 : u.getReg .x16 = s.getMem (W (a + 16)) := by pev [u, bSRead.res, h10, bv_ofNat_add]
  have hu17 : u.getReg .x17 = s.getMem (W (a + 16) + 8#64) := by pev [u, bSRead.res, h10, bv_ofNat_add]
  let p := readPair s (W a)
  let q := readPair s (W (a + 16))
  let a0 := p.1 + 159#64
  let c0 : Word := if a0.ult 159#64 then 1#64 else 0#64
  let a1 := p.2 + c0
  let lo := a0 + q.1
  let c1 : Word := if lo.ult q.1 then 1#64 else 0#64
  let hi0 := a1 + q.2
  let hi := hi0 + c1
  have hv1_5 : v1.getReg .x5 = lo := by pev [v1, bSAddA.res, hu14, hu16]; rfl
  have hv1_7 : v1.getReg .x7 = hi0 := by pev [v1, bSAddA.res, hu14, hu15, hu17]; rfl
  have hv1_29 : v1.getReg .x29 = hi := by pev [v1, bSAddA.res, hu14, hu15, hu16, hu17]; rfl
  have hv1_pc : v1.pc = if hi0.ult q.2 then pcP 546 else pcP 542 := by
    pev [v1, bSAddA.res, hu14, hu15, hu17]
    change (if hi0.ult q.2 then _ else _) = _; split <;> rfl
  have hfin : ∀ {v : MachineState} {kv : Nat}, kv ≤ 16 → Steps im s kv kv v → v.pc = pcP 546 →
      (v.getReg .x5, v.getReg .x29) = rawAddP p q →
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17, .x28, .x29, .x30] s v →
      (∀ x, v.getMem x = s.getMem x) →
      ∃ t k, k ≤ 20 ∧ Steps im s k k t ∧
        t.pc = (if W (a + 16) = s.getReg .x11 then pcP 550 else pcP 530) ∧
        t.getReg .x10 = W (a + 16) ∧
        storePair s t (W a) (rawAddP p q) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30] s t := by
    intro v kv hkv stv vp hadd rv hm
    have v10 : v.getReg .x10 = W a := (rv .x10 (by decide)).trans h10
    have v11 : v.getReg .x11 = s.getReg .x11 := rv .x11 (by decide)
    have st3 := pblk bSStoreU hc (by decide) (s := v) vp (by
      pev [bSStoreU.res, v10, bv_ofNat_add]
      exact ⟨pav (by omega) (by omega), pav ha8 (by omega)⟩)
    let t := bSStoreU.res.toState v
    have rt : RegsPreserved [.x10] v t := SymState.regsPreserved rfl v _
    refine ⟨t, kv + 4, by omega, stv.trans st3, ?_, ?_, fun x => ?_, rv.trans rt (by decide) (by decide)⟩
    · pev [t, bSStoreU.res, v10, v11, bv_ofNat_add]
      by_cases e : W (a + 16) = s.getReg .x11 <;> simp [e] <;> rfl
    · pev [t, bSStoreU.res, v10, bv_ofNat_add]
    · have h1 : v.getReg .x5 = (rawAddP p q).1 := congrArg Prod.fst hadd
      have h2 : v.getReg .x29 = (rawAddP p q).2 := congrArg Prod.snd hadd
      simp only [t, Result.toState_getMem, bSStoreU.res, memEval, Addr.eval, E.eval, v10, BitVec.add_zero]
      rw [hm x, h1, h2]
  have hm1 : ∀ x, v1.getMem x = s.getMem x := fun x =>
    (SymState.memEq_of_nil rfl u _ x).trans (SymState.memEq_of_nil rfl s _ x)
  have rsv1 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17, .x28, .x29, .x30] s v1 :=
    ru.trans rv1 (by decide) (by decide)
  have hmath : (if hi0.ult q.2 || hi.ult hi0 then (lo, hi)
      else (lo + 18446744073709551457#64, hi - (if lo.ult 159#64 then (1#64 : Word) else 0#64))) = rawAddP p q :=
    prebias_modadd hp hq
  by_cases h1 : hi0.ult q.2 = true
  · rw [if_pos h1] at hv1_pc
    refine hfin (by decide) (st1.trans st2) hv1_pc ?_ rsv1 hm1
    rw [hv1_5, hv1_29]; simp only [h1, Bool.true_or, ↓reduceIte] at hmath; exact hmath
  · rw [if_neg h1] at hv1_pc
    have st2b := pblk bSAddB hc (by decide) (s := v1) hv1_pc trivial
    let v2 := bSAddB.res.toState v1
    have rv2 : RegsPreserved [] v1 v2 := SymState.regsPreserved rfl v1 _
    have hm2 : ∀ x, v2.getMem x = s.getMem x := fun x => (SymState.memEq_of_nil rfl v1 _ x).trans (hm1 x)
    have rsv2 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17, .x28, .x29, .x30] s v2 :=
      rsv1.trans rv2 (by decide) (by decide)
    have hv2_pc : v2.pc = if hi.ult hi0 then pcP 546 else pcP 543 := by
      pev [v2, bSAddB.res, hv1_29, hv1_7]; split <;> rfl
    by_cases h2 : hi.ult hi0 = true
    · rw [if_pos h2] at hv2_pc
      refine hfin (by decide) ((st1.trans st2).trans st2b) hv2_pc ?_ rsv2 hm2
      rw [rv2 .x5 (by simp), rv2 .x29 (by simp), hv1_5, hv1_29]
      simp only [h2, Bool.or_true, ↓reduceIte] at hmath; exact hmath
    · rw [if_neg h2] at hv2_pc
      have st2c := pblk bSAddC hc (by decide) (s := v2) hv2_pc trivial
      let v3 := bSAddC.res.toState v2
      have rv3 : RegsPreserved [.x5, .x6, .x29] v2 v3 := SymState.regsPreserved rfl v2 _
      refine hfin (by decide) (((st1.trans st2).trans st2b).trans st2c) rfl ?_
        (rsv2.trans rv3 (by decide) (by decide))
        (fun x => (SymState.memEq_of_nil rfl v2 _ x).trans (hm2 x))
      have hv2_5 : v2.getReg .x5 = lo := (rv2 .x5 (by simp)).trans hv1_5
      have hv2_29 : v2.getReg .x29 = hi := (rv2 .x29 (by simp)).trans hv1_29
      have hv3_5 : v3.getReg .x5 = lo + 18446744073709551457#64 := by pev [v3, bSAddC.res, hv2_5]
      have hv3_29 : v3.getReg .x29 = hi - (if lo.ult 159#64 then (1#64 : Word) else 0#64) := by pev [v3, bSAddC.res, hv2_5, hv2_29]; rfl
      rw [hv3_5, hv3_29]
      simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hmath
      exact hmath

theorem sUpdate_loop (hc : Pa im) : ∀ (ps : List Pair) {s : MachineState} {a : Nat} {p q : Pair},
    s.pc = pcP 530 → s.getReg .x10 = W a → s.getReg .x11 = W (a + 16 * (ps.length + 1)) →
    a % 8 = 0 → a + 16 * (ps.length + 2) ≤ 0x1000000 → Cells s a (p :: q :: ps) →
    (∀ x ∈ p :: q :: ps, valP x < P_D) →
    ∃ t k, k ≤ 20 * (ps.length + 1) ∧ Steps im s k k t ∧ t.pc = pcP 550 ∧
      Cells t a (updateP (p :: q :: ps)) ∧
      PFr [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30] [(a, a + 16 * (ps.length + 1))] s t
  | [], s, a, p, q, hpc, h10, h11, ha8, ha, hcs, hcan => by
    rw [Cells] at hcs
    have hq1 : readPair s (W (a + 16)) = q := hcs.2.1
    obtain ⟨t, k, hk, st, tp, _, tsp, trg⟩ := sPair_step hc hpc h10 ha8 (by omega)
      (by rw [hcs.1]; exact hcan p (by simp)) (by rw [hq1]; exact hcan q (by simp))
    rw [hcs.1, hq1] at tsp
    obtain ⟨hr, hm⟩ := storePair_out tsp (by omega)
    have tail := hcs.2.frame (by simp; omega) fun x l _ => hm x (by simp; omega)
    refine ⟨t, k, by omega, st, ?_, ⟨hr, tail⟩, trg, hm⟩
    rw [tp, h11]; simp
  | b :: ps, s, a, p, q, hpc, h10, h11, ha8, ha, hcs, hcan => by
    rw [Cells] at hcs
    have hq1 : readPair s (W (a + 16)) = q := hcs.2.1
    obtain ⟨u, k1, hk1, st1, up, u10, usp, urg⟩ := sPair_step hc hpc h10 ha8 (by simp at ha; omega)
      (by rw [hcs.1]; exact hcan p (by simp)) (by rw [hq1]; exact hcan q (by simp))
    rw [hcs.1, hq1] at usp
    obtain ⟨hr, hm⟩ := storePair_out usp (by simp at ha; omega)
    have tail := hcs.2.frame (by simp at ha ⊢; omega) fun x l _ => hm x (by simp; omega)
    have hlenb : (b :: ps).length = ps.length + 1 := rfl
    have up' : u.pc = pcP 530 := by
      rw [up, h11, if_neg (by rw [pinj (by omega) (by omega)]; omega)]
    have u11 : u.getReg .x11 = W (a + 16 + 16 * (ps.length + 1)) := by
      rw [urg .x11 (by decide), h11]; congr 1; omega
    obtain ⟨t, k2, hk2, st2, tp, tc, tf⟩ := sUpdate_loop hc ps up' u10 u11 (by omega) (by omega) tail
      (fun x hx => hcan x (by simp [hx]))
    refine ⟨t, k1 + k2, by simp only [List.length_cons]; omega, st1.trans st2, tp, ⟨?_, tc⟩, ?_⟩
    · unfold readPair
      rw [pmem tf.2 (by omega) (by simp), bv_ofNat_add, pmem tf.2 (by omega) (by simp), ← bv_ofNat_add]
      exact hr
    · exact (PFr.weaken ⟨urg, hm⟩ (fun _ h => h)
        (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * ((b :: ps).length + 1)), by simp, le_rfl, by omega⟩)).trans
        (tf.weaken (fun _ h => h) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * ((b :: ps).length + 1)), by simp, by omega, by omega⟩))

theorem sEmit_loop (hc : Pa im) : ∀ (n : Nat) {s : MachineState} {a : Nat} {ps : List Pair},
    s.pc = pcP 42 → s.getReg .x11 = 0x407d0#64 → s.getReg .x12 = W a →
    s.getReg .x13 = W (a + 16 * (n + 1)) → a % 8 = 0 → 0x50000 ≤ a → a + 16 * (n + 1) ≤ 0x60000 →
    ps.length = 126 → Cells s 0x40000 ps → (∀ x ∈ ps, valP x < P_D) →
    ∃ t k, k ≤ 8 + 2883 * n ∧ Steps im s k k t ∧ t.pc = pc 47 ∧
      Nodes t a (outputsP (n + 1) ps) ∧ PFr callerClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1))] s t
  | 0, s, a, ps, hpc, _, h12, h13, ha8, _, ha, hlen, hcs, _ => by
    obtain ⟨p, q, l, rfl⟩ : ∃ p q l, ps = p :: q :: l := by
      cases ps with | nil => simp at hlen | cons p ps => cases ps with | nil => simp at hlen | cons q l => exact ⟨p, q, l, rfl⟩
    have st := pblk bSEmit hc (by decide) hpc (by
      pev [bSEmit.res, h12, bv_ofNat_add]
      exact ⟨pav (by omega) (by omega), pav ha8 (by omega)⟩)
    let u := bSEmit.res.toState s
    have hsp : storePair s u (W a) p := fun x => by
      simp only [u, Result.toState_getMem, bSEmit.res, memEval, Addr.eval, E.eval, h12, BitVec.add_zero]
      rw [← hcs.1]; rfl
    obtain ⟨hr, hm⟩ := storePair_out hsp (by omega)
    have hup : u.pc = pcP 382 := by pev [u, bSEmit.res, h12, h13, bv_ofNat_add]; simp; rfl
    have stT := pblk bSEmitTramp hc (by decide) hup trivial
    let t := bSEmitTramp.res.toState u
    have ft : PFr [] [] u t := pfrR rfl rfl _
    refine ⟨t, 8, by decide, st.trans stT, rfl, ⟨by
        have heq : readPair t (W a) = readPair u (W a) := by
          unfold readPair; rw [ft.2 _ (by simp), ft.2 _ (by simp)]
        rw [heq, hr]; rfl, trivial⟩,
      (PFr.weaken ⟨SymState.regsPreserved rfl s _, hm⟩ (fun _ h => h)
        (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * (0 + 1)), by simp, le_rfl, le_rfl⟩)).trans
        (ft.weaken (by decide) (by simp [PSub]))⟩
  | n + 1, s, a, ps, hpc, h11, h12, h13, ha8, hlo, ha, hlen, hcs, hcan => by
    obtain ⟨p, q, l, rfl⟩ : ∃ p q l, ps = p :: q :: l := by
      cases ps with | nil => simp at hlen | cons p ps => cases ps with | nil => simp at hlen | cons q l => exact ⟨p, q, l, rfl⟩
    have hll : l.length = 124 := by simp at hlen; omega
    have st1 := pblk bSEmit hc (by decide) hpc (by
      pev [bSEmit.res, h12, bv_ofNat_add]
      exact ⟨pav (by omega) (by omega), pav ha8 (by omega)⟩)
    let u0 := bSEmit.res.toState s
    have hsp : storePair s u0 (W a) p := fun x => by
      simp only [u0, Result.toState_getMem, bSEmit.res, memEval, Addr.eval, E.eval, h12, BitVec.add_zero]
      rw [← hcs.1]; rfl
    obtain ⟨hr, hm⟩ := storePair_out hsp (by omega)
    have ru0 : RegsPreserved [.x10, .x12, .x14, .x15] s u0 := SymState.regsPreserved rfl s _
    have u0p : u0.pc = pcP 49 := by
      pev [u0, bSEmit.res, h12, h13, bv_ofNat_add]
      rw [if_neg (by rw [beq_iff_eq, pinj (by omega) (by omega)]; omega)]
      rfl
    have st1j := pblk bSEmitJump hc (by decide) u0p trivial
    let u := bSEmitJump.res.toState u0
    have ruj : RegsPreserved [] u0 u := SymState.regsPreserved rfl u0 _
    have ru : RegsPreserved [.x10, .x12, .x14, .x15] s u := ru0.trans ruj (by decide) (by decide)
    have hmu : ∀ x, u.getMem x = u0.getMem x := SymState.memEq_of_nil rfl u0 _
    have u10 : u.getReg .x10 = 0x40000#64 := (ruj .x10 (by simp)).trans rfl
    have u11 : u.getReg .x11 = W (0x40000 + 16 * (l.length + 1)) := by rw [ru .x11 (by decide), h11, hll]
    have u12 : u.getReg .x12 = W (a + 16) := by
      rw [ruj .x12 (by simp)]; pev [u0, bSEmit.res, h12, bv_ofNat_add]
    have u13 : u.getReg .x13 = W (a + 16 + 16 * (n + 1)) := by
      rw [ru .x13 (by decide), h13]; congr 1; omega
    have ucs : Cells u 0x40000 (p :: q :: l) :=
      hcs.frame (by rw [hlen]; decide) fun x _ h2 => (hmu x).trans (hm x (by simp; rw [hlen] at h2; omega))
    obtain ⟨v, k2, hk2, st2, vp, vcs, fv⟩ := sUpdate_loop hc l rfl u10 u11 (by decide) (by rw [hll]; decide) ucs hcan
    rw [hll] at hk2 fv
    have st3 := pblk bSBackE hc (by decide) vp trivial
    let w := bSBackE.res.toState v
    have fw : PFr [] [] v w := pfrR rfl rfl _
    have hlen' : (updateP (p :: q :: l)).length = 126 := (updateP_length _).trans hlen
    have wcs : Cells w 0x40000 (updateP (p :: q :: l)) :=
      vcs.frame (by rw [hlen']; decide) fun x _ _ => fw.2 x (by simp)
    obtain ⟨t, k4, hk4, st4, tp, tnd, ft⟩ := sEmit_loop hc n (s := w) (a := a + 16) rfl
      ((fw.1 .x11 (by decide)).trans ((fv.1 .x11 (by decide)).trans ((ru .x11 (by decide)).trans h11)))
      ((fw.1 .x12 (by decide)).trans ((fv.1 .x12 (by decide)).trans u12))
      ((fw.1 .x13 (by decide)).trans ((fv.1 .x13 (by decide)).trans u13))
      (by omega) (by omega) (by omega) hlen' wcs (updateP_ok hcan).2
    have f1 : PFr callerClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1 + 1))] s u :=
      PFr.weaken ⟨ru, fun x hx => (hmu x).trans (hm x hx)⟩ (by decide)
        (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * (n + 1 + 1)), by simp, le_rfl, by omega⟩)
    have f2 : PFr callerClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1 + 1))] u v :=
      fv.weaken (by decide) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(0x40000, 0x407e0), by simp, le_rfl, by decide⟩)
    have f3 : PFr callerClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1 + 1))] v w :=
      fw.weaken (by decide) (by simp [PSub])
    have f4 : PFr callerClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1 + 1))] w t :=
      ft.weaken (fun _ h => h) (by
        intro r hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl
        · exact ⟨(0x40000, 0x407e0), by simp, le_rfl, le_rfl⟩
        · exact ⟨(a, a + 16 * (n + 1 + 1)), by simp, by omega, by omega⟩)
    have fuvt := (f2.trans f3).trans f4
    refine ⟨t, 7 + 1 + k2 + 1 + k4, by omega, (((st1.trans st1j).trans st2).trans st3).trans st4, tp, ⟨?_, tnd⟩, f1.trans fuvt⟩
    have ha0 : readPair t (W a) = p := by
      unfold readPair
      rw [pmem ft.2 (by omega) (by simp; omega), pmem fw.2 (by omega) (by simp),
        pmem fv.2 (by omega) (by simp; omega), hmu, bv_ofNat_add,
        pmem ft.2 (by omega) (by simp; omega), pmem fw.2 (by omega) (by simp),
        pmem fv.2 (by omega) (by simp; omega), hmu, ← bv_ofNat_add]
      exact hr
    rw [ha0]; rfl
theorem seeds_run (hc : Pa im) {s : MachineState} {seed : BitVec 128} {pos : Nat}
    (hp : pos < 2 ^ 40) (hpc : s.pc = pcP 450) (h5 : s.getReg .x5 = 0#64) (hpos : s.getMem 0x10e0#64 = W pos) (hsk : SkSeedInMem s seed) :
    PRun im s (ftsSeedsM seed pos) (rowK 14 - 3) D_CALLS fun t seeds =>
      t.pc = pc 47 ∧ SeedsAt t seeds ∧ PFr callerClob seedR s t := by
  obtain ⟨u, st0, ust, fu⟩ := sInit_run hc hpc h5 hpos hsk
  have hlp := PRun.seqFrom (im := im) (s := u) (f := fun i => hQuery (wireBgsPrf pos 14 0 i seed))
    (n := D_CALLS) (i0 := 0) (K := 6) (B := 1) (SPrfLoop s seed pos)
    (fun i xs v _ hi hl inv => sPrf_turn hc hp hi hl inv) ⟨ust, trivial, fu⟩
  unfold ftsSeedsM
  refine PRun.mono (K := 20 + (D_CALLS * 6 + 6420002)) (B := D_CALLS * 1 + 0)
    (PRun.steps st0 le_rfl (PRun.bind hlp (K' := 6420002) (B' := 0) ?_))
    (by unfold rowK SG_D D_CALLS; decide) (by decide) fun _ _ h => h
  rintro v xs ⟨hlen, inv⟩
  have vp := inv.st.pc; rw [if_neg (by omega)] at vp
  have stRet := pblk bSRet hc (by decide) vp (by pev [bSRet.res, inv.st.x1])
  let v1 := bSRet.res.toState v
  have fv1 : PFr [] [] v v1 := pfrR rfl rfl _
  have v1p : v1.pc = pcP 456 := by pev [v1, bSRet.res, inv.st.x1]; rfl
  have st1 := pblk bSCmpStart hc (by decide) v1p trivial
  let w := bSCmpStart.res.toState v1
  have fw1 : PFr [.x10, .x11, .x13] [] v1 w := pfrR rfl rfl _
  have fw : PFr [.x10, .x11, .x13] [] v w := (fv1.weaken (by decide) (by simp [PSub])).trans fw1
  have hw13 : w.getReg .x13 = 0x407e0#64 := by
    pev [w, bSCmpStart.res, (fv1.1 .x12 (by simp)).trans inv.st.x12]; rfl
  have hhl : (halves xs).length = 126 := by rw [halves_length, hlen]; rfl
  have hne : halves xs ≠ [] := by intro e; rw [e] at hhl; contradiction
  obtain ⟨y, kc, hkc, st2, yp, ycs, fy⟩ := sCompact_loop hc (halves xs) (s := w) (a := 0x40000) (b := 0x40000) (n := 126)
    (by rw [if_neg hne]; rfl) rfl rfl hw13 (by decide) (by decide) le_rfl (by rw [hhl]) (by decide)
    (inv.cells.frame (by rw [hhl]; decide) fun x _ _ => fw.2 x (by simp))
  have hy13 : y.getReg .x13 = 0x407e0#64 := (fy.1 .x13 (by decide)).trans hw13
  have st3 := pblk bSEmitInit hc (by decide) yp trivial
  let z := bSEmitInit.res.toState y
  have fz : PFr callerClob [] y z := pfrR rfl rfl _
  obtain ⟨hcl, hcm, hco⟩ := compactP_spec xs hlen
  change Cells y 0x40000 (compactP xs) at ycs
  have hz11 : z.getReg .x11 = 0x407d0#64 := by pev [z, bSEmitInit.res, hy13]; decide
  obtain ⟨q, ke, hke, st4, qp, qnd, fq⟩ := sEmit_loop hc 2047 (s := z) (a := 0x50000) (ps := compactP xs) rfl hz11 rfl rfl
    (by decide) le_rfl (by decide) hcl (ycs.frame (by rw [hcl]; decide) fun x _ _ => fz.2 x (by simp)) hco
  let t := q
  have ft : PFr callerClob seedR q t := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [outputsP_eq 2048 _ hco, hcm] at qnd
  have hall : PFr callerClob seedR s t :=
    (((inv.fr.trans (fw.weaken (by decide) (by simp [PSub]))).trans
      (fy.weaken (by decide) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(0x40000, 0x60000), by simp [seedR], by decide, by decide⟩))).trans
      (fz.weaken (fun _ h => h) (by simp [PSub]))).trans
      ((fq.weaken (fun _ h => h) (by
        intro r hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl <;> exact ⟨(0x40000, 0x60000), by simp [seedR], by decide, by decide⟩)).trans ft)
  have hstep := (((stRet.trans st1).trans st2).trans st3).trans st4
  change Steps im v (1 + 4 + kc + 3 + ke) (1 + 4 + kc + 3 + ke) t at hstep
  refine (PRun.steps hstep le_rfl (PRun.ret (a := seedRow 2048 (seedDiffs xs))
    ⟨qp, fun j hj => ?_, hall⟩)).mono (by rw [hhl] at hkc; omega) le_rfl fun _ _ h => h
  have := dNodes qnd (by rw [seedRow_length]; exact hj)
  exact this
end Seeds
section MergeArith
structure Trio where
  l : Word
  m : Word
  h : Word
def valT (x : Trio) : Nat := x.l.toNat + 2 ^ 64 * x.m.toNat + 2 ^ 128 * x.h.toNat
def limbs (n : Node) : Trio := ⟨nodeLo0 n, nodeLo1 n, BitVec.ofNat 64 (nodeHiBit n)⟩
theorem val_limbs (n : Node) : valT (limbs n) = n.toNat := by
  have hn := n.isLt
  have hi : nodeHiBit n = n.toNat / 2 ^ 128 := by
    rw [nodeHiBit, ← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega
  simp only [valT, limbs, nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, hi]
  omega
theorem val_inj (x y : Trio) (h : valT x = valT y) : x = y := by
  cases x with | mk a b c =>
    cases y with | mk d e f =>
      simp only [valT] at h
      have := a.isLt; have := b.isLt; have := d.isLt; have := e.isLt
      congr 1 <;> apply BitVec.eq_of_toNat_eq <;> omega
theorem catT (x y : Word) (k : Nat) (hk : k ≤ 64) (hx : x.toNat < 2 ^ k) :
    (x ||| y <<< k).toNat = x.toNat + y.toNat % 2 ^ (64 - k) * 2 ^ k := by
  have e : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, e, Nat.mul_mod_mul_right,
    ← Nat.shiftLeft_eq, nat_lor_eq_add_of_shift hx, Nat.shiftLeft_eq]
def rem135 (x : Word) : Word := rv64_remu x 135#64
def quo135 (x : Word) : Word := rv64_divu x 135#64
theorem rem135N (x : Word) : (rem135 x).toNat = x.toNat % 135 := rv64_remu_toNat x _ (by decide)
theorem quo135N (x : Word) : (quo135 x).toNat = x.toNat / 135 := rv64_divu_toNat x _ (by decide)
def finishT (x y r : Word) : Trio :=
  ⟨x, ((y <<< 7) >>> 7) ||| (r <<< 57), r >>> 7⟩
theorem finishT_val (x y r : Word) :
    valT (finishT x y r) = x.toNat + 2 ^ 64 * (y.toNat % 2 ^ 57) + r.toNat * 2 ^ 121 := by
  have ey := bv_shl_shr_toNat y 7 (by decide)
  simp only [valT, finishT]
  rw [catT _ _ _ (by decide) (by omega), ey, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega
def wordAt (a : BitVec 256) (k : Nat) : Word := a.extractLsb' k 64
theorem chain_limbs (a : BitVec 256) :
    finishT (wordAt a 0) (wordAt a 64) (rem135 (wordAt a 128)) = limbs (chainNodeOf a) := by
  apply val_inj
  have ha := a.isLt
  have h1 := (a.extractLsb' 0 121).isLt
  have h2 : (a.extractLsb' 128 64).toNat % 135 < 135 := Nat.mod_lt _ (by decide)
  rw [finishT_val, rem135N, val_limbs, chainNodeOf, HI_A, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : (a.extractLsb' 0 121).toNat + (a.extractLsb' 128 64).toNat % 135 * 2 ^ 121 < 2 ^ 129)]
  simp only [wordAt, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  omega
def dig1 (v u : Word) : Word :=
  ((rem135 (u >>> 41) <<< 56) ||| ((u <<< 23) >>> 8)) ||| (v >>> 49)
def dig0 (d v w : Word) : Word :=
  ((rem135 d <<< 56) ||| ((v <<< 15) >>> 8)) ||| (w >>> 57)
theorem dig1_val (v u : Word) :
    (dig1 v u).toNat = (u.toNat / 2 ^ 41 % 135) * 2 ^ 56 + (u.toNat % 2 ^ 41) * 2 ^ 15 + v.toNat / 2 ^ 49 := by
  have eu := u.isLt; have ev := v.isLt
  have mid : (u <<< 23) >>> 8 = ((u <<< 23) >>> 23) <<< 15 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [dig1, mid, BitVec.or_assoc, BitVec.or_comm (((u <<< 23) >>> 23) <<< 15), BitVec.or_comm]
  have s0 : (v >>> 49).toNat < 2 ^ 15 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have e := catT (v >>> 49) ((u <<< 23) >>> 23) 15 (by decide) s0
  rw [bv_shl_shr_toNat _ _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e
  rw [catT _ _ _ (by decide) (by omega), e, rem135N, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega
theorem dig0_val (d v w : Word) :
    (dig0 d v w).toNat = (d.toNat % 135) * 2 ^ 56 + (v.toNat % 2 ^ 49) * 2 ^ 7 + w.toNat / 2 ^ 57 := by
  have ev := v.isLt; have ew := w.isLt
  have mid : (v <<< 15) >>> 8 = ((v <<< 15) >>> 15) <<< 7 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [dig0, mid, BitVec.or_assoc, BitVec.or_comm (((v <<< 15) >>> 15) <<< 7), BitVec.or_comm]
  have s0 : (w >>> 57).toNat < 2 ^ 7 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  have e := catT (w >>> 57) ((v <<< 15) >>> 15) 7 (by decide) s0
  rw [bv_shl_shr_toNat _ _ (by decide), BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at e
  rw [catT _ _ _ (by decide) (by omega), e, rem135N]
  omega
def red56X (x w v u : Word) : Trio := finishT x w (rem135 (dig0 (dig1 v u) v w))
def red56Q (w v u : Word) : Pair :=
  let d1 := dig1 v u
  let q2 := quo135 (u >>> 41)
  let q1 := quo135 d1
  let q0 := quo135 (dig0 d1 v w)
  (q0 ||| (q1 <<< 56), (q1 >>> 8) ||| (q2 <<< 48))
theorem red56_split (x w v u : Word) :
    let z := x.toNat + 2 ^ 64 * w.toNat + 2 ^ 128 * v.toNat + 2 ^ 192 * u.toNat
    valT (red56X x w v u) = z % CHAIN_RADIX ∧ valP (red56Q w v u) = z / CHAIN_RADIX := by
  intro z
  have h1 := dig1_val v u
  have h0 := dig0_val (dig1 v u) v w
  have hx := x.isLt; have hw := w.isLt; have hv := v.isLt; have hu := u.isLt
  have hq0 : (quo135 (dig0 (dig1 v u) v w)).toNat < 2 ^ 56 := by rw [quo135N]; omega
  have hq1 : (quo135 (dig1 v u) >>> 8).toNat < 2 ^ 48 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, quo135N]; omega
  dsimp only [z, CHAIN_RADIX, HI_A]
  constructor
  · rw [red56X, finishT_val, rem135N]; omega
  · dsimp only [valP, red56Q]
    rw [catT _ _ _ (by decide) hq0, catT _ _ _ (by decide) hq1]
    simp only [quo135N, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
def rx56 (a : BitVec 256) : Trio := red56X (wordAt a 0) (wordAt a 64) (wordAt a 128) (wordAt a 192)
def rq56 (a : BitVec 256) : Pair := red56Q (wordAt a 64) (wordAt a 128) (wordAt a 192)
theorem red56_spec (a : BitVec 256) :
    rx56 a = limbs (mergeNodeOf a) ∧ valP (rq56 a) = mergeQuot a ∧ mergeQuot a < 2 ^ 128 := by
  have ha := a.isLt
  have he : (wordAt a 0).toNat + 2 ^ 64 * (wordAt a 64).toNat + 2 ^ 128 * (wordAt a 128).toNat +
      2 ^ 192 * (wordAt a 192).toNat = a.toNat := by
    simp only [wordAt, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  have h := red56_split (wordAt a 0) (wordAt a 64) (wordAt a 128) (wordAt a 192)
  dsimp only at h
  rw [he] at h
  exact ⟨val_inj _ _ (by rw [val_limbs, mergeNodeOf_toNat]; exact h.1), h.2,
    by unfold mergeQuot CHAIN_RADIX HI_A; omega⟩
def carryR (x y : Word) : Word := if (x + y).ult y then 1#64 else 0#64
theorem carryR_val (x y : Word) : (x + y).toNat + 2 ^ 64 * (carryR x y).toNat = x.toNat + y.toNat := by
  have := x.isLt; have := y.isLt
  simp only [carryR, BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
  split <;> simp only [BitVec.reduceToNat] <;> omega
def plus2 (x : Trio) (p : Pair) : Trio :=
  let c := carryR x.l p.1
  ⟨x.l + p.1, x.m + p.2 + c, x.h + carryR x.m p.2 + carryR (x.m + p.2) c⟩
def plus3 (x y : Trio) : Trio :=
  let c := carryR x.l y.l
  ⟨x.l + y.l, x.m + y.m + c, x.h + y.h + carryR x.m y.m + carryR (x.m + y.m) c⟩
theorem plus2_val (x : Trio) (p : Pair) (h : valT x + valP p < 2 ^ 192) :
    valT (plus2 x p) = valT x + valP p := by
  have h0 := carryR_val x.l p.1
  have h1 := carryR_val x.m p.2
  have h2 := carryR_val (x.m + p.2) (carryR x.l p.1)
  have := (x.l + p.1).isLt; have := (x.m + p.2 + carryR x.l p.1).isLt
  simp only [valT, valP, plus2] at h ⊢
  rw [BitVec.toNat_add (x.h + _), BitVec.toNat_add x.h]
  omega
theorem plus3_val (x y : Trio) (h : valT x + valT y < 2 ^ 192) :
    valT (plus3 x y) = valT x + valT y := by
  have h0 := carryR_val x.l y.l
  have h1 := carryR_val x.m y.m
  have h2 := carryR_val (x.m + y.m) (carryR x.l y.l)
  have := (x.l + y.l).isLt; have := (x.m + y.m + carryR x.l y.l).isLt
  simp only [valT, plus3] at h ⊢
  rw [BitVec.toNat_add (x.h + y.h + _), BitVec.toNat_add (x.h + y.h), BitVec.toNat_add x.h]
  omega
def scaledT (x k : Word) (s t : Nat) : Trio :=
  let l := x * k
  let h := rv64_mulhu x k
  ⟨l <<< s, (l >>> t) ||| (h <<< s), h >>> t⟩
theorem scaledT_val (x k : Word) (s t : Nat) (hs : s + t = 64) :
    valT (scaledT x k s t) = x.toNat * k.toNat * 2 ^ s := by
  have e : (2 : Nat) ^ 64 = 2 ^ s * 2 ^ t := by rw [← pow_add, hs]
  have lt : ((x * k) >>> t).toNat < 2 ^ s := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← e]
    exact (x * k).isLt
  simp only [scaledT, valT]
  rw [catT _ _ _ (by omega) lt, show 64 - s = t by omega]
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_mul, rv64_mulhu_toNat]
  generalize x.toNat * k.toNat = p
  have sh : (p % 2 ^ 64 * 2 ^ s) % 2 ^ 64 = (p % 2 ^ 64 % 2 ^ t) * 2 ^ s := by
    conv_lhs => rhs; rw [e, Nat.mul_comm]
    rw [Nat.mul_mod_mul_right]
  rw [sh]
  have d0 := Nat.mod_add_div (p % 2 ^ 64) (2 ^ t)
  have d1 := Nat.mod_add_div (p / 2 ^ 64) (2 ^ t)
  have d2 := Nat.mod_add_div p (2 ^ 64)
  rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 by rfl]
  have e128 : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 64 * (2 ^ s * 2 ^ t) := congrArg (2 ^ 64 * ·) e
  calc
    _ = (p % 2 ^ 64 % 2 ^ t + 2 ^ t * (p % 2 ^ 64 / 2 ^ t) + 2 ^ 64 * (p / 2 ^ 64 % 2 ^ t + 2 ^ t * (p / 2 ^ 64 / 2 ^ t))) * 2 ^ s := by
      rw [e128, show 2 ^ 64 * (p % 2 ^ 64 / 2 ^ t + p / 2 ^ 64 % 2 ^ t * 2 ^ s) =
        2 ^ s * 2 ^ t * (p % 2 ^ 64 / 2 ^ t) + 2 ^ 64 * (p / 2 ^ 64 % 2 ^ t * 2 ^ s) by rw [← e, Nat.mul_add]]
      ring
    _ = _ := by rw [d0, d1, d2]
def offsetT (k : Nat) (q : Pair) : Trio :=
  if k = 1 then scaledT q.2 18225#64 50 14 else scaledT q.1 135#64 57 7
theorem offsetT_val (k : Nat) (q : Pair) :
    valT (offsetT k q) = smA k (valP q) ∧ valT (offsetT k q) < 2 ^ 130 := by
  have hl := q.1.isLt; have hm := q.2.isLt
  unfold offsetT
  split
  · subst k
    rw [scaledT_val _ _ _ _ (by decide)]
    simp only [smA, smA1, SM_S1, SM_B, valP, BitVec.reduceToNat]; omega
  · rename_i h
    rw [scaledT_val _ _ _ _ (by decide), show smA k = smA0 by unfold smA; split <;> first | contradiction | rfl]
    simp only [smA0, SM_S0, SM_B, valP, BitVec.reduceToNat]; omega
def reduceT (x : Trio) : Trio := finishT x.l x.m (rem135 ((x.h <<< 7) ||| (x.m >>> 57)))
theorem reduceT_val (x : Trio) (h : valT x < 2 ^ 185) :
    valT (reduceT x) = valT x % CHAIN_RADIX := by
  have := x.l.isLt; have := x.m.isLt
  have hm : (x.m >>> 57).toNat < 2 ^ 7 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  rw [reduceT, finishT_val, rem135N, BitVec.or_comm, catT _ _ _ (by decide) hm,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [valT, CHAIN_RADIX, HI_A] at h ⊢
  rw [Nat.mod_eq_of_lt (by omega : x.h.toNat < 2 ^ (64 - 7))]
  omega
def synT (k : Nat) (a b : BitVec 256) : Trio :=
  reduceT (plus3 (plus3 (plus2 (offsetT k (rq56 a)) (rq56 b)) (rx56 b)) (rx56 a))
theorem synT_eq (k : Nat) (a b : BitVec 256) :
    synT k a b = limbs (smSyn (smA k) a b) := by
  obtain ⟨ha, qa, _⟩ := red56_spec a
  obtain ⟨hb, qb, lb⟩ := red56_spec b
  obtain ⟨hg, lg⟩ := offsetT_val k (rq56 a)
  have va : valT (rx56 a) = a.toNat % CHAIN_RADIX := by rw [ha, val_limbs, mergeNodeOf_toNat]
  have vb : valT (rx56 b) = b.toNat % CHAIN_RADIX := by rw [hb, val_limbs, mergeNodeOf_toNat]
  have ma : valT (rx56 a) < 2 ^ 129 := by rw [ha, val_limbs]; exact (mergeNodeOf a).isLt
  have mb : valT (rx56 b) < 2 ^ 129 := by rw [hb, val_limbs]; exact (mergeNodeOf b).isLt
  have e1 := plus2_val (offsetT k (rq56 a)) (rq56 b) (by omega)
  have e2 := plus3_val (plus2 (offsetT k (rq56 a)) (rq56 b)) (rx56 b) (by omega)
  have e3 := plus3_val (plus3 (plus2 (offsetT k (rq56 a)) (rq56 b)) (rx56 b)) (rx56 a) (by omega)
  apply val_inj
  rw [synT, reduceT_val _ (by omega), e3, e2, e1, hg, qa, qb, va, vb, val_limbs, smSyn_toNat]
  congr 1; omega
end MergeArith
section LCall
pblock bLCall 383 11
pblock bLHop 394 1
abbrev lcallClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]
theorem lcall_run (hc : Pa im) {s : MachineState} {R : Word} {src g r lf pos ow : Nat} {tp : Node × Node}
    (hpc : s.pc = pcP 383) (hR : s.getReg .x1 &&& ~~~1#64 = R)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000) (h8 : s.getReg .x8 = W src)
    (h20 : s.getReg .x20 = W g) (hg : g < 1024)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (h28 : s.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r lf 0 0 0)
    (h29 : s.getReg .x29 = W (bgsWord1 pos 0 ow)) :
    PRun im s (hQuery (wireBgsMerge pos r ow lf tp.1 tp.2)) 32 1 fun t ans =>
      t.pc = R ∧ HoutAt t ans ∧ PFr lcallClob [(0x1000, 0x1060)] s t := by
  have hmod : (W g &&& 511#64) = W (g % 512) := pand 9 (by omega) (by decide)
  have hptr : W src + (W g &&& 511#64) <<< 6 = W (src + 64 * (g % 512)) := by
    rw [hmod, pshl, bv_ofNat_add]; congr 1; omega
  have hlt : g % 512 < 512 := Nat.mod_lt _ (by decide)
  have hroom : src + 64 * (g % 512) + 56 ≤ 0x1000000 := by omega
  have st1 := pblk bLCall hc (by decide) hpc (by
    pev [bLCall.res, h8, h20, hptr, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega),
      pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  have st2 := pblk bLHop hc (by decide) (s := bLCall.res.toState s) rfl trivial
  have st1 := st1.trans st2
  let u := bLHop.res.toState (bLCall.res.toState s)
  have r1 : RegsPreserved lcallClob s (bLCall.res.toState s) := SymState.regsPreserved rfl s _
  have r2 : RegsPreserved [] (bLCall.res.toState s) u := SymState.regsPreserved rfl _ _
  have ru : RegsPreserved lcallClob s u := fun r hr => (r2 r (by simp)).trans (r1 r hr)
  have mu : ∀ a, u.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl _ _ a).trans (SymState.memEq_of_nil rfl s _ a)
  have hcode : CodeAt im 0x2460 CODE_hash_merge_m := hc.2.1
  have hhm := ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs.hashMergeM_spec hcode u rfl KIND_BGS_LEAF r (bgsWord1 pos 0 ow) lf 0 tp.1 tp.2
    (by pev [u, bLHop.res, bLCall.res, h28]) (by pev [u, bLHop.res, bLCall.res, h29])
    (by pev [u, bLHop.res, bLCall.res, h8, h20, hptr]; exact ht1.1)
    (by pev [u, bLHop.res, bLCall.res, h8, h20, hptr, bv_ofNat_add]; exact ht1.2.1)
    (by pev [u, bLHop.res, bLCall.res, h8, h20, hptr, bv_ofNat_add]; exact ht1.2.2)
    (by pev [u, bLHop.res, bLCall.res, h8, h20, hptr, bv_ofNat_add]; exact ht2.1)
    (by pev [u, bLHop.res, bLCall.res, h8, h20, hptr, bv_ofNat_add]; rw [show src + 64 * (g % 512) + 40 = src + 64 * (g % 512) + 32 + 8 by omega]; exact ht2.2.1)
    (by pev [u, bLHop.res, bLCall.res, h8, h20, hptr, bv_ofNat_add]; rw [show src + 64 * (g % 512) + 48 = src + 64 * (g % 512) + 32 + 16 by omega]; exact ht2.2.2)
  have hhm' : PRun im u (hQuery (wireBgsMerge pos r ow lf tp.1 tp.2)) 20 1 fun t ans =>
      t.pc = R ∧ HoutAt t ans ∧ PFr lcallClob [(0x1000, 0x1060)] s t := by
    refine hhm.conseq le_rfl ?_
    rintro t ans c ⟨h1, h2, h3, h4, h5, h6, h7, rfl⟩ _
    refine ⟨⟨h1.trans (by rw [ru .x1 (by decide), hR]), fun i hi => ?_,
      ru.trans h6 (fun _ h => h) (by decide), fun a ha => (h7 a ha).trans (mu a)⟩,
      by simp only [Cost]; omega, le_rfl⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [h2, h3, h4, h5]
  exact PRun.steps st1 le_rfl hhm'
end LCall
section RowPass
pblock bRMask0 73 3
pblock bRMask0J 76 1
pblock bRMask1 50 3
pblock bRMaskAlt 53 1
pblock bRMask1J 54 1
pblock bRMask2 55 3
pblock bRMask3 58 2
pblock bRMaskEnd 580 4
pblock bGrp0 86 5
pblock bGrpR1A 91 5
pblock bGrpR1B 96 1
pblock bGrpCPre 97 9
pblock bGrpCLoop 106 7
pblock bGrpCPost 113 3
pblock bGrpJumpM 116 1
pblock bGrpJumpR 117 1
pblock bMPrep1 551 3
pblock bMPrep2 554 2
pblock bMLCall 556 1
pblock bML1a 557 3
pblock bML1b 500 11
pblock bML1c 511 1
pblock bML2 512 7
pblock bML3a 519 3
pblock bML3b 470 15
pblock bSynJ 485 1
pblock bSyn0 420 8
pblock bSyn1a 428 3
pblock bSyn1b 431 6
pblock bSyn2a 437 6
pblock bSyn2b 443 2
pblock bMJump 445 1
pblock bBodyA 248 11
pblock bBodyATail 258 2
pblock bAdd8 271 9
pblock bAdd9 270 10
pblock bBodyB 260 5
pblock bBodyC 265 4
pblock bBodyCJ 269 1
pblock bBodyD 395 14
pblock bRLCall 369 1
pblock bRLC1 370 2
pblock bRLPost 372 7
pblock bGNext 379 2
pblock bGNextJ 585 1
pblock bGExit 381 2
abbrev rowR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000, 0xf0000), (0x40000, 0x60000)]
theorem rowMask_val' : ∀ U ∈ ([16, 32, 64] : List Nat), ∀ r < 14, 1 ≤ r →
    BitVec.signExtend 64
      (wordResult WordOp.srl
        (BitVec.truncate 32 ((if U ≠ 16 ∧ r < 3 then 0x3fd78000#64 else 0x3f180000#64) + 18446744073709551615#64))
        (BitVec.truncate 32 (W r <<< 3))) &&& 255#64 =
      W ((smMasks U).getD r 0) := by
  decide +kernel
theorem smMasks_lt : ∀ U ∈ ([16, 32, 64] : List Nat), ∀ r < 14, (smMasks U).getD r 0 < 256 := by
  decide +kernel
theorem smGroups_shift {p : HTPos} {r : Nat} (h1 : 1 ≤ r) (h2 : r < 14) :
    (W (nOwners p.U r) <<< ((if (W r).ult 2#64 then (1 : Word) else 0).toNat % 64)) =
      W (smGroups p.U r) := by
  have hu : p.U = 16 ∨ p.U = 32 ∨ p.U = 64 := by
    unfold HTPos.U; rcases uLog_mem p with h | h | h <;> rw [h] <;> decide
  rcases hu with h | h | h <;> rw [h] <;> (clear * - h1 h2; revert r; decide +kernel)
theorem rowInit_run (hc : Pa im) {s : MachineState} {gd : Item} {r : Nat}
    (h1 : 1 ≤ r) (h2 : r < 14) (hpc : s.pc = pcP 73) (h7 : s.getReg .x7 = 0x1000#64)
    (h21 : s.getReg .x21 = W (nOwners gd.pos.U r)) (h22 : s.getReg .x22 = W r)
    (hul : s.getMem 0x1118#64 = W gd.pos.uLog) :
    ∃ u k, k ≤ 19 ∧ Steps im s k k u ∧ u.pc = pcP 86 ∧
      u.getReg .x4 &&& 255#64 = W ((smMasks gd.pos.U).getD r 0) ∧
      u.getReg .x3 = W (smGroups gd.pos.U r) ∧
      u.getReg .x31 = 0xb0000#64 ∧
      PFr [.x3, .x4, .x5, .x6, .x7, .x31] [] s u := by
  have hUmem : gd.pos.U ∈ ([16, 32, 64] : List Nat) := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have st0 := pblk bRMask0 hc (by decide) hpc trivial
  let u0 := bRMask0.res.toState s
  have f0 : PFr [.x5, .x6] [] s u0 := pfrR rfl rfl _
  have hu0_5 : u0.getReg .x5 = 0x3f180000#64 := rfl
  have hu0_7 : u0.getReg .x7 = 0x1000#64 := (f0.1 .x7 (by decide)).trans h7
  have hu0_21 : u0.getReg .x21 = W (nOwners gd.pos.U r) := (f0.1 .x21 (by decide)).trans h21
  have hu0_22 : u0.getReg .x22 = W r := (f0.1 .x22 (by decide)).trans h22
  have hfinish : ∀ {v : MachineState} {k0 : Nat}, k0 ≤ 9 → Steps im s k0 k0 v → v.pc = pcP 54 →
      v.getReg .x5 = (if gd.pos.U ≠ 16 ∧ r < 3 then 0x3fd78000#64 else 0x3f180000#64) →
      v.getReg .x21 = W (nOwners gd.pos.U r) → v.getReg .x22 = W r →
      PFr [.x5, .x6, .x7] [] s v →
      ∃ u k, k ≤ 19 ∧ Steps im s k k u ∧ u.pc = pcP 86 ∧
        u.getReg .x4 &&& 255#64 = W ((smMasks gd.pos.U).getD r 0) ∧
        u.getReg .x3 = W (smGroups gd.pos.U r) ∧
        u.getReg .x31 = 0xb0000#64 ∧
        PFr [.x3, .x4, .x5, .x6, .x7, .x31] [] s u := by
    intro v k0 hk0 stv vp v5 v21 v22 fv
    have stJ := pblk bRMask1J hc (by decide) vp trivial
    let v1 := bRMask1J.res.toState v
    have fJ : PFr [] [] v v1 := pfrR rfl rfl _
    have st2 := pblk bRMask2 hc (by decide) (show v1.pc = pcP 55 from rfl) trivial
    let v2 := bRMask2.res.toState v1
    have f2 : PFr [.x5, .x6] [] v1 v2 := pfrR rfl rfl _
    have st3 := pblk bRMask3 hc (by decide) (show v2.pc = pcP 58 from rfl) trivial
    let v3 := bRMask3.res.toState v2
    have f3 : PFr [.x4] [] v2 v3 := pfrR rfl rfl _
    have stE := pblk bRMaskEnd hc (by decide) (show v3.pc = pcP 580 from rfl) trivial
    let u := bRMaskEnd.res.toState v3
    have fE : PFr [.x3, .x5, .x31] [] v3 u := pfrR rfl rfl _
    have hv2_5 : v2.getReg .x5 = (if gd.pos.U ≠ 16 ∧ r < 3 then 0x3fd78000#64 else 0x3f180000#64) + 18446744073709551615#64 := by
      pev [v2, bRMask2.res, (fJ.1 .x5 (by simp)).trans v5]
    have hv2_6 : v2.getReg .x6 = W r <<< 3 := by
      pev [v2, bRMask2.res, (fJ.1 .x22 (by simp)).trans v22]
    have hv3_4 : v3.getReg .x4 &&& 255#64 = W ((smMasks gd.pos.U).getD r 0) := by
      pev [v3, bRMask3.res, hv2_5, hv2_6]
      exact rowMask_val' gd.pos.U hUmem r h2 h1
    have hv3_21 : v3.getReg .x21 = W (nOwners gd.pos.U r) :=
      (f3.1 .x21 (by decide)).trans ((f2.1 .x21 (by decide)).trans ((fJ.1 .x21 (by simp)).trans v21))
    have hv3_22 : v3.getReg .x22 = W r :=
      (f3.1 .x22 (by decide)).trans ((f2.1 .x22 (by decide)).trans ((fJ.1 .x22 (by simp)).trans v22))
    refine ⟨u, k0 + 10, by omega, (((stv.trans stJ).trans st2).trans st3).trans stE, rfl, ?_, ?_, rfl,
      ((((fv.weaken (by decide) (by simp [PSub])).trans (fJ.weaken (by decide) (by simp [PSub]))).trans
        (f2.weaken (by decide) (by simp [PSub]))).trans (f3.weaken (by decide) (by simp [PSub]))).trans
        (fE.weaken (by decide) (by simp [PSub]))⟩
    · rw [fE.1 .x4 (by decide)]; exact hv3_4
    · pev [u, bRMaskEnd.res, hv3_21, hv3_22]
      exact smGroups_shift h1 h2
  have hp0 : u0.pc = if r < 3 then pcP 76 else pcP 54 := by
    pev [u0, bRMask0.res, h22]
    clear * - h1 h2; revert r; decide +kernel
  by_cases hr3 : r < 3
  · rw [if_pos hr3] at hp0
    have st0j := pblk bRMask0J hc (by decide) hp0 trivial
    let u0j := bRMask0J.res.toState u0
    have f0j : PFr [] [] u0 u0j := pfrR rfl rfl _
    have hu0j_7 : u0j.getReg .x7 = 0x1000#64 := (f0j.1 .x7 (by simp)).trans hu0_7
    have st1 := pblk bRMask1 hc (by decide) (show u0j.pc = pcP 50 from rfl) (by pev [bRMask1.res, hu0j_7]; decide)
    let u1 := bRMask1.res.toState u0j
    have f1 : PFr [.x5, .x6, .x7] [] s u1 :=
      ((f0.weaken (by decide) (by simp [PSub])).trans (f0j.weaken (by decide) (by simp [PSub]))).trans
        ((pfrR (cl := [.x7]) rfl rfl []).weaken (by decide) (by simp [PSub]))
    have hu1_5 : u1.getReg .x5 = 0x3f180000#64 := (SymState.regsPreserved (clob := [.x7]) rfl u0j _ .x5 (by decide)).trans ((f0j.1 .x5 (by simp)).trans hu0_5)
    have hu0j_ul : u0j.getMem 0x1118#64 = W gd.pos.uLog := (f0j.2 0x1118#64 (by simp)).trans ((SymState.memEq_of_nil rfl s _ 0x1118#64).trans hul)
    have hp1 : u1.pc = if gd.pos.uLog = 4 then pcP 54 else pcP 53 := by
      pev [u1, bRMask1.res, hu0j_7, show (0x1000#64 : Word) + 280#64 = 0x1118#64 from rfl, hu0j_ul]
      rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> rfl
    rcases uLog_mem gd.pos with hU | hU
    · rw [if_pos hU] at hp1
      have hUeq : gd.pos.U = 16 := by unfold HTPos.U; rw [hU]; rfl
      exact hfinish (by decide) ((st0.trans st0j).trans st1) hp1 (by rw [if_neg (by omega)]; exact hu1_5)
        ((f1.1 .x21 (by decide)).trans h21) ((f1.1 .x22 (by decide)).trans h22) f1
    · have hne4 : gd.pos.uLog ≠ 4 := by rcases hU with h | h <;> omega
      have hUne16 : gd.pos.U ≠ 16 := by unfold HTPos.U; rcases hU with h | h <;> rw [h] <;> decide
      rw [if_neg hne4] at hp1
      have st2 := pblk bRMaskAlt hc (by decide) hp1 trivial
      let u2 := bRMaskAlt.res.toState u1
      have f2 : PFr [.x5, .x6, .x7] [] s u2 := f1.trans ((pfrR (cl := [.x5]) rfl rfl []).weaken (by decide) (by simp [PSub]))
      refine hfinish (by decide) (((st0.trans st0j).trans st1).trans st2) rfl ?_
        ((f2.1 .x21 (by decide)).trans h21) ((f2.1 .x22 (by decide)).trans h22) f2
      rw [if_pos ⟨hUne16, hr3⟩]; rfl
  · rw [if_neg hr3] at hp0
    exact hfinish (by decide) st0 hp0 (by rw [if_neg (by omega)]; exact hu0_5) hu0_21 hu0_22
      (f0.weaken (by decide) (by simp [PSub]))
theorem owner_stride {U r g j : Nat} (_h1 : 1 ≤ r) (_h2 : r < 14) (hg : g < smGroups U r) (hU : U = 16 ∨ U = 32 ∨ U = 64)
    (hj : j < 8) :
    smOwnerAt r g j = smOwnerAt r g 0 + j * (if r = 1 then 32 else 64) ∧ smOwnerAt r g j < 512 := by
  have hsg : smGroups U r ≤ if r = 1 then 1024 else 512 := by
    unfold smGroups nOwners; rcases hU with rfl | rfl | rfl <;> split_ifs <;> omega
  unfold smOwnerAt smOwner
  split_ifs at * <;> omega
theorem bgsWord1_step {pos r g j : Nat} {U : Nat} (hp : pos < 2 ^ 40) (h1 : 1 ≤ r) (h2 : r < 14)
    (hU : U = 16 ∨ U = 32 ∨ U = 64) (hg : g < smGroups U r) (hj : j < 7) :
    W (bgsWord1 pos 0 (smOwnerAt r g j)) + W ((if r = 1 then 32 else 64) * 2 ^ 48) =
      W (bgsWord1 pos 0 (smOwnerAt r g (j + 1))) := by
  have ⟨a0, b0⟩ := owner_stride h1 h2 hg hU (show j < 8 by omega)
  have ⟨a1, b1⟩ := owner_stride h1 h2 hg hU (show j + 1 < 8 by omega)
  rw [bv_ofNat_add]; apply congrArg W
  simp only [bgsWord1, Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt (show smOwnerAt r g j < 2 ^ 16 by omega),
    Nat.mod_eq_of_lt (show smOwnerAt r g (j + 1) < 2 ^ 16 by omega)]
  rw [a0, a1]; split_ifs <;> omega
theorem bgsWord1_plus3 {pos r g : Nat} {U : Nat} (hp : pos < 2 ^ 40) (h1 : 1 ≤ r) (h2 : r < 14)
    (hU : U = 16 ∨ U = 32 ∨ U = 64) (hg : g < smGroups U r) :
    let st : Word := W ((if r = 1 then 32 else 64) * 2 ^ 48)
    W (bgsWord1 pos 0 (smOwnerAt r g 0)) + ((st <<< 1) + st) = W (bgsWord1 pos 0 (smOwnerAt r g 3)) := by
  have h01 := bgsWord1_step hp h1 h2 hU hg (j := 0) (by decide)
  have h12 := bgsWord1_step hp h1 h2 hU hg (j := 1) (by decide)
  have h23 := bgsWord1_step hp h1 h2 hU hg (j := 2) (by decide)
  dsimp only
  have hsh : (W ((if r = 1 then 32 else 64) * 2 ^ 48) <<< 1) =
      W ((if r = 1 then 32 else 64) * 2 ^ 48) + W ((if r = 1 then 32 else 64) * 2 ^ 48) := by
    rw [pshl, bv_ofNat_add]; apply congrArg W; split_ifs <;> decide
  rw [hsh, ← BitVec.add_assoc, ← BitVec.add_assoc, h01, h12, h23]
theorem smClass_eval (t : Nat) (ht : t < 512) :
    (((if (W t >>> 6).ult 3#64 then (1 : Word) else 0) <<< 2) +
      ((if ((W t >>> 3) &&& 7#64).ult 3#64 then (1 : Word) else 0) <<< 1) +
      (if (W t &&& 7#64).ult 3#64 then (1 : Word) else 0)) = W (smClass t) := by
  rw [pshr 6 (by omega), pshr 3 (by omega), pand3 (by omega), pand3 (by omega),
    pult (by omega) (by decide), pult (by omega) (by decide), pult (by omega) (by decide)]
  unfold smClass
  by_cases a : t / 64 < 3 <;> by_cases b : t / 8 % 8 < 3 <;> by_cases c : t % 8 < 3 <;>
    simp [a, b, c]
theorem mask_testBit_eq {m c : Nat} (hm : m < 256) (hc : c < 8) :
    (((W m >>> (W c).toNat) &&& 1#64) == 0#64) = !m.testBit c := by
  have hdiv : m / 2 ^ c ≤ m := Nat.div_le_self _ _
  rw [bv_ofNat_toNat_of_lt (by omega), pshr c (by omega), pand1 (by omega),
    Nat.testBit_eq_decide_div_mod_eq]
  have : m / 2 ^ c % 2 = 0 ∨ m / 2 ^ c % 2 = 1 := by omega
  rcases this with h | h <;> rw [h] <;> decide
theorem mask_low8_testBit {x : Word} {m c : Nat} (hx : x &&& 255#64 = W m) (hm : m < 256) (hc : c < 8) :
    (((x >>> (W c).toNat) &&& 1#64) == 0#64) = !m.testBit c := by
  have heq : (x >>> (W c).toNat) &&& 1#64 = (W m >>> (W c).toNat) &&& 1#64 := by
    rw [← hx]; apply BitVec.eq_of_getLsbD_eq; intro i hi64
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, bv_ofNat_toNat_of_lt (by omega : c < 2 ^ 64)]
    by_cases hi : i = 0
    · subst hi; simp only [BitVec.getLsbD_ofNat, Nat.zero_add]
      have h255 : Nat.testBit 255 c = true := by clear * - hc; interval_cases c <;> decide
      simp [show c < 64 by omega, h255]
    · have h1 : (1#64).getLsbD i = false := by
        simp only [BitVec.getLsbD_ofNat, Nat.testBit_eq_decide_div_mod_eq, hi64, decide_true, Bool.true_and]
        have : 1 / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow hi)
        simp [this]
      simp [h1]
  rw [heq]; exact mask_testBit_eq hm hc
theorem hdr_merge_eq {r lf : Nat} (hr : r < 14) (hlf : lf < 16) :
    ((W r <<< 12) + 1024#64 ||| (W lf <<< 16)) = packHdr0 0 KIND_BGS_LEAF r lf 0 0 0 := by
  rw [pshl, pshl, bv_ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    show lf * 2 ^ 16 = lf <<< 16 by rw [Nat.shiftLeft_eq],
    nat_lor_eq_add_of_shift (by omega : r * 2 ^ 12 + 1024 < 2 ^ 16)]
  simp only [packHdr0, KIND_BGS_LEAF, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : r % 16 = r := Nat.mod_eq_of_lt (by omega)
  have : lf % 4096 = lf := Nat.mod_eq_of_lt (by omega)
  rw [‹r % 16 = r›, ‹lf % 4096 = lf›]
  omega
theorem word1_or_eq {pos ow : Nat} (hp : pos < 2 ^ 40) (how : ow < 512) :
    (W pos ||| (W ow <<< 48)) = W (bgsWord1 pos 0 ow) := by
  rw [pshl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
    show ow * 2 ^ 48 = ow <<< 48 by rw [Nat.shiftLeft_eq],
    nat_lor_eq_add_of_shift (by omega : pos < 2 ^ 48)]
  simp only [bgsWord1, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt (show ow < 2 ^ 16 by omega)]
  omega
theorem smClass_loop_eval (g lf : Nat) (hg : g < 1024) (hlf : lf < 16) :
    let b2 : Word := if ((W g >>> 6) &&& 7#64).ult 3#64 then 1 else 0
    let b1 : Word := if ((W g >>> 3) &&& 7#64).ult 3#64 then 1 else 0
    let b0 : Word := if ((W g >>> 0) &&& 7#64).ult 3#64 then 1 else 0
    (((((((W lf <<< 16) <<< 1) ||| b2) <<< 1) ||| b1) <<< 1) ||| b0).toNat % 64 = smClass (g % 512) := by
  intro b2 b1 b0
  have hb2 : b2 = if (g % 512) / 64 < 3 then 1#64 else 0#64 := by
    dsimp only [b2]; rw [pshr 6 (by omega), pand3 (by omega), pult (by omega) (by decide)]
    have : g / 2 ^ 6 % 8 = (g % 512) / 64 := by omega
    rw [this]; by_cases h : (g % 512) / 64 < 3 <;> simp [h]
  have hb1 : b1 = if (g % 512) / 8 % 8 < 3 then 1#64 else 0#64 := by
    dsimp only [b1]; rw [pshr 3 (by omega), pand3 (by omega), pult (by omega) (by decide)]
    have : g / 2 ^ 3 % 8 = (g % 512) / 8 % 8 := by omega
    rw [this]; by_cases h : (g % 512) / 8 % 8 < 3 <;> simp [h]
  have hb0 : b0 = if (g % 512) % 8 < 3 then 1#64 else 0#64 := by
    dsimp only [b0]; rw [pshr 0 (by omega), pand3 (by omega), pult (by omega) (by decide)]
    have : g / 2 ^ 0 % 8 = (g % 512) % 8 := by omega
    rw [this]; by_cases h : (g % 512) % 8 < 3 <;> simp [h]
  have hcomb : ∀ (k : Nat) (x y z : Word), k < 16 → (x = 0#64 ∨ x = 1#64) → (y = 0#64 ∨ y = 1#64) → (z = 0#64 ∨ z = 1#64) →
      (((((((W k <<< 16) <<< 1) ||| x) <<< 1) ||| y) <<< 1) ||| z).toNat % 64 = 4 * x.toNat + 2 * y.toNat + z.toNat := by
    intro k x y z hk hx hy hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      (clear * - hk; revert k; decide +kernel)
  rw [hcomb lf b2 b1 b0 hlf (by rw [hb2]; split <;> simp) (by rw [hb1]; split <;> simp) (by rw [hb0]; split <;> simp)]
  rw [hb2, hb1, hb0]; unfold smClass
  have hm8 : g % 512 % 8 = g % 8 := by omega
  by_cases a : (g % 512) / 64 < 3 <;> by_cases b : (g % 512) / 8 % 8 < 3 <;> by_cases c : g % 8 < 3 <;>
    simp [a, b, c, hm8]
theorem groupHead_run (hc : Pa im) {s : MachineState} {gd : Item} {r g : Nat}
    (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hpc : s.pc = pcP 86) (h3 : s.getReg .x3 = W (smGroups gd.pos.U r))
    (h4 : s.getReg .x4 &&& 255#64 = W ((smMasks gd.pos.U).getD r 0))
    (h20 : s.getReg .x20 = W g) (h21 : s.getReg .x21 = W (nOwners gd.pos.U r))
    (h22 : s.getReg .x22 = W r)
    (hpos : s.getMem 0x10e0#64 = W gd.pos.nat) :
    ∃ u k, k ≤ 45 ∧ Steps im s k k u ∧
      u.pc = (if smMaskedAt gd.pos.U r (g % 512) then pcP 551 else pcP 369) ∧
      u.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0 ∧
      u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)) ∧
      u.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) ∧
      PFr [.x5, .x6, .x7, .x28, .x29, .x30] [] s u := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega)
  have hhp := htPos_lt gd.pos
  have hst0 := pblk bGrp0 hc (by decide) hpc trivial
  let u0 := bGrp0.res.toState s
  have f0 : PFr [.x6, .x7, .x30] [] s u0 := pfrR rfl rfl _
  have hu0_30 : u0.getReg .x30 = W (64 * 2 ^ 48) := rfl
  have hu0_6 : u0.getReg .x6 = W (g % 8) := by pev [u0, bGrp0.res, h20]; exact pand3 (by omega)
  have hu0_7 : u0.getReg .x7 = W (g / 8) := by pev [u0, bGrp0.res, h20]; exact pshr 3 (by omega)
  have hp0 : u0.pc = if r = 1 then pcP 91 else pcP 97 := by
    pev [u0, bGrp0.res, h3, h21]
    rcases hU with hU' | hU' | hU' <;> rw [hU'] <;> (clear * - h1 h2; revert r; decide +kernel)
  have hfinish : ∀ {v : MachineState} {k0 : Nat}, k0 ≤ 11 → Steps im s k0 k0 v → v.pc = pcP 97 →
      v.getReg .x6 = W (g % 2 ^ roundL r) → v.getReg .x7 = W (smOwnerAt r g 0) →
      v.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) →
      PFr [.x5, .x6, .x7, .x30] [] s v →
      ∃ u k, k ≤ 45 ∧ Steps im s k k u ∧
        u.pc = (if smMaskedAt gd.pos.U r (g % 512) then pcP 551 else pcP 369) ∧
        u.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0 ∧
        u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)) ∧
        u.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) ∧
        PFr [.x5, .x6, .x7, .x28, .x29, .x30] [] s u := by
    intro v k0 hk0 stv vp v6 v7 v30 fv
    have stPre := pblk bGrpCPre hc (by decide) vp (by pev [bGrpCPre.res])
    let w0 := bGrpCPre.res.toState v
    have fPre : PFr [.x5, .x6, .x7, .x28, .x29] [] v w0 := pfrR rfl rfl _
    have v4 : v.getReg .x4 &&& 255#64 = W ((smMasks gd.pos.U).getD r 0) := by rw [fv.1 .x4 (by decide)]; exact h4
    have v20 : v.getReg .x20 = W g := (fv.1 .x20 (by decide)).trans h20
    have v22 : v.getReg .x22 = W r := (fv.1 .x22 (by decide)).trans h22
    have vpos : v.getMem 0x10e0#64 = W gd.pos.nat := (fv.2 0x10e0#64 (by simp)).trans hpos
    have hlf : g % 2 ^ roundL r < 16 := by
      have : 2 ^ roundL r ≤ 16 := by unfold roundL; split_ifs <;> decide
      exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) this
    have how : smOwnerAt r g 0 < 512 := (owner_stride h1 h2 hg hU (by decide)).2
    have hmlt : (smMasks gd.pos.U).getD r 0 < 256 := by
      rcases hU with h | h | h <;> rw [h] <;> exact smMasks_lt _ (by simp) r h2
    have hclt : smClass (g % 512) < 8 := by unfold smClass; split_ifs <;> omega
    have hw0_20 : w0.getReg .x20 = W g := (fPre.1 .x20 (by decide)).trans v20
    have hw0_6 : w0.getReg .x6 = W (g % 2 ^ roundL r) <<< 16 := by pev [w0, bGrpCPre.res, v6]
    have hw0_7 : w0.getReg .x7 = 6#64 := rfl
    have stL1 := pblk bGrpCLoop hc (by decide) (s := w0) rfl trivial
    let w1 := bGrpCLoop.res.toState w0
    have fL1 : PFr [.x5, .x6, .x7] [] w0 w1 := pfrR rfl rfl _
    have hw1_pc : w1.pc = pcP 106 := by pev [w1, bGrpCLoop.res, hw0_7]; rfl
    have hw1_20 : w1.getReg .x20 = W g := (fL1.1 .x20 (by decide)).trans hw0_20
    have hw1_7 : w1.getReg .x7 = 3#64 := by pev [w1, bGrpCLoop.res, hw0_7]; rfl
    have hw1_6 : w1.getReg .x6 = ((W (g % 2 ^ roundL r) <<< 16) <<< 1) |||
        (if ((W g >>> 6) &&& 7#64).ult 3#64 then 1 else 0) := by
      pev [w1, bGrpCLoop.res, hw0_20, hw0_6, hw0_7]
    have stL2 := pblk bGrpCLoop hc (by decide) (s := w1) hw1_pc trivial
    let w2 := bGrpCLoop.res.toState w1
    have fL2 : PFr [.x5, .x6, .x7] [] w1 w2 := pfrR rfl rfl _
    have hw2_pc : w2.pc = pcP 106 := by pev [w2, bGrpCLoop.res, hw1_7]; rfl
    have hw2_20 : w2.getReg .x20 = W g := (fL2.1 .x20 (by decide)).trans hw1_20
    have hw2_7 : w2.getReg .x7 = 0#64 := by pev [w2, bGrpCLoop.res, hw1_7]; rfl
    have hw2_6 : w2.getReg .x6 = (w1.getReg .x6 <<< 1) |||
        (if ((W g >>> 3) &&& 7#64).ult 3#64 then 1 else 0) := by
      pev [w2, bGrpCLoop.res, hw1_20, hw1_7]
    have stL3 := pblk bGrpCLoop hc (by decide) (s := w2) hw2_pc trivial
    let w3 := bGrpCLoop.res.toState w2
    have fL3 : PFr [.x5, .x6, .x7] [] w2 w3 := pfrR rfl rfl _
    have hw3_pc : w3.pc = pcP 113 := by pev [w3, bGrpCLoop.res, hw2_7]; rfl
    have hw3_6 : w3.getReg .x6 = (w2.getReg .x6 <<< 1) |||
        (if ((W g >>> 0) &&& 7#64).ult 3#64 then 1 else 0) := by
      pev [w3, bGrpCLoop.res, hw2_20, hw2_7]
    have stPost := pblk bGrpCPost hc (by decide) (s := w3) hw3_pc trivial
    let u := bGrpCPost.res.toState w3
    have fPost : PFr [.x6] [] w3 u := pfrR rfl rfl _
    have fRest : PFr [.x5, .x6, .x7] [] w0 u :=
      ((fL1.trans fL2).trans fL3).trans (fPost.weaken (by decide) (by simp [PSub]))
    have fC : PFr [.x5, .x6, .x7, .x28, .x29] [] v u :=
      fPre.trans (fRest.weaken (by decide) (by simp [PSub]))
    have hw3_4 : w3.getReg .x4 &&& 255#64 = W ((smMasks gd.pos.U).getD r 0) := by
      rw [fL3.1 .x4 (by decide), fL2.1 .x4 (by decide), fL1.1 .x4 (by decide), fPre.1 .x4 (by decide)]; exact v4
    have hu_pc0 : u.pc = if smMaskedAt gd.pos.U r (g % 512) then pcP 116 else pcP 117 := by
      have hcls := smClass_loop_eval g (g % 2 ^ roundL r) hgB hlf
      have hsh : (w3.getReg .x6).toNat % 64 = smClass (g % 512) := by
        rw [hw3_6, hw2_6, hw1_6]; exact hcls
      have hu_pc : u.pc = if ((w3.getReg .x4 >>> ((w3.getReg .x6).toNat % 64)) &&& 1#64) == 0#64 then pcP 117 else pcP 116 := rfl
      rw [hu_pc, hsh, show smClass (g % 512) = (W (smClass (g % 512))).toNat from (bv_ofNat_toNat_of_lt (by omega)).symm,
        mask_low8_testBit hw3_4 hmlt hclt]
      unfold smMaskedAt
      cases ((smMasks gd.pos.U).getD r 0).testBit (smClass (g % 512)) <;> rfl
    have hu28 : u.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0 := by
      rw [fRest.1 .x28 (by decide)]; pev [w0, bGrpCPre.res, v6, v22]; exact hdr_merge_eq h2 hlf
    have hu29 : u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)) := by
      rw [fRest.1 .x29 (by decide)]; pev [w0, bGrpCPre.res, v7, vpos]; exact word1_or_eq hhp how
    have hu30 : u.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) := (fC.1 .x30 (by decide)).trans v30
    have hsu := ((((stv.trans stPre).trans stL1).trans stL2).trans stL3).trans stPost
    have fsu : PFr [.x5, .x6, .x7, .x28, .x29, .x30] [] s u :=
      (fv.weaken (by decide) (by simp [PSub])).trans (fC.weaken (by decide) (by simp [PSub]))
    by_cases hmk : smMaskedAt gd.pos.U r (g % 512) = true
    · rw [if_pos hmk] at hu_pc0
      have stJ := pblk bGrpJumpM hc (by decide) hu_pc0 trivial
      let u' := bGrpJumpM.res.toState u
      have fJ : PFr [] [] u u' := pfrR rfl rfl _
      refine ⟨u', k0 + 9 + 7 + 7 + 7 + 3 + 1, by omega, hsu.trans stJ,
        by rw [if_pos hmk]; rfl,
        (fJ.1 .x28 (by simp)).trans hu28, (fJ.1 .x29 (by simp)).trans hu29, (fJ.1 .x30 (by simp)).trans hu30,
        fsu.trans (fJ.weaken (by decide) (by simp [PSub]))⟩
    · rw [if_neg hmk] at hu_pc0
      have stJ := pblk bGrpJumpR hc (by decide) hu_pc0 trivial
      let u' := bGrpJumpR.res.toState u
      have fJ : PFr [] [] u u' := pfrR rfl rfl _
      refine ⟨u', k0 + 9 + 7 + 7 + 7 + 3 + 1, by omega, hsu.trans stJ,
        by rw [if_neg hmk]; rfl,
        (fJ.1 .x28 (by simp)).trans hu28, (fJ.1 .x29 (by simp)).trans hu29, (fJ.1 .x30 (by simp)).trans hu30,
        fsu.trans (fJ.weaken (by decide) (by simp [PSub]))⟩
  by_cases hr1 : r = 1
  · rw [if_pos hr1] at hp0
    have st1 := pblk bGrpR1A hc (by decide) hp0 trivial
    let v1 := bGrpR1A.res.toState u0
    have f1 : PFr [.x5, .x6, .x7, .x30] [] u0 v1 := pfrR rfl rfl _
    have fv1 : PFr [.x5, .x6, .x7, .x30] [] s v1 := (f0.weaken (by decide) (by simp [PSub])).trans f1
    have u0_20 : u0.getReg .x20 = W g := (f0.1 .x20 (by decide)).trans h20
    have hv1_6 : v1.getReg .x6 = W (g % 2 ^ roundL r) := by
      subst r; pev [v1, bGrpR1A.res, u0_20]; exact pand4 (by omega)
    have hv1_7 : v1.getReg .x7 = W (g / 16) := by
      pev [v1, bGrpR1A.res, hu0_7]
      rw [pshr 1 (by omega)]; congr 1; omega
    have hv1_30 : v1.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) := by
      subst r; pev [v1, bGrpR1A.res, hu0_30]; rfl
    have hv1_pc : v1.pc = if g < 512 then pcP 97 else pcP 96 := by
      pev [v1, bGrpR1A.res, u0_20, pult (show g < 2 ^ 64 by omega) (show 512 < 2 ^ 64 by decide)]
      by_cases hlt : g < 512 <;> simp [hlt] <;> rfl
    by_cases hlt : g < 512
    · rw [if_pos hlt] at hv1_pc
      refine hfinish (by decide) (hst0.trans st1) hv1_pc hv1_6 ?_ hv1_30 fv1
      rw [hv1_7]; subst r; unfold smOwnerAt smOwner; simp; apply congrArg W; omega
    · rw [if_neg hlt] at hv1_pc
      have st2 := pblk bGrpR1B hc (by decide) hv1_pc trivial
      let v2 := bGrpR1B.res.toState v1
      have f2 : PFr [.x7] [] v1 v2 := pfrR rfl rfl _
      refine hfinish (by decide) ((hst0.trans st1).trans st2) rfl
        ((f2.1 .x6 (by decide)).trans hv1_6) ?_ ((f2.1 .x30 (by decide)).trans hv1_30)
        (fv1.trans (f2.weaken (by decide) (by simp [PSub])))
      pev [v2, bGrpR1B.res, hv1_7, bv_ofNat_add]
      subst r; unfold smOwnerAt smOwner; simp; apply congrArg W; omega
  · rw [if_neg hr1] at hp0
    have hrl : roundL r = 3 := by unfold roundL; split_ifs <;> omega
    refine hfinish (by decide) hst0 hp0 ?_ ?_ ?_ (f0.weaken (by decide) (by simp [PSub]))
    · rw [hrl]; exact hu0_6
    · rw [hu0_7]; unfold smOwnerAt smOwner; simp [hr1]
    · simp only [if_neg hr1]; exact hu0_30
abbrev laneClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x29, .x31]
theorem rlane_body (hc : Pa im) {s : MachineState} {ans : BitVec 256} {pos r g j U : Nat}
    (hp : pos < 2 ^ 40) (h1 : 1 ≤ r) (h2 : r < 14) (hU : U = 16 ∨ U = 32 ∨ U = 64)
    (hg : g < smGroups U r) (hj : j < 8) (hpc : s.pc = pcP 370)
    (hout : HoutAt s ans) (h29 : s.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g j)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g + 32 * j)) :
    ∃ t, Steps im s 21 24 t ∧
      t.pc = (if j + 1 < 8 then pcP 369 else pcP 379) ∧
      (j + 1 < 8 → t.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g (j + 1)))) ∧
      t.getReg .x31 = W (0xb0000 + 256 * g + 32 * (j + 1)) ∧
      PNd t (0xb0000 + 256 * g + 32 * j) (chainNodeOf ans) ∧
      PFr laneClob [(0xb0000 + 256 * g + 32 * j, 0xb0000 + 256 * g + 32 * j + 24)] s t := by
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with rfl | rfl | rfl <;> split_ifs <;> omega)
  have haddr : 0xb0000 + 256 * g + 32 * j + 24 ≤ 0xf0000 := by omega
  have st1 := pblk bRLC1 hc (by decide) hpc trivial
  let u1 := bRLC1.res.toState s
  have f1 : PFr [.x1, .x13] [] s u1 := pfrR rfl rfl _
  have m1 : ∀ x, u1.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  obtain ⟨u2, st2, p2, n10, n11, n12, r2, m2⟩ :=
    houtNodeChain_spec hc.2.2.1 u1 rfl ans
      (by pev [u1, bRLC1.res])
      ((m1 _).trans (hout 0 (by decide))) ((m1 _).trans (hout 1 (by decide))) ((m1 _).trans (hout 2 (by decide)))
  have p2' : u2.pc = pcP 372 := p2.trans (by pev [u1, bRLC1.res]; decide)
  have u2_29 : u2.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g j)) :=
    (r2 .x29 (by decide)).trans ((f1.1 .x29 (by decide)).trans h29)
  have u2_30 : u2.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) :=
    (r2 .x30 (by decide)).trans ((f1.1 .x30 (by decide)).trans h30)
  have u2_31 : u2.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) :=
    (r2 .x31 (by decide)).trans ((f1.1 .x31 (by decide)).trans h31)
  have st3 := pblk bRLPost hc (by decide) p2' (by
    pev [bRLPost.res, u2_31, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  let t := bRLPost.res.toState u2
  have hm : ∀ x, t.getMem x = memEval u2 bRLPost.res.st.mem x := fun _ => rfl
  obtain ⟨nd, m3⟩ := store3 (t := t) (a := 0xb0000 + 256 * g + 32 * j) (nd := chainNodeOf ans) hm (by omega)
    (by pev [u2_31, BitVec.add_zero]) (by pev [u2_31, bv_ofNat_add]) (by pev [u2_31, bv_ofNat_add])
    (by pev [n10]) (by pev [n11]) (by pev [n12])
  have f12 : PFr laneClob [] s u2 :=
    (f1.weaken (by decide) (by simp [PSub])).trans ⟨r2.mono (by decide), fun a _ => m2 a⟩
  have f3 : PFr laneClob [(0xb0000 + 256 * g + 32 * j, 0xb0000 + 256 * g + 32 * j + 24)] u2 t :=
    ⟨(SymState.regsPreserved (clob := [.x5, .x29, .x31]) rfl u2 _).mono (by decide), m3⟩
  refine ⟨t, (st1.trans st2).trans st3, ?_, fun hlt => ?_, ?_, nd,
    (f12.weaken (fun _ h => h) (by simp [PSub])).trans f3⟩
  · pev [t, bRLPost.res, u2_31, bv_ofNat_add]
    rw [pand8 (by omega)]
    have hmod : (0xb0000 + 256 * g + 32 * j + 32) % 256 = (32 * (j + 1)) % 256 := by omega
    rw [hmod]
    interval_cases j <;> rfl
  · pev [t, bRLPost.res, u2_29, u2_30]
    exact bgsWord1_step hp h1 h2 hU hg (by omega)
  · pev [t, bRLPost.res, u2_31, bv_ofNat_add]; apply congrArg W; omega
theorem getD_push {α : Type} (as : List α) (a d : α) (j : Nat) :
    (as ++ [a]).getD j d = if j < as.length then as.getD j d else if j = as.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · simp [h2]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl
theorem rawGroup_run (hc : Pa im) {s : MachineState} {gd : Item} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 369) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g)
    (h28 : s.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0)
    (h29 : s.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) :
    let lf := g % 2 ^ roundL r
    PRun im s (seqM (fun j => chainNodeOf <$> hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2)) 8 0)
      (8 * 57) 8 fun t ns =>
        t.pc = pcP 379 ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j < 8, PNd t (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧
        PFr laneClob [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1))] s t := by
  intro lf
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega)
  have hhp := htPos_lt gd.pos
  have hmod512 : g % 512 < 512 := Nat.mod_lt _ (by decide)
  let grR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1))]
  let Inv (j : Nat) (ns : List Node) (u : MachineState) : Prop :=
    u.pc = (if j < 8 then pcP 369 else pcP 379) ∧
    (j < 8 → u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g j))) ∧
    u.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) ∧
    (∀ k < j, PNd u (0xb0000 + 256 * g + 32 * k) (ns.getD k 0)) ∧
    PFr laneClob grR s u
  have hlp := PRun.seqFrom (im := im) (s := s)
    (f := fun j => chainNodeOf <$> hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2))
    (n := 8) (i0 := 0) (K := 57) (B := 1) Inv (fun j ns u _ hj hlen hI => by
      obtain ⟨up, u29, u31, und, fu⟩ := hI
      rw [if_pos hj] at up
      have stC := pblk bRLCall hc (by decide) up trivial
      let v := bRLCall.res.toState u
      change Steps im u 1 1 v at stC
      have fv0 : PFr [.x1] [] u v := pfrR rfl rfl _
      have fv : PFr laneClob grR u v := fv0.weaken (by decide) (by simp [PSub])
      have fsv := fu.trans fv
      have vtp1 : PNd v (src + 64 * (g % 512)) tp.1 :=
        ht1.frame fsv.2 (by omega) (by intro q hq; simp only [grR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> omega)
      have vtp2 : PNd v (src + 64 * (g % 512) + 32) tp.2 :=
        ht2.frame fsv.2 (by omega) (by intro q hq; simp only [grR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> omega)
      have hlc := lcall_run hc (s := v) (R := pcP 370) rfl (by pev [v, bRLCall.res]; decide) hsrc
        ((fsv.1 .x8 (by decide)).trans h8) ((fsv.1 .x20 (by decide)).trans h20) hgB vtp1 vtp2
        ((fsv.1 .x28 (by decide)).trans h28) ((fv0.1 .x29 (by decide)).trans (u29 hj))
      have hstep := PRun.steps stC le_rfl (PRun.andThen (c := 24)
        (Q := fun t ans => Inv (j + 1) (ns ++ [chainNodeOf ans]) t) hlc fun w ans ⟨wp, wout, fw⟩ => by
        have fw' : PFr laneClob grR v w := fw.weaken (by decide) (by
          intro q hq; simp at hq; subst hq; exact ⟨(0x1000, 0x1060), by simp [grR], le_rfl, le_rfl⟩)
        have hbw29 : w.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g j)) :=
          (fw.1 .x29 (by decide)).trans ((fv0.1 .x29 (by decide)).trans (u29 hj))
        have hbw30 : w.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) :=
          (fw.1 .x30 (by decide)).trans ((fsv.1 .x30 (by decide)).trans h30)
        have hbw31 : w.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) :=
          (fw.1 .x31 (by decide)).trans ((fv0.1 .x31 (by decide)).trans u31)
        obtain ⟨t, stb, tp', t29, t31, tnd, ft⟩ :=
          rlane_body hc hhp h1 h2 hU hg hj wp wout hbw29 hbw30 hbw31
        have ft' : PFr laneClob grR w t := ft.weaken (fun _ h => h) (by
          intro q hq; simp at hq; subst hq; exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [grR], by omega, by omega⟩)
        refine ⟨t, 21, by decide, stb, tp', t29, t31, fun k hk => ?_, (fsv.trans fw').trans ft'⟩
        rw [getD_push, hlen, Nat.sub_zero]
        by_cases hkj : k < j
        · rw [if_pos hkj]
          exact (((und k hkj).frame fv0.2 (by omega) (by simp)).frame fw.2 (by omega) (by simp; omega)).frame
            ft.2 (by omega) (by simp; omega)
        · have hke : k = j := by omega
          subst k; rw [if_neg (by omega), if_pos rfl]; exact tnd)
      refine (hstep.map chainNodeOf).mono (by decide) le_rfl ?_
      rintro t _ ⟨ans, hinv, rfl⟩; exact hinv)
    ⟨hpc, fun _ => h29, by simpa using h31, fun _ h => absurd h (Nat.not_lt_zero _), PFr.refl _ _ _⟩
  refine hlp.mono le_rfl le_rfl ?_
  rintro t ns ⟨_, tp', _, t31, tnd, ft⟩
  exact ⟨tp', t31, tnd, ft⟩
theorem valP_inj {p q : Pair} (h : valP p = valP q) : p = q := by
  have hp1 := p.1.isLt; have hp2 := p.2.isLt; have hq1 := q.1.isLt; have hq2 := q.2.isLt
  unfold valP at h
  exact Prod.ext (BitVec.eq_of_toNat_eq (by omega)) (BitVec.eq_of_toNat_eq (by omega))
theorem divmod_merge_math (ans : BitVec 256) :
    let w0 := wordAt ans 0
    let w1 := wordAt ans 64
    let w2 := wordAt ans 128
    let w3 := wordAt ans 192
    let lo1 := (w2 >>> 57) ||| (w3 <<< 7)
    let hi1 := w3 >>> 57
    let V1 := lo1.toNat + hi1.toNat * 2 ^ 64
    let qhi := W ((V1 / 135) % 2 ^ 64)
    let r1 := W (V1 % 135)
    let lo2 := (w1 >>> 57) ||| (w2 <<< 7)
    let V2 := lo2.toNat + r1.toNat * 2 ^ 64
    let qlo := W ((V2 / 135) % 2 ^ 64)
    let rem := W (V2 % 135)
    finishT w0 w1 rem = limbs (mergeNodeOf ans) ∧ (qlo, qhi) = rq56 ans := by
  intro w0 w1 w2 w3 lo1 hi1 V1 qhi r1 lo2 V2 qlo rem
  have ha := ans.isLt
  have hw0 := w0.isLt; have hw1 := w1.isLt; have hw2 := w2.isLt; have hw3 := w3.isLt
  have hchain : w0.toNat + 2 ^ 64 * w1.toNat + 2 ^ 128 * w2.toNat + 2 ^ 192 * w3.toNat = ans.toNat := by
    simp only [w0, w1, w2, w3, wordAt, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  have hlo1 : lo1.toNat = w2.toNat / 2 ^ 57 + (w3.toNat % 2 ^ 57) * 2 ^ 7 := by
    dsimp only [lo1]
    rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow]
    have hlt : w2.toNat / 2 ^ 57 < 2 ^ 7 := by omega
    have hsh : w3.toNat <<< 7 % 2 ^ 64 = (w3.toNat % 2 ^ 57) <<< 7 := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
    rw [hsh, nat_lor_eq_add_of_shift hlt]
  have hhi1 : hi1.toNat = w3.toNat / 2 ^ 57 := by
    dsimp only [hi1]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hV1 : V1 = ans.toNat / 2 ^ 185 := by
    dsimp only [V1]; rw [hlo1, hhi1]; omega
  have hlo2 : lo2.toNat = w1.toNat / 2 ^ 57 + (w2.toNat % 2 ^ 57) * 2 ^ 7 := by
    dsimp only [lo2]
    rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow]
    have hlt : w1.toNat / 2 ^ 57 < 2 ^ 7 := by omega
    have hsh : w2.toNat <<< 7 % 2 ^ 64 = (w2.toNat % 2 ^ 57) <<< 7 := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
    rw [hsh, nat_lor_eq_add_of_shift hlt]
  have hV1_lt : V1 < 2 ^ 71 := by omega
  have hqhi : qhi.toNat = V1 / 135 := by
    dsimp only [qhi]; rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hr1 : r1.toNat = V1 % 135 := by
    dsimp only [r1]; rw [bv_ofNat_toNat_of_lt (by omega)]
  have hV2_lt : V2 < 135 * 2 ^ 64 := by dsimp only [V2]; rw [hr1]; have := lo2.isLt; omega
  have hqlo : qlo.toNat = V2 / 135 := by
    dsimp only [qlo]; rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hrem : rem.toNat = V2 % 135 := by
    dsimp only [rem]; rw [bv_ofNat_toNat_of_lt (by omega)]
  have hZ : ans.toNat / 2 ^ 121 = V1 * 2 ^ 64 + lo2.toNat := by
    rw [hV1, hlo2]; omega
  have hdiv : ans.toNat / 2 ^ 121 = (qlo.toNat + 2 ^ 64 * qhi.toNat) * 135 + rem.toNat := by
    rw [hZ, hqlo, hqhi, hrem]; dsimp only [V2]; rw [hr1]; omega
  constructor
  · apply val_inj
    rw [val_limbs, mergeNodeOf_toNat, finishT_val, hrem]
    unfold CHAIN_RADIX HI_A; omega
  · apply valP_inj
    rw [(red56_spec ans).2.1]
    simp only [valP, mergeQuot, CHAIN_RADIX, HI_A, hqlo, hqhi]
    omega
theorem mlane_body (hc : Pa im) {s : MachineState} {ans : BitVec 256} {pos r g j U : Nat}
    (hp : pos < 2 ^ 40) (h1 : 1 ≤ r) (h2 : r < 14) (hU : U = 16 ∨ U = 32 ∨ U = 64)
    (hg : g < smGroups U r) (hj3 : 3 ≤ j) (hj : j < 8) (hpc : s.pc = pcP 557)
    (hout : HoutAt s ans) (h29 : s.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g j)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g + 32 * j)) :
    ∃ t k c, k ≤ 1336 ∧ c ≤ 1348 ∧ Steps im s k c t ∧
      t.pc = (if j + 1 < 8 then pcP 556 else pcP 485) ∧
      (j + 1 < 8 → t.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g (j + 1)))) ∧
      t.getReg .x31 = W (0xb0000 + 256 * g + 32 * (j + 1)) ∧
      PNd t (0xb0000 + 256 * g + 32 * j) (mergeNodeOf ans) ∧
      readPair t (W (0x40000 + 32 * j)) = rq56 ans ∧
      PFr laneClob [(0xb0000 + 256 * g + 32 * j, 0xb0000 + 256 * g + 32 * j + 24),
        (0x40000 + 32 * j, 0x40000 + 32 * j + 16)] s t := by
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with rfl | rfl | rfl <;> split_ifs <;> omega)
  have haddr : 0xb0000 + 256 * g + 32 * j + 24 ≤ 0xf0000 := by omega
  have hw0 : s.getMem 0x1040#64 = wordAt ans 0 := hout 0 (by decide)
  have hw1 : s.getMem 0x1048#64 = wordAt ans 64 := hout 1 (by decide)
  have hw2 : s.getMem 0x1050#64 = wordAt ans 128 := hout 2 (by decide)
  have hw3 : s.getMem 0x1058#64 = wordAt ans 192 := hout 3 (by decide)
  let lo1 := (wordAt ans 128 >>> 57) ||| (wordAt ans 192 <<< 7)
  let hi1 := wordAt ans 192 >>> 57
  let V1 := lo1.toNat + hi1.toNat * 2 ^ 64
  let qhi := W ((V1 / 135) % 2 ^ 64)
  let r1 := W (V1 % 135)
  let lo2 := (wordAt ans 64 >>> 57) ||| (wordAt ans 128 <<< 7)
  let V2 := lo2.toNat + r1.toNat * 2 ^ 64
  let qlo := W ((V2 / 135) % 2 ^ 64)
  let rem := W (V2 % 135)
  have hmath := divmod_merge_math ans
  have st1a := pblk bML1a hc (by decide) hpc (by pev [bML1a.res])
  let u1a := bML1a.res.toState s
  have ru1a : RegsPreserved [.x5, .x10] s u1a := SymState.regsPreserved rfl s _
  have hu1a_mem : ∀ x, u1a.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have hu1a_5 : u1a.getReg .x5 = 0x1000#64 := rfl
  have hu1a_10 : u1a.getReg .x10 = wordAt ans 0 := by pev [u1a, bML1a.res, hw0]
  have hu1a_28 : u1a.getReg .x28 = s.getReg .x28 := ru1a .x28 (by decide)
  have hu1a_31 : u1a.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) := (ru1a .x31 (by decide)).trans h31
  have ha48 : (0x1000#64 : Word) + 72#64 = 0x1048#64 := rfl
  have ha50 : (0x1000#64 : Word) + 80#64 = 0x1050#64 := rfl
  have ha58 : (0x1000#64 : Word) + 88#64 = 0x1058#64 := rfl
  have st1b := pblk bML1b hc (by decide) (s := u1a) rfl (by
    pev [bML1b.res, hu1a_5, hu1a_31, ha48, ha50, ha58, BitVec.add_zero]
    exact ⟨pav (by omega) (by omega), by decide, by decide, by decide⟩)
  let u1b := bML1b.res.toState u1a
  have ru1b : RegsPreserved [.x5, .x10, .x11, .x12, .x15, .x16, .x17] u1a u1b := SymState.regsPreserved rfl u1a _
  have hu1b_mem0 : ∀ x, u1b.getMem x = memEval u1a bML1b.res.st.mem x := fun _ => rfl
  have hu1b_mem : ∀ x, u1b.getMem x = if x = W (0xb0000 + 256 * g + 32 * j) then wordAt ans 0 else s.getMem x := fun x => by
    rw [hu1b_mem0]; simp only [bML1b.res, memEval, Addr.eval, E.eval, hu1a_31, hu1a_10, BitVec.add_zero, hu1a_mem]
  have st1c := pblk bML1c hc (by decide) (s := u1b) rfl trivial
  let u1 := bML1c.res.toState u1b
  have ru1c : RegsPreserved [.x1] u1b u1 := SymState.regsPreserved rfl u1b _
  have hu1_mem : ∀ x, u1.getMem x = if x = W (0xb0000 + 256 * g + 32 * j) then wordAt ans 0 else s.getMem x := fun x =>
    (SymState.memEq_of_nil rfl u1b _ x).trans (hu1b_mem x)
  have st1 := (st1a.trans st1b).trans st1c
  have ru1 : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x15, .x16, .x17] s u1 := fun r hr =>
    (ru1c r (fun h => hr (by revert h; cases r <;> decide))).trans
      ((ru1b r (fun h => hr (by revert h; cases r <;> decide))).trans
        (ru1a r (fun h => hr (by revert h; cases r <;> decide))))
  have hu1_pc : u1.pc = 0x1994#64 := rfl
  have hu1_1 : u1.getReg .x1 = pcP 512 := rfl
  have hu1_10 : u1.getReg .x10 = lo1 := by
    rw [ru1c .x10 (by decide)]; pev [u1b, bML1b.res, hu1a_5, ha50, ha58, hu1a_mem, hw2, hw3]; rfl
  have hu1_11 : u1.getReg .x11 = hi1 := by
    rw [ru1c .x11 (by decide)]; pev [u1b, bML1b.res, hu1a_5, ha58, hu1a_mem, hw3]; rfl
  have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 135 := by
    rw [ru1c .x12 (by decide)]; rfl
  have hu1_15 : u1.getReg .x15 = s.getReg .x28 := by
    rw [ru1c .x15 (by decide)]; pev [u1b, bML1b.res, hu1a_28]
  have hu1_16 : u1.getReg .x16 = wordAt ans 128 := by
    rw [ru1c .x16 (by decide)]; pev [u1b, bML1b.res, hu1a_5, ha50, hu1a_mem, hw2]
  have hu1_17 : u1.getReg .x17 = wordAt ans 64 := by
    rw [ru1c .x17 (by decide)]; pev [u1b, bML1b.res, hu1a_5, ha48, hu1a_mem, hw1]
  obtain ⟨u2, k1, c1, hk1, hc1, stD1, hu2_pc, hu2_10, -, hu2_12, ru2, hu2_mem⟩ :=
    divmod128_64_spec hc.2.2.2.2.2.2.2.2.2.1 u1 hu1_pc lo1 hi1 135 (by decide) (by decide) hu1_10 hu1_11 hu1_12
  rw [hu1_1] at hu2_pc
  have hu2_pc' : u2.pc = pcP 512 := hu2_pc.trans (by decide)
  have hu2_15 : u2.getReg .x15 = s.getReg .x28 := (ru2 .x15 (by decide)).trans hu1_15
  have hu2_16 : u2.getReg .x16 = wordAt ans 128 := (ru2 .x16 (by decide)).trans hu1_16
  have hu2_17 : u2.getReg .x17 = wordAt ans 64 := (ru2 .x17 (by decide)).trans hu1_17
  have st2 := pblk bML2 hc (by decide) (s := u2) hu2_pc' trivial
  let u3 := bML2.res.toState u2
  have ru3 : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x14] u2 u3 := SymState.regsPreserved rfl u2 _
  have hu3_mem : ∀ x, u3.getMem x = u2.getMem x := SymState.memEq_of_nil rfl u2 _
  have hu3_pc : u3.pc = 0x1994#64 := rfl
  have hu3_1 : u3.getReg .x1 = pcP 519 := rfl
  have hu3_10 : u3.getReg .x10 = lo2 := by pev [u3, bML2.res, hu2_16, hu2_17]; rfl
  have hu3_11 : u3.getReg .x11 = r1 := by pev [u3, bML2.res, hu2_12]; rfl
  have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 135 := rfl
  have hu3_14 : u3.getReg .x14 = qhi := by pev [u3, bML2.res, hu2_10]; rfl
  have hu3_15 : u3.getReg .x15 = s.getReg .x28 := (ru3 .x15 (by decide)).trans hu2_15
  have hu3_17 : u3.getReg .x17 = wordAt ans 64 := (ru3 .x17 (by decide)).trans hu2_17
  obtain ⟨u4, k2, c2, hk2, hc2, stD2, hu4_pc, hu4_10, -, hu4_12, ru4, hu4_mem⟩ :=
    divmod128_64_spec hc.2.2.2.2.2.2.2.2.2.1 u3 hu3_pc lo2 r1 135 (by decide) (by decide) hu3_10 hu3_11 hu3_12
  rw [hu3_1] at hu4_pc
  have hu4_pc' : u4.pc = pcP 519 := hu4_pc.trans (by decide)
  have rsu4_ne28 : ∀ r, r ∉ (.x28 :: laneClob) → u4.getReg r = s.getReg r := fun r hr => by
    have h1' : r ∉ divmod128Clob := fun h => hr (by revert h; cases r <;> decide)
    have h2' : r ∉ [.x1, .x5, .x10, .x11, .x12, .x14] := fun h => hr (by revert h; cases r <;> decide)
    have h3' : r ∉ [.x1, .x5, .x10, .x11, .x12, .x15, .x16, .x17] := fun h => hr (by revert h; cases r <;> decide)
    exact (ru4 r h1').trans ((ru3 r h2').trans ((ru2 r h1').trans (ru1 r h3')))
  have hu4_14 : u4.getReg .x14 = qhi := (ru4 .x14 (by decide)).trans hu3_14
  have hu4_15 : u4.getReg .x15 = s.getReg .x28 := (ru4 .x15 (by decide)).trans hu3_15
  have hu4_17 : u4.getReg .x17 = wordAt ans 64 := (ru4 .x17 (by decide)).trans hu3_17
  have hu4_29 : u4.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g j)) :=
    (ru4 .x29 (by decide)).trans ((ru3 .x29 (by decide)).trans ((ru2 .x29 (by decide)).trans ((ru1 .x29 (by decide)).trans h29)))
  have hu4_30 : u4.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) :=
    (ru4 .x30 (by decide)).trans ((ru3 .x30 (by decide)).trans ((ru2 .x30 (by decide)).trans ((ru1 .x30 (by decide)).trans h30)))
  have hu4_31 : u4.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) :=
    (ru4 .x31 (by decide)).trans ((ru3 .x31 (by decide)).trans ((ru2 .x31 (by decide)).trans ((ru1 .x31 (by decide)).trans h31)))
  have hqptr : (W (0xb0000 + 256 * g + 32 * j) &&& 255#64) + 0x40000#64 = W (0x40000 + 32 * j) := by
    rw [pand8 (by omega), bv_ofNat_add]; apply congrArg W; omega
  have hqptr8 : (W (0xb0000 + 256 * g + 32 * j) &&& 255#64) + 0x40008#64 = W (0x40000 + 32 * j + 8) := by
    rw [pand8 (by omega), bv_ofNat_add]; apply congrArg W; omega
  have st3a := pblk bML3a hc (by decide) (s := u4) hu4_pc' trivial
  let u5 := bML3a.res.toState u4
  have ru5 : RegsPreserved [.x17, .x28] u4 u5 := SymState.regsPreserved rfl u4 _
  have hu5_mem : ∀ x, u5.getMem x = u4.getMem x := SymState.memEq_of_nil rfl u4 _
  have hu5_10 : u5.getReg .x10 = qlo := (ru5 .x10 (by decide)).trans hu4_10
  have hu5_12 : u5.getReg .x12 = rem := (ru5 .x12 (by decide)).trans hu4_12
  have hu5_14 : u5.getReg .x14 = qhi := (ru5 .x14 (by decide)).trans hu4_14
  have hu5_17 : u5.getReg .x17 = wordAt ans 64 <<< 7 := by pev [u5, bML3a.res, hu4_17]
  have hu5_28 : u5.getReg .x28 = s.getReg .x28 := by pev [u5, bML3a.res, hu4_15]
  have hu5_29 : u5.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g j)) := (ru5 .x29 (by decide)).trans hu4_29
  have hu5_30 : u5.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) := (ru5 .x30 (by decide)).trans hu4_30
  have hu5_31 : u5.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) := (ru5 .x31 (by decide)).trans hu4_31
  have st3b := pblk bML3b hc (by decide) (s := u5) rfl (by
    pev [bML3b.res, hu5_31, hqptr, hqptr8, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  have st3 := st3a.trans st3b
  let t := bML3b.res.toState u5
  have rt : RegsPreserved [.x5, .x6, .x12, .x17, .x29, .x31] u5 t := SymState.regsPreserved rfl u5 _
  have ht_28 : t.getReg .x28 = s.getReg .x28 := (rt .x28 (by decide)).trans hu5_28
  have ht_reg : RegsPreserved laneClob s t := fun r hr => by
    by_cases h28 : r = .x28
    · subst h28; exact ht_28
    · have hr1 : r ∉ ([.x5, .x6, .x12, .x17, .x29, .x31] : List Reg) := fun h => by
        revert hr h28 h; cases r <;> decide
      have hr2 : r ∉ ([.x17, .x28] : List Reg) := fun h => by
        revert hr h28 h; cases r <;> decide
      exact (rt r hr1).trans ((ru5 r hr2).trans (rsu4_ne28 r (by simp [h28, hr])))
  have hm4 : ∀ x, u5.getMem x = u1.getMem x := fun x => (hu5_mem x).trans ((hu4_mem x).trans ((hu3_mem x).trans (hu2_mem x)))
  have hta_mem0 : ∀ x, t.getMem x = memEval u5 bML3b.res.st.mem x := fun _ => rfl
  have hta_mem : ∀ x, t.getMem x =
      if x = W (0x40000 + 32 * j + 8) then qhi
      else if x = W (0x40000 + 32 * j) then qlo
      else if x = W (0xb0000 + 256 * g + 32 * j + 16) then (finishT (wordAt ans 0) (wordAt ans 64) rem).h
      else if x = W (0xb0000 + 256 * g + 32 * j + 8) then (finishT (wordAt ans 0) (wordAt ans 64) rem).m
      else if x = W (0xb0000 + 256 * g + 32 * j) then (finishT (wordAt ans 0) (wordAt ans 64) rem).l
      else s.getMem x := fun x => by
    have ha0 : W (0xb0000 + 256 * g + 32 * j) + 8#64 = W (0xb0000 + 256 * g + 32 * j + 8) := bv_ofNat_add _ _
    have ha16 : W (0xb0000 + 256 * g + 32 * j) + 16#64 = W (0xb0000 + 256 * g + 32 * j + 16) := bv_ofNat_add _ _
    have hq8 : W (0x40000 + 32 * j) + 8#64 = W (0x40000 + 32 * j + 8) := bv_ofNat_add _ _
    rw [hta_mem0]
    simp only [bML3b.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hu5_31, hu5_10, hu5_12, hu5_14, hu5_17, hqptr, hqptr8, BitVec.add_zero, ha0, ha16, hq8, hm4, hu1_mem, finishT]; rfl
  have hnd : PNd t (0xb0000 + 256 * g + 32 * j) (mergeNodeOf ans) := by
    have hL : (finishT (wordAt ans 0) (wordAt ans 64) rem).l = (limbs (mergeNodeOf ans)).l := congrArg Trio.l hmath.1
    have hM : (finishT (wordAt ans 0) (wordAt ans 64) rem).m = (limbs (mergeNodeOf ans)).m := congrArg Trio.m hmath.1
    have hH : (finishT (wordAt ans 0) (wordAt ans 64) rem).h = (limbs (mergeNodeOf ans)).h := congrArg Trio.h hmath.1
    have hne : ∀ a b : Nat, a < 2 ^ 64 → b < 2 ^ 64 → a ≠ b → W a ≠ W b := fun a b ha hb hne e => hne ((pinj ha hb).mp e)
    refine ⟨?_, ?_, ?_⟩
    · rw [hta_mem, if_neg (hne _ _ (by omega) (by omega) (by omega)), if_neg (hne _ _ (by omega) (by omega) (by omega)),
        if_neg (hne _ _ (by omega) (by omega) (by omega)), if_neg (hne _ _ (by omega) (by omega) (by omega)),
        if_pos rfl, hL]; rfl
    · rw [hta_mem, if_neg (hne _ _ (by omega) (by omega) (by omega)), if_neg (hne _ _ (by omega) (by omega) (by omega)),
        if_neg (hne _ _ (by omega) (by omega) (by omega)), if_pos rfl, hM]; rfl
    · rw [hta_mem, if_neg (hne _ _ (by omega) (by omega) (by omega)), if_neg (hne _ _ (by omega) (by omega) (by omega)),
        if_pos rfl, hH]; rfl
  have hrq : readPair t (W (0x40000 + 32 * j)) = rq56 ans := by
    have hne : W (0x40000 + 32 * j) ≠ W (0x40000 + 32 * j + 8) := fun e => by
      have := (pinj (by omega) (by omega)).mp e; omega
    rw [← hmath.2]; unfold readPair
    rw [bv_ofNat_add, hta_mem, hta_mem, if_neg hne, if_pos rfl, if_pos rfl]
  have hmem_out : MemEqOutside [(0xb0000 + 256 * g + 32 * j, 0xb0000 + 256 * g + 32 * j + 24),
      (0x40000 + 32 * j, 0x40000 + 32 * j + 16)] s t := by
    intro x hx
    have h1' := hx (0xb0000 + 256 * g + 32 * j, 0xb0000 + 256 * g + 32 * j + 24) (by simp)
    have h2' := hx (0x40000 + 32 * j, 0x40000 + 32 * j + 16) (by simp)
    have hne : ∀ a : Nat, a < 2 ^ 64 → x.toNat ≠ a → x ≠ W a := fun a ha hne e =>
      hne (by rw [e, bv_ofNat_toNat_of_lt ha])
    rw [hta_mem,
      if_neg (hne _ (by omega) (by omega)), if_neg (hne _ (by omega) (by omega)),
      if_neg (hne _ (by omega) (by omega)), if_neg (hne _ (by omega) (by omega)),
      if_neg (hne _ (by omega) (by omega))]
  refine ⟨t, 15 + k1 + 7 + k2 + 18, 15 + c1 + 7 + c2 + 18, by omega, by omega,
    (((st1.trans stD1).trans st2).trans stD2).trans st3, ?_, fun hlt => ?_, ?_, hnd, hrq, ht_reg, hmem_out⟩
  · pev [t, bML3b.res, hu5_31, bv_ofNat_add]
    rw [pand8 (by omega)]
    have hmod : (0xb0000 + 256 * g + 32 * j + 32) % 256 = (32 * (j + 1)) % 256 := by omega
    rw [hmod]
    interval_cases j <;> rfl
  · pev [t, bML3b.res, hu5_29, hu5_30]
    exact bgsWord1_step hp h1 h2 hU hg (by omega)
  · pev [t, bML3b.res, hu5_31, bv_ofNat_add]; apply congrArg W; omega
theorem maskedLanes_run (hc : Pa im) {s : MachineState} {gd : Item} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 551) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g)
    (h28 : s.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0)
    (h29 : s.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) :
    let lf := g % 2 ^ roundL r
    PRun im s (seqM (fun j => hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2)) 5 3)
      (5 + 5 * 1381) 5 fun t hs =>
        hs.length = 5 ∧ t.pc = pcP 485 ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j, 3 ≤ j → j < 8 →
          PNd t (0xb0000 + 256 * g + 32 * j) (mergeNodeOf (hs.getD (j - 3) 0)) ∧
          readPair t (W (0x40000 + 32 * j)) = rq56 (hs.getD (j - 3) 0)) ∧
        PFr laneClob [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)] s t := by
  intro lf
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega)
  have hhp := htPos_lt gd.pos
  have hmod512 : g % 512 < 512 := Nat.mod_lt _ (by decide)
  let mgR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)]
  have stP1 := pblk bMPrep1 hc (by decide) hpc trivial
  let u0a := bMPrep1.res.toState s
  have f0a : PFr [.x5] [] s u0a := pfrR rfl rfl _
  have stP2 := pblk bMPrep2 hc (by decide) (s := u0a) rfl trivial
  let u0 := bMPrep2.res.toState u0a
  have stP := stP1.trans stP2
  have f0b : PFr [.x29, .x31] [] u0a u0 := pfrR rfl rfl _
  have f0 : PFr laneClob mgR s u0 :=
    (f0a.weaken (by decide) (by simp [PSub])).trans (f0b.weaken (by decide) (by simp [PSub]))
  have u0a_5 : u0a.getReg .x5 = (W ((if r = 1 then 32 else 64) * 2 ^ 48) <<< 1) + W ((if r = 1 then 32 else 64) * 2 ^ 48) := by
    pev [u0a, bMPrep1.res, h30]
  have u0a_29 : u0a.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)) := (f0a.1 .x29 (by decide)).trans h29
  have u0a_31 : u0a.getReg .x31 = W (0xb0000 + 256 * g) := (f0a.1 .x31 (by decide)).trans h31
  have u0_29 : u0.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 3)) := by
    pev [u0, bMPrep2.res, u0a_29, u0a_5]; exact bgsWord1_plus3 hhp h1 h2 hU hg
  have u0_31 : u0.getReg .x31 = W (0xb0000 + 256 * g + 32 * 3) := by
    pev [u0, bMPrep2.res, u0a_31, bv_ofNat_add]
  let Inv (j : Nat) (hs : List (BitVec 256)) (u : MachineState) : Prop :=
    u.pc = (if j < 8 then pcP 556 else pcP 485) ∧
    (j < 8 → u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g j))) ∧
    u.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) ∧
    (∀ k, 3 ≤ k → k < j →
      PNd u (0xb0000 + 256 * g + 32 * k) (mergeNodeOf (hs.getD (k - 3) 0)) ∧
      readPair u (W (0x40000 + 32 * k)) = rq56 (hs.getD (k - 3) 0)) ∧
    PFr laneClob mgR s u
  have hlp := PRun.seqFrom (im := im) (s := u0)
    (f := fun j => hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2))
    (n := 5) (i0 := 3) (K := 1381) (B := 1) Inv (fun j hs u hj3 hj hlen hI => by
      obtain ⟨up, u29, u31, und, fu⟩ := hI
      rw [if_pos hj] at up
      have stC := pblk bMLCall hc (by decide) up trivial
      let v := bMLCall.res.toState u
      change Steps im u 1 1 v at stC
      have fv0 : PFr [.x1] [] u v := pfrR rfl rfl _
      have fv : PFr laneClob mgR u v := fv0.weaken (by decide) (by simp [PSub])
      have fsv := fu.trans fv
      have vtp1 : PNd v (src + 64 * (g % 512)) tp.1 :=
        ht1.frame fsv.2 (by omega) (by intro q hq; simp only [mgR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      have vtp2 : PNd v (src + 64 * (g % 512) + 32) tp.2 :=
        ht2.frame fsv.2 (by omega) (by intro q hq; simp only [mgR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      have hlc := lcall_run hc (s := v) (R := pcP 557) rfl (by pev [v, bMLCall.res]; decide) hsrc
        ((fsv.1 .x8 (by decide)).trans h8) ((fsv.1 .x20 (by decide)).trans h20) hgB vtp1 vtp2
        ((fsv.1 .x28 (by decide)).trans h28) ((fv0.1 .x29 (by decide)).trans (u29 hj))
      exact (PRun.steps stC le_rfl (PRun.andThenLe (cmax := 1348) hlc fun w ans ⟨wp, wout, fw⟩ => by
        have fw' : PFr laneClob mgR v w := fw.weaken (by decide) (by
          intro q hq; simp at hq; subst hq; exact ⟨(0x1000, 0x1060), by simp [mgR], le_rfl, le_rfl⟩)
        have hbw29 : w.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g j)) :=
          (fw.1 .x29 (by decide)).trans ((fv0.1 .x29 (by decide)).trans (u29 hj))
        have hbw30 : w.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) :=
          (fw.1 .x30 (by decide)).trans ((fsv.1 .x30 (by decide)).trans h30)
        have hbw31 : w.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) :=
          (fw.1 .x31 (by decide)).trans ((fv0.1 .x31 (by decide)).trans u31)
        obtain ⟨t, kb, cb, hkb, hcb, stb, tp', t29, t31, tnd, trq, ft⟩ :=
          mlane_body hc hhp h1 h2 hU hg hj3 hj wp wout hbw29 hbw30 hbw31
        have ft' : PFr laneClob mgR w t := ft.weaken (fun _ h => h) (by
          intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], by omega, by omega⟩
          · exact ⟨(0x40000, 0x40100), by simp [mgR], by omega, by omega⟩)
        refine ⟨t, kb, cb, by omega, hcb, stb, tp', t29, t31, fun k hk3 hk => ?_, (fsv.trans fw').trans ft'⟩
        rw [getD_push, hlen]
        by_cases hkj : k < j
        · rw [if_pos (by omega)]
          have ⟨pnd, prq⟩ := und k hk3 hkj
          refine ⟨((pnd.frame fv0.2 (by omega) (by simp)).frame fw.2 (by omega) (by simp; omega)).frame
              ft.2 (by omega) (by simp; omega), ?_⟩
          exact ((readPair_frame ft.2 (by omega) (by simp; omega)).trans
            ((readPair_frame fw.2 (by omega) (by simp; omega)).trans
              (readPair_frame fv0.2 (by omega) (by simp)))).trans prq
        · have hke : k = j := by omega
          subst k; rw [if_neg (by omega), if_pos (by omega)]; exact ⟨tnd, trq⟩)).mono (by decide) le_rfl fun _ _ h => h)
    ⟨rfl, fun _ => u0_29, u0_31, fun _ h3 hlt => by omega, f0⟩
  refine (PRun.steps stP le_rfl hlp).mono le_rfl le_rfl ?_
  rintro t hs ⟨hlen, tp', _, t31, tnd, ft⟩
  exact ⟨hlen, tp', t31, tnd, ft⟩
abbrev bodyClob : List Reg := [.x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x30]
abbrev synClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x29, .x30]
theorem body_run (hc : Pa im) {s : MachineState} {R m K : Word} {sh t g bNeg aPtr outPtr : Nat}
    {qb : Pair} {xb xa : Trio} {nd : Node}
    (hg : g < 1024)
    (hb8 : bNeg % 8 = 0) (hbLo : 32 ≤ bNeg) (hbHi : bNeg ≤ 256)
    (ha8 : aPtr % 8 = 0) (haHi : aPtr + 24 ≤ 0x1000000)
    (ho8 : outPtr % 8 = 0) (hoHi : outPtr + 24 ≤ 0x1000000)
    (hshLt : sh < 64) (hsh1 : (W sh).toNat % 64 = sh) (hsh2 : (0#64 - W sh).toNat % 64 = t)
    (hpc : s.pc = pcP 248) (h1 : s.getReg .x1 &&& ~~~1#64 = R)
    (h5 : s.getReg .x5 = 0x40000#64) (h6 : s.getReg .x6 = K) (h7 : s.getReg .x7 = W sh)
    (h10 : s.getReg .x10 = m) (h16 : s.getReg .x16 = W outPtr)
    (h17 : s.getReg .x17 = W (2 ^ 64 - bNeg)) (h29 : s.getReg .x29 = W aPtr)
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * (g + 1)))
    (hqb : readPair s (W (0x40000 + (256 - bNeg))) = qb)
    (hxb0 : s.getMem (W (0xb0000 + 256 * g + (256 - bNeg))) = xb.l)
    (hxb1 : s.getMem (W (0xb0000 + 256 * g + (256 - bNeg) + 8)) = xb.m)
    (hxb2 : s.getMem (W (0xb0000 + 256 * g + (256 - bNeg) + 16)) = xb.h)
    (hxa0 : s.getMem (W aPtr) = xa.l)
    (hxa1 : s.getMem (W (aPtr + 8)) = xa.m)
    (hxa2 : s.getMem (W (aPtr + 16)) = xa.h)
    (hres : reduceT (plus3 (plus3 (plus2 (scaledT m K sh t) qb) xb) xa) = limbs nd) :
    ∃ u, Steps im s 66 75 u ∧ u.pc = R ∧ PNd u outPtr nd ∧
      PFr bodyClob [(outPtr, outPtr + 24)] s u := by
  have h264 : (18446744073709551616 : Nat) = 2 ^ 64 :=
    (by simp only [Nat.reducePow] : 2 ^ 64 = 18446744073709551616).symm
  have hqPtr : (0x40000#64 + W (18446744073709551616 - bNeg)) + 256#64 = W (0x40000 + (256 - bNeg)) := by
    rw [h264]
    change W 0x40000 + W (2 ^ 64 - bNeg) + W 256 = _
    rw [psub_imm (by omega) (by decide), bv_ofNat_add]; apply congrArg W; omega
  have hqPtr8 : (0x40000#64 + W (18446744073709551616 - bNeg)) + 264#64 = W (0x40000 + (256 - bNeg) + 8) := by
    rw [h264]
    change W 0x40000 + W (2 ^ 64 - bNeg) + W 264 = _
    rw [psub_imm (by omega) (by decide), bv_ofNat_add]; apply congrArg W; omega
  have stLo := pblk bBodyA hc (by decide) hpc (by
    pev [bBodyA.res, h5, h17, hqPtr]
    exact pav (by omega) (by omega))
  let lo := bBodyA.res.toState s
  have stHi := pblk bBodyATail hc (by decide) (s := lo) rfl (by
    pev [lo, bBodyATail.res, bBodyA.res, h5, h17, hqPtr8]
    exact pav (by omega) (by omega))
  let u1a := bBodyATail.res.toState lo
  have stA1 := pblk bAdd8 hc (by decide) (s := u1a) rfl trivial
  let u1 := bAdd8.res.toState u1a
  have stA := (stLo.trans stHi).trans stA1
  have f1 : PFr bodyClob [] s u1 := ((pfrR rfl rfl _).trans (pfrR rfl rfl _)).trans (pfrR rfl rfl _)
  have m1 : ∀ x, u1.getMem x = s.getMem x := fun _ => rfl
  have u1_pc : u1.pc = pcP 260 := by pev [u1, u1a, lo, bAdd8.res, bBodyATail.res, bBodyA.res]; decide
  have hsh1' : sh % 18446744073709551616 % 64 = sh := by omega
  have ha1 : (u1.getReg .x13, u1.getReg .x14, u1.getReg .x15) =
      let p := plus2 (scaledT m K sh t) qb; (p.l, p.m, p.h) := by
    have qb0 : s.getMem (W (0x40000 + (256 - bNeg))) = qb.1 := congrArg Prod.fst hqb
    have qb1 : s.getMem (W (0x40000 + (256 - bNeg) + 8)) = qb.2 := by
      have h := congrArg Prod.snd hqb
      simp only [readPair, bv_ofNat_add] at h
      exact h
    pev [u1, u1a, lo, bAdd8.res, bBodyATail.res, bBodyA.res, h5, h6, h7, h10, h17, hqPtr, hqPtr8, qb0, hsh1, hsh1', hsh2]
    have loadHi : lo.getMem (W (0x40000 + (256 - bNeg) + 8)) = qb.2 := qb1
    erw [loadHi]; rfl
  have u1_17 : u1.getReg .x17 = W (2 ^ 64 - bNeg) := (f1.1 .x17 (by decide)).trans h17
  have u1_31 : u1.getReg .x31 = W (0xb0000 + 256 * (g + 1)) := (f1.1 .x31 (by decide)).trans h31
  have hxbPtr : W (0xb0000 + 256 * (g + 1)) + W (18446744073709551616 - bNeg) = W (0xb0000 + 256 * g + (256 - bNeg)) := by
    rw [h264, psub_imm (by omega) (by omega)]; apply congrArg W; omega
  have stB0 := pblk bBodyB hc (by decide) (s := u1) u1_pc (by
    pev [bBodyB.res, u1_31, u1_17, hxbPtr]
    rw [BitVec.add_zero, bv_ofNat_add, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  let u2a := bBodyB.res.toState u1
  have stB1 := pblk bAdd9 hc (by decide) (s := u2a) rfl trivial
  let u2 := bAdd9.res.toState u2a
  have stB := stB0.trans stB1
  have f2 : PFr bodyClob [] u1 u2 := (pfrR rfl rfl _).trans (pfrR rfl rfl _)
  have m2 : ∀ x, u2.getMem x = s.getMem x := fun x =>
    (SymState.memEq_of_nil rfl u2a _ x).trans ((SymState.memEq_of_nil rfl u1 _ x).trans (m1 x))
  have u2_pc : u2.pc = pcP 265 := by pev [u2, u2a, bAdd9.res, bBodyB.res]; decide
  have ha2 : (u2.getReg .x13, u2.getReg .x14, u2.getReg .x15) =
      let p := plus3 (plus2 (scaledT m K sh t) qb) xb; (p.l, p.m, p.h) := by
    have r13 : u1.getReg .x13 = (plus2 (scaledT m K sh t) qb).l := congrArg Prod.fst ha1
    have r14 : u1.getReg .x14 = (plus2 (scaledT m K sh t) qb).m := congrArg (fun x => x.2.1) ha1
    have r15 : u1.getReg .x15 = (plus2 (scaledT m K sh t) qb).h := congrArg (fun x => x.2.2) ha1
    generalize plus2 (scaledT m K sh t) qb = pa at r13 r14 r15 ⊢
    pev [u2, u2a, bAdd9.res, bBodyB.res, m1, u1_31, u1_17, hxbPtr]
    simp only [bv_ofNat_add, r13, r14, r15, hxb0, hxb1, hxb2]
    rfl
  have u2_29 : u2.getReg .x29 = W aPtr := (f2.1 .x29 (by decide)).trans ((f1.1 .x29 (by decide)).trans h29)
  have stC0 := pblk bBodyC hc (by decide) (s := u2) u2_pc (by
    pev [bBodyC.res, u2_29, BitVec.add_zero, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  let u3a := bBodyC.res.toState u2
  have stC1 := pblk bAdd9 hc (by decide) (s := u3a) rfl trivial
  let u3b := bAdd9.res.toState u3a
  have u3b_pc : u3b.pc = pcP 269 := by pev [u3b, u3a, bAdd9.res, bBodyC.res]; decide
  have stC2 := pblk bBodyCJ hc (by decide) (s := u3b) u3b_pc trivial
  let u3 := bBodyCJ.res.toState u3b
  have f3 : PFr bodyClob [] u2 u3 := ((pfrR rfl rfl _).trans (pfrR rfl rfl _)).trans (pfrR rfl rfl _)
  have stC := (stC0.trans stC1).trans stC2
  have ha3 : (u3.getReg .x13, u3.getReg .x14, u3.getReg .x15) =
      let p := plus3 (plus3 (plus2 (scaledT m K sh t) qb) xb) xa; (p.l, p.m, p.h) := by
    have r13 : u2.getReg .x13 = (plus3 (plus2 (scaledT m K sh t) qb) xb).l := congrArg Prod.fst ha2
    have r14 : u2.getReg .x14 = (plus3 (plus2 (scaledT m K sh t) qb) xb).m := congrArg (fun x => x.2.1) ha2
    have r15 : u2.getReg .x15 = (plus3 (plus2 (scaledT m K sh t) qb) xb).h := congrArg (fun x => x.2.2) ha2
    generalize plus3 (plus2 (scaledT m K sh t) qb) xb = pa at r13 r14 r15 ⊢
    pev [u3, u3b, u3a, bBodyCJ.res, bAdd9.res, bBodyC.res, m2, u2_29, BitVec.add_zero, bv_ofNat_add, r13, r14, r15, hxa0, hxa1, hxa2]
    rfl
  have u3_16 : u3.getReg .x16 = W outPtr :=
    (f3.1 .x16 (by decide)).trans ((f2.1 .x16 (by decide)).trans ((f1.1 .x16 (by decide)).trans h16))
  have u3_1 : u3.getReg .x1 &&& ~~~1#64 = R := by
    rw [(f3.1 .x1 (by decide)).trans ((f2.1 .x1 (by decide)).trans (f1.1 .x1 (by decide)))]; exact h1
  have stD := pblk bBodyD hc (by decide) (s := u3) rfl (by
    pev [bBodyD.res, u3_16, BitVec.add_zero, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  let u := bBodyD.res.toState u3
  have hmD : ∀ x, u.getMem x = memEval u3 bBodyD.res.st.mem x := fun _ => rfl
  have r13 : u3.getReg .x13 = (plus3 (plus3 (plus2 (scaledT m K sh t) qb) xb) xa).l := congrArg Prod.fst ha3
  have r14 : u3.getReg .x14 = (plus3 (plus3 (plus2 (scaledT m K sh t) qb) xb) xa).m := congrArg (fun x => x.2.1) ha3
  have r15 : u3.getReg .x15 = (plus3 (plus3 (plus2 (scaledT m K sh t) qb) xb) xa).h := congrArg (fun x => x.2.2) ha3
  generalize plus3 (plus3 (plus2 (scaledT m K sh t) qb) xb) xa = pt at hres r13 r14 r15
  obtain ⟨hnd, md⟩ := store3 (t := u) (a := outPtr) (nd := nd) hmD (by omega)
    (by pev [u3_16, BitVec.add_zero])
    (by pev [u3_16, bv_ofNat_add])
    (by pev [u3_16, bv_ofNat_add])
    (by pev [r13]; exact congrArg Trio.l hres)
    (by pev [r14, r15]; exact congrArg Trio.m hres)
    (by pev [r14, r15]; exact congrArg Trio.h hres)
  have upc : u.pc = R := by change u3.getReg .x1 &&& ~~~1#64 = R; exact u3_1
  exact ⟨u, ((stA.trans stB).trans stC).trans stD, upc, hnd,
    (((f1.trans f2).trans f3).weaken (fun _ h => h) (by simp [PSub])).trans
      ⟨SymState.regsPreserved rfl u3 _, md⟩⟩
theorem syn0_run (hc : Pa im) {s : MachineState} {g : Nat} {h3 h4 : BitVec 256}
    (hg : g < 1024) (hpc : s.pc = pcP 485) (h31 : s.getReg .x31 = W (0xb0000 + 256 * (g + 1)))
    (hx3 : PNd s (0xb0000 + 256 * g + 32 * 3) (mergeNodeOf h3))
    (hx4 : PNd s (0xb0000 + 256 * g + 32 * 4) (mergeNodeOf h4))
    (hq3 : readPair s (W (0x40000 + 32 * 3)) = rq56 h3)
    (hq4 : readPair s (W (0x40000 + 32 * 4)) = rq56 h4) :
    ∃ t, Steps im s 75 84 t ∧ t.pc = pcP 428 ∧ t.getReg .x5 = 0x40000#64 ∧
      PNd t (0xb0000 + 256 * g) (smSyn (smA 0) h3 h4) ∧
      PFr synClob [(0xb0000 + 256 * g, 0xb0000 + 256 * g + 24)] s t := by
  have stJ := pblk bSynJ hc (by decide) hpc trivial
  let sJ := bSynJ.res.toState s
  have st0 := stJ.trans (pblk bSyn0 hc (by decide) (s := sJ) rfl (by pev [bSyn0.res]))
  let u0 := bSyn0.res.toState sJ
  have f0 : PFr synClob [] s u0 := (pfrR (s := s) rfl rfl _).trans (pfrR (s := sJ) rfl rfl _)
  have m0 : ∀ x, u0.getMem x = s.getMem x := fun x =>
    (SymState.memEq_of_nil rfl sJ _ x).trans (SymState.memEq_of_nil rfl s _ x)
  have e3 := (red56_spec h3).1
  have e4 := (red56_spec h4).1
  have q3l : s.getMem 0x40060#64 = (rq56 h3).1 := congrArg Prod.fst hq3
  obtain ⟨t, stB, tp, nd, fB⟩ := body_run hc (R := pcP 428) (m := (rq56 h3).1) (K := 135#64)
    (sh := 57) (t := 7) (g := g) (bNeg := 128) (aPtr := 0xb0000 + 256 * g + 32 * 3)
    (outPtr := 0xb0000 + 256 * g) (qb := rq56 h4) (xb := rx56 h4) (xa := rx56 h3)
    (nd := smSyn (smA 0) h3 h4)
    hg (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide)
    rfl (by pev [u0, sJ, bSynJ.res, bSyn0.res]; decide)
    (by pev [u0, sJ, bSynJ.res, bSyn0.res]) (by pev [u0, sJ, bSynJ.res, bSyn0.res]) (by pev [u0, sJ, bSynJ.res, bSyn0.res])
    (by pev [u0, sJ, bSynJ.res, bSyn0.res]; exact (SymState.memEq_of_nil rfl s _ _).trans q3l)
    (by pev [u0, sJ, bSynJ.res, bSyn0.res, h31]; rw [synNeg hg _ (by omega) (by omega)]; apply congrArg W; omega)
    (by pev [u0, sJ, bSynJ.res, bSyn0.res])
    (by pev [u0, sJ, bSynJ.res, bSyn0.res, h31]; rw [synNeg hg _ (by omega) (by omega)]; apply congrArg W; omega)
    ((f0.1 .x31 (by decide)).trans h31)
    (by rw [readPair_frame f0.2 (by decide) (by simp)]; exact hq4)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 128) = 0xb0000 + 256 * g + 32 * 4 by omega, hx4.1, e4]; rfl)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 128) + 8 = 0xb0000 + 256 * g + 32 * 4 + 8 by omega, hx4.2.1, e4]; rfl)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 128) + 16 = 0xb0000 + 256 * g + 32 * 4 + 16 by omega, hx4.2.2, e4]; rfl)
    (by rw [m0, hx3.1, e3]; rfl)
    (by rw [m0, hx3.2.1, e3]; rfl)
    (by rw [m0, hx3.2.2, e3]; rfl)
    (synT_eq 0 h3 h4)
  exact ⟨t, st0.trans stB, tp, (fB.1 .x5 (by decide)).trans (by pev [u0, sJ, bSynJ.res, bSyn0.res]), nd,
    (f0.weaken (fun _ h => h) (by simp [PSub])).trans (fB.weaken (by decide) (fun _ h => ⟨_, h, le_rfl, le_rfl⟩))⟩
theorem syn1_run (hc : Pa im) {s : MachineState} {g : Nat} {h3 h5 : BitVec 256}
    (hg : g < 1024) (hpc : s.pc = pcP 428) (hr5 : s.getReg .x5 = 0x40000#64)
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * (g + 1)))
    (hx3 : PNd s (0xb0000 + 256 * g + 32 * 3) (mergeNodeOf h3))
    (hx5 : PNd s (0xb0000 + 256 * g + 32 * 5) (mergeNodeOf h5))
    (hq3 : readPair s (W (0x40000 + 32 * 3)) = rq56 h3)
    (hq5 : readPair s (W (0x40000 + 32 * 5)) = rq56 h5) :
    ∃ t, Steps im s 75 84 t ∧ t.pc = pcP 437 ∧ t.getReg .x5 = 0x40000#64 ∧
      PNd t (0xb0000 + 256 * g + 32) (smSyn (smA 1) h3 h5) ∧
      PFr synClob [(0xb0000 + 256 * g + 32, 0xb0000 + 256 * g + 56)] s t := by
  have st0a := pblk bSyn1a hc (by decide) hpc trivial
  let u0a := bSyn1a.res.toState s
  have st0b := pblk bSyn1b hc (by decide) (s := u0a) rfl (by pev [bSyn1b.res, u0a, bSyn1a.res, hr5]; decide)
  let u0 := bSyn1b.res.toState u0a
  have st0 : Steps im s 9 9 u0 := st0a.trans st0b
  have f0 : PFr synClob [] s u0 := (pfrR (s := s) rfl rfl _).trans (pfrR (s := u0a) rfl rfl _)
  have m0 : ∀ x, u0.getMem x = s.getMem x := fun x =>
    (SymState.memEq_of_nil rfl u0a _ x).trans (SymState.memEq_of_nil rfl s _ x)
  have e3 := (red56_spec h3).1
  have e5 := (red56_spec h5).1
  have q3h : s.getMem 0x40068#64 = (rq56 h3).2 := congrArg Prod.snd hq3
  have u0_5 : u0.getReg .x5 = 0x40000#64 := (SymState.regsPreserved (clob := [.x1, .x6, .x7, .x10, .x16, .x17, .x29]) rfl u0a _ .x5 (by decide)).trans ((SymState.regsPreserved (clob := [.x1, .x6, .x7, .x10, .x16, .x17, .x29]) rfl s _ .x5 (by decide)).trans hr5)
  obtain ⟨t, stB, tp, nd, fB⟩ := body_run hc (R := pcP 437) (m := (rq56 h3).2) (K := 18225#64)
    (sh := 50) (t := 14) (g := g) (bNeg := 96) (aPtr := 0xb0000 + 256 * g + 32 * 3)
    (outPtr := 0xb0000 + 256 * g + 32) (qb := rq56 h5) (xb := rx56 h5) (xa := rx56 h3)
    (nd := smSyn (smA 1) h3 h5)
    hg (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide)
    rfl (by pev [u0, bSyn1a.res, bSyn1b.res, u0a]; decide)
    u0_5 (by pev [u0, bSyn1a.res, bSyn1b.res, u0a]) (by pev [u0, bSyn1a.res, bSyn1b.res, u0a])
    (by pev [u0, bSyn1a.res, bSyn1b.res, u0a, hr5]; exact (SymState.memEq_of_nil rfl s _ _).trans q3h)
    (by pev [u0, bSyn1a.res, bSyn1b.res, u0a, h31]; rw [synNeg hg _ (by omega) (by omega)]; apply congrArg W; omega)
    (by pev [u0, bSyn1a.res, bSyn1b.res, u0a])
    (by pev [u0, bSyn1a.res, bSyn1b.res, u0a, h31]; rw [synNeg hg _ (by omega) (by omega)]; apply congrArg W; omega)
    ((f0.1 .x31 (by decide)).trans h31)
    (by rw [readPair_frame f0.2 (by decide) (by simp)]; exact hq5)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 96) = 0xb0000 + 256 * g + 32 * 5 by omega, hx5.1, e5]; rfl)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 96) + 8 = 0xb0000 + 256 * g + 32 * 5 + 8 by omega, hx5.2.1, e5]; rfl)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 96) + 16 = 0xb0000 + 256 * g + 32 * 5 + 16 by omega, hx5.2.2, e5]; rfl)
    (by rw [m0, hx3.1, e3]; rfl)
    (by rw [m0, hx3.2.1, e3]; rfl)
    (by rw [m0, hx3.2.2, e3]; rfl)
    (synT_eq 1 h3 h5)
  exact ⟨t, st0.trans stB, tp, (fB.1 .x5 (by decide)).trans u0_5, nd,
    (f0.weaken (fun _ h => h) (by simp [PSub])).trans (fB.weaken (by decide) (fun _ h => ⟨_, h, le_rfl, le_rfl⟩))⟩
theorem syn2_run (hc : Pa im) {s : MachineState} {g : Nat} {h6 h7 : BitVec 256}
    (hg : g < 1024) (hpc : s.pc = pcP 437) (hr5 : s.getReg .x5 = 0x40000#64)
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * (g + 1)))
    (hx6 : PNd s (0xb0000 + 256 * g + 32 * 6) (mergeNodeOf h6))
    (hx7 : PNd s (0xb0000 + 256 * g + 32 * 7) (mergeNodeOf h7))
    (hq6 : readPair s (W (0x40000 + 32 * 6)) = rq56 h6)
    (hq7 : readPair s (W (0x40000 + 32 * 7)) = rq56 h7) :
    ∃ t, Steps im s 74 83 t ∧ t.pc = pcP 445 ∧
      PNd t (0xb0000 + 256 * g + 64) (smSyn (smA 2) h6 h7) ∧
      PFr synClob [(0xb0000 + 256 * g + 64, 0xb0000 + 256 * g + 88)] s t := by
  have st0a := pblk bSyn2a hc (by decide) hpc (by pev [bSyn2a.res, hr5]; decide)
  let u0a := bSyn2a.res.toState s
  have st0 := st0a.trans (pblk bSyn2b hc (by decide) (s := u0a) rfl trivial)
  let u0 := bSyn2b.res.toState u0a
  have f0 : PFr synClob [] s u0 := (pfrR (s := s) rfl rfl _).trans (pfrR (s := u0a) rfl rfl _)
  have m0 : ∀ x, u0.getMem x = s.getMem x := fun x =>
    (SymState.memEq_of_nil rfl u0a _ x).trans (SymState.memEq_of_nil rfl s _ x)
  have e6 := (red56_spec h6).1
  have e7 := (red56_spec h7).1
  have q6l : s.getMem 0x400c0#64 = (rq56 h6).1 := congrArg Prod.fst hq6
  have u0_5 : u0.getReg .x5 = 0x40000#64 := (SymState.regsPreserved (clob := [.x1, .x6, .x7, .x10, .x16, .x17, .x29]) rfl u0a _ .x5 (by decide)).trans ((SymState.regsPreserved (clob := [.x1, .x6, .x7, .x10, .x16, .x17, .x29]) rfl s _ .x5 (by decide)).trans hr5)
  obtain ⟨t, stB, tp, nd, fB⟩ := body_run hc (R := pcP 445) (m := (rq56 h6).1) (K := 135#64)
    (sh := 57) (t := 7) (g := g) (bNeg := 32) (aPtr := 0xb0000 + 256 * g + 32 * 6)
    (outPtr := 0xb0000 + 256 * g + 64) (qb := rq56 h7) (xb := rx56 h7) (xa := rx56 h6)
    (nd := smSyn (smA 2) h6 h7)
    hg (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide)
    rfl (by pev [u0, u0a, bSyn2a.res, bSyn2b.res]; decide)
    u0_5 (by pev [u0, u0a, bSyn2a.res, bSyn2b.res]) (by pev [u0, u0a, bSyn2a.res, bSyn2b.res])
    (by pev [u0, u0a, bSyn2a.res, bSyn2b.res, hr5, show (0x40000#64 : Word) + 192#64 = 0x400c0#64 from rfl, q6l])
    (by pev [u0, u0a, bSyn2a.res, bSyn2b.res, h31]; rw [synNeg hg _ (by omega) (by omega)]; apply congrArg W; omega)
    (by pev [u0, u0a, bSyn2a.res, bSyn2b.res])
    (by pev [u0, u0a, bSyn2a.res, bSyn2b.res, h31]; rw [synNeg hg _ (by omega) (by omega)]; apply congrArg W; omega)
    ((f0.1 .x31 (by decide)).trans h31)
    (by rw [readPair_frame f0.2 (by decide) (by simp)]; exact hq7)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 32) = 0xb0000 + 256 * g + 32 * 7 by omega, hx7.1, e7]; rfl)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 32) + 8 = 0xb0000 + 256 * g + 32 * 7 + 8 by omega, hx7.2.1, e7]; rfl)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 32) + 16 = 0xb0000 + 256 * g + 32 * 7 + 16 by omega, hx7.2.2, e7]; rfl)
    (by rw [m0, hx6.1, e6]; rfl)
    (by rw [m0, hx6.2.1, e6]; rfl)
    (by rw [m0, hx6.2.2, e6]; rfl)
    (synT_eq 2 h6 h7)
  exact ⟨t, st0.trans stB, tp, nd,
    (f0.weaken (fun _ h => h) (by simp [PSub])).trans (fB.weaken (by decide) (fun _ h => ⟨_, h, le_rfl, le_rfl⟩))⟩
theorem maskedGroup_run (hc : Pa im) {s : MachineState} {gd : Item} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 551) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g)
    (h28 : s.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0)
    (h29 : s.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) :
    let lf := g % 2 ^ roundL r
    PRun im s (do
        let hs ← seqM (fun j => hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2)) 5 3
        pure ((List.range 8).map (smValue fun j => hs.getD (j - 3) 0)))
      7162 5 fun t ns =>
        t.pc = pcP 379 ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j < 8, PNd t (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧
        PFr (.x30 :: laneClob) [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)] s t := by
  intro lf
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega)
  let mgR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)]
  have hml := maskedLanes_run hc h1 h2 hg hsrc ht1 ht2 hpc h8 h20 h28 h29 h30 h31
  refine (PRun.bind hml (K' := 252) (B' := 0) fun u hs ⟨_, up, u31, und, fu⟩ => by
    have hq_frame : ∀ {a b : MachineState} {lo hi k : Nat},
        MemEqOutside [(lo, hi)] a b → 0x40100 ≤ lo → 3 ≤ k → k < 8 →
        readPair a (W (0x40000 + 32 * k)) = rq56 (hs.getD (k - 3) 0) →
        readPair b (W (0x40000 + 32 * k)) = rq56 (hs.getD (k - 3) 0) :=
      fun hm hlo hk3 hk hq => (readPair_frame hm (by omega) (by simp; omega)).trans hq
    obtain ⟨v1, st0, v1p, v1_5, nd0, f0⟩ := syn0_run hc hgB up u31 (und 3 (by decide) (by decide)).1
      (und 4 (by decide) (by decide)).1 (und 3 (by decide) (by decide)).2 (und 4 (by decide) (by decide)).2
    have v1_31 : v1.getReg .x31 = W (0xb0000 + 256 * (g + 1)) := (f0.1 .x31 (by decide)).trans u31
    obtain ⟨v2, st1, v2p, v2_5, nd1, f1⟩ := syn1_run hc hgB v1p v1_5 v1_31
      ((und 3 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp))
      ((und 5 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp))
      (hq_frame f0.2 (by omega) (by decide) (by decide) (und 3 (by decide) (by decide)).2)
      (hq_frame f0.2 (by omega) (by decide) (by decide) (und 5 (by decide) (by decide)).2)
    have v2_31 : v2.getReg .x31 = W (0xb0000 + 256 * (g + 1)) := (f1.1 .x31 (by decide)).trans v1_31
    obtain ⟨v3, st2, v3p, nd2, f2⟩ := syn2_run hc hgB v2p v2_5 v2_31
      (((und 6 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp))
      (((und 7 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp))
      (hq_frame f1.2 (by omega) (by decide) (by decide) (hq_frame f0.2 (by omega) (by decide) (by decide) (und 6 (by decide) (by decide)).2))
      (hq_frame f1.2 (by omega) (by decide) (by decide) (hq_frame f0.2 (by omega) (by decide) (by decide) (und 7 (by decide) (by decide)).2))
    have stJ := pblk bMJump hc (by decide) v3p trivial
    let t := bMJump.res.toState v3
    have fJ : PFr [] [] v3 t := pfrR rfl rfl _
    have hstep := ((st0.trans st1).trans st2).trans stJ
    change Steps im u (75 + 75 + 74 + 1) (84 + 84 + 83 + 1) t at hstep
    have fall : PFr (.x30 :: laneClob) mgR s t :=
      ((((fu.weaken (by decide) (fun _ h => ⟨_, h, le_rfl, le_rfl⟩)).trans (f0.weaken (by decide) (by intro q hq; simp at hq; subst hq; exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], le_rfl, by omega⟩))).trans
        (f1.weaken (by decide) (by intro q hq; simp at hq; subst hq; exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], by omega, by omega⟩))).trans
        (f2.weaken (by decide) (by intro q hq; simp at hq; subst hq; exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], by omega, by omega⟩))).trans
        (fJ.weaken (by decide) (by simp [PSub]))
    refine (PRun.steps hstep (by decide) (PRun.ret (a := (List.range 8).map (smValue fun j => hs.getD (j - 3) 0))
      ⟨rfl, (fJ.1 .x31 (by decide)).trans ((f2.1 .x31 (by decide)).trans v2_31), fun j hj => ?_, fall⟩)).mono
        (by decide) le_rfl fun _ _ h => h
    have hget : ((List.range 8).map (smValue fun j => hs.getD (j - 3) 0)).getD j 0 =
        smValue (fun k => hs.getD (k - 3) 0) j := by
      simp [List.getD_eq_getElem?_getD, hj]
    rw [hget]
    interval_cases j
    · exact ((nd0.frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact (nd1.frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact nd2.frame fJ.2 (by omega) (by simp)
    · exact ((((und 3 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact ((((und 4 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact ((((und 5 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact ((((und 6 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)
    · exact ((((und 7 (by decide) (by decide)).1.frame f0.2 (by omega) (by simp)).frame f1.2 (by omega) (by simp)).frame f2.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp)).mono
    (by decide) (by decide) fun _ _ h => h
abbrev grpClob : List Reg := .x20 :: .x28 :: .x30 :: laneClob
theorem group_run (hc : Pa im) {s : MachineState} {gd : Item} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 86) (h3 : s.getReg .x3 = W (smGroups gd.pos.U r))
    (h4 : s.getReg .x4 &&& 255#64 = W ((smMasks gd.pos.U).getD r 0))
    (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g)
    (h21 : s.getReg .x21 = W (nOwners gd.pos.U r)) (h22 : s.getReg .x22 = W r)
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) (hpos : s.getMem 0x10e0#64 = W gd.pos.nat) :
    PRun im s (ftsGroupM gd.pos.U gd.pos.nat r g tp) 7210 8 fun t ns =>
      t.pc = (if g + 1 < smGroups gd.pos.U r then pcP 86 else pcP 381) ∧
      t.getReg .x20 = W (g + 1) ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
      (∀ j < 8, PNd t (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧
      PFr grpClob [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)] s t := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hsgB : smGroups gd.pos.U r ≤ 1024 := by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega
  let mgR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)]
  obtain ⟨u, k0, hk0, stH, up, u28, u29, u30, fH⟩ := groupHead_run hc h1 h2 hg hpc h3 h4 h20 h21 h22 hpos
  have fH' : PFr grpClob mgR s u := fH.weaken (by decide) (by simp [PSub])
  have ut1 : PNd u (src + 64 * (g % 512)) tp.1 := ht1.frame fH.2 (by omega) (by simp)
  have ut2 : PNd u (src + 64 * (g % 512) + 32) tp.2 := ht2.frame fH.2 (by omega) (by simp)
  have u8 : u.getReg .x8 = W src := (fH.1 .x8 (by decide)).trans h8
  have u20 : u.getReg .x20 = W g := (fH.1 .x20 (by decide)).trans h20
  have u31 : u.getReg .x31 = W (0xb0000 + 256 * g) := (fH.1 .x31 (by decide)).trans h31
  have finish : ∀ {K B : Nat} {p : OracleComp HashSpec (List Node)}, K ≤ 7162 → B ≤ 8 →
      PRun im u p K B (fun v ns =>
        v.pc = pcP 379 ∧ v.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j < 8, PNd v (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧ PFr (.x30 :: laneClob) mgR u v) →
      PRun im s p 7210 8 fun t ns =>
        t.pc = (if g + 1 < smGroups gd.pos.U r then pcP 86 else pcP 381) ∧
        t.getReg .x20 = W (g + 1) ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j < 8, PNd t (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧ PFr grpClob mgR s t := by
    intro K B p hK hB hrun
    refine (PRun.steps stH le_rfl (PRun.andThenLe (cmax := 3) hrun fun v ns ⟨vp, v31, vnd, fv⟩ => by
      have stN := pblk bGNext hc (by decide) vp trivial
      let t0 := bGNext.res.toState v
      have fN : PFr [.x20] [] v t0 := pfrR rfl rfl _
      have v3 : v.getReg .x3 = W (smGroups gd.pos.U r) := (fv.1 .x3 (by decide)).trans ((fH.1 .x3 (by decide)).trans h3)
      have v20 : v.getReg .x20 = W g := (fv.1 .x20 (by decide)).trans u20
      have ht0_20 : t0.getReg .x20 = W (g + 1) := by pev [t0, bGNext.res, v20, bv_ofNat_add]
      have ht0_pc : t0.pc = if g + 1 < smGroups gd.pos.U r then pcP 86 else pcP 585 := by
        pev [t0, bGNext.res, v3, v20, bv_ofNat_add, pult (show g + 1 < 2 ^ 64 by omega) (show smGroups gd.pos.U r < 2 ^ 64 by omega)]
        by_cases hlt : g + 1 < smGroups gd.pos.U r <;> simp [hlt] <;> rfl
      by_cases hlt : g + 1 < smGroups gd.pos.U r
      · rw [if_pos hlt] at ht0_pc
        refine ⟨t0, 2, 2, by decide, by decide, stN, by rw [if_pos hlt]; exact ht0_pc,
          ht0_20, (fN.1 .x31 (by decide)).trans v31,
          fun j hj => (vnd j hj).frame fN.2 (by omega) (by simp),
          (fH'.trans (fv.weaken (by decide) (fun _ h => ⟨_, h, le_rfl, le_rfl⟩))).trans
            (fN.weaken (by decide) (by simp [PSub]))⟩
      · rw [if_neg hlt] at ht0_pc
        have stJ := pblk bGNextJ hc (by decide) ht0_pc trivial
        let t := bGNextJ.res.toState t0
        have fJ : PFr [] [] t0 t := pfrR rfl rfl _
        refine ⟨t, 3, 3, le_rfl, le_rfl, stN.trans stJ, by rw [if_neg hlt]; rfl,
          (fJ.1 .x20 (by simp)).trans ht0_20, (fJ.1 .x31 (by simp)).trans ((fN.1 .x31 (by decide)).trans v31),
          fun j hj => ((vnd j hj).frame fN.2 (by omega) (by simp)).frame fJ.2 (by omega) (by simp),
          ((fH'.trans (fv.weaken (by decide) (fun _ h => ⟨_, h, le_rfl, le_rfl⟩))).trans
            (fN.weaken (by decide) (by simp [PSub]))).trans (fJ.weaken (by decide) (by simp [PSub]))⟩)).mono (by omega) (by omega) fun _ _ h => h
  unfold ftsGroupM
  by_cases hm : smMaskedAt gd.pos.U r (g % 512) = true
  · rw [if_pos hm] at up ⊢
    exact finish le_rfl (by decide) (maskedGroup_run hc h1 h2 hg hsrc ut1 ut2 up u8 u20 u28 u29 u30 u31)
  · rw [if_neg hm] at up ⊢
    have hraw := rawGroup_run hc h1 h2 hg hsrc ut1 ut2 up u8 u20 u28 u29 u30 u31
    refine finish (by decide) le_rfl (hraw.mono le_rfl le_rfl fun v ns ⟨vp, v31, vnd, fv⟩ =>
      ⟨vp, v31, vnd, fv.weaken (by decide) (by
        intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨(0x1000, 0x1060), by simp [mgR], le_rfl, le_rfl⟩
        · exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], le_rfl, le_rfl⟩)⟩)
theorem rowPass_run (hc : Pa im) {s : MachineState} {gd : Item} {src r : Nat} {tops : List (Node × Node)}
    (h1 : 1 ≤ r) (h2 : r < 14) (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (htlen : tops.length = nOwners gd.pos.U (r + 1)) (htp : TopsAt s src tops)
    (hpc : s.pc = pcP 73) (h7 : s.getReg .x7 = 0x1000#64) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = 0#64)
    (h21 : s.getReg .x21 = W (nOwners gd.pos.U r)) (h22 : s.getReg .x22 = W r)
    (hpos : s.getMem 0x10e0#64 = W gd.pos.nat) (hul : s.getMem 0x1118#64 = W gd.pos.uLog) :
    PRun im s (ftsMergeRowM gd.pos.nat gd.pos.U r tops) (rowK r - 3) (rowB r) fun t mg =>
      t.pc = pc 47 ∧ t.getReg .x20 = 0#64 ∧ mg.length = smGroups gd.pos.U r ∧ RowAt t r mg ∧
      PFr prepClob rowR s t := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hsgB : smGroups gd.pos.U r ≤ if r = 1 then 1024 else 512 := by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega
  have hsgPos : 0 < smGroups gd.pos.U r := by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega
  have hsg1024 : smGroups gd.pos.U r ≤ 1024 := by split_ifs at hsgB <;> omega
  have ht512 : tops.length = 512 := by
    rw [htlen]; unfold nOwners; rw [if_neg (by omega), if_neg (by omega)]
  obtain ⟨u0, k0, hk0, st0, u0p, u0_4, u0_3, u0_31, f0⟩ := rowInit_run hc h1 h2 hpc h7 h21 h22 hul
  have f0' : PFr prepClob rowR s u0 := f0.weaken (by decide) (by simp [PSub])
  let Inv (g : Nat) (mg : List (List Node)) (u : MachineState) : Prop :=
    u.pc = (if g < smGroups gd.pos.U r then pcP 86 else pcP 381) ∧
    u.getReg .x3 = W (smGroups gd.pos.U r) ∧ u.getReg .x4 &&& 255#64 = W ((smMasks gd.pos.U).getD r 0) ∧
    u.getReg .x20 = W g ∧ u.getReg .x31 = W (0xb0000 + 256 * g) ∧
    (∀ k < g, ∀ j < 8, PNd u (0xb0000 + 256 * k + 32 * j) ((mg.getD k []).getD j 0)) ∧
    PFr prepClob rowR s u
  have hlp := PRun.seqFrom (im := im) (s := u0)
    (f := fun g => ftsGroupM gd.pos.U gd.pos.nat r g (tops.getD (g % 512) 0))
    (n := smGroups gd.pos.U r) (i0 := 0) (K := 7210) (B := 8) Inv (fun g mg u _ hg hlen hI => by
      obtain ⟨up, u3, u4, u20, u31, und, fu⟩ := hI
      have hg' : g < smGroups gd.pos.U r := by omega
      rw [if_pos hg'] at up
      have hmod512 : g % 512 < 512 := Nat.mod_lt _ (by decide)
      have ⟨tp1, tp2⟩ := htp (g % 512) (by omega)
      have ut1 : PNd u (src + 64 * (g % 512)) (tops.getD (g % 512) 0).1 :=
        (pnd_iff.mp tp1).frame fu.2 (by omega) (by intro q hq; simp only [rowR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      have ut2 : PNd u (src + 64 * (g % 512) + 32) (tops.getD (g % 512) 0).2 :=
        (pnd_iff.mp tp2).frame fu.2 (by omega) (by intro q hq; simp only [rowR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      have hgr := group_run hc h1 h2 hg' hsrc ut1 ut2 up u3 u4 ((fu.1 .x8 (by decide)).trans h8) u20
        ((fu.1 .x21 (by decide)).trans h21) ((fu.1 .x22 (by decide)).trans h22) u31 ((pmem fu.2 (by decide) (by simp [rowR])).trans hpos)
      refine hgr.mono le_rfl le_rfl fun t ns ⟨tp', t20, t31, tnd, ft⟩ => ?_
      have ft' : PFr prepClob rowR u t := ft.weaken (by decide) (by
        intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨(0x1000, 0x1060), by simp [rowR], le_rfl, le_rfl⟩
        · exact ⟨(0xb0000, 0xf0000), by simp [rowR], by omega, by omega⟩
        · exact ⟨(0x40000, 0x60000), by simp [rowR], le_rfl, by decide⟩)
      refine ⟨tp', (ft.1 .x3 (by decide)).trans u3, by rw [ft.1 .x4 (by decide)]; exact u4, t20, t31, fun k hk j hj => ?_, fu.trans ft'⟩
      rw [getD_push, hlen, Nat.sub_zero]
      by_cases hkg : k < g
      · rw [if_pos hkg]
        exact (und k hkg j hj).frame ft.2 (by omega) (by simp; omega)
      · have hke : k = g := by omega
        subst k; rw [if_neg (by omega), if_pos rfl]; exact tnd j hj)
    ⟨by rw [if_pos hsgPos]; exact u0p, u0_3, u0_4, (f0.1 .x20 (by decide)).trans h20, by simpa using u0_31,
      fun _ h => absurd h (Nat.not_lt_zero _), f0'⟩
  have hcostK : k0 + (smGroups gd.pos.U r * 7210 + 2) ≤ rowK r - 3 := by
    unfold rowK; split_ifs at hsgB ⊢ <;> omega
  have hcostB : smGroups gd.pos.U r * 8 ≤ rowB r := by
    unfold rowB; split_ifs at hsgB ⊢ <;> omega
  unfold ftsMergeRowM
  refine (PRun.steps st0 le_rfl (PRun.andThen (c := 2) hlp fun v mg ⟨hlen, vp, _, _, _, _, vnd, fv⟩ => by
    rw [Nat.zero_add, if_neg (by omega)] at vp
    have stE := pblk bGExit hc (by decide) vp trivial
    let t := bGExit.res.toState v
    have fE : PFr [.x20] [] v t := pfrR rfl rfl _
    have ft : PFr prepClob rowR v t := fE.weaken (by decide) (by simp [PSub])
    refine ⟨t, 2, by decide, stE, rfl, rfl, hlen, fun _ _ k hk j hj => ?_, fv.trans ft⟩
    rw [hlen] at hk
    exact pnd_iff.mpr ((vnd k (by omega) j hj).frame fE.2 (by omega) (by simp)))).mono
      hcostK hcostB fun _ _ h => h
end RowPass
section Entry
theorem prepare_main (hc : Pa im) : RowRun im := by
  intro s seed gd r src dst tops hr1 hr hbuf hpc h5 h7 h20 hargs hro hdig hsd htp
  have hsp : (s.getReg .x2).toNat = 0xfa0000 := by rw [hargs.sp]; rfl
  let outR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000, 0xf0000), (0x40000, 0x60000), stk s 144]
  have hro_keep : ∀ {u}, MemEqOutside outR s u → BookMem u := fun {u} hm =>
    ro_frame hm (fun n hn => by
      simp only [outR, stk, hsp, List.mem_cons, List.not_mem_nil, or_false]
      unfold bookBase at hn
      rintro _ (rfl | rfl | rfl | rfl) <;> omega) hro
  have hdig_keep : ∀ {u}, MemEqOutside outR s u → DigMem u gd := fun {u} hm =>
    dig_frame hm (fun n h1 h2 h3 => by
      simp only [outR, stk, hsp, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (rfl | rfl | rfl | rfl) <;> omega) hdig
  have htp_keep : ∀ {u}, MemEqOutside outR s u →
      r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt u src tops := fun {u} hm =>
    htp.imp id fun ⟨hl, ht⟩ => ⟨hl, tops_frame hm (by unfold buffers at hbuf; omega)
      (by rw [hl]; exact (nOwners_cap gd.pos (r + 1)).1.trans (by unfold nCap; split <;> decide))
      (fun n hn1 hn2 => by
        simp only [outR, stk, hsp, List.mem_cons, List.not_mem_nil, or_false]
        have hsrc : src = 0xa0000 ∨ src = 0xa8000 := hbuf.1
        rintro _ (rfl | rfl | rfl | rfl) <;> omega) ht⟩
  suffices PRun im s (prepareM seed gd r tops) (rowK r) (rowB r) fun u q =>
      u.pc = pc 47 ∧ u.getReg .x20 = 0 ∧ OwEnv u q.1 gd r src dst tops q.2 ∧ MemEqOutside outR s u by
    exact this.conseq le_rfl fun u q c ⟨⟨h1, h2, h3, h4⟩, hc⟩ _ => ⟨h1, h2, h3, h4, hc⟩
  by_cases hr14 : r = 14
  · subst r
    rw [if_pos rfl] at hpc
    have hrun := seeds_run hc (htPos_lt gd.pos) hpc (h5 rfl) hdig.pos hsd
    simp only [prepareM, if_pos rfl, ftsMergeRowM, show smGroups gd.pos.U 14 = 0 from rfl, seqM, pure_bind]
    refine (PRun.bind hrun (K' := 0) (B' := 0) fun t seeds ⟨tp, tsd, ft⟩ => by
      have fall : PFr prepClob outR s t :=
        ft.weaken (by decide) (by
          intro q hq; simp only [seedR, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact ⟨(0x1000, 0x1060), by simp [outR], le_rfl, le_rfl⟩
          · exact ⟨(0x40000, 0x60000), by simp [outR], le_rfl, le_rfl⟩)
      exact PRun.ret ⟨tp, (ft.1 .x20 (by decide)).trans h20,
        ⟨rfl, fun _ h => by omega, hro_keep fall.2, hdig_keep fall.2, fun _ => tsd,
         args_of_prepClob hargs fall.1, Or.inl rfl⟩, fall.2⟩).mono
      (by unfold rowK SG_D; decide) (by unfold rowB D_CALLS; decide) fun _ _ h => h
  · rw [if_neg hr14] at hpc
    have h2 : r < 14 := by omega
    obtain ⟨htlen, htps⟩ := htp.resolve_left hr14
    have hrun := rowPass_run hc hr1 h2 hbuf.1 htlen htps
      hpc h7 hargs.h8 h20 hargs.h21 hargs.h22 hdig.pos hdig.uLog
    simp only [prepareM, if_neg hr14, pure_bind]
    refine (PRun.bind hrun (K' := 0) (B' := 0) fun t mg ⟨tp, t20, hlen, hrow, ft⟩ => by
      have fall : PFr prepClob outR s t :=
        ft.weaken (fun _ h => h) (by
          intro q hq; simp only [rowR, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨(0x1000, 0x1060), by simp [outR], le_rfl, le_rfl⟩
          · exact ⟨(0xb0000, 0xf0000), by simp [outR], le_rfl, le_rfl⟩
          · exact ⟨(0x40000, 0x60000), by simp [outR], le_rfl, le_rfl⟩)
      exact PRun.ret ⟨tp, t20,
        ⟨hlen, hrow, hro_keep fall.2, hdig_keep fall.2, fun h => absurd h hr14,
         args_of_prepClob hargs fall.1, htp_keep fall.2⟩, fall.2⟩).mono
      (by unfold rowK; split_ifs <;> omega) (by omega) fun _ _ h => h
end Entry
end RvsPrep
theorem prepare_run {im : Image} (h : CodeAt im 0x1328 prepareCode) (ha : CodeAt im 0x3830 prepAdd)
    (ho : CodeAt im 0x2460 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hash_merge_m)
    (hn : CodeAt im 0x3924 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hout_node_c1)
    (hBD : CodeAt im 0x4d54 prepBodyD)
    (hLC : CodeAt im 0x3858 prepLCall)
    (hRL : CodeAt im 0x13a8 prepRawLoop) (scale : CodeAt im 0x285c prepScale)
    (scaleEnd : CodeAt im 0x2fcc prepScaleEnd) (hT : CodeAt im 0x2d3c prepTail) (hW : CodeAt im 0x32ec prepW)
    (h3 : CodeAt im 0x3e88 prepH3) (hdm : CodeAt im 0x1994 CODE_divmod_128_64)
    (hIB : CodeAt im 0x41e8 prepInitB) (hRH : CodeAt im 0x2fac prepRowHead)
    (hMT : CodeAt im 0x475c prepML3Tail) (hSPrf : CodeAt im 0x13ec prepSharedPrf)
    (hSB : CodeAt im 0x4470 prepSeedB) (hSP : CodeAt im 0x4654 prepSeedPad)
    (hHC : CodeAt im 0x4cf0 prepHoleCarry) (hHS : CodeAt im 0x4e6c prepHoleS2)
    (hHP : CodeAt im 0x2b94 prepHolePath) (hHCa : CodeAt im 0x412c prepHoleCache)
    (hRet : CodeAt im 0x143c prepRet) (hEx : CodeAt im 0x42f8 prepExit)
    (hEM0 : CodeAt im 0x4bac prepEmitMask0) (hM1 : CodeAt im 0x40cc prepMask1)
    (hM2 : CodeAt im 0x31a4 prepMask2) (hM3 : CodeAt im 0x2888 prepMask3) : RowRun im :=
  RvsPrep.prepare_main ⟨⟨h,ha,scale,scaleEnd,hIB,hRH,hMT,hSPrf,hSB,hSP,hHC,hHS,hHP,hHCa,hRet,hEx⟩, ho, hn, hBD, hLC, hRL, hT, hW, h3, hdm, hEM0, hM1, hM2, hM3⟩
end ShrincsGolfCandidate.S2769.Machine.Mid.Sign
