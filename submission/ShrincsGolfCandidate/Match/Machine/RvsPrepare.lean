-- Modified 2026-12-22 (Yukon, P6d: prepareCode trimmed 183 -> 149 words (`0x5328..0x557c`, word 148 jumps to `prepH1` at `0x4644`); `bMLCall`+`bMLRed` split across H1..H8 (`0x4644, 0x1cd0, 0x20e4, 0x1428, 0x4138, 0x4190, 0x4788, 0x3c2c`); ours).
-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours): `prepareCode` trimmed 272 -> 183 words (`0x5328..0x5604`, word 182 jumps to `prepMLQuot` at `0x1c04`); `prepMLQuot` (16w @ `0x1c04`), `prepSyn0` (9w @ `0x4c90`), `prepSyn1` (8w @ `0x4c38`), `prepSyn2p1` (7w @ `0x386c`), `prepSyn2p2` (2w @ `0x3134`), and `prepBody` (22w @ `0x3068`) relocated into freed holes.
-- Modified 2026-12-22 (Yukon, P6a / S-MERKLE-HASH + S-ROUTE-WALK-CHILD + S-C18-WALK-POST + S-MOD91: shared Merkle hash, child-pair calc, C18/Select batchBuild hoist, caller prep, and mod91; prepareCode tail relocated into freed holes; ours): `prepareCode` trimmed 364 -> 272 words (`0x5328..0x5768`); `prepAdd192` (10w @ `0x423c`), `prepBodyD` (14w @ `0x2e2c`), `prepLCall` (12w @ `0x2fcc`), and `prepRawLoop` (14w @ `0x5164`) relocated into holes; `bMLCall`, `bBodyA/B/C`, `bBodyCJ`, `bRLCall` retargeted.
-- Modified 2026-12-21 (Yukon, P5f / S-ROW-STAGE harvest: Row.body 110w holes filled with remaining ownerCode and prepareCode tail; ours): `prepareCode` trimmed 423 -> 364 words (`0x5328..0x58d8`); `prepBodyD` (14w @ `0x4b14`), `prepLCall` (12w @ `0x4b4c`), and `prepRawLoop` (14w @ `0x5164`) relocated into `Row.body` holes; `bGrpC[22]`, `bMLCall`, `bMJump`, `bBodyCJ`, `ownerHoleB2[8]`, `bouterT`, `binnerT` retargeted.
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer and 16w twins unpack; ownerCode tail relocated into freed holes; ours): `twinsMoved[0..15]` (`prepareCode[308..323]`, 0x57f8..0x5838) calls shared `twinsUnpack` at 0x36a4 and jumps to 0x5838; freed 14w at 0x5800..0x5838 hold `ownerHoleP`.
-- Modified 2026-12-21 (Yukon, P4b / S-FOLD-BANK + S-PREP-C1-ADD: shared Compact.bank walk loops and RvsPrepare bRLBody calling CODE_hout_node_c1; ownerCode tail relocated into freed holes; ours): `bRLBody` calls `CODE_hout_node_c1` at 0x3924; 3x 192-bit carry-add in `body1` shares `add192` via `jal x30`; `lcall` slid to 383..394 and `bodyD` to 395..408; freed slots 282..291 (0x5790) and 409..420 (0x598c) hold relocated `ownerCode` slices `ownerHoleB2` and `ownerHoleB1`.
-- Modified 2026-12-21 (Yukon, P2 / OD: prepareCode[403] calls guard's `CODE_hash_merge_m` at 0x2460; idea: RKursatV, submission 9801fd29): `bLHop` -> `0xaedfc06f`, `Pa` / `prepare_run` take `CodeAt im 0x2460 CODE_hash_merge_m`.
-- Modified 2026-12-21 (Yukon, P2a / S4a: shared sparse-tree layer driver front and scatter; twins tail, walk block and twins[0..19] moved to 0x3888; idea: RKursatV, submission 89350212): relocated twins jumps at 0x584c and 0x5864 re-encoded to 0x38e0.
-- Modified 2026-12-21 (Yukon, Z1: move twins word 19 (`bne`) + jump into unused `prepareCode[421..422]` at `0x59bc..0x59c0`, zero relink; ours): words 421..422 hold `twinsTest`.
-- Modified 2026-12-21 (Yukon, P1a: shared 3-copy mul-add-reduce body in prepareCode and twins[20..80] relocated to 0x57f8; idea: RKursatV, submission 304c8fa6): words 196..219 hold the 3 call sites + exit jump; words 250..291 and 404..420 hold one shared 59-word mul-add-reduce body (`body_run`); words 308..368 hold relocated twins words 20..80; maskedGroup/group budgets +22 (722, 757).
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, R-w2+: image-end block moved into code holes as jal hops): prepare words 307..308 (0x5abc) hold twins word 80 and `j 0x2914`.
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): prepare words 250 and 293..308 re-encoded for the new `Lz.bR1`/`Lz.bR2`.
-- Modified 2026-12-19 (Yukon, R-f2: the decoder tail and the books generator's end check move into the twins free words at 0x2624 (plan: unit K5; hole: unit W)): prepare word 299 (`j bEnd`) re-encoded for 0x266c.
-- Modified 2026-12-19 (Yukon, R-h2: the books generator in prepare's free words; idea: Yukon K5, holes: unit P1): prepare words 221..250 and 293..308 hold `Lz.bR1` and `Lz.bR2`.
-- Modified 2026-12-18 (Yukon, P-r3: the prepare's two copies of the 31-word syndrome tail share one subroutine; idea: unit K5's dedup survey): `jal x5` at words 220 and 278 call it; it returns with `jalr x0,120(x5)`; +3 cycles per syndrome (masked and group budgets +6).
-- Modified 2026-12-19 (Yukon, R-h1: prepareCode's hash-merge copy jumps to ownerCode's; idea: Yukon K5): word 404 jumps to ownerCode's `CODE_hash_merge_m` at 0x60f4 (`bLHop`); words 405..423 are free; `Pa` carries the merge; lane budgets +1 (694, 729).
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.FtsSignAll

namespace ShrincsGolfCandidate.S2769.Machine.FtsSignP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Yukon R-h2 (idea: Yukon K5): words 221..250 and 293..308 (dead after the prepare subroutine) hold the books
generator's pieces `Lz.bR1` and `Lz.bR2`. -/
def prepareCode : List (BitVec 32) := [
  0x140b0663#32, 0xff2b0293#32, 0x14029463#32, 0x000012b7#32, 0x0e02b503#32, 0x00001337#32, 0x00a33423#32, 0x01003383#32,
  0x00733823#32, 0x01803383#32, 0x00733c23#32, 0x02033023#32, 0x02033423#32, 0x02033823#32, 0x02033c23#32, 0x00030513#32,
  0x00000293#32, 0x04000593#32, 0x00040637#32, 0x7e060693#32, 0x0000e737#32, 0x10170713#32, 0x000107b7#32, 0x00e53023#32,
  0x00000073#32, 0x00f70733#32, 0x02060613#32, 0xfed618e3#32, 0x00040537#32, 0x00050593#32, 0x00053703#32, 0x00853783#32,
  0xf6173813#32, 0xfff7b893#32, 0x01186833#32, 0x00481813#32, 0x00e5b023#32, 0x00f5b423#32, 0x010585b3#32, 0x01050513#32,
  0xfcd51ce3#32, 0x00d58a63#32, 0x0005b023#32, 0x0005b423#32, 0x01058593#32, 0xfed59ae3#32, 0x000405b7#32, 0x7d058593#32,
  0x00050637#32, 0x000586b7#32, 0x00040537#32, 0x00053703#32, 0x00853783#32, 0x00e63023#32, 0x00f63423#32, 0x01060613#32,
  0x06d60663#32, 0x00053703#32, 0x00853783#32, 0x01053803#32, 0x01853883#32, 0x010702b3#32, 0x00e2b333#32, 0x011783b3#32,
  0x00f3be33#32, 0x00638eb3#32, 0x007ebf33#32, 0x01ee6e33#32, 0xf612b313#32, 0xfffeb393#32, 0x00736333#32, 0x00134313#32,
  0x006e6e33#32, 0x41c00333#32, 0x09f37313#32, 0x006283b3#32, 0x0053be33#32, 0x01ce8eb3#32, 0x00753023#32, 0x01d53423#32,
  0x01050513#32, 0xfab510e3#32, 0xf81ff06f#32, 0xe29ff06f#32, 0xffff42b7#32, 0xf1728293#32, 0xffeb0313#32, 0x00337313#32,
  0x00331313#32, 0x0062d2b3#32, 0x0ff2f213#32, 0x000013b7#32, 0x1183b383#32, 0xffc38393#32, 0x02038063#32, 0xfffb0293#32,
  0x00029663#32, 0x07f00213#32, 0x0100006f#32, 0xffeb0293#32, 0x00029463#32, 0x0d700213#32, 0xfffb0293#32, 0x0012b293#32,
  0x005a91b3#32, 0x000b0fb7#32, 0xfffb0293#32, 0x00028c63#32, 0x007a7313#32, 0x003a5393#32, 0x00100f13#32, 0x036f1f13#32,
  0x0240006f#32, 0x00fa7313#32, 0x1ffa7393#32, 0x0043d393#32, 0x009a5293#32, 0x00829293#32, 0x005383b3#32, 0x00100f13#32,
  0x035f1f13#32, 0x00cb1e13#32, 0x400e0e13#32, 0x01031313#32, 0x006e6e33#32, 0x03039393#32, 0x000012b7#32, 0x0e02be83#32,
  0x007eeeb3#32, 0x1ffa7293#32, 0x0062d313#32, 0x00333313#32, 0x00231313#32, 0x0032d393#32, 0x0073f393#32, 0x0033b393#32,
  0x00139393#32, 0x00730333#32, 0x0072f393#32, 0x0033b393#32, 0x00730333#32, 0x00625333#32, 0x00137313#32, 0xc00300e3#32,
  0x001f1293#32, 0x01e282b3#32, 0x005e8eb3#32, 0x060f8f93#32, 0x8ccff06f#32]

def prepH1 : List (BitVec 32) := [
  0x989fe0ef#32, 0x000012b7#32, 0x0402b503#32, 0x0482b583#32, 0x0502b603#32, 0x0582b683#32,
  0x08700393#32, 0x0296d713#32, 0x027757b3#32, 0x02777733#32, 0x03871713#32, 0xe60fd06f#32]
def prepH2 : List (BitVec 32) := [
  0x01769813#32, 0x00885813#32, 0x01076733#32, 0x03165813#32, 0x01076733#32,
  0x02775833#32, 0x02777733#32, 0x03871713#32, 0x00f61893#32, 0x0088d893#32, 0x3ec0006f#32]
def prepH3 : List (BitVec 32) := [0x01176733#32, 0x0395d893#32, 0x01176733#32, 0xb38ff06f#32]
def prepH4 : List (BitVec 32) := [0x027758b3#32, 0x02777733#32, 0x5090206f#32]
def prepH5 : List (BitVec 32) := [0x00759593#32, 0x0075d593#32, 0x0500006f#32]
def prepH6 : List (BitVec 32) := [0x03971313#32, 0x0065e5b3#32, 0x5f00006f#32]
def prepH7 : List (BitVec 32) := [0x00775713#32, 0x00afb023#32, 0xc9cff06f#32]
def prepH8 : List (BitVec 32) := [0x00bfb423#32, 0x00efb823#32, 0xfd1fd06f#32]

def prepMLQuot : List (BitVec 32) := [
  0x03881313#32, 0x0068e8b3#32, 0x00885813#32, 0x03079793#32, 0x00f86833#32, 0x0ffff293#32, 0x00040337#32, 0x006282b3#32,
  0x0112b023#32, 0x0102b423#32, 0x01ee8eb3#32, 0x020f8f93#32, 0x0ffff293#32, 0x00028463#32, 0x13d0306f#32, 0x0500306f#32]

def prepSyn0 : List (BitVec 32) := [
  0x000402b7#32, 0xf00f8813#32, 0xf60f8e93#32, 0x0602b503#32, 0x08700313#32, 0x03900393#32, 0xf8000893#32, 0xbbcfe0ef#32,
  0xf89ff06f#32]

def prepSyn1 : List (BitVec 32) := [
  0xf20f8813#32, 0x0682b503#32, 0x00004337#32, 0x73130313#32, 0x03200393#32, 0xfa000893#32, 0xc18fe0ef#32, 0xc19fe06f#32]

def prepSyn2p1 : List (BitVec 32) := [
  0xf40f8813#32, 0xfc0f8e93#32, 0x0c02b503#32, 0x08700313#32, 0x03900393#32, 0xfe000893#32, 0x8b1ff06f#32]

def prepSyn2p2 : List (BitVec 32) := [
  0xf35ff0ef#32, 0x0540206f#32]

def prepBody : List (BitVec 32) := [
  0x026505b3#32, 0x02653633#32, 0x40700333#32, 0x007596b3#32, 0x0065d733#32, 0x007617b3#32, 0x00f76733#32, 0x006657b3#32,
  0x01128333#32, 0x10033503#32, 0x10833583#32, 0x1ac01f6f#32, 0x011f8333#32, 0x00033503#32, 0x00833583#32, 0x01033603#32,
  0x19401f6f#32, 0x000eb503#32, 0x008eb583#32, 0x010eb603#32, 0x18401f6f#32, 0xd71ff06f#32]

def prepAdd192 : List (BitVec 32) := [
  0x00c787b3#32, 0x00a686b3#32, 0x00a6b333#32, 0x00b70733#32, 0x00b733b3#32, 0x00670733#32, 0x00673333#32, 0x007787b3#32,
  0x006787b3#32, 0x000f0067#32]

def prepBodyD : List (BitVec 32) := [
  0x03975313#32, 0x00779793#32, 0x0067e7b3#32, 0x08700393#32, 0x0277f7b3#32, 0x00771713#32, 0x00775713#32, 0x03979313#32,
  0x00676733#32, 0x0077d793#32, 0x00d83023#32, 0x00e83423#32, 0x00f83823#32, 0x00008067#32]

def prepLCall : List (BitVec 32) := [
  0x1ffa7293#32, 0x00629293#32, 0x005402b3#32, 0x0002b603#32, 0x0082b683#32, 0x0102b703#32, 0x0202b783#32, 0x0282b803#32,
  0x0302b883#32, 0x000e0513#32, 0x000e8593#32, 0xc68ff06f#32]

def prepRawLoop : List (BitVec 32) := [
  0xe69fd0ef#32, 0x08700693#32, 0xfb8fe0ef#32, 0x00afb023#32, 0x00bfb423#32, 0x00cfb823#32, 0x01ee8eb3#32, 0x020f8f93#32,
  0x0ffff293#32, 0xfc029ee3#32, 0x001a0a13#32, 0x343a6063#32, 0x00000a13#32, 0x2dc0006f#32]

theorem prepare_length : prepareCode.length = 149 := rfl
theorem prepare_fits : prepareCode.length ≤ 149 := prepare_length.le

namespace RvsPrep

variable {im : Image}

/-- Yukon P6c (ours): trimmed prepare block (183w at `0x5328`), guard's `CODE_hash_merge_m` (`0x2460`),
`CODE_hout_node_c1` (`0x3924`), and relocated `prepMLQuot` (`0x1c04`), `prepSyn0` (`0x4c90`), `prepSyn1` (`0x4c38`),
`prepSyn2p1` (`0x386c`), `prepSyn2p2` (`0x3134`), `prepBody` (`0x3068`), `prepAdd192` (`0x423c`), `prepBodyD` (`0x2e2c`),
`prepLCall` (`0x2fcc`), `prepRawLoop` (`0x5164`). -/
structure Pa (im : Image) : Prop where
  prep : CodeAt im 0x5328 prepareCode
  merge : CodeAt im 0x2460 CODE_hash_merge_m
  node : CodeAt im 0x3924 CODE_hout_node_c1
  h1 : CodeAt im 0x4644 prepH1
  h2 : CodeAt im 0x1cd0 prepH2
  h3 : CodeAt im 0x20e4 prepH3
  h4 : CodeAt im 0x1428 prepH4
  h5 : CodeAt im 0x4138 prepH5
  h6 : CodeAt im 0x4190 prepH6
  h7 : CodeAt im 0x4788 prepH7
  h8 : CodeAt im 0x3c2c prepH8
  mlQuot : CodeAt im 0x1c04 prepMLQuot
  syn0 : CodeAt im 0x4c90 prepSyn0
  syn1 : CodeAt im 0x4c38 prepSyn1
  syn2p1 : CodeAt im 0x386c prepSyn2p1
  syn2p2 : CodeAt im 0x3134 prepSyn2p2
  body : CodeAt im 0x3068 prepBody
  add192 : CodeAt im 0x423c prepAdd192
  bodyD : CodeAt im 0x2e2c prepBodyD
  lcall : CodeAt im 0x2fcc prepLCall
  rawLoop : CodeAt im 0x5164 prepRawLoop

abbrev pcP (i : Nat) : Word :=
  if i < 149 then 0x5328 + BitVec.ofNat 64 (4 * i)
  else if i < 160 then 0x4644 + BitVec.ofNat 64 (4 * (i - 149))
  else if i < 170 then 0x1cd0 + BitVec.ofNat 64 (4 * (i - 160))
  else if i < 173 then 0x20e4 + BitVec.ofNat 64 (4 * (i - 170))
  else if i < 175 then 0x1428 + BitVec.ofNat 64 (4 * (i - 173))
  else if i < 177 then 0x4138 + BitVec.ofNat 64 (4 * (i - 175))
  else if i < 179 then 0x4190 + BitVec.ofNat 64 (4 * (i - 177))
  else if i < 181 then 0x4788 + BitVec.ofNat 64 (4 * (i - 179))
  else if i < 183 then 0x3c2c + BitVec.ofNat 64 (4 * (i - 181))
  else if i < 199 then 0x1c04 + BitVec.ofNat 64 (4 * (i - 183))
  else if i < 208 then 0x4c90 + BitVec.ofNat 64 (4 * (i - 199))
  else if i < 216 then 0x4c38 + BitVec.ofNat 64 (4 * (i - 208))
  else if i < 223 then 0x386c + BitVec.ofNat 64 (4 * (i - 216))
  else if i < 225 then 0x3134 + BitVec.ofNat 64 (4 * (i - 223))
  else if i < 272 then 0x3068 + BitVec.ofNat 64 (4 * (i - 250))
  else if i < 282 then 0x423c + BitVec.ofNat 64 (4 * (i - 272))
  else if i < 383 then 0x5164 + BitVec.ofNat 64 (4 * (i - 369))
  else if i < 395 then 0x2fcc + BitVec.ofNat 64 (4 * (i - 383))
  else 0x2e2c + BitVec.ofNat 64 (4 * (i - 395))

abbrev cutP (i n : Nat) :=
  if i < 149 then (prepareCode.drop i).take n
  else if i < 160 then (prepH1.drop (i - 149)).take n
  else if i < 170 then (prepH2.drop (i - 160)).take n
  else if i < 173 then (prepH3.drop (i - 170)).take n
  else if i < 175 then (prepH4.drop (i - 173)).take n
  else if i < 177 then (prepH5.drop (i - 175)).take n
  else if i < 179 then (prepH6.drop (i - 177)).take n
  else if i < 181 then (prepH7.drop (i - 179)).take n
  else if i < 183 then (prepH8.drop (i - 181)).take n
  else if i < 199 then (prepMLQuot.drop (i - 183)).take n
  else if i < 208 then (prepSyn0.drop (i - 199)).take n
  else if i < 216 then (prepSyn1.drop (i - 208)).take n
  else if i < 223 then (prepSyn2p1.drop (i - 216)).take n
  else if i < 225 then (prepSyn2p2.drop (i - 223)).take n
  else if i < 272 then (prepBody.drop (i - 250)).take n
  else if i < 282 then (prepAdd192.drop (i - 272)).take n
  else if i < 383 then (prepRawLoop.drop (i - 369)).take n
  else if i < 395 then (prepLCall.drop (i - 383)).take n
  else (prepBodyD.drop (i - 395)).take n

abbrev ValidRange (i n : Nat) : Prop :=
  (i + n ≤ 149) ∨ (149 ≤ i ∧ i + n ≤ 160) ∨ (160 ≤ i ∧ i + n ≤ 170) ∨
  (170 ≤ i ∧ i + n ≤ 173) ∨ (173 ≤ i ∧ i + n ≤ 175) ∨ (175 ≤ i ∧ i + n ≤ 177) ∨
  (177 ≤ i ∧ i + n ≤ 179) ∨ (179 ≤ i ∧ i + n ≤ 181) ∨ (181 ≤ i ∧ i + n ≤ 183) ∨
  (183 ≤ i ∧ i + n ≤ 199) ∨ (199 ≤ i ∧ i + n ≤ 208) ∨
  (208 ≤ i ∧ i + n ≤ 216) ∨ (216 ≤ i ∧ i + n ≤ 223) ∨ (223 ≤ i ∧ i + n ≤ 225) ∨
  (250 ≤ i ∧ i + n ≤ 272) ∨ (272 ≤ i ∧ i + n ≤ 282) ∨ (369 ≤ i ∧ i + n ≤ 383) ∨
  (383 ≤ i ∧ i + n ≤ 395) ∨ (395 ≤ i ∧ i + n ≤ 409)

theorem Pa.sub (h : Pa im) (i n : Nat) (hn : ValidRange i n := by decide) :
    CodeAt im (pcP i) (cutP i n) := by
  have empty (lo : Nat) (hlo : lo = 149 ∨ lo = 160 ∨ lo = 170 ∨ lo = 173 ∨ lo = 175 ∨ lo = 177 ∨ lo = 179 ∨ lo = 181 ∨
      lo = 183 ∨ lo = 199 ∨ lo = 208 ∨ lo = 216 ∨ lo = 223 ∨ lo = 225 ∨ lo = 272 ∨ lo = 282 ∨
      lo = 383 ∨ lo = 395) (e1 : i = lo) (e2 : n = 0) : CodeAt im (pcP i) (cutP i n) := by
    rw [e1, e2]
    refine ⟨?_, ?_, ?_, by simp [cutP]⟩
    all_goals rcases hlo with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hn with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hi : i < 149
    · simp only [pcP, cutP, hi, ite_true]
      exact CodeAt.sub h.prep i n (by rw [prepare_length]; exact h1)
    · exact empty 149 (by decide) (by omega) (by omega)
  · by_cases hi : i < 160
    · simp only [pcP, cutP, show ¬ i < 149 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.h1 (i - 149) n (by change _ ≤ 12; omega)
    · exact empty 160 (by decide) (by omega) (by omega)
  · by_cases hi : i < 170
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.h2 (i - 160) n (by change _ ≤ 11; omega)
    · exact empty 170 (by decide) (by omega) (by omega)
  · by_cases hi : i < 173
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.h3 (i - 170) n (by change _ ≤ 4; omega)
    · exact empty 173 (by decide) (by omega) (by omega)
  · by_cases hi : i < 175
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.h4 (i - 173) n (by change _ ≤ 3; omega)
    · exact empty 175 (by decide) (by omega) (by omega)
  · by_cases hi : i < 177
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, show ¬ i < 175 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.h5 (i - 175) n (by change _ ≤ 3; omega)
    · exact empty 177 (by decide) (by omega) (by omega)
  · by_cases hi : i < 179
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, show ¬ i < 175 by omega, show ¬ i < 177 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.h6 (i - 177) n (by change _ ≤ 3; omega)
    · exact empty 179 (by decide) (by omega) (by omega)
  · by_cases hi : i < 181
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, show ¬ i < 175 by omega, show ¬ i < 177 by omega, show ¬ i < 179 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.h7 (i - 179) n (by change _ ≤ 3; omega)
    · exact empty 181 (by decide) (by omega) (by omega)
  · by_cases hi : i < 183
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, show ¬ i < 175 by omega, show ¬ i < 177 by omega, show ¬ i < 179 by omega, show ¬ i < 181 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.h8 (i - 181) n (by change _ ≤ 3; omega)
    · exact empty 183 (by decide) (by omega) (by omega)
  · by_cases hi : i < 199
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, show ¬ i < 175 by omega, show ¬ i < 177 by omega, show ¬ i < 179 by omega, show ¬ i < 181 by omega, show ¬ i < 183 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.mlQuot (i - 183) n (by change _ ≤ 16; omega)
    · exact empty 199 (by decide) (by omega) (by omega)
  · by_cases hi : i < 208
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, show ¬ i < 175 by omega, show ¬ i < 177 by omega, show ¬ i < 179 by omega, show ¬ i < 181 by omega, show ¬ i < 183 by omega, show ¬ i < 199 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.syn0 (i - 199) n (by change _ ≤ 9; omega)
    · exact empty 208 (by decide) (by omega) (by omega)
  · by_cases hi : i < 216
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, show ¬ i < 175 by omega, show ¬ i < 177 by omega, show ¬ i < 179 by omega, show ¬ i < 181 by omega, show ¬ i < 183 by omega, show ¬ i < 199 by omega, show ¬ i < 208 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.syn1 (i - 208) n (by change _ ≤ 8; omega)
    · exact empty 216 (by decide) (by omega) (by omega)
  · by_cases hi : i < 223
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, show ¬ i < 175 by omega, show ¬ i < 177 by omega, show ¬ i < 179 by omega, show ¬ i < 181 by omega, show ¬ i < 183 by omega, show ¬ i < 199 by omega, show ¬ i < 208 by omega, show ¬ i < 216 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.syn2p1 (i - 216) n (by change _ ≤ 7; omega)
    · exact empty 223 (by decide) (by omega) (by omega)
  · by_cases hi : i < 225
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, show ¬ i < 175 by omega, show ¬ i < 177 by omega, show ¬ i < 179 by omega, show ¬ i < 181 by omega, show ¬ i < 183 by omega, show ¬ i < 199 by omega, show ¬ i < 208 by omega, show ¬ i < 216 by omega, show ¬ i < 223 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.syn2p2 (i - 223) n (by change _ ≤ 2; omega)
    · exact empty 225 (by decide) (by omega) (by omega)
  · by_cases hi : i < 272
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, show ¬ i < 175 by omega, show ¬ i < 177 by omega, show ¬ i < 179 by omega, show ¬ i < 181 by omega, show ¬ i < 183 by omega, show ¬ i < 199 by omega, show ¬ i < 208 by omega, show ¬ i < 216 by omega, show ¬ i < 223 by omega, show ¬ i < 225 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.body (i - 250) n (by change _ ≤ 22; omega)
    · exact empty 272 (by decide) (by omega) (by omega)
  · by_cases hi : i < 282
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, show ¬ i < 175 by omega, show ¬ i < 177 by omega, show ¬ i < 179 by omega, show ¬ i < 181 by omega, show ¬ i < 183 by omega, show ¬ i < 199 by omega, show ¬ i < 208 by omega, show ¬ i < 216 by omega, show ¬ i < 223 by omega, show ¬ i < 225 by omega, show ¬ i < 272 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.add192 (i - 272) n (by change _ ≤ 10; omega)
    · exact empty 282 (by decide) (by omega) (by omega)
  · by_cases hi : i < 383
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, show ¬ i < 175 by omega, show ¬ i < 177 by omega, show ¬ i < 179 by omega, show ¬ i < 181 by omega, show ¬ i < 183 by omega, show ¬ i < 199 by omega, show ¬ i < 208 by omega, show ¬ i < 216 by omega, show ¬ i < 223 by omega, show ¬ i < 225 by omega, show ¬ i < 272 by omega, show ¬ i < 282 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.rawLoop (i - 369) n (by change _ ≤ 14; omega)
    · exact empty 383 (by decide) (by omega) (by omega)
  · by_cases hi : i < 395
    · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, show ¬ i < 175 by omega, show ¬ i < 177 by omega, show ¬ i < 179 by omega, show ¬ i < 181 by omega, show ¬ i < 183 by omega, show ¬ i < 199 by omega, show ¬ i < 208 by omega, show ¬ i < 216 by omega, show ¬ i < 223 by omega, show ¬ i < 225 by omega, show ¬ i < 272 by omega, show ¬ i < 282 by omega, show ¬ i < 383 by omega, hi, ite_false, ite_true]
      exact CodeAt.sub h.lcall (i - 383) n (by change _ ≤ 12; omega)
    · exact empty 395 (by decide) (by omega) (by omega)
  · simp only [pcP, cutP, show ¬ i < 149 by omega, show ¬ i < 160 by omega, show ¬ i < 170 by omega, show ¬ i < 173 by omega, show ¬ i < 175 by omega, show ¬ i < 177 by omega, show ¬ i < 179 by omega, show ¬ i < 181 by omega, show ¬ i < 183 by omega, show ¬ i < 199 by omega, show ¬ i < 208 by omega, show ¬ i < 216 by omega, show ¬ i < 223 by omega, show ¬ i < 225 by omega, show ¬ i < 272 by omega, show ¬ i < 282 by omega, show ¬ i < 383 by omega, show ¬ i < 395 by omega, ite_false]
    exact CodeAt.sub h.bodyD (i - 395) n (by change _ ≤ 14; omega)

macro "pblock " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun {} (cutP $i $k) (pcP $i) $k)

theorem pblk {cfg : Config} {i k f : Nat} {r : Result} (hr : symRun cfg (cutP i k) (pcP i) f = some r)
    (hc : Pa im) (hk : ValidRange i k := by decide)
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

theorem args_of_prepClob {gd : GoodDigest} {r src dst : Nat}
    (a : Args s gd r src dst) (h : RegsPreserved prepClob s t) : Args t gd r src dst := by
  constructor
  all_goals intros; rw [h _ (by decide)]
  exacts [a.sp, a.h8, a.h9, a.h18, a.h19, a.h21, a.h22, a.h23, a.h24 _, a.h25, a.h26, a.h27]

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
  let ov := c1 ||| c2
  let t3 := ov ||| (flagP lo hi ^^^ 1#64)
  let w := (0#64 - t3) &&& 159#64
  (lo + w, hi + carryL lo w)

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
  have hw_eq (a b : Word) (k : Bool) (ha : a = 0#64 ∨ a = 1#64) (hb : b = 0#64 ∨ b = 1#64) :
      (0#64 - ((a ||| b) ||| ((if k then 1#64 else 0#64) ^^^ 1#64))) &&& 159#64 =
        if a = 0#64 ∧ b = 0#64 ∧ k = true then 0#64 else 159#64 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases k <;> decide
  unfold rawAddP; dsimp only; rw [flagP_eq, hw_eq _ _ _ hc1 hc2]
  have hlt128 : ∀ (lo hi : Word), lo.toNat + 2 ^ 64 * hi.toNat < P_D → valP (lo, hi) < P_D := fun _ _ h => h
  have hadd159 (lo hi : Word) :
      (lo + 159#64).toNat + 2 ^ 64 * (carryL lo 159#64).toNat = lo.toNat + 159 := carryL_val lo 159#64
  rcases hc1 with e1 | e1 <;> rcases hc2 with e2 | e2 <;> cases hk : keepP (p.1 + q.1, p.2 + q.2 + carryL p.1 q.1)
  ·
    rw [e1, e2] at hsum; simp only [BitVec.reduceToNat] at hsum
    simp only [e1, e2, hk, Bool.false_eq_true, and_false, if_false]
    have hlt : ¬ ((p.1 + q.1).toNat + 2 ^ 64 * (p.2 + q.2 + carryL p.1 q.1).toNat < P_D) := by
      simpa [keepP, valP] using hk
    have h3 := hadd159 (p.1 + q.1) (p.2 + q.2 + carryL p.1 q.1)
    have hhi_eq : (p.2 + q.2 + carryL p.1 q.1).toNat = 2 ^ 64 - 1 := by simp only [P_D] at hlt; omega
    have hc3 : carryL (p.1 + q.1) 159#64 = 1#64 := by
      simp only [P_D] at hlt; unfold carryL BitVec.ult; simp only [BitVec.toNat_add, BitVec.reduceToNat]
      rw [if_pos]; simp only [decide_eq_true_eq]; omega
    simp only [valP, hc3, BitVec.toNat_add, BitVec.reduceToNat, hhi_eq] at h3 ⊢
    simp only [valP, P_D] at hsum hp hq hlt ⊢; omega
  ·
    rw [e1, e2] at hsum; simp only [BitVec.reduceToNat] at hsum
    simp only [e1, e2, hk, and_self, if_true]
    have hlt : (p.1 + q.1).toNat + 2 ^ 64 * (p.2 + q.2 + carryL p.1 q.1).toNat < P_D := by
      simpa [keepP, valP] using hk
    have hc3 : carryL (p.1 + q.1) 0#64 = 0#64 := by simp [carryL, BitVec.ult]
    simp only [hc3, BitVec.add_zero]
    simp only [valP, P_D] at hsum hlt hp hq ⊢; omega
  ·
    have hlt : ¬ ((p.1 + q.1).toNat + 2 ^ 64 * (p.2 + q.2 + carryL p.1 q.1).toNat < P_D) := by
      simpa [keepP, valP] using hk
    have hhi0 : (p.2 + q.2 + carryL p.1 q.1).toNat = 0 := by
      rw [e2] at h2; rcases hc0 with e0 | e0 <;> (have := h2; rw [e0] at this; simp only [BitVec.reduceToNat] at this; rw [e0]; omega)
    simp only [P_D] at hlt; omega
  ·
    rw [e1, e2] at hsum; simp only [BitVec.reduceToNat] at hsum
    simp only [e1, e2, hk, show ¬ (1#64 = 0#64) by decide, false_and, and_false, if_false]
    have h3 := hadd159 (p.1 + q.1) (p.2 + q.2 + carryL p.1 q.1)
    have hc3 : carryL (p.1 + q.1) 159#64 = 0#64 ∨ carryL (p.1 + q.1) 159#64 = 1#64 := by unfold carryL; split <;> simp
    have hhi0 : (p.2 + q.2 + carryL p.1 q.1).toNat = 0 := by
      rw [e2] at h2; rcases hc0 with e0 | e0 <;> (have := h2; rw [e0] at this; simp only [BitVec.reduceToNat] at this; rw [e0]; omega)
    rcases hc3 with e3 | e3 <;>
      simp only [valP, e3, BitVec.toNat_add, BitVec.reduceToNat, hhi0] at h3 ⊢ <;>
      simp only [valP, P_D] at hsum hp hq ⊢ <;> omega
  ·
    rw [e1, e2] at hsum; simp only [BitVec.reduceToNat] at hsum
    have hlt : ¬ ((p.1 + q.1).toNat + 2 ^ 64 * (p.2 + q.2 + carryL p.1 q.1).toNat < P_D) := by
      simpa [keepP, valP] using hk
    simp only [valP, P_D] at hsum hlt hp hq; omega
  ·
    rw [e1, e2] at hsum; simp only [BitVec.reduceToNat] at hsum
    simp only [e1, e2, hk, show ¬ (1#64 = 0#64) by decide, false_and, if_false]
    have h3 := carryL_val (p.1 + q.1) 159#64
    simp only [BitVec.reduceToNat] at h3
    have h4 : ((p.2 + q.2 + carryL p.1 q.1) + carryL (p.1 + q.1) 159#64).toNat =
        (p.2 + q.2 + carryL p.1 q.1).toNat + (carryL (p.1 + q.1) 159#64).toNat := by
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
      simp only [valP, P_D] at hsum hp hq; omega
    unfold valP; dsimp only; rw [h4]
    simp only [valP, P_D] at hsum hp hq ⊢; omega
  ·
    rcases hc0 with e0 | e0 <;> rw [e2, e0] at h2 <;> rw [e1] at h1 <;> simp only [BitVec.reduceToNat] at h1 h2 <;> omega
  ·
    rcases hc0 with e0 | e0 <;> rw [e2, e0] at h2 <;> rw [e1] at h1 <;> simp only [BitVec.reduceToNat] at h1 h2 <;> omega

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

pblock bSInit 3 20
pblock bSStore 23 1
pblock bSBack 25 3
pblock bSCmpStart 28 2
pblock bSCmp 30 11
pblock bSPadChk 41 1
pblock bSPad 42 4
pblock bSEmitInit 46 4
pblock bSEmit 50 7
pblock bSRead 57 4
pblock bSAdd 61 17
pblock bSStoreU 78 4
pblock bSBackE 82 1
pblock bExit 83 1

abbrev seedR : List (Nat × Nat) := [(0x1000, 0x1060), (0x40000, 0x60000)]

def sPtr (i : Nat) : Nat := 0x40000 + 32 * i
def sHdr (i : Nat) : Word := packHdr0 TAG_PRF 1 14 i 0 0 0

structure SPrfSt (u : MachineState) (seed : BitVec 128) (pos i : Nat) : Prop where
  pc : u.pc = pcP (if i < D_CALLS then 23 else 28)
  x5 : u.getReg .x5 = 0#64
  x10 : u.getReg .x10 = 0x1000#64
  x11 : u.getReg .x11 = 64#64
  x12 : u.getReg .x12 = W (sPtr i)
  x13 : u.getReg .x13 = 0x407e0#64
  x14 : u.getReg .x14 = sHdr i
  x15 : u.getReg .x15 = 0x10000#64
  w1 : u.getMem 0x1008#64 = W pos
  w2 : u.getMem 0x1010#64 = seed.extractLsb' 0 64
  w3 : u.getMem 0x1018#64 = seed.extractLsb' 64 64
  pad : u.getMem 0x1020#64 = 0#64 ∧ u.getMem 0x1028#64 = 0#64 ∧
        u.getMem 0x1030#64 = 0#64 ∧ u.getMem 0x1038#64 = 0#64

theorem sInit_run (hc : Pa im) {s : MachineState} {seed : BitVec 128} {pos : Nat}
    (hpc : s.pc = pcP 3) (hpos : s.getMem 0x10e0#64 = W pos) (hsk : SkSeedInMem s seed) :
    ∃ u, Steps im s 20 20 u ∧ SPrfSt u seed pos 0 ∧ PFr callerClob seedR s u := by
  have st := pblk bSInit hc (by decide) hpc (by pev [bSInit.res])
  let u := bSInit.res.toState s
  have hmem : ∀ x, u.getMem x = memEval s bSInit.res.st.mem x := fun _ => rfl
  refine ⟨u, st, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    SymState.regsPreserved rfl s _, fun x hx => ?_⟩
  · simp [hmem, bSInit.res, memEval, Addr.eval, E.eval, hpos]
  · simp [hmem, bSInit.res, memEval, Addr.eval, E.eval, hsk.1]
  · simp [hmem, bSInit.res, memEval, Addr.eval, E.eval, hsk.2]
  · simp [hmem, bSInit.res, memEval, Addr.eval, E.eval]
  · simp [hmem, bSInit.res, memEval, Addr.eval, E.eval]
  · simp [hmem, bSInit.res, memEval, Addr.eval, E.eval]
  · simp [hmem, bSInit.res, memEval, Addr.eval, E.eval]
  · have h0 := hx (0x1000, 0x1060) (by simp [seedR])
    rw [hmem]; refine memEval_eq_of_ne _ _ _ fun kv hkv => ?_
    simp only [bSInit.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; rintro rfl; revert h0; decide)

structure SPrfLoop (s : MachineState) (seed : BitVec 128) (pos i : Nat) (xs : List (BitVec 256)) (u : MachineState) : Prop where
  st : SPrfSt u seed pos i
  cells : Cells u 0x40000 (halves xs)
  fr : PFr callerClob seedR s u

theorem sPrf_turn (hc : Pa im) {s u : MachineState} {seed : BitVec 128} {pos i : Nat} {xs : List (BitVec 256)}
    (hp : pos < 2 ^ 40) (hi : i < D_CALLS) (hlen : xs.length = i) (inv : SPrfLoop s seed pos i xs u) :
    PRun im u (hQuery (wireBgsPrf pos 14 0 i seed)) 5 1 fun t a => SPrfLoop s seed pos (i + 1) (xs ++ [a]) t := by
  have g := inv.st
  have hpc := g.pc; rw [if_pos hi] at hpc
  have st1 := pblk bSStore hc (by decide) hpc (by pev [bSStore.res, g.x10]; decide)
  let v := bSStore.res.toState u
  have vp : v.pc = pcP 24 := rfl
  have vf : fetch im v = some (.base .ECALL) :=
    (CodeAt.fetch_at hc.1 24 0x00000073#32 rfl v vp).trans decode_ecall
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
  refine PRun.steps st1 le_rfl (PRun.andThen (c := 3) hrun ?_)
  rintro _ a rfl
  let z := writeHash v a
  have zp : z.pc = pcP 25 := by rw [show z = _ from rfl, writeHash_pc, vp]; rfl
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
  refine ⟨t, 3, le_rfl, st2, ⟨⟨?_, (rz _).trans g.x5, (rz _).trans g.x10, (rz _).trans g.x11, ?_,
    (rz _).trans g.x13, ?_, (rz _).trans g.x15,
    (buf _ (by decide) (by decide)).trans g.w1, (buf _ (by decide) (by decide)).trans g.w2,
    (buf _ (by decide) (by decide)).trans g.w3,
    ⟨(buf _ (by decide) (by decide)).trans g.pad.1, (buf _ (by decide) (by decide)).trans g.pad.2.1,
     (buf _ (by decide) (by decide)).trans g.pad.2.2.1, (buf _ (by decide) (by decide)).trans g.pad.2.2.2⟩⟩,
    ?_, ?_, ?_⟩⟩
  · pev [t, bSBack.res, rz, g.x12, g.x13, bv_ofNat_add, sPtr, D_CALLS]
    clear * - hi; revert i; decide +kernel
  · pev [t, bSBack.res, rz, g.x12, bv_ofNat_add]; apply congrArg W; unfold sPtr; omega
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

theorem sCmp_step (hc : Pa im) {s : MachineState} (hpc : s.pc = pcP 30) {a b : Nat}
    (h10 : s.getReg .x10 = W a) (h11 : s.getReg .x11 = W b)
    (ha8 : a % 8 = 0) (hb8 : b % 8 = 0) (ha : a + 16 ≤ 0x1000000) (hb : b + 16 ≤ 0x1000000) :
    ∃ t, Steps im s 11 11 t ∧
      t.pc = (if W (a + 16) = s.getReg .x13 then pcP 41 else pcP 30) ∧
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
    s.pc = pcP 42 → s.getReg .x11 = W b → s.getReg .x13 = W (b + 16 * (n + 1)) →
    b % 8 = 0 → b + 16 * (n + 1) ≤ 0x1000000 →
    ∃ t, Steps im s (4 * (n + 1)) (4 * (n + 1)) t ∧ t.pc = pcP 46 ∧
      Cells t b (List.replicate (n + 1) (0#64, 0#64)) ∧
      PFr callerClob [(b, b + 16 * (n + 1))] s t
  | 0, s, b, hpc, h11, h13, hb8, hb => by
    have st := pblk bSPad hc (by decide) hpc (by
      pev [bSPad.res, h11, bv_ofNat_add]
      exact ⟨pav (by omega) (by omega), pav hb8 (by omega)⟩)
    let t := bSPad.res.toState s
    have hsp : storePair s t (W b) (0#64, 0#64) := fun x => by
      simp only [t, Result.toState_getMem, bSPad.res, memEval, Addr.eval, E.eval, h11, BitVec.add_zero]
    obtain ⟨hr, hm⟩ := storePair_out hsp (by omega)
    refine ⟨t, st, ?_, ⟨hr, trivial⟩, SymState.regsPreserved rfl s _, hm⟩
    pev [t, bSPad.res, h11, h13, bv_ofNat_add]; simp; rfl
  | n + 1, s, b, hpc, h11, h13, hb8, hb => by
    have st := pblk bSPad hc (by decide) hpc (by
      pev [bSPad.res, h11, bv_ofNat_add]
      exact ⟨pav (by omega) (by omega), pav hb8 (by omega)⟩)
    let u := bSPad.res.toState s
    have ru : RegsPreserved [.x11] s u := SymState.regsPreserved rfl s _
    have hsp : storePair s u (W b) (0#64, 0#64) := fun x => by
      simp only [u, Result.toState_getMem, bSPad.res, memEval, Addr.eval, E.eval, h11, BitVec.add_zero]
    obtain ⟨hr, hm⟩ := storePair_out hsp (by omega)
    have up : u.pc = pcP 42 := by
      pev [u, bSPad.res, h11, h13, bv_ofNat_add, pne (show b + 16 < 2 ^ 64 by omega) (show b + 16 * (n + 1 + 1) < 2 ^ 64 by omega)]
      rw [if_pos (by simp)]; rfl
    have u11 : u.getReg .x11 = W (b + 16) := by pev [u, bSPad.res, h11, bv_ofNat_add]
    have u13 : u.getReg .x13 = W (b + 16 + 16 * (n + 1)) := by
      rw [ru .x13 (by decide), h13]; congr 1; omega
    obtain ⟨t, st2, tp, tc, tf⟩ := sPad_loop hc n up u11 u13 (by omega) (by omega)
    have hsteps := st.trans st2
    change Steps im s (4 + 4 * (n + 1)) (4 + 4 * (n + 1)) t at hsteps
    rw [show 4 + 4 * (n + 1) = 4 * (n + 1 + 1) by omega] at hsteps
    refine ⟨t, hsteps, tp, ?_, ?_⟩
    · rw [List.replicate_succ, Cells]
      refine ⟨?_, tc⟩
      unfold readPair
      rw [pmem tf.2 (by omega) (by simp), bv_ofNat_add, pmem tf.2 (by omega) (by simp), ← bv_ofNat_add]
      exact hr
    · exact (PFr.weaken ⟨ru, hm⟩ (by decide)
        (by intro r hr'; simp at hr'; subst hr'; exact ⟨(b, b + 16 * (n + 1 + 1)), by simp, le_rfl, by omega⟩)).trans
        (tf.weaken (fun _ h => h) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(b, b + 16 * (n + 1 + 1)), by simp, by omega, by omega⟩))

theorem sCompact_loop (hc : Pa im) : ∀ (ps : List Pair) {s : MachineState} {a b n : Nat},
    s.pc = pcP (if ps = [] then 41 else 30) → s.getReg .x10 = W a → s.getReg .x11 = W b →
    s.getReg .x13 = W (b + 16 * n) → a % 8 = 0 → b % 8 = 0 → b ≤ a →
    a + 16 * ps.length = b + 16 * n → b + 16 * n ≤ 0x1000000 → Cells s a ps →
    ∃ t k, k ≤ 11 * ps.length + 1 + 4 * (n - (ps.filter keepP).length) ∧
      Steps im s k k t ∧ t.pc = pcP 46 ∧
      Cells t b (ps.filter keepP ++ List.replicate (n - (ps.filter keepP).length) (0#64, 0#64)) ∧
      PFr callerClob [(b, b + 16 * n)] s t
  | [], s, a, b, n, hpc, _, h11, h13, _, hb8, _, _, hb, _ => by
    simp only [if_true] at hpc
    have st := pblk bSPadChk hc (by decide) hpc trivial
    let u := bSPadChk.res.toState s
    have fu : PFr callerClob [(b, b + 16 * n)] s u := pfrR rfl rfl _
    cases n with
    | zero =>
      refine ⟨u, 1, by decide, st, ?_, trivial, fu⟩
      pev [u, bSPadChk.res, h11, h13]; simp; rfl
    | succ n =>
      have up : u.pc = pcP 42 := by
        pev [u, bSPadChk.res, h11, h13]
        rw [if_neg (by rw [beq_iff_eq, pinj (by omega) (by omega)]; omega)]
        rfl
      obtain ⟨t, st2, tp, tc, tf⟩ := sPad_loop hc n up h11 h13 hb8 hb
      exact ⟨t, 1 + 4 * (n + 1), by simp, st.trans st2, tp, by simpa using tc, fu.trans tf⟩
  | p :: ps, s, a, b, n, hpc, h10, h11, h13, ha8, hb8, hba, heq, hb, hcs => by
    simp only [List.cons_ne_nil, if_false] at hpc
    simp only [List.length_cons] at heq
    obtain ⟨u, st1, up, u10, u11, usp, urg⟩ := sCmp_step hc hpc h10 h11 ha8 hb8 (by omega) (by omega)
    rw [Cells] at hcs
    rw [hcs.1] at u11 usp
    obtain ⟨hr, hm⟩ := storePair_out usp (by omega)
    have tail := hcs.2.frame (by omega) fun x l _ => hm x (by simp; omega)
    have up' : u.pc = pcP (if ps = [] then 41 else 30) := by
      rw [up, h13]
      by_cases e : ps = []
      · subst ps; simp only [List.length_nil] at heq
        rw [show b + 16 * n = a + 16 by omega, if_pos rfl, if_pos rfl]
      · have := List.length_pos_iff.mpr e
        rw [if_neg (by rw [pinj (by omega) (by omega)]; omega), if_neg e]
    have hfl := List.length_filter_le keepP ps
    have fu : PFr callerClob [(b, b + 16 * n)] s u :=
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

theorem sPair_step (hc : Pa im) {s : MachineState} (hpc : s.pc = pcP 57) {a : Nat}
    (h10 : s.getReg .x10 = W a) (ha8 : a % 8 = 0) (ha : a + 32 ≤ 0x1000000) :
    ∃ t, Steps im s 25 25 t ∧
      t.pc = (if W (a + 16) = s.getReg .x11 then pcP 82 else pcP 57) ∧
      t.getReg .x10 = W (a + 16) ∧
      storePair s t (W a) (rawAddP (readPair s (W a)) (readPair s (W (a + 16)))) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30] s t := by
  have st1 := pblk bSRead hc (by decide) hpc (by
    pev [bSRead.res, h10, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega), pav (by omega) (by omega), pav ha8 (by omega)⟩)
  let u := bSRead.res.toState s
  have ru : RegsPreserved [.x14, .x15, .x16, .x17] s u := SymState.regsPreserved rfl s _
  have st2 := pblk bSAdd hc (by decide) (s := u) rfl trivial
  let v := bSAdd.res.toState u
  have rv : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] u v := SymState.regsPreserved rfl u _
  have v10 : v.getReg .x10 = W a := (rv .x10 (by decide)).trans ((ru .x10 (by decide)).trans h10)
  have v11 : v.getReg .x11 = s.getReg .x11 := (rv .x11 (by decide)).trans (ru .x11 (by decide))
  have st3 := pblk bSStoreU hc (by decide) (s := v) rfl (by
    pev [bSStoreU.res, v10, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav ha8 (by omega)⟩)
  let t := bSStoreU.res.toState v
  have rt : RegsPreserved [.x10] v t := SymState.regsPreserved rfl v _
  have hadd : (v.getReg .x7, v.getReg .x29) = rawAddP (readPair s (W a)) (readPair s (W (a + 16))) := by
    have hu14 : u.getReg .x14 = s.getMem (W a) := by pev [u, bSRead.res, h10]
    have hu15 : u.getReg .x15 = s.getMem (W a + 8#64) := by pev [u, bSRead.res, h10]
    have hu16 : u.getReg .x16 = s.getMem (W (a + 16)) := by pev [u, bSRead.res, h10, bv_ofNat_add]
    have hu17 : u.getReg .x17 = s.getMem (W (a + 16) + 8#64) := by
      pev [u, bSRead.res, h10, bv_ofNat_add]
    change (bSAdd.res.toState u |>.getReg .x7, bSAdd.res.toState u |>.getReg .x29) = _
    pev [bSAdd.res, hu14, hu15, hu16, hu17]
    rfl
  refine ⟨t, (st1.trans st2).trans st3, ?_, ?_, fun x => ?_,
    (ru.trans (c := [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30]) rv (by decide) (by decide)).trans
      rt (by decide) (by decide)⟩
  · pev [t, bSStoreU.res, v10, v11, bv_ofNat_add]
    by_cases e : W (a + 16) = s.getReg .x11 <;> simp [e] <;> rfl
  · pev [t, bSStoreU.res, v10, bv_ofNat_add]
  · have h1 : v.getReg .x7 = (rawAddP (readPair s (W a)) (readPair s (W (a + 16)))).1 := congrArg Prod.fst hadd
    have h2 : v.getReg .x29 = (rawAddP (readPair s (W a)) (readPair s (W (a + 16)))).2 := congrArg Prod.snd hadd
    simp only [t, Result.toState_getMem, bSStoreU.res, memEval, Addr.eval, E.eval, v10, BitVec.add_zero]
    rw [show v.getMem x = s.getMem x from (SymState.memEq_of_nil rfl u _ x).trans (SymState.memEq_of_nil rfl s _ x), h1, h2]

theorem sUpdate_loop (hc : Pa im) : ∀ (ps : List Pair) {s : MachineState} {a : Nat} {p q : Pair},
    s.pc = pcP 57 → s.getReg .x10 = W a → s.getReg .x11 = W (a + 16 * (ps.length + 1)) →
    a % 8 = 0 → a + 16 * (ps.length + 2) ≤ 0x1000000 → Cells s a (p :: q :: ps) →
    ∃ t, Steps im s (25 * (ps.length + 1)) (25 * (ps.length + 1)) t ∧ t.pc = pcP 82 ∧
      Cells t a (updateP (p :: q :: ps)) ∧
      PFr [.x5, .x6, .x7, .x10, .x14, .x15, .x16, .x17, .x28, .x29, .x30] [(a, a + 16 * (ps.length + 1))] s t
  | [], s, a, p, q, hpc, h10, h11, ha8, ha, hcs => by
    obtain ⟨t, st, tp, _, tsp, trg⟩ := sPair_step hc hpc h10 ha8 (by omega)
    rw [Cells] at hcs
    have hq1 : readPair s (W (a + 16)) = q := hcs.2.1
    rw [hcs.1, hq1] at tsp
    obtain ⟨hr, hm⟩ := storePair_out tsp (by omega)
    have tail := hcs.2.frame (by simp; omega) fun x l _ => hm x (by simp; omega)
    refine ⟨t, st, ?_, ⟨hr, tail⟩, trg, hm⟩
    rw [tp, h11]; simp
  | b :: ps, s, a, p, q, hpc, h10, h11, ha8, ha, hcs => by
    obtain ⟨u, st1, up, u10, usp, urg⟩ := sPair_step hc hpc h10 ha8 (by simp at ha; omega)
    rw [Cells] at hcs
    have hq1 : readPair s (W (a + 16)) = q := hcs.2.1
    rw [hcs.1, hq1] at usp
    obtain ⟨hr, hm⟩ := storePair_out usp (by simp at ha; omega)
    have tail := hcs.2.frame (by simp at ha ⊢; omega) fun x l _ => hm x (by simp; omega)
    have hlenb : (b :: ps).length = ps.length + 1 := rfl
    have up' : u.pc = pcP 57 := by
      rw [up, h11, if_neg (by rw [pinj (by omega) (by omega)]; omega)]
    have u11 : u.getReg .x11 = W (a + 16 + 16 * (ps.length + 1)) := by
      rw [urg .x11 (by decide), h11]; congr 1; omega
    obtain ⟨t, st2, tp, tc, tf⟩ := sUpdate_loop hc ps up' u10 u11 (by omega) (by omega) tail
    have hst := st1.trans st2
    rw [show 25 + 25 * (ps.length + 1) = 25 * ((b :: ps).length + 1) by omega] at hst
    refine ⟨t, hst, tp, ⟨?_, tc⟩, ?_⟩
    · unfold readPair
      rw [pmem tf.2 (by omega) (by simp), bv_ofNat_add, pmem tf.2 (by omega) (by simp), ← bv_ofNat_add]
      exact hr
    · exact (PFr.weaken ⟨urg, hm⟩ (fun _ h => h)
        (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * ((b :: ps).length + 1)), by simp, le_rfl, by omega⟩)).trans
        (tf.weaken (fun _ h => h) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * ((b :: ps).length + 1)), by simp, by omega, by omega⟩))

theorem sEmit_loop (hc : Pa im) : ∀ (n : Nat) {s : MachineState} {a : Nat} {ps : List Pair},
    s.pc = pcP 50 → s.getReg .x11 = 0x407d0#64 → s.getReg .x12 = W a →
    s.getReg .x13 = W (a + 16 * (n + 1)) → a % 8 = 0 → 0x50000 ≤ a → a + 16 * (n + 1) ≤ 0x60000 →
    ps.length = 126 → Cells s 0x40000 ps →
    ∃ t, Steps im s (7 + 3133 * n) (7 + 3133 * n) t ∧ t.pc = pcP 83 ∧
      Nodes t a (outputsP (n + 1) ps) ∧ PFr callerClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1))] s t
  | 0, s, a, ps, hpc, _, h12, h13, ha8, _, ha, hlen, hcs => by
    obtain ⟨p, q, l, rfl⟩ : ∃ p q l, ps = p :: q :: l := by
      cases ps with | nil => simp at hlen | cons p ps => cases ps with | nil => simp at hlen | cons q l => exact ⟨p, q, l, rfl⟩
    have st := pblk bSEmit hc (by decide) hpc (by
      pev [bSEmit.res, h12, bv_ofNat_add]
      exact ⟨pav (by omega) (by omega), pav ha8 (by omega)⟩)
    let t := bSEmit.res.toState s
    have hsp : storePair s t (W a) p := fun x => by
      simp only [t, Result.toState_getMem, bSEmit.res, memEval, Addr.eval, E.eval, h12, BitVec.add_zero]
      rw [← hcs.1]; rfl
    obtain ⟨hr, hm⟩ := storePair_out hsp (by omega)
    refine ⟨t, st, ?_, ⟨by rw [hr]; rfl, trivial⟩,
      PFr.weaken ⟨SymState.regsPreserved rfl s _, hm⟩ (fun _ h => h)
        (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * (0 + 1)), by simp, le_rfl, le_rfl⟩)⟩
    pev [t, bSEmit.res, h12, h13, bv_ofNat_add]; simp; rfl
  | n + 1, s, a, ps, hpc, h11, h12, h13, ha8, hlo, ha, hlen, hcs => by
    obtain ⟨p, q, l, rfl⟩ : ∃ p q l, ps = p :: q :: l := by
      cases ps with | nil => simp at hlen | cons p ps => cases ps with | nil => simp at hlen | cons q l => exact ⟨p, q, l, rfl⟩
    have hll : l.length = 124 := by simp at hlen; omega
    have st1 := pblk bSEmit hc (by decide) hpc (by
      pev [bSEmit.res, h12, bv_ofNat_add]
      exact ⟨pav (by omega) (by omega), pav ha8 (by omega)⟩)
    let u := bSEmit.res.toState s
    have hsp : storePair s u (W a) p := fun x => by
      simp only [u, Result.toState_getMem, bSEmit.res, memEval, Addr.eval, E.eval, h12, BitVec.add_zero]
      rw [← hcs.1]; rfl
    obtain ⟨hr, hm⟩ := storePair_out hsp (by omega)
    have ru : RegsPreserved [.x10, .x12, .x14, .x15] s u := SymState.regsPreserved rfl s _
    have up : u.pc = pcP 57 := by
      pev [u, bSEmit.res, h12, h13, bv_ofNat_add]
      rw [if_neg (by rw [beq_iff_eq, pinj (by omega) (by omega)]; omega)]
      rfl
    have u10 : u.getReg .x10 = 0x40000#64 := rfl
    have u11 : u.getReg .x11 = W (0x40000 + 16 * (l.length + 1)) := by rw [ru .x11 (by decide), h11, hll]
    have u12 : u.getReg .x12 = W (a + 16) := by pev [u, bSEmit.res, h12, bv_ofNat_add]
    have u13 : u.getReg .x13 = W (a + 16 + 16 * (n + 1)) := by
      rw [ru .x13 (by decide), h13]; congr 1; omega
    have ucs : Cells u 0x40000 (p :: q :: l) :=
      hcs.frame (by rw [hlen]; decide) fun x _ h2 => hm x (by simp; rw [hlen] at h2; omega)
    obtain ⟨v, st2, vp, vcs, fv⟩ := sUpdate_loop hc l up u10 u11 (by decide) (by rw [hll]; decide) ucs
    rw [hll] at st2 fv
    have st3 := pblk bSBackE hc (by decide) vp trivial
    let w := bSBackE.res.toState v
    have fw : PFr [] [] v w := pfrR rfl rfl _
    have hlen' : (updateP (p :: q :: l)).length = 126 := (updateP_length _).trans hlen
    have wcs : Cells w 0x40000 (updateP (p :: q :: l)) :=
      vcs.frame (by rw [hlen']; decide) fun x _ _ => fw.2 x (by simp)
    obtain ⟨t, st4, tp, tnd, ft⟩ := sEmit_loop hc n (s := w) (a := a + 16) rfl
      ((fw.1 .x11 (by decide)).trans ((fv.1 .x11 (by decide)).trans ((ru .x11 (by decide)).trans h11)))
      ((fw.1 .x12 (by decide)).trans ((fv.1 .x12 (by decide)).trans u12))
      ((fw.1 .x13 (by decide)).trans ((fv.1 .x13 (by decide)).trans u13))
      (by omega) (by omega) (by omega) hlen' wcs
    have hst := ((st1.trans st2).trans st3).trans st4
    change Steps im s (7 + 25 * (124 + 1) + 1 + (7 + 3133 * n)) (7 + 25 * (124 + 1) + 1 + (7 + 3133 * n)) t at hst
    rw [show 7 + 25 * (124 + 1) + 1 + (7 + 3133 * n) = 7 + 3133 * (n + 1) by omega] at hst
    have f1 : PFr callerClob [(0x40000, 0x407e0), (a, a + 16 * (n + 1 + 1))] s u :=
      PFr.weaken ⟨ru, hm⟩ (by decide) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(a, a + 16 * (n + 1 + 1)), by simp, le_rfl, by omega⟩)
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
    refine ⟨t, hst, tp, ⟨?_, tnd⟩, f1.trans fuvt⟩
    have ha0 : readPair t (W a) = p := by
      unfold readPair
      rw [pmem ft.2 (by omega) (by simp; omega), pmem fw.2 (by omega) (by simp),
        pmem fv.2 (by omega) (by simp; omega), bv_ofNat_add,
        pmem ft.2 (by omega) (by simp; omega), pmem fw.2 (by omega) (by simp),
        pmem fv.2 (by omega) (by simp; omega), ← bv_ofNat_add]
      exact hr
    rw [ha0]; rfl

theorem seeds_run (hc : Pa im) {s : MachineState} {seed : BitVec 128} {pos : Nat}
    (hp : pos < 2 ^ 40) (hpc : s.pc = pcP 3) (hpos : s.getMem 0x10e0#64 = W pos) (hsk : SkSeedInMem s seed) :
    PRun im s (ftsSeedsM seed pos) (rowK 14 - 3) D_CALLS fun t seeds =>
      t.pc = pc 51 ∧ SeedsAt t seeds ∧ PFr callerClob seedR s t := by
  obtain ⟨u, st0, ust, fu⟩ := sInit_run hc hpc hpos hsk
  have hlp := PRun.seqFrom (im := im) (s := u) (f := fun i => hQuery (wireBgsPrf pos 14 0 i seed))
    (n := D_CALLS) (i0 := 0) (K := 5) (B := 1) (SPrfLoop s seed pos)
    (fun i xs v _ hi hl inv => sPrf_turn hc hp hi hl inv) ⟨ust, trivial, fu⟩
  unfold ftsSeedsM
  refine PRun.mono (K := 20 + (D_CALLS * 5 + 6420000)) (B := D_CALLS * 1 + 0)
    (PRun.steps st0 le_rfl (PRun.bind hlp (K' := 6420000) (B' := 0) ?_))
    (by unfold rowK SG_D D_CALLS; decide) (by decide) fun _ _ h => h
  rintro v xs ⟨hlen, inv⟩
  have vp := inv.st.pc; rw [if_neg (by omega)] at vp
  have st1 := pblk bSCmpStart hc (by decide) vp trivial
  let w := bSCmpStart.res.toState v
  have fw : PFr callerClob [] v w := pfrR rfl rfl _
  have hhl : (halves xs).length = 126 := by rw [halves_length, hlen]; rfl
  have hne : halves xs ≠ [] := by intro e; rw [e] at hhl; contradiction
  obtain ⟨y, kc, hkc, st2, yp, ycs, fy⟩ := sCompact_loop hc (halves xs) (s := w) (a := 0x40000) (b := 0x40000) (n := 126)
    (by rw [if_neg hne]; rfl) rfl rfl inv.st.x13 (by decide) (by decide) le_rfl (by rw [hhl]) (by decide)
    (inv.cells.frame (by rw [hhl]; decide) fun x _ _ => fw.2 x (by simp))
  have st3 := pblk bSEmitInit hc (by decide) yp trivial
  let z := bSEmitInit.res.toState y
  have fz : PFr callerClob [] y z := pfrR rfl rfl _
  obtain ⟨hcl, hcm, hco⟩ := compactP_spec xs hlen
  change Cells y 0x40000 (compactP xs) at ycs
  obtain ⟨q, st4, qp, qnd, fq⟩ := sEmit_loop hc 2047 (s := z) (a := 0x50000) (ps := compactP xs) rfl rfl rfl rfl
    (by decide) le_rfl (by decide) hcl (ycs.frame (by rw [hcl]; decide) fun x _ _ => fz.2 x (by simp))
  have st6 := pblk bExit hc (by decide) qp trivial
  let t := bExit.res.toState q
  have ft : PFr callerClob seedR q t := pfrR rfl rfl _
  rw [outputsP_eq 2048 _ hco, hcm] at qnd
  have hall : PFr callerClob seedR s t :=
    (((inv.fr.trans (fw.weaken (fun _ h => h) (by simp [PSub]))).trans
      (fy.weaken (fun _ h => h) (by intro r hr'; simp at hr'; subst hr'; exact ⟨(0x40000, 0x60000), by simp [seedR], by decide, by decide⟩))).trans
      (fz.weaken (fun _ h => h) (by simp [PSub]))).trans
      ((fq.weaken (fun _ h => h) (by
        intro r hr'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl <;> exact ⟨(0x40000, 0x60000), by simp [seedR], by decide, by decide⟩)).trans ft)
  have hstep := (((st1.trans st2).trans st3).trans st4).trans st6
  change Steps im v (2 + kc + 4 + (7 + 3133 * 2047) + 1) (2 + kc + 4 + (7 + 3133 * 2047) + 1) t at hstep
  refine (PRun.steps hstep le_rfl (PRun.ret (a := seedRow 2048 (seedDiffs xs))
    ⟨by pev [t, bExit.res]; rfl, fun j hj => ?_, hall⟩)).mono (by rw [hhl] at hkc; omega) le_rfl fun _ _ h => h
  have := dNodes qnd (by rw [seedRow_length]; exact hj)
  have hq : ∀ a, t.getMem a = q.getMem a := fun a =>
    SymState.memEq_of_nil rfl q _ a
  exact ⟨⟨(hq _).trans this.1.1, (hq _).trans this.1.2⟩, this.2⟩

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
-- Yukon P4b / S-PREP-C1-ADD: word 394 jumps to guard's merge at 0x2460.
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
  have hcode : CodeAt im 0x2460 CODE_hash_merge_m := hc.merge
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

pblock bRMask0 84 11
pblock bRMask1 95 2
pblock bRMask1Set 97 2
pblock bRMask2 99 2
pblock bRMask2Set 101 1
pblock bRMaskEnd 102 4

pblock bGrp0 106 2
pblock bGrpMid 108 5
pblock bGrpR1 113 8
pblock bGrpC 121 23

pblock bMPrep 144 4
pblock bMLJump 148 1
pblock bMLCall 149 1
pblock bMLRedC1 150 10
pblock bMLRedC2 160 10
pblock bMLRedC3 170 3
pblock bMLRedC4 173 2
pblock bMLRedC5 175 2
pblock bMLRedC6 177 2
pblock bMLRedC7 179 2
pblock bMLRedC8 181 2
def bMLRedHops : List (Word × BitVec 32) := [(0x4670#64,0xe60fd06f#32),(0x1cf8#64,0x3ec0006f#32),(0x20f0#64,0xb38ff06f#32),(0x1430#64,0x5090206f#32),(0x4140#64,0x0500006f#32),(0x4198#64,0x5f00006f#32),(0x4790#64,0xc9cff06f#32),(0x3c34#64,0xfd1fd06f#32)]
pblock bMLQuot 183 14
pblock bMLBack 197 1
pblock bMLDone 198 1

pblock bSyn0 199 8
pblock bSyn0J 207 1
pblock bSyn1 208 7
pblock bSyn1J 215 1
pblock bSyn2p1 216 7
pblock bSyn2p2 223 1
pblock bMJump 224 1

pblock bBodyA 250 12
pblock bAdd8 273 9
pblock bAdd9 272 10
pblock bBodyB 262 5
pblock bBodyC 267 4
pblock bBodyCJ 271 1
pblock bBodyD 395 14

pblock bRLCall 369 1
pblock bRLC1 370 2
pblock bRLPost 372 7

pblock bGNext 379 2
pblock bGExit 381 2

abbrev rowR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000, 0xf0000), (0x40000, 0x60000)]

def rowMaskExpr (r : Nat) : Word :=
  ((0xffffffffffff3f17#64 >>> (((W r + 18446744073709551614#64 &&& 3#64) <<< 3).toNat % 64)) &&& 255#64)

theorem rowMask_val : ∀ r < 14, 1 ≤ r →
    rowMaskExpr r = W ((smMasks 16).getD r 0) ∧
    (r ≠ 1 → r ≠ 2 → (smMasks 32).getD r 0 = (smMasks 16).getD r 0 ∧
      (smMasks 64).getD r 0 = (smMasks 16).getD r 0) := by
  decide +kernel

theorem smMasks_lt : ∀ U ∈ ([16, 32, 64] : List Nat), ∀ r < 14, (smMasks U).getD r 0 < 256 := by
  decide +kernel

theorem smGroups_shift {p : HTPos} {r : Nat} (h1 : 1 ≤ r) (h2 : r < 14) :
    (W (nOwners p.U r) <<< ((if (W r + 18446744073709551615#64).ult 1#64 then (1 : Word) else 0).toNat % 64)) =
      W (smGroups p.U r) := by
  have hu : p.U = 16 ∨ p.U = 32 ∨ p.U = 64 := by
    unfold HTPos.U; rcases uLog_mem p with h | h | h <;> rw [h] <;> decide
  rcases hu with h | h | h <;> rw [h] <;> (clear * - h1 h2; revert r; decide +kernel)

theorem rowInit_run (hc : Pa im) {s : MachineState} {gd : GoodDigest} {r : Nat}
    (h1 : 1 ≤ r) (h2 : r < 14) (hpc : s.pc = pcP 84)
    (h21 : s.getReg .x21 = W (nOwners gd.pos.U r)) (h22 : s.getReg .x22 = W r)
    (hul : s.getMem 0x1118#64 = W gd.pos.uLog) :
    ∃ u k, k ≤ 21 ∧ Steps im s k k u ∧ u.pc = pcP 106 ∧
      u.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) ∧
      u.getReg .x3 = W (smGroups gd.pos.U r) ∧
      u.getReg .x31 = 0xb0000#64 ∧
      PFr [.x3, .x4, .x5, .x6, .x7, .x31] [] s u := by
  have st0 := pblk bRMask0 hc (by decide) hpc (by pev [bRMask0.res])
  let u0 := bRMask0.res.toState s
  have f0 : PFr [.x4, .x5, .x6, .x7] [] s u0 := pfrR rfl rfl _
  have hm16 := (rowMask_val r h2 h1).1
  have hu0_4' : u0.getReg .x4 = W ((smMasks 16).getD r 0) := by
    pev [u0, bRMask0.res, h22]; exact hm16
  have hu0_21 : u0.getReg .x21 = W (nOwners gd.pos.U r) := (f0.1 .x21 (by decide)).trans h21
  have hu0_22 : u0.getReg .x22 = W r := (f0.1 .x22 (by decide)).trans h22
  have hfinish : ∀ {v : MachineState} {k0 : Nat}, k0 ≤ 17 → Steps im s k0 k0 v → v.pc = pcP 102 →
      v.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) →
      v.getReg .x21 = W (nOwners gd.pos.U r) → v.getReg .x22 = W r →
      PFr [.x4, .x5, .x6, .x7] [] s v →
      ∃ u k, k ≤ 21 ∧ Steps im s k k u ∧ u.pc = pcP 106 ∧
        u.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) ∧
        u.getReg .x3 = W (smGroups gd.pos.U r) ∧
        u.getReg .x31 = 0xb0000#64 ∧
        PFr [.x3, .x4, .x5, .x6, .x7, .x31] [] s u := by
    intro v k0 hk0 stv vp v4 v21 v22 fv
    have stE := pblk bRMaskEnd hc (by decide) vp trivial
    let u := bRMaskEnd.res.toState v
    have fE : PFr [.x3, .x5, .x31] [] v u := pfrR rfl rfl _
    refine ⟨u, k0 + 4, by omega, stv.trans stE, rfl, (fE.1 .x4 (by decide)).trans v4, ?_, rfl,
      (fv.weaken (by decide) (by simp [PSub])).trans (fE.weaken (by decide) (by simp [PSub]))⟩
    pev [u, bRMaskEnd.res, v21, v22]
    exact smGroups_shift h1 h2
  have hp0 : u0.pc = if gd.pos.uLog = 4 then pcP 102 else pcP 95 := by
    pev [u0, bRMask0.res, hul]
    rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> rfl
  rcases uLog_mem gd.pos with hU | hU
  · rw [if_pos hU] at hp0
    have hUeq : gd.pos.U = 16 := by unfold HTPos.U; rw [hU]; rfl
    exact hfinish (by decide) st0 hp0 (by rw [hUeq]; exact hu0_4') hu0_21 hu0_22 f0
  · have hne4 : gd.pos.uLog ≠ 4 := by rcases hU with h | h <;> omega
    rw [if_neg hne4] at hp0
    have hUeq : gd.pos.U = 32 ∨ gd.pos.U = 64 := by unfold HTPos.U; rcases hU with h | h <;> rw [h] <;> decide
    have st1 := pblk bRMask1 hc (by decide) hp0 trivial
    let u1 := bRMask1.res.toState u0
    have f1 : PFr [.x4, .x5, .x6, .x7] [] s u1 := f0.trans (pfrR rfl rfl _)
    have hp1 : u1.pc = if r = 1 then pcP 97 else pcP 99 := by
      pev [u1, bRMask1.res, hu0_22]
      clear * - h1 h2; revert r; decide +kernel
    by_cases hr1 : r = 1
    · rw [if_pos hr1] at hp1
      have st2 := pblk bRMask1Set hc (by decide) hp1 trivial
      let u2 := bRMask1Set.res.toState u1
      have f2 : PFr [.x4, .x5, .x6, .x7] [] s u2 := f1.trans (pfrR rfl rfl _)
      refine hfinish (by decide) ((st0.trans st1).trans st2) rfl ?_ ((f2.1 .x21 (by decide)).trans h21)
        ((f2.1 .x22 (by decide)).trans h22) f2
      subst r; rcases hUeq with h | h <;> rw [h] <;> rfl
    · rw [if_neg hr1] at hp1
      have st2 := pblk bRMask2 hc (by decide) hp1 trivial
      let u2 := bRMask2.res.toState u1
      have f2 : PFr [.x4, .x5, .x6, .x7] [] s u2 := f1.trans (pfrR rfl rfl _)
      have hp2 : u2.pc = if r = 2 then pcP 101 else pcP 102 := by
        pev [u2, bRMask2.res, (f1.1 .x22 (by decide)).trans h22]
        clear * - h1 h2; revert r; decide +kernel
      by_cases hr2 : r = 2
      · rw [if_pos hr2] at hp2
        have st3 := pblk bRMask2Set hc (by decide) hp2 trivial
        let u3 := bRMask2Set.res.toState u2
        have f3 : PFr [.x4, .x5, .x6, .x7] [] s u3 := f2.trans (pfrR rfl rfl _)
        refine hfinish (by decide) (((st0.trans st1).trans st2).trans st3) rfl ?_
          ((f3.1 .x21 (by decide)).trans h21) ((f3.1 .x22 (by decide)).trans h22) f3
        subst r; rcases hUeq with h | h <;> rw [h] <;> rfl
      · rw [if_neg hr2] at hp2
        refine hfinish (by decide) ((st0.trans st1).trans st2) hp2 ?_
          ((f2.1 .x21 (by decide)).trans h21) ((f2.1 .x22 (by decide)).trans h22) f2
        have hsame := (rowMask_val r h2 h1).2 hr1 hr2
        have hu2_4 : u2.getReg .x4 = W ((smMasks 16).getD r 0) := by
          have : u2.getReg .x4 = u0.getReg .x4 :=
            (SymState.regsPreserved (clob := [.x5]) rfl u1 _ .x4 (by decide)).trans
              (SymState.regsPreserved (clob := [.x5]) rfl u0 _ .x4 (by decide))
          exact this.trans hu0_4'
        rcases hUeq with h | h <;> rw [h, hu2_4]
        · rw [hsame.1]
        · rw [hsame.2]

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

theorem groupHead_run (hc : Pa im) {s : MachineState} {gd : GoodDigest} {r g : Nat}
    (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hpc : s.pc = pcP 106) (h4 : s.getReg .x4 = W ((smMasks gd.pos.U).getD r 0))
    (h20 : s.getReg .x20 = W g) (h22 : s.getReg .x22 = W r)
    (hpos : s.getMem 0x10e0#64 = W gd.pos.nat) :
    ∃ u k, k ≤ 33 ∧ Steps im s k k u ∧
      u.pc = (if smMaskedAt gd.pos.U r (g % 512) then pcP 144 else pcP 369) ∧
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
  have f0 : PFr [.x5] [] s u0 := pfrR rfl rfl _
  have hp0 : u0.pc = if r = 1 then pcP 113 else pcP 108 := by
    pev [u0, bGrp0.res, h22]; clear * - h1 h2; revert r; decide +kernel
  have hfinish : ∀ {v : MachineState} {k0 : Nat}, k0 ≤ 10 → Steps im s k0 k0 v → v.pc = pcP 121 →
      v.getReg .x6 = W (g % 2 ^ roundL r) → v.getReg .x7 = W (smOwnerAt r g 0) →
      v.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) →
      PFr [.x5, .x6, .x7, .x30] [] s v →
      ∃ u k, k ≤ 33 ∧ Steps im s k k u ∧
        u.pc = (if smMaskedAt gd.pos.U r (g % 512) then pcP 144 else pcP 369) ∧
        u.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0 ∧
        u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)) ∧
        u.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) ∧
        PFr [.x5, .x6, .x7, .x28, .x29, .x30] [] s u := by
    intro v k0 hk0 stv vp v6 v7 v30 fv
    have stC := pblk bGrpC hc (by decide) vp (by pev [bGrpC.res])
    let u := bGrpC.res.toState v
    have fC : PFr [.x5, .x6, .x7, .x28, .x29] [] v u := pfrR rfl rfl _
    have v4 : v.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) := (fv.1 .x4 (by decide)).trans h4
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
    refine ⟨u, k0 + 23, by omega, stv.trans stC, ?_, ?_, ?_, (fC.1 .x30 (by decide)).trans v30,
      (fv.weaken (by decide) (by simp [PSub])).trans (fC.weaken (by decide) (by simp [PSub]))⟩
    · have h512 : W g &&& 511#64 = W (g % 512) := pand 9 (by omega) (by decide)
      have hcls := smClass_eval (g % 512) (Nat.mod_lt _ (by decide))
      pev [u, bGrpC.res, v4, v20, h512]
      rw [hcls, show (W (smClass (g % 512))).toNat % 64 = (W (smClass (g % 512))).toNat by
        rw [bv_ofNat_toNat_of_lt (by omega)]; omega, mask_testBit_eq hmlt hclt]
      unfold smMaskedAt
      cases ((smMasks gd.pos.U).getD r 0).testBit (smClass (g % 512)) <;> rfl
    · pev [u, bGrpC.res, v6, v22]
      exact hdr_merge_eq h2 hlf
    · pev [u, bGrpC.res, v7, vpos]
      exact word1_or_eq hhp how
  by_cases hr1 : r = 1
  · rw [if_pos hr1] at hp0
    have st1 := pblk bGrpR1 hc (by decide) hp0 trivial
    let v := bGrpR1.res.toState u0
    have fv : PFr [.x5, .x6, .x7, .x30] [] s v :=
      (f0.weaken (by decide) (by simp [PSub])).trans (pfrR rfl rfl _)
    have u0_20 : u0.getReg .x20 = W g := (f0.1 .x20 (by decide)).trans h20
    refine hfinish (by decide) (hst0.trans st1) rfl ?_ ?_ ?_ fv
    · subst r; pev [v, bGrpR1.res, u0_20]; exact pand4 (by omega)
    · subst r; pev [v, bGrpR1.res, u0_20]
      rw [pand9 (by omega), pshr 4 (by omega), pshr 9 (by omega), pshl, bv_ofNat_add]
      unfold smOwnerAt; simp only [ite_true, Nat.mul_zero, Nat.add_zero]
      apply congrArg W; omega
    · subst r; rfl
  · rw [if_neg hr1] at hp0
    have st1 := pblk bGrpMid hc (by decide) hp0 trivial
    let v := bGrpMid.res.toState u0
    have fv : PFr [.x5, .x6, .x7, .x30] [] s v :=
      (f0.weaken (by decide) (by simp [PSub])).trans (pfrR rfl rfl _)
    have u0_20 : u0.getReg .x20 = W g := (f0.1 .x20 (by decide)).trans h20
    have hrl : roundL r = 3 := by unfold roundL; split_ifs <;> omega
    refine hfinish (by decide) (hst0.trans st1) rfl ?_ ?_ ?_ fv
    · pev [v, bGrpMid.res, u0_20]; rw [hrl]; exact pand3 (by omega)
    · pev [v, bGrpMid.res, u0_20]; rw [pshr 3 (by omega)]
      unfold smOwnerAt smOwner; simp [hr1]
    · simp only [if_neg hr1]; rfl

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
    houtNodeChain_spec hc.node u1 rfl ans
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

theorem rawGroup_run (hc : Pa im) {s : MachineState} {gd : GoodDigest} {src r g : Nat}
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

private theorem bML_steps :
    bMLRedC1.res.steps = 10 ∧ bMLRedC1.res.cycles = 16 ∧
    bMLRedC2.res.steps = 10 ∧ bMLRedC2.res.cycles = 16 ∧
    bMLRedC3.res.steps = 3 ∧ bMLRedC3.res.cycles = 3 ∧
    bMLRedC4.res.steps = 2 ∧ bMLRedC4.res.cycles = 8 ∧
    bMLRedC5.res.steps = 2 ∧ bMLRedC5.res.cycles = 2 ∧
    bMLRedC6.res.steps = 2 ∧ bMLRedC6.res.cycles = 2 ∧
    bMLRedC7.res.steps = 2 ∧ bMLRedC7.res.cycles = 2 ∧
    bMLRedC8.res.steps = 2 ∧ bMLRedC8.res.cycles = 2 := by decide

private theorem mlRed_run (hc : Pa im) {s : MachineState} {ans : BitVec 256} {a : Nat}
    (ha8 : a % 8 = 0) (haHi : a + 24 ≤ 0x1000000)
    (hpc : s.pc = pcP 150) (h31 : s.getReg .x31 = W a) (hout : HoutAt s ans) :
    ∃ u, Steps im s 41 59 u ∧ u.pc = pcP 183 ∧
      RegsPreserved lcallClob s u ∧
      u.getReg .x15 = quo135 (wordAt ans 192 >>> 41) ∧
      u.getReg .x16 = quo135 (dig1 (wordAt ans 128) (wordAt ans 192)) ∧
      u.getReg .x17 = quo135 (dig0 (dig1 (wordAt ans 128) (wordAt ans 192)) (wordAt ans 128) (wordAt ans 64)) ∧
      ∀ x, u.getMem x =
        if x = W a + 16#64 then (limbs (mergeNodeOf ans)).h
        else if x = W a + 8#64 then (limbs (mergeNodeOf ans)).m
        else if x = W a + 0#64 then (limbs (mergeNodeOf ans)).l
        else s.getMem x := by
  have jhop : ∀ {pc dst : Word} {w : BitVec 32} {st : MachineState},
      CodeAt im pc [w] → st.pc = pc →
      (∃ d, decodeInstruction w = some (.base (.JAL .x0 d)) ∧ pc + signExtend21 d = dst) →
      Steps im st 1 1 (st.setPC dst) := by
    intro pc dst w st hcw hpc ⟨d, hd, hdst⟩
    have hf := (CodeAt.fetch_at hcw 0 w rfl st (by simpa using hpc)).trans hd
    have hs := Steps.of_j hf
    rwa [hpc, hdst] at hs
  have hw0 : s.getMem 0x1040#64 = wordAt ans 0 := hout 0 (by decide)
  have hw1 : s.getMem 0x1048#64 = wordAt ans 64 := hout 1 (by decide)
  have hw2 : s.getMem 0x1050#64 = wordAt ans 128 := hout 2 (by decide)
  have hw3 : s.getMem 0x1058#64 = wordAt ans 192 := hout 3 (by decide)
  have step1 : ∃ u1, Steps im s 10 16 u1 ∧ u1.pc = pcP 150 + 40#64 ∧ RegsPreserved lcallClob s u1 ∧
      (∀ x, u1.getMem x = s.getMem x) ∧ u1.getReg .x7 = 135#64 ∧ u1.getReg .x10 = wordAt ans 0 ∧
      u1.getReg .x11 = wordAt ans 64 ∧ u1.getReg .x12 = wordAt ans 128 ∧ u1.getReg .x13 = wordAt ans 192 ∧
      u1.getReg .x14 = rv64_remu (wordAt ans 192 >>> 41) 135#64 <<< 56 ∧ u1.getReg .x15 = quo135 (wordAt ans 192 >>> 41) := by
    have st := pblk bMLRedC1 hc (by decide) hpc (by pev [bMLRedC1.res])
    have hs := bML_steps
    refine ⟨bMLRedC1.res.toState s, Steps.of_eq st hs.1 hs.2.1, rfl, SymState.regsPreserved rfl s _,
      fun _ => rfl, rfl, by pev [bMLRedC1.res, hw0], by pev [bMLRedC1.res, hw1], by pev [bMLRedC1.res, hw2],
      by pev [bMLRedC1.res, hw3],
      by simp only [Result.toState_getReg, bMLRedC1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hw3]; rfl,
      by simp only [Result.toState_getReg, bMLRedC1.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hw3]; rfl⟩
  obtain ⟨u1, stC1, u1pc, r1, m1, u1_7, u1_10, u1_11, u1_12, u1_13, u1_14, u1_15⟩ := step1
  have stJ1 := jhop (st := u1) (dst := pcP 160) (CodeAt.sub hc.h1 11 1 (by decide)) u1pc ⟨_, rfl, rfl⟩
  have step2 : ∃ u2, Steps im (u1.setPC (pcP 160)) 10 16 u2 ∧ u2.pc = pcP 160 + 40#64 ∧
      RegsPreserved lcallClob u1 u2 ∧ (∀ x, u2.getMem x = s.getMem x) ∧
      u2.getReg .x7 = 135#64 ∧ u2.getReg .x10 = wordAt ans 0 ∧ u2.getReg .x11 = wordAt ans 64 ∧
      u2.getReg .x14 = rv64_remu (dig1 (wordAt ans 128) (wordAt ans 192)) 135#64 <<< 56 ∧
      u2.getReg .x15 = quo135 (wordAt ans 192 >>> 41) ∧
      u2.getReg .x16 = quo135 (dig1 (wordAt ans 128) (wordAt ans 192)) ∧
      u2.getReg .x17 = wordAt ans 128 <<< 15 >>> 8 := by
    have st := pblk bMLRedC2 hc (by decide) (s := u1.setPC (pcP 160)) rfl trivial
    have hs := bML_steps
    have hreg : RegsPreserved lcallClob u1 (bMLRedC2.res.toState (u1.setPC (pcP 160))) := SymState.regsPreserved rfl _ _
    refine ⟨bMLRedC2.res.toState (u1.setPC (pcP 160)), Steps.of_eq st hs.2.2.1 hs.2.2.2.1, rfl, hreg,
      fun x => (m1 x), u1_7, u1_10, u1_11,
      by simp only [Result.toState_getReg, bMLRedC2.res, RegFile.get, E.eval, BinOp.eval,
           show (u1.setPC (pcP 160)).getReg .x7 = _ from u1_7,
           show (u1.setPC (pcP 160)).getReg .x12 = _ from u1_12,
           show (u1.setPC (pcP 160)).getReg .x13 = _ from u1_13,
           show (u1.setPC (pcP 160)).getReg .x14 = _ from u1_14]; rfl,
      u1_15,
      by simp only [Result.toState_getReg, bMLRedC2.res, RegFile.get, E.eval, BinOp.eval,
           show (u1.setPC (pcP 160)).getReg .x7 = _ from u1_7,
           show (u1.setPC (pcP 160)).getReg .x12 = _ from u1_12,
           show (u1.setPC (pcP 160)).getReg .x13 = _ from u1_13,
           show (u1.setPC (pcP 160)).getReg .x14 = _ from u1_14]; rfl,
      by simp only [Result.toState_getReg, bMLRedC2.res, RegFile.get, E.eval, BinOp.eval,
           show (u1.setPC (pcP 160)).getReg .x12 = _ from u1_12]; rfl⟩
  obtain ⟨u2, stC2, u2pc, r2, m2, u2_7, u2_10, u2_11, u2_14, u2_15, u2_16, u2_17⟩ := step2
  have stJ2 := jhop (st := u2) (dst := pcP 170) (CodeAt.sub hc.h2 10 1 (by decide)) u2pc ⟨_, rfl, rfl⟩
  have step3 : ∃ u3, Steps im (u2.setPC (pcP 170)) 3 3 u3 ∧ u3.pc = pcP 170 + 12#64 ∧
      RegsPreserved lcallClob u2 u3 ∧ (∀ x, u3.getMem x = s.getMem x) ∧
      u3.getReg .x7 = 135#64 ∧ u3.getReg .x10 = wordAt ans 0 ∧ u3.getReg .x11 = wordAt ans 64 ∧
      u3.getReg .x14 = dig0 (dig1 (wordAt ans 128) (wordAt ans 192)) (wordAt ans 128) (wordAt ans 64) ∧
      u3.getReg .x15 = quo135 (wordAt ans 192 >>> 41) ∧
      u3.getReg .x16 = quo135 (dig1 (wordAt ans 128) (wordAt ans 192)) := by
    have st := pblk bMLRedC3 hc (by decide) (s := u2.setPC (pcP 170)) rfl trivial
    have hs := bML_steps
    refine ⟨bMLRedC3.res.toState (u2.setPC (pcP 170)), Steps.of_eq st hs.2.2.2.2.1 hs.2.2.2.2.2.1, rfl,
      SymState.regsPreserved rfl _ _, fun x => (m2 x), u2_7, u2_10, u2_11,
      by simp only [Result.toState_getReg, bMLRedC3.res, RegFile.get, E.eval, BinOp.eval,
           show (u2.setPC (pcP 170)).getReg .x11 = _ from u2_11,
           show (u2.setPC (pcP 170)).getReg .x14 = _ from u2_14,
           show (u2.setPC (pcP 170)).getReg .x17 = _ from u2_17]; rfl,
      u2_15, u2_16⟩
  obtain ⟨u3, stC3, u3pc, r3, m3, u3_7, u3_10, u3_11, u3_14, u3_15, u3_16⟩ := step3
  have stJ3 := jhop (st := u3) (dst := pcP 173) (CodeAt.sub hc.h3 3 1 (by decide)) u3pc ⟨_, rfl, rfl⟩
  have step4 : ∃ u4, Steps im (u3.setPC (pcP 173)) 2 8 u4 ∧ u4.pc = pcP 173 + 8#64 ∧
      RegsPreserved lcallClob u3 u4 ∧ (∀ x, u4.getMem x = s.getMem x) ∧
      u4.getReg .x10 = wordAt ans 0 ∧ u4.getReg .x11 = wordAt ans 64 ∧
      u4.getReg .x14 = rv64_remu (dig0 (dig1 (wordAt ans 128) (wordAt ans 192)) (wordAt ans 128) (wordAt ans 64)) 135#64 ∧
      u4.getReg .x15 = quo135 (wordAt ans 192 >>> 41) ∧
      u4.getReg .x16 = quo135 (dig1 (wordAt ans 128) (wordAt ans 192)) ∧
      u4.getReg .x17 = quo135 (dig0 (dig1 (wordAt ans 128) (wordAt ans 192)) (wordAt ans 128) (wordAt ans 64)) := by
    have st := pblk bMLRedC4 hc (by decide) (s := u3.setPC (pcP 173)) rfl trivial
    have hs := bML_steps
    refine ⟨bMLRedC4.res.toState (u3.setPC (pcP 173)), Steps.of_eq st hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1, rfl,
      SymState.regsPreserved rfl _ _, fun x => (m3 x), u3_10, u3_11,
      by simp only [Result.toState_getReg, bMLRedC4.res, RegFile.get, E.eval, BinOp.eval,
           show (u3.setPC (pcP 173)).getReg .x7 = _ from u3_7,
           show (u3.setPC (pcP 173)).getReg .x14 = _ from u3_14],
      u3_15, u3_16,
      by simp only [Result.toState_getReg, bMLRedC4.res, RegFile.get, E.eval, BinOp.eval,
           show (u3.setPC (pcP 173)).getReg .x7 = _ from u3_7,
           show (u3.setPC (pcP 173)).getReg .x14 = _ from u3_14]; rfl⟩
  obtain ⟨u4, stC4, u4pc, r4, m4, u4_10, u4_11, u4_14, u4_15, u4_16, u4_17⟩ := step4
  have stJ4 := jhop (st := u4) (dst := pcP 175) (CodeAt.sub hc.h4 2 1 (by decide)) u4pc ⟨_, rfl, rfl⟩
  have step5 : ∃ u5, Steps im (u4.setPC (pcP 175)) 2 2 u5 ∧ u5.pc = pcP 175 + 8#64 ∧
      RegsPreserved lcallClob u4 u5 ∧ (∀ x, u5.getMem x = s.getMem x) ∧
      u5.getReg .x10 = wordAt ans 0 ∧ u5.getReg .x11 = wordAt ans 64 <<< 7 >>> 7 ∧
      u5.getReg .x14 = u4.getReg .x14 ∧ u5.getReg .x15 = u4.getReg .x15 ∧
      u5.getReg .x16 = u4.getReg .x16 ∧ u5.getReg .x17 = u4.getReg .x17 := by
    have st := pblk bMLRedC5 hc (by decide) (s := u4.setPC (pcP 175)) rfl trivial
    have hs := bML_steps
    refine ⟨bMLRedC5.res.toState (u4.setPC (pcP 175)), Steps.of_eq st hs.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.1, rfl,
      SymState.regsPreserved rfl _ _, fun x => (m4 x), u4_10,
      by simp only [Result.toState_getReg, bMLRedC5.res, RegFile.get, E.eval, BinOp.eval,
           show (u4.setPC (pcP 175)).getReg .x11 = _ from u4_11]; rfl,
      rfl, rfl, rfl, rfl⟩
  obtain ⟨u5, stC5, u5pc, r5, m5, u5_10, u5_11, u5_14, u5_15, u5_16, u5_17⟩ := step5
  have stJ5 := jhop (st := u5) (dst := pcP 177) (CodeAt.sub hc.h5 2 1 (by decide)) u5pc ⟨_, rfl, rfl⟩
  have hred := (red56_spec ans).1
  have step6 : ∃ u6, Steps im (u5.setPC (pcP 177)) 2 2 u6 ∧ u6.pc = pcP 177 + 8#64 ∧
      RegsPreserved lcallClob u5 u6 ∧ (∀ x, u6.getMem x = s.getMem x) ∧
      u6.getReg .x10 = (limbs (mergeNodeOf ans)).l ∧ u6.getReg .x11 = (limbs (mergeNodeOf ans)).m ∧
      u6.getReg .x14 = u4.getReg .x14 ∧ u6.getReg .x15 = u4.getReg .x15 ∧
      u6.getReg .x16 = u4.getReg .x16 ∧ u6.getReg .x17 = u4.getReg .x17 := by
    have st := pblk bMLRedC6 hc (by decide) (s := u5.setPC (pcP 177)) rfl trivial
    have hs := bML_steps
    refine ⟨bMLRedC6.res.toState (u5.setPC (pcP 177)), Steps.of_eq st hs.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.1, rfl,
      SymState.regsPreserved rfl _ _, fun x => (m5 x),
      u5_10.trans (congrArg Trio.l hred),
      by simp only [Result.toState_getReg, bMLRedC6.res, RegFile.get, E.eval, BinOp.eval,
           show (u5.setPC (pcP 177)).getReg .x11 = _ from u5_11,
           show (u5.setPC (pcP 177)).getReg .x14 = _ from u5_14, u4_14]; exact congrArg Trio.m hred,
      u5_14, u5_15, u5_16, u5_17⟩
  obtain ⟨u6, stC6, u6pc, r6, m6, u6_10, u6_11, u6_14, u6_15, u6_16, u6_17⟩ := step6
  have stJ6 := jhop (st := u6) (dst := pcP 179) (CodeAt.sub hc.h6 2 1 (by decide)) u6pc ⟨_, rfl, rfl⟩
  have u6_31 : u6.getReg .x31 = W a :=
    (r6 .x31 (by decide)).trans ((r5 .x31 (by decide)).trans ((r4 .x31 (by decide)).trans
      ((r3 .x31 (by decide)).trans ((r2 .x31 (by decide)).trans ((r1 .x31 (by decide)).trans h31)))))
  have step7 : ∃ u7, Steps im (u6.setPC (pcP 179)) 2 2 u7 ∧ u7.pc = pcP 179 + 8#64 ∧
      RegsPreserved lcallClob u6 u7 ∧ u7.getReg .x31 = W a ∧
      u7.getReg .x11 = (limbs (mergeNodeOf ans)).m ∧ u7.getReg .x14 = (limbs (mergeNodeOf ans)).h ∧
      u7.getReg .x15 = u6.getReg .x15 ∧ u7.getReg .x16 = u6.getReg .x16 ∧ u7.getReg .x17 = u6.getReg .x17 ∧
      ∀ x, u7.getMem x = if x = W a + 0#64 then (limbs (mergeNodeOf ans)).l else s.getMem x := by
    have st := pblk bMLRedC7 hc (by decide) (s := u6.setPC (pcP 179)) rfl (by
      pev [bMLRedC7.res, show (u6.setPC (pcP 179)).getReg .x31 = W a from u6_31, BitVec.add_zero]
      exact pav (by omega) (by omega))
    have hs := bML_steps
    refine ⟨bMLRedC7.res.toState (u6.setPC (pcP 179)),
      Steps.of_eq st hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1, rfl,
      SymState.regsPreserved rfl _ _, (SymState.regsPreserved rfl _ _ : RegsPreserved lcallClob (u6.setPC (pcP 179)) _) .x31 (by decide) |>.trans u6_31,
      u6_11,
      by simp only [Result.toState_getReg, bMLRedC7.res, RegFile.get, E.eval, BinOp.eval,
           show (u6.setPC (pcP 179)).getReg .x14 = _ from u6_14, u4_14]; exact congrArg Trio.h hred,
      rfl, rfl, rfl,
      fun x => by
        simp only [Result.toState_getMem, bMLRedC7.res, memEval, Addr.eval, E.eval, MachineState.getMem_setPC,
          show (u6.setPC (pcP 179)).getReg .x31 = W a from u6_31,
          show (u6.setPC (pcP 179)).getReg .x10 = _ from u6_10, m6]⟩
  obtain ⟨u7, stC7, u7pc, r7, u7_31, u7_11, u7_14, u7_15, u7_16, u7_17, m7⟩ := step7
  have stJ7 := jhop (st := u7) (dst := pcP 181) (CodeAt.sub hc.h7 2 1 (by decide)) u7pc ⟨_, rfl, rfl⟩
  have stC8 := pblk bMLRedC8 hc (by decide) (s := u7.setPC (pcP 181)) rfl (by
    pev [bMLRedC8.res, show (u7.setPC (pcP 181)).getReg .x31 = W a from u7_31, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  have hs := bML_steps
  let u8 := bMLRedC8.res.toState (u7.setPC (pcP 181))
  have stC8' : Steps im (u7.setPC (pcP 181)) 2 2 u8 := Steps.of_eq stC8 (by exact bML_steps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by exact bML_steps.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have stHop := jhop (st := u8) (dst := pcP 183) (CodeAt.sub hc.h8 2 1 (by decide)) rfl ⟨_, rfl, rfl⟩
  have r8 : RegsPreserved lcallClob u7 u8 := SymState.regsPreserved rfl _ _
  refine ⟨u8.setPC (pcP 183), Steps.of_eq (((((((((((((((stC1.trans stJ1).trans stC2).trans stJ2).trans stC3).trans stJ3).trans
    stC4).trans stJ4).trans stC5).trans stJ5).trans stC6).trans stJ6).trans stC7).trans stJ7).trans stC8').trans stHop) (by decide) (by decide),
    rfl, fun r hr => (r8 r hr).trans ((r7 r hr).trans ((r6 r hr).trans ((r5 r hr).trans ((r4 r hr).trans ((r3 r hr).trans ((r2 r hr).trans (r1 r hr))))))),
    (show (u8.setPC (pcP 183)).getReg .x15 = u7.getReg .x15 from rfl).trans (u7_15.trans (u6_15.trans u4_15)),
    (show (u8.setPC (pcP 183)).getReg .x16 = u7.getReg .x16 from rfl).trans (u7_16.trans (u6_16.trans u4_16)),
    (show (u8.setPC (pcP 183)).getReg .x17 = u7.getReg .x17 from rfl).trans (u7_17.trans (u6_17.trans u4_17)),
    fun x => by
      simp only [u8, MachineState.getMem_setPC, Result.toState_getMem, bMLRedC8.res, memEval, Addr.eval, E.eval,
        show (u7.setPC (pcP 181)).getReg .x31 = W a from u7_31,
        show (u7.setPC (pcP 181)).getReg .x11 = _ from u7_11,
        show (u7.setPC (pcP 181)).getReg .x14 = _ from u7_14, m7]⟩

theorem mlane_body (hc : Pa im) {s : MachineState} {ans : BitVec 256} {pos r g j U : Nat}
    (hp : pos < 2 ^ 40) (h1 : 1 ≤ r) (h2 : r < 14) (hU : U = 16 ∨ U = 32 ∨ U = 64)
    (hg : g < smGroups U r) (hj3 : 3 ≤ j) (hj : j < 8) (hpc : s.pc = pcP 150)
    (hout : HoutAt s ans) (h29 : s.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g j)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g + 32 * j)) :
    ∃ t, Steps im s 56 74 t ∧
      t.pc = (if j + 1 < 8 then pcP 148 else pcP 199) ∧
      (j + 1 < 8 → t.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g (j + 1)))) ∧
      t.getReg .x31 = W (0xb0000 + 256 * g + 32 * (j + 1)) ∧
      PNd t (0xb0000 + 256 * g + 32 * j) (mergeNodeOf ans) ∧
      readPair t (W (0x40000 + 32 * j)) = rq56 ans ∧
      PFr laneClob [(0xb0000 + 256 * g + 32 * j, 0xb0000 + 256 * g + 32 * j + 24),
        (0x40000 + 32 * j, 0x40000 + 32 * j + 16)] s t := by
  have hgB : g < 1024 := lt_of_lt_of_le hg (by
    unfold smGroups nOwners; rcases hU with rfl | rfl | rfl <;> split_ifs <;> omega)
  have haddr : 0xb0000 + 256 * g + 32 * j + 24 ≤ 0xf0000 := by omega
  obtain ⟨u, st1Hop, hupc, ru, hu15, hu16, hu17, hm1⟩ := mlRed_run hc (by omega) (by omega) hpc h31 hout
  have hne : ∀ {p q : Nat}, p < 2 ^ 64 → q < 2 ^ 64 → p ≠ q → W p ≠ W q := fun hp hq hn e => hn (by
    have := congrArg BitVec.toNat e; rwa [bv_ofNat_toNat_of_lt hp, bv_ofNat_toNat_of_lt hq] at this)
  have ndu : PNd u (0xb0000 + 256 * g + 32 * j) (mergeNodeOf ans) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hm1, show W (0xb0000 + 256 * g + 32 * j) + 16#64 = W (0xb0000 + 256 * g + 32 * j + 16) from bv_ofNat_add _ _,
          show W (0xb0000 + 256 * g + 32 * j) + 8#64 = W (0xb0000 + 256 * g + 32 * j + 8) from bv_ofNat_add _ _,
          BitVec.add_zero, if_neg (hne (by omega) (by omega) (by omega)), if_neg (hne (by omega) (by omega) (by omega)), if_pos rfl]; rfl
    · rw [hm1, show W (0xb0000 + 256 * g + 32 * j) + 16#64 = W (0xb0000 + 256 * g + 32 * j + 16) from bv_ofNat_add _ _,
          show W (0xb0000 + 256 * g + 32 * j) + 8#64 = W (0xb0000 + 256 * g + 32 * j + 8) from bv_ofNat_add _ _,
          if_neg (hne (by omega) (by omega) (by omega)), if_pos rfl]; rfl
    · rw [hm1, show W (0xb0000 + 256 * g + 32 * j) + 16#64 = W (0xb0000 + 256 * g + 32 * j + 16) from bv_ofNat_add _ _,
          if_pos rfl]; rfl
  have mu : MemEqOutside [(0xb0000 + 256 * g + 32 * j, 0xb0000 + 256 * g + 32 * j + 24)] s u := by
    intro x hx
    have ho := hx _ List.mem_cons_self
    rw [hm1, show W (0xb0000 + 256 * g + 32 * j) + 16#64 = W (0xb0000 + 256 * g + 32 * j + 16) from bv_ofNat_add _ _,
        show W (0xb0000 + 256 * g + 32 * j) + 8#64 = W (0xb0000 + 256 * g + 32 * j + 8) from bv_ofNat_add _ _,
        BitVec.add_zero]
    rw [if_neg (fun e => by rw [e, bv_ofNat_toNat_of_lt (by omega)] at ho; omega),
        if_neg (fun e => by rw [e, bv_ofNat_toNat_of_lt (by omega)] at ho; omega),
        if_neg (fun e => by rw [e, bv_ofNat_toNat_of_lt (by omega)] at ho; omega)]
  have u29 : u.getReg .x29 = W (bgsWord1 pos 0 (smOwnerAt r g j)) := (ru .x29 (by decide)).trans h29
  have u30 : u.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) := (ru .x30 (by decide)).trans h30
  have u31 : u.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) := (ru .x31 (by decide)).trans h31
  have hqptr : (W (0xb0000 + 256 * g + 32 * j) &&& 255#64) + 0x40000#64 = W (0x40000 + 32 * j) := by
    rw [pand8 (by omega), bv_ofNat_add]; apply congrArg W; omega
  have hqptr8 : (W (0xb0000 + 256 * g + 32 * j) &&& 255#64) + 0x40008#64 = W (0x40000 + 32 * j + 8) := by
    rw [pand8 (by omega), bv_ofNat_add]; apply congrArg W; omega
  have st2 := pblk bMLQuot hc (by decide) (s := u) hupc (by
    pev [bMLQuot.res, u31, hqptr, hqptr8, bv_ofNat_add]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  let t0 := bMLQuot.res.toState u
  have rt0 : RegsPreserved [.x5, .x6, .x15, .x16, .x17, .x29, .x31] u t0 := SymState.regsPreserved rfl u _
  have hsp : storePair u t0 (W (0x40000 + 32 * j)) (rq56 ans) := fun x => by
    simp only [t0, Result.toState_getMem, bMLQuot.res, memEval, Addr.eval, E.eval, BinOp.eval, u31, hqptr, hqptr8,
      hu15, hu16, hu17, BitVec.add_zero]
    rw [show W (0x40000 + 32 * j) + 8#64 = W (0x40000 + 32 * j + 8) from bv_ofNat_add _ _]
    rfl
  obtain ⟨hrq, mt0⟩ := storePair_out hsp (by omega)
  have ht0pc : t0.pc = if j + 1 < 8 then pcP 197 else pcP 198 := by
    pev [t0, bMLQuot.res, u31, bv_ofNat_add]
    rw [pand8 (by omega)]
    have hmod : (0xb0000 + 256 * g + 32 * j + 32) % 256 = (32 * (j + 1)) % 256 := by omega
    rw [hmod]
    interval_cases j <;> rfl
  have st3 : ∃ t, Steps im t0 1 1 t ∧ t.pc = (if j + 1 < 8 then pcP 148 else pcP 199) ∧
      RegsPreserved [] t0 t ∧ ∀ a, t.getMem a = t0.getMem a := by
    by_cases hlt : j + 1 < 8
    · rw [if_pos hlt] at ht0pc ⊢
      exact ⟨_, pblk bMLBack hc (by decide) ht0pc trivial, rfl, SymState.regsPreserved rfl t0 _,
        SymState.memEq_of_nil rfl t0 _⟩
    · rw [if_neg hlt] at ht0pc ⊢
      exact ⟨_, pblk bMLDone hc (by decide) ht0pc trivial, rfl, SymState.regsPreserved rfl t0 _,
        SymState.memEq_of_nil rfl t0 _⟩
  obtain ⟨t, stEnd, htpc, rtE, mtE⟩ := st3
  have mtE0 : MemEqOutside [] t0 t := fun a _ => mtE a
  refine ⟨t, (st1Hop.trans st2).trans stEnd, htpc, fun hlt => ?_, ?_,
    (ndu.frame mt0 (by omega) (by simp; omega)).frame mtE0 (by omega) (by simp),
    (readPair_frame mtE0 (by omega) (by simp)).trans hrq,
    ru.trans (rt0.trans rtE (fun _ h => h) (by decide)) (by decide) (by decide), ?_⟩
  · rw [rtE .x29 (by decide)]; pev [t0, bMLQuot.res, u29, u30]
    exact bgsWord1_step hp h1 h2 hU hg (by omega)
  · rw [rtE .x31 (by decide)]; pev [t0, bMLQuot.res, u31, bv_ofNat_add]; apply congrArg W; omega
  · intro a ha
    rw [mtE a, mt0 a (by simp at ha ⊢; exact ha.2), mu a (by simp at ha ⊢; exact ha.1)]

theorem maskedLanes_run (hc : Pa im) {s : MachineState} {gd : GoodDigest} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 144) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g)
    (h28 : s.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0)
    (h29 : s.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) :
    let lf := g % 2 ^ roundL r
    PRun im s (seqM (fun j => hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2)) 5 3)
      (4 + 5 * 108) 5 fun t hs =>
        hs.length = 5 ∧ t.pc = pcP 199 ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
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
  have stP := pblk bMPrep hc (by decide) hpc trivial
  let u0 := bMPrep.res.toState s
  have f0 : PFr laneClob mgR s u0 := (pfrR (cl := [.x5, .x29, .x31]) rfl rfl []).weaken (by decide) (by simp [PSub])
  have u0_29 : u0.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 3)) := by
    pev [u0, bMPrep.res, h29, h30]; exact bgsWord1_plus3 hhp h1 h2 hU hg
  have u0_31 : u0.getReg .x31 = W (0xb0000 + 256 * g + 32 * 3) := by
    pev [u0, bMPrep.res, h31, bv_ofNat_add]
  let Inv (j : Nat) (hs : List (BitVec 256)) (u : MachineState) : Prop :=
    u.pc = (if j < 8 then pcP 148 else pcP 199) ∧
    (j < 8 → u.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g j))) ∧
    u.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) ∧
    (∀ k, 3 ≤ k → k < j →
      PNd u (0xb0000 + 256 * g + 32 * k) (mergeNodeOf (hs.getD (k - 3) 0)) ∧
      readPair u (W (0x40000 + 32 * k)) = rq56 (hs.getD (k - 3) 0)) ∧
    PFr laneClob mgR s u
  have hlp := PRun.seqFrom (im := im) (s := u0)
    (f := fun j => hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2))
    (n := 5) (i0 := 3) (K := 108) (B := 1) Inv (fun j hs u hj3 hj hlen hI => by
      obtain ⟨up, u29, u31, und, fu⟩ := hI
      rw [if_pos hj] at up
      have stJ := pblk bMLJump hc (by decide) up trivial
      have stC := pblk bMLCall hc (by decide) (s := bMLJump.res.toState u) rfl trivial
      let v := bMLCall.res.toState (bMLJump.res.toState u)
      have stJC : Steps im u 2 2 v := stJ.trans stC
      have fvJ : PFr [] [] u (bMLJump.res.toState u) := pfrR rfl rfl _
      have fvC : PFr [.x1] [] (bMLJump.res.toState u) v := pfrR rfl rfl _
      have fv0 : PFr [.x1] [] u v := (fvJ.weaken (by decide) (by simp [PSub])).trans fvC
      have fv : PFr laneClob mgR u v := fv0.weaken (by decide) (by simp [PSub])
      have fsv := fu.trans fv
      have vtp1 : PNd v (src + 64 * (g % 512)) tp.1 :=
        ht1.frame fsv.2 (by omega) (by intro q hq; simp only [mgR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      have vtp2 : PNd v (src + 64 * (g % 512) + 32) tp.2 :=
        ht2.frame fsv.2 (by omega) (by intro q hq; simp only [mgR, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> omega)
      have hlc := lcall_run hc (s := v) (R := pcP 150) rfl (by pev [v, bMLCall.res]; decide) hsrc
        ((fsv.1 .x8 (by decide)).trans h8) ((fsv.1 .x20 (by decide)).trans h20) hgB vtp1 vtp2
        ((fsv.1 .x28 (by decide)).trans h28) ((fv0.1 .x29 (by decide)).trans (u29 hj))
      exact (PRun.steps stJC le_rfl (PRun.andThen (c := 74) hlc fun w ans ⟨wp, wout, fw⟩ => by
        have fw' : PFr laneClob mgR v w := fw.weaken (by decide) (by
          intro q hq; simp at hq; subst hq; exact ⟨(0x1000, 0x1060), by simp [mgR], le_rfl, le_rfl⟩)
        have hbw29 : w.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g j)) :=
          (fw.1 .x29 (by decide)).trans ((fv0.1 .x29 (by decide)).trans (u29 hj))
        have hbw30 : w.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48) :=
          (fw.1 .x30 (by decide)).trans ((fsv.1 .x30 (by decide)).trans h30)
        have hbw31 : w.getReg .x31 = W (0xb0000 + 256 * g + 32 * j) :=
          (fw.1 .x31 (by decide)).trans ((fv0.1 .x31 (by decide)).trans u31)
        obtain ⟨t, stb, tp', t29, t31, tnd, trq, ft⟩ :=
          mlane_body hc hhp h1 h2 hU hg hj3 hj wp wout hbw29 hbw30 hbw31
        have ft' : PFr laneClob mgR w t := ft.weaken (fun _ h => h) (by
          intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact ⟨(0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), by simp [mgR], by omega, by omega⟩
          · exact ⟨(0x40000, 0x40100), by simp [mgR], by omega, by omega⟩)
        refine ⟨t, 56, by decide, stb, tp', t29, t31, fun k hk3 hk => ?_, (fsv.trans fw').trans ft'⟩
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

/-- Yukon P1a + P4b / S-PREP-C1-ADD: shared mul-add-reduce body calling 10-word `add192` via `jal x30`
at `pcP 250..281` + `pcP 395..408`. -/
theorem body_run (hc : Pa im) {s : MachineState} {R m K : Word} {sh t g bNeg aPtr outPtr : Nat}
    {qb : Pair} {xb xa : Trio} {nd : Node}
    (hg : g < 1024)
    (hb8 : bNeg % 8 = 0) (hbLo : 32 ≤ bNeg) (hbHi : bNeg ≤ 256)
    (ha8 : aPtr % 8 = 0) (haHi : aPtr + 24 ≤ 0x1000000)
    (ho8 : outPtr % 8 = 0) (hoHi : outPtr + 24 ≤ 0x1000000)
    (hshLt : sh < 64) (hsh1 : (W sh).toNat % 64 = sh) (hsh2 : (0#64 - W sh).toNat % 64 = t)
    (hpc : s.pc = pcP 250) (h1 : s.getReg .x1 &&& ~~~1#64 = R)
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
    ∃ u, Steps im s 65 74 u ∧ u.pc = R ∧ PNd u outPtr nd ∧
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
  have stA0 := pblk bBodyA hc (by decide) hpc (by
    pev [bBodyA.res, h5, h17, hqPtr, hqPtr8]
    exact ⟨pav (by omega) (by omega), pav (by omega) (by omega)⟩)
  let u1a := bBodyA.res.toState s
  have stA1 := pblk bAdd8 hc (by decide) (s := u1a) rfl trivial
  let u1 := bAdd8.res.toState u1a
  have stA := stA0.trans stA1
  have f1 : PFr bodyClob [] s u1 := (pfrR rfl rfl _).trans (pfrR rfl rfl _)
  have m1 : ∀ x, u1.getMem x = s.getMem x := fun x => (SymState.memEq_of_nil rfl u1a _ x).trans (SymState.memEq_of_nil rfl s _ x)
  have u1_pc : u1.pc = pcP 262 := by pev [u1, u1a, bAdd8.res, bBodyA.res]; decide
  have hsh1' : sh % 18446744073709551616 % 64 = sh := by omega
  have ha1 : (u1.getReg .x13, u1.getReg .x14, u1.getReg .x15) =
      let p := plus2 (scaledT m K sh t) qb; (p.l, p.m, p.h) := by
    have qb0 : s.getMem (W (0x40000 + (256 - bNeg))) = qb.1 := congrArg Prod.fst hqb
    have qb1 : s.getMem (W (0x40000 + (256 - bNeg) + 8)) = qb.2 := by
      have h := congrArg Prod.snd hqb
      simp only [readPair, bv_ofNat_add] at h
      exact h
    pev [u1, u1a, bAdd8.res, bBodyA.res, h5, h6, h7, h10, h17, hqPtr, hqPtr8, qb0, qb1, hsh1, hsh1', hsh2]; rfl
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
  have u2_pc : u2.pc = pcP 267 := by pev [u2, u2a, bAdd9.res, bBodyB.res]; decide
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
  have u3b_pc : u3b.pc = pcP 271 := by pev [u3b, u3a, bAdd9.res, bBodyC.res]; decide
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
    (hg : g < 1024) (hpc : s.pc = pcP 199) (h31 : s.getReg .x31 = W (0xb0000 + 256 * (g + 1)))
    (hx3 : PNd s (0xb0000 + 256 * g + 32 * 3) (mergeNodeOf h3))
    (hx4 : PNd s (0xb0000 + 256 * g + 32 * 4) (mergeNodeOf h4))
    (hq3 : readPair s (W (0x40000 + 32 * 3)) = rq56 h3)
    (hq4 : readPair s (W (0x40000 + 32 * 4)) = rq56 h4) :
    ∃ t, Steps im s 74 83 t ∧ t.pc = pcP 208 ∧ t.getReg .x5 = 0x40000#64 ∧
      t.getReg .x29 = W (0xb0000 + 256 * g + 32 * 3) ∧
      PNd t (0xb0000 + 256 * g) (smSyn (smA 0) h3 h4) ∧
      PFr synClob [(0xb0000 + 256 * g, 0xb0000 + 256 * g + 24)] s t := by
  have st0 := pblk bSyn0 hc (by decide) hpc (by pev [bSyn0.res])
  let u0 := bSyn0.res.toState s
  have f0 : PFr synClob [] s u0 := pfrR rfl rfl _
  have m0 : ∀ x, u0.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have e3 := (red56_spec h3).1
  have e4 := (red56_spec h4).1
  have q3l : s.getMem 0x40060#64 = (rq56 h3).1 := congrArg Prod.fst hq3
  have u0_29 : u0.getReg .x29 = W (0xb0000 + 256 * g + 32 * 3) := by
    pev [u0, bSyn0.res, h31]; rw [synNeg hg _ (by omega) (by omega)]; apply congrArg W; omega
  obtain ⟨v, stB, vp, nd, fB⟩ := body_run hc (R := pcP 207) (m := (rq56 h3).1) (K := 135#64)
    (sh := 57) (t := 7) (g := g) (bNeg := 128) (aPtr := 0xb0000 + 256 * g + 32 * 3)
    (outPtr := 0xb0000 + 256 * g) (qb := rq56 h4) (xb := rx56 h4) (xa := rx56 h3)
    (nd := smSyn (smA 0) h3 h4)
    hg (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide)
    rfl (by pev [u0, bSyn0.res]; decide)
    (by pev [u0, bSyn0.res]) (by pev [u0, bSyn0.res]) (by pev [u0, bSyn0.res])
    (by pev [u0, bSyn0.res, q3l])
    (by pev [u0, bSyn0.res, h31]; rw [synNeg hg _ (by omega) (by omega)]; apply congrArg W; omega)
    (by pev [u0, bSyn0.res])
    u0_29
    ((f0.1 .x31 (by decide)).trans h31)
    (by rw [readPair_frame f0.2 (by decide) (by simp)]; exact hq4)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 128) = 0xb0000 + 256 * g + 32 * 4 by omega, hx4.1, e4]; rfl)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 128) + 8 = 0xb0000 + 256 * g + 32 * 4 + 8 by omega, hx4.2.1, e4]; rfl)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 128) + 16 = 0xb0000 + 256 * g + 32 * 4 + 16 by omega, hx4.2.2, e4]; rfl)
    (by rw [m0, hx3.1, e3]; rfl)
    (by rw [m0, hx3.2.1, e3]; rfl)
    (by rw [m0, hx3.2.2, e3]; rfl)
    (synT_eq 0 h3 h4)
  have stJ := pblk bSyn0J hc (by decide) vp trivial
  let t := bSyn0J.res.toState v
  have fJ : PFr [] [] v t := pfrR rfl rfl _
  exact ⟨t, (st0.trans stB).trans stJ, rfl,
    (fJ.1 .x5 (by decide)).trans ((fB.1 .x5 (by decide)).trans (by pev [u0, bSyn0.res])),
    (fJ.1 .x29 (by decide)).trans ((fB.1 .x29 (by decide)).trans u0_29),
    nd.frame fJ.2 (by omega) (by simp),
    ((f0.weaken (fun _ h => h) (by simp [PSub])).trans
      (fB.weaken (by decide) (fun _ h => ⟨_, h, le_rfl, le_rfl⟩))).trans
      (fJ.weaken (by decide) (by simp [PSub]))⟩

theorem syn1_run (hc : Pa im) {s : MachineState} {g : Nat} {h3 h5 : BitVec 256}
    (hg : g < 1024) (hpc : s.pc = pcP 208) (hr5 : s.getReg .x5 = 0x40000#64)
    (hr29 : s.getReg .x29 = W (0xb0000 + 256 * g + 32 * 3))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * (g + 1)))
    (hx3 : PNd s (0xb0000 + 256 * g + 32 * 3) (mergeNodeOf h3))
    (hx5 : PNd s (0xb0000 + 256 * g + 32 * 5) (mergeNodeOf h5))
    (hq3 : readPair s (W (0x40000 + 32 * 3)) = rq56 h3)
    (hq5 : readPair s (W (0x40000 + 32 * 5)) = rq56 h5) :
    ∃ t, Steps im s 73 82 t ∧ t.pc = pcP 216 ∧ t.getReg .x5 = 0x40000#64 ∧
      PNd t (0xb0000 + 256 * g + 32) (smSyn (smA 1) h3 h5) ∧
      PFr synClob [(0xb0000 + 256 * g + 32, 0xb0000 + 256 * g + 56)] s t := by
  have st0 := pblk bSyn1 hc (by decide) hpc (by pev [bSyn1.res, hr5]; decide)
  let u0 := bSyn1.res.toState s
  have f0 : PFr synClob [] s u0 := pfrR rfl rfl _
  have m0 : ∀ x, u0.getMem x = s.getMem x := SymState.memEq_of_nil rfl s _
  have e3 := (red56_spec h3).1
  have e5 := (red56_spec h5).1
  have q3h : s.getMem 0x40068#64 = (rq56 h3).2 := congrArg Prod.snd hq3
  have u0_5 : u0.getReg .x5 = 0x40000#64 := (SymState.regsPreserved (clob := [.x1, .x6, .x7, .x10, .x16, .x17]) rfl s _ .x5 (by decide)).trans hr5
  have u0_29 : u0.getReg .x29 = W (0xb0000 + 256 * g + 32 * 3) :=
    (SymState.regsPreserved (clob := [.x1, .x6, .x7, .x10, .x16, .x17]) rfl s _ .x29 (by decide)).trans hr29
  obtain ⟨v, stB, vp, nd, fB⟩ := body_run hc (R := pcP 215) (m := (rq56 h3).2) (K := 18225#64)
    (sh := 50) (t := 14) (g := g) (bNeg := 96) (aPtr := 0xb0000 + 256 * g + 32 * 3)
    (outPtr := 0xb0000 + 256 * g + 32) (qb := rq56 h5) (xb := rx56 h5) (xa := rx56 h3)
    (nd := smSyn (smA 1) h3 h5)
    hg (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide)
    rfl (by pev [u0, bSyn1.res]; decide)
    u0_5 (by pev [u0, bSyn1.res]) (by pev [u0, bSyn1.res])
    (by pev [u0, bSyn1.res, hr5, show (0x40000#64 : Word) + 104#64 = 0x40068#64 from rfl, q3h])
    (by pev [u0, bSyn1.res, h31]; rw [synNeg hg _ (by omega) (by omega)]; apply congrArg W; omega)
    (by pev [u0, bSyn1.res])
    u0_29
    ((f0.1 .x31 (by decide)).trans h31)
    (by rw [readPair_frame f0.2 (by decide) (by simp)]; exact hq5)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 96) = 0xb0000 + 256 * g + 32 * 5 by omega, hx5.1, e5]; rfl)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 96) + 8 = 0xb0000 + 256 * g + 32 * 5 + 8 by omega, hx5.2.1, e5]; rfl)
    (by rw [m0, show 0xb0000 + 256 * g + (256 - 96) + 16 = 0xb0000 + 256 * g + 32 * 5 + 16 by omega, hx5.2.2, e5]; rfl)
    (by rw [m0, hx3.1, e3]; rfl)
    (by rw [m0, hx3.2.1, e3]; rfl)
    (by rw [m0, hx3.2.2, e3]; rfl)
    (synT_eq 1 h3 h5)
  have stJ := pblk bSyn1J hc (by decide) vp trivial
  let t := bSyn1J.res.toState v
  have fJ : PFr [] [] v t := pfrR rfl rfl _
  exact ⟨t, (st0.trans stB).trans stJ, rfl,
    (fJ.1 .x5 (by decide)).trans ((fB.1 .x5 (by decide)).trans u0_5),
    nd.frame fJ.2 (by omega) (by simp),
    ((f0.weaken (fun _ h => h) (by simp [PSub])).trans
      (fB.weaken (by decide) (fun _ h => ⟨_, h, le_rfl, le_rfl⟩))).trans
      (fJ.weaken (by decide) (by simp [PSub]))⟩

theorem syn2_run (hc : Pa im) {s : MachineState} {g : Nat} {h6 h7 : BitVec 256}
    (hg : g < 1024) (hpc : s.pc = pcP 216) (hr5 : s.getReg .x5 = 0x40000#64)
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * (g + 1)))
    (hx6 : PNd s (0xb0000 + 256 * g + 32 * 6) (mergeNodeOf h6))
    (hx7 : PNd s (0xb0000 + 256 * g + 32 * 7) (mergeNodeOf h7))
    (hq6 : readPair s (W (0x40000 + 32 * 6)) = rq56 h6)
    (hq7 : readPair s (W (0x40000 + 32 * 7)) = rq56 h7) :
    ∃ t, Steps im s 73 82 t ∧ t.pc = pcP 224 ∧
      PNd t (0xb0000 + 256 * g + 64) (smSyn (smA 2) h6 h7) ∧
      PFr synClob [(0xb0000 + 256 * g + 64, 0xb0000 + 256 * g + 88)] s t := by
  have st0a := pblk bSyn2p1 hc (by decide) hpc (by pev [bSyn2p1.res, hr5]; decide)
  let u0a := bSyn2p1.res.toState s
  have st0b := pblk bSyn2p2 hc (by decide) (s := u0a) rfl trivial
  let u0 := bSyn2p2.res.toState u0a
  have st0 := st0a.trans st0b
  have f0a : PFr [.x6, .x7, .x10, .x16, .x17, .x29] [] s u0a := pfrR rfl rfl _
  have f0b : PFr [.x1] [] u0a u0 := pfrR rfl rfl _
  have f0 : PFr synClob [] s u0 := (f0a.weaken (by decide) (by simp [PSub])).trans (f0b.weaken (by decide) (by simp [PSub]))
  have m0 : ∀ x, u0.getMem x = s.getMem x := fun x =>
    (SymState.memEq_of_nil rfl u0a _ x).trans (SymState.memEq_of_nil rfl s _ x)
  have e6 := (red56_spec h6).1
  have e7 := (red56_spec h7).1
  have q6l : s.getMem 0x400c0#64 = (rq56 h6).1 := congrArg Prod.fst hq6
  have u0_5 : u0.getReg .x5 = 0x40000#64 := (f0b.1 .x5 (by decide)).trans ((f0a.1 .x5 (by decide)).trans hr5)
  obtain ⟨t, stB, tp, nd, fB⟩ := body_run hc (R := pcP 224) (m := (rq56 h6).1) (K := 135#64)
    (sh := 57) (t := 7) (g := g) (bNeg := 32) (aPtr := 0xb0000 + 256 * g + 32 * 6)
    (outPtr := 0xb0000 + 256 * g + 64) (qb := rq56 h7) (xb := rx56 h7) (xa := rx56 h6)
    (nd := smSyn (smA 2) h6 h7)
    hg (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide)
    rfl (by pev [u0, bSyn2p2.res]; decide)
    u0_5 (by rw [f0b.1 .x6 (by decide)]; pev [u0a, bSyn2p1.res]) (by rw [f0b.1 .x7 (by decide)]; pev [u0a, bSyn2p1.res])
    (by rw [f0b.1 .x10 (by decide)]; pev [u0a, bSyn2p1.res, hr5, show (0x40000#64 : Word) + 192#64 = 0x400c0#64 from rfl, q6l])
    (by rw [f0b.1 .x16 (by decide)]; pev [u0a, bSyn2p1.res, h31]; rw [synNeg hg _ (by omega) (by omega)]; apply congrArg W; omega)
    (by rw [f0b.1 .x17 (by decide)]; pev [u0a, bSyn2p1.res])
    (by rw [f0b.1 .x29 (by decide)]; pev [u0a, bSyn2p1.res, h31]; rw [synNeg hg _ (by omega) (by omega)]; apply congrArg W; omega)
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

theorem maskedGroup_run (hc : Pa im) {s : MachineState} {gd : GoodDigest} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 144) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g)
    (h28 : s.getReg .x28 = packHdr0 0 KIND_BGS_LEAF r (g % 2 ^ roundL r) 0 0 0)
    (h29 : s.getReg .x29 = W (bgsWord1 gd.pos.nat 0 (smOwnerAt r g 0)))
    (h30 : s.getReg .x30 = W ((if r = 1 then 32 else 64) * 2 ^ 48))
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) :
    let lf := g % 2 ^ roundL r
    PRun im s (do
        let hs ← seqM (fun j => hQuery (wireBgsMerge gd.pos.nat r (smOwnerAt r g j) lf tp.1 tp.2)) 5 3
        pure ((List.range 8).map (smValue fun j => hs.getD (j - 3) 0)))
      792 5 fun t ns =>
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
  refine (PRun.bind hml (K' := 248) (B' := 0) fun u hs ⟨_, up, u31, und, fu⟩ => by
    have hq_frame : ∀ {a b : MachineState} {lo hi k : Nat},
        MemEqOutside [(lo, hi)] a b → 0x40100 ≤ lo → 3 ≤ k → k < 8 →
        readPair a (W (0x40000 + 32 * k)) = rq56 (hs.getD (k - 3) 0) →
        readPair b (W (0x40000 + 32 * k)) = rq56 (hs.getD (k - 3) 0) :=
      fun hm hlo hk3 hk hq => (readPair_frame hm (by omega) (by simp; omega)).trans hq
    obtain ⟨v1, st0, v1p, v1_5, v1_29, nd0, f0⟩ := syn0_run hc hgB up u31 (und 3 (by decide) (by decide)).1
      (und 4 (by decide) (by decide)).1 (und 3 (by decide) (by decide)).2 (und 4 (by decide) (by decide)).2
    have v1_31 : v1.getReg .x31 = W (0xb0000 + 256 * (g + 1)) := (f0.1 .x31 (by decide)).trans u31
    obtain ⟨v2, st1, v2p, v2_5, nd1, f1⟩ := syn1_run hc hgB v1p v1_5 v1_29 v1_31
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
    change Steps im u (74 + 73 + 73 + 1) (83 + 82 + 82 + 1) t at hstep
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

theorem group_run (hc : Pa im) {s : MachineState} {gd : GoodDigest} {src r g : Nat}
    {tp : Node × Node} (h1 : 1 ≤ r) (h2 : r < 14) (hg : g < smGroups gd.pos.U r)
    (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (ht1 : PNd s (src + 64 * (g % 512)) tp.1) (ht2 : PNd s (src + 64 * (g % 512) + 32) tp.2)
    (hpc : s.pc = pcP 106) (h3 : s.getReg .x3 = W (smGroups gd.pos.U r))
    (h4 : s.getReg .x4 = W ((smMasks gd.pos.U).getD r 0))
    (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = W g) (h22 : s.getReg .x22 = W r)
    (h31 : s.getReg .x31 = W (0xb0000 + 256 * g)) (hpos : s.getMem 0x10e0#64 = W gd.pos.nat) :
    PRun im s (ftsGroupM gd.pos.U gd.pos.nat r g tp) 827 8 fun t ns =>
      t.pc = (if g + 1 < smGroups gd.pos.U r then pcP 106 else pcP 381) ∧
      t.getReg .x20 = W (g + 1) ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
      (∀ j < 8, PNd t (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧
      PFr grpClob [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)] s t := by
  have hU : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
    unfold HTPos.U; rcases uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
  have hsgB : smGroups gd.pos.U r ≤ 1024 := by
    unfold smGroups nOwners; rcases hU with h | h | h <;> rw [h] <;> split_ifs <;> omega
  let mgR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000 + 256 * g, 0xb0000 + 256 * (g + 1)), (0x40000, 0x40100)]
  obtain ⟨u, k0, hk0, stH, up, u28, u29, u30, fH⟩ := groupHead_run hc h1 h2 hg hpc h4 h20 h22 hpos
  have fH' : PFr grpClob mgR s u := fH.weaken (by decide) (by simp [PSub])
  have ut1 : PNd u (src + 64 * (g % 512)) tp.1 := ht1.frame fH.2 (by omega) (by simp)
  have ut2 : PNd u (src + 64 * (g % 512) + 32) tp.2 := ht2.frame fH.2 (by omega) (by simp)
  have u8 : u.getReg .x8 = W src := (fH.1 .x8 (by decide)).trans h8
  have u20 : u.getReg .x20 = W g := (fH.1 .x20 (by decide)).trans h20
  have u31 : u.getReg .x31 = W (0xb0000 + 256 * g) := (fH.1 .x31 (by decide)).trans h31
  have finish : ∀ {K B : Nat} {p : OracleComp HashSpec (List Node)}, K ≤ 792 → B ≤ 8 →
      PRun im u p K B (fun v ns =>
        v.pc = pcP 379 ∧ v.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j < 8, PNd v (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧ PFr (.x30 :: laneClob) mgR u v) →
      PRun im s p 827 8 fun t ns =>
        t.pc = (if g + 1 < smGroups gd.pos.U r then pcP 106 else pcP 381) ∧
        t.getReg .x20 = W (g + 1) ∧ t.getReg .x31 = W (0xb0000 + 256 * (g + 1)) ∧
        (∀ j < 8, PNd t (0xb0000 + 256 * g + 32 * j) (ns.getD j 0)) ∧ PFr grpClob mgR s t := by
    intro K B p hK hB hrun
    refine (PRun.steps stH le_rfl (PRun.andThen (c := 2) hrun fun v ns ⟨vp, v31, vnd, fv⟩ => by
      have stN := pblk bGNext hc (by decide) vp trivial
      let t := bGNext.res.toState v
      have fN : PFr [.x20] [] v t := pfrR rfl rfl _
      have v3 : v.getReg .x3 = W (smGroups gd.pos.U r) := (fv.1 .x3 (by decide)).trans ((fH.1 .x3 (by decide)).trans h3)
      have v20 : v.getReg .x20 = W g := (fv.1 .x20 (by decide)).trans u20
      refine ⟨t, 2, le_rfl, stN, ?_, ?_, (fN.1 .x31 (by decide)).trans v31,
        fun j hj => (vnd j hj).frame fN.2 (by omega) (by simp),
        (fH'.trans (fv.weaken (by decide) (fun _ h => ⟨_, h, le_rfl, le_rfl⟩))).trans
          (fN.weaken (by decide) (by simp [PSub]))⟩
      · pev [t, bGNext.res, v3, v20, bv_ofNat_add, pult (show g + 1 < 2 ^ 64 by omega) (show smGroups gd.pos.U r < 2 ^ 64 by omega)]
        by_cases hlt : g + 1 < smGroups gd.pos.U r <;> simp [hlt] <;> rfl
      · pev [t, bGNext.res, v20, bv_ofNat_add])).mono (by omega) (by omega) fun _ _ h => h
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

theorem rowPass_run (hc : Pa im) {s : MachineState} {gd : GoodDigest} {src r : Nat} {tops : List (Node × Node)}
    (h1 : 1 ≤ r) (h2 : r < 14) (hsrc : src = 0xa0000 ∨ src = 0xa8000)
    (htlen : tops.length = nOwners gd.pos.U (r + 1)) (htp : TopsAt s src tops)
    (hpc : s.pc = pcP 84) (h8 : s.getReg .x8 = W src) (h20 : s.getReg .x20 = 0#64)
    (h21 : s.getReg .x21 = W (nOwners gd.pos.U r)) (h22 : s.getReg .x22 = W r)
    (hpos : s.getMem 0x10e0#64 = W gd.pos.nat) (hul : s.getMem 0x1118#64 = W gd.pos.uLog) :
    PRun im s (ftsMergeRowM gd.pos.nat gd.pos.U r tops) (rowK r - 3) (rowB r) fun t mg =>
      t.pc = pc 51 ∧ t.getReg .x20 = 0#64 ∧ mg.length = smGroups gd.pos.U r ∧ RowAt t r mg ∧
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
  obtain ⟨u0, k0, hk0, st0, u0p, u0_4, u0_3, u0_31, f0⟩ := rowInit_run hc h1 h2 hpc h21 h22 hul
  have f0' : PFr prepClob rowR s u0 := f0.weaken (by decide) (by simp [PSub])
  let Inv (g : Nat) (mg : List (List Node)) (u : MachineState) : Prop :=
    u.pc = (if g < smGroups gd.pos.U r then pcP 106 else pcP 381) ∧
    u.getReg .x3 = W (smGroups gd.pos.U r) ∧ u.getReg .x4 = W ((smMasks gd.pos.U).getD r 0) ∧
    u.getReg .x20 = W g ∧ u.getReg .x31 = W (0xb0000 + 256 * g) ∧
    (∀ k < g, ∀ j < 8, PNd u (0xb0000 + 256 * k + 32 * j) ((mg.getD k []).getD j 0)) ∧
    PFr prepClob rowR s u
  have hlp := PRun.seqFrom (im := im) (s := u0)
    (f := fun g => ftsGroupM gd.pos.U gd.pos.nat r g (tops.getD (g % 512) 0))
    (n := smGroups gd.pos.U r) (i0 := 0) (K := 827) (B := 8) Inv (fun g mg u _ hg hlen hI => by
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
        ((fu.1 .x22 (by decide)).trans h22) u31 ((pmem fu.2 (by decide) (by simp [rowR])).trans hpos)
      refine hgr.mono le_rfl le_rfl fun t ns ⟨tp', t20, t31, tnd, ft⟩ => ?_
      have ft' : PFr prepClob rowR u t := ft.weaken (by decide) (by
        intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨(0x1000, 0x1060), by simp [rowR], le_rfl, le_rfl⟩
        · exact ⟨(0xb0000, 0xf0000), by simp [rowR], by omega, by omega⟩
        · exact ⟨(0x40000, 0x60000), by simp [rowR], le_rfl, by decide⟩)
      refine ⟨tp', (ft.1 .x3 (by decide)).trans u3, (ft.1 .x4 (by decide)).trans u4, t20, t31, fun k hk j hj => ?_, fu.trans ft'⟩
      rw [getD_push, hlen, Nat.sub_zero]
      by_cases hkg : k < g
      · rw [if_pos hkg]
        exact (und k hkg j hj).frame ft.2 (by omega) (by simp; omega)
      · have hke : k = g := by omega
        subst k; rw [if_neg (by omega), if_pos rfl]; exact tnd j hj)
    ⟨by rw [if_pos hsgPos]; exact u0p, u0_3, u0_4, (f0.1 .x20 (by decide)).trans h20, by simpa using u0_31,
      fun _ h => absurd h (Nat.not_lt_zero _), f0'⟩
  have hcostK : k0 + (smGroups gd.pos.U r * 827 + 3) ≤ rowK r - 3 := by
    unfold rowK; split_ifs at hsgB ⊢ <;> omega
  have hcostB : smGroups gd.pos.U r * 8 ≤ rowB r := by
    unfold rowB; split_ifs at hsgB ⊢ <;> omega
  unfold ftsMergeRowM
  refine (PRun.steps st0 le_rfl (PRun.andThen (c := 3) hlp fun v mg ⟨hlen, vp, _, _, _, _, vnd, fv⟩ => by
    rw [Nat.zero_add, if_neg (by omega)] at vp
    have stE := pblk bGExit hc (by decide) vp trivial
    have stX := pblk bExit hc (by decide) (s := bGExit.res.toState v) rfl trivial
    let t := bExit.res.toState (bGExit.res.toState v)
    have fE : PFr [.x20] [] v (bGExit.res.toState v) := pfrR rfl rfl _
    have fX : PFr [] [] (bGExit.res.toState v) t := pfrR rfl rfl _
    have ft : PFr prepClob rowR v t :=
      (fE.weaken (by decide) (by simp [PSub])).trans (fX.weaken (by decide) (by simp [PSub]))
    refine ⟨t, 3, le_rfl, stE.trans stX, by pev [t, bExit.res]; rfl,
      (fX.1 .x20 (by decide)).trans (by pev [bGExit.res]), hlen, fun _ _ k hk j hj => ?_, fv.trans ft⟩
    rw [hlen] at hk
    exact pnd_iff.mpr (((vnd k (by omega) j hj).frame fE.2 (by omega) (by simp)).frame fX.2 (by omega) (by simp)))).mono
      hcostK hcostB fun _ _ h => h

end RowPass

section Entry

pblock bEntry0 0 1
pblock bEntry1 1 2

theorem prepare_main (hc : Pa im) : RowRun im := by
  intro s seed gd r src dst tops hr hbuf hpc _ h20 hargs hro hdig hsd htp
  have hsp : (s.getReg .x2).toNat = 0xfa0000 := by rw [hargs.sp]; rfl
  let outR : List (Nat × Nat) := [(0x1000, 0x1060), (0xb0000, 0xf0000), (0x40000, 0x60000), stk s 144]
  have hro_keep : ∀ {u}, MemEqOutside outR s u → Survive.RodataAt u := fun {u} hm =>
    ro_frame hm (fun n hn => by
      simp only [outR, stk, hsp, List.mem_cons, List.not_mem_nil, or_false]
      unfold Survive.RO_FOLD_ODD at hn
      rintro _ (rfl | rfl | rfl | rfl) <;> omega) hro
  have hdig_keep : ∀ {u}, MemEqOutside outR s u → Survive.DigMem u gd := fun {u} hm =>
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
      u.pc = pc 51 ∧ u.getReg .x20 = 0 ∧ OwEnv u q.1 gd r src dst tops q.2 ∧ MemEqOutside outR s u by
    exact this.conseq le_rfl fun u q c ⟨⟨h1, h2, h3, h4⟩, hc⟩ _ => ⟨h1, h2, h3, h4, hc⟩
  have st0 := pblk bEntry0 hc (by decide) hpc trivial
  let u0 := bEntry0.res.toState s
  change Steps im s 1 1 u0 at st0
  have f0 : PFr [] [] s u0 := pfrR rfl rfl _
  have hp0 : u0.pc = if r = 0 then pcP 83 else pcP 1 := by
    pev [u0, bEntry0.res, hargs.h22]; clear * - hr; revert r; decide +kernel
  by_cases hr0 : r = 0
  · subst r
    rw [if_pos rfl] at hp0
    have stX := pblk bExit hc (by decide) hp0 trivial
    let t := bExit.res.toState u0
    change Steps im u0 1 1 t at stX
    have ft : PFr [] [] s t := f0.trans (pfrR rfl rfl _)
    have hme : MemEqOutside outR s t := fun a _ => ft.2 a (by simp)
    simp only [prepareM, if_neg (by decide : ¬ (0 : Nat) = 14), pure_bind, ftsMergeRowM,
      show smGroups gd.pos.U 0 = 0 from rfl, seqM]
    refine (PRun.steps (st0.trans stX) le_rfl (PRun.ret (a := ([], []))
      ⟨by pev [t, bExit.res]; rfl, (ft.1 .x20 (by decide)).trans h20,
       ⟨rfl, fun h => by omega, hro_keep hme, hdig_keep hme, fun h => by omega,
        args_of_prepClob hargs (ft.1.mono (by decide)), htp_keep hme⟩, hme⟩)).mono
      (by unfold rowK; decide) (by unfold rowB; decide) fun _ _ h => h
  rw [if_neg hr0] at hp0
  have st1 := pblk bEntry1 hc (by decide) hp0 trivial
  let u1 := bEntry1.res.toState u0
  change Steps im u0 2 2 u1 at st1
  have f1 : PFr [.x5] [] s u1 := (f0.weaken (by decide) (by simp [PSub])).trans (pfrR rfl rfl _)
  have hp1 : u1.pc = if r = 14 then pcP 3 else pcP 84 := by
    pev [u1, bEntry1.res, (f0.1 .x22 (by decide)).trans hargs.h22]
    clear * - hr hr0; revert r; decide +kernel
  by_cases hr14 : r = 14
  · subst r
    rw [if_pos rfl] at hp1
    have hrun := seeds_run hc (htPos_lt gd.pos) hp1
      ((f1.2 0x10e0#64 (by simp)).trans hdig.pos)
      (seed_frame f1.2 (by simp) hsd)
    simp only [prepareM, if_pos rfl, ftsMergeRowM, show smGroups gd.pos.U 14 = 0 from rfl, seqM, pure_bind]
    refine (PRun.steps (st0.trans st1) le_rfl (PRun.bind hrun (K' := 0) (B' := 0) fun t seeds ⟨tp, tsd, ft⟩ => by
      have fall : PFr prepClob outR s t :=
        (f1.weaken (by decide) (by simp [PSub])).trans
          (ft.weaken (by decide) (by
            intro q hq; simp only [seedR, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · exact ⟨(0x1000, 0x1060), by simp [outR], le_rfl, le_rfl⟩
            · exact ⟨(0x40000, 0x60000), by simp [outR], le_rfl, le_rfl⟩))
      exact PRun.ret ⟨tp, (ft.1 .x20 (by decide)).trans ((f1.1 .x20 (by decide)).trans h20),
        ⟨rfl, fun _ h => by omega, hro_keep fall.2, hdig_keep fall.2, fun _ => tsd,
         args_of_prepClob hargs fall.1, Or.inl rfl⟩, fall.2⟩)).mono
      (by unfold rowK SG_D; decide) (by unfold rowB D_CALLS; decide) fun _ _ h => h
  · rw [if_neg hr14] at hp1
    have h1 : 1 ≤ r := by omega
    have h2 : r < 14 := by omega
    obtain ⟨htlen, htps⟩ := htp.resolve_left hr14
    have hrun := rowPass_run hc h1 h2 hbuf.1 htlen
      (tops_frame f1.2 (by unfold buffers at hbuf; omega)
        (by rw [htlen]; exact (nOwners_cap gd.pos (r + 1)).1.trans (by unfold nCap; split <;> decide))
        (by simp) htps)
      hp1 ((f1.1 .x8 (by decide)).trans hargs.h8) ((f1.1 .x20 (by decide)).trans h20)
      ((f1.1 .x21 (by decide)).trans hargs.h21) ((f1.1 .x22 (by decide)).trans hargs.h22)
      ((f1.2 0x10e0#64 (by simp)).trans hdig.pos) ((f1.2 0x1118#64 (by simp)).trans hdig.uLog)
    simp only [prepareM, if_neg hr14, pure_bind]
    refine (PRun.steps (st0.trans st1) le_rfl (PRun.bind hrun (K' := 0) (B' := 0) fun t mg ⟨tp, t20, hlen, hrow, ft⟩ => by
      have fall : PFr prepClob outR s t :=
        (f1.weaken (by decide) (by simp [PSub])).trans
          (ft.weaken (fun _ h => h) (by
            intro q hq; simp only [rowR, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl
            · exact ⟨(0x1000, 0x1060), by simp [outR], le_rfl, le_rfl⟩
            · exact ⟨(0xb0000, 0xf0000), by simp [outR], le_rfl, le_rfl⟩
            · exact ⟨(0x40000, 0x60000), by simp [outR], le_rfl, le_rfl⟩))
      exact PRun.ret ⟨tp, t20,
        ⟨hlen, hrow, hro_keep fall.2, hdig_keep fall.2, fun h => absurd h hr14,
         args_of_prepClob hargs fall.1, htp_keep fall.2⟩, fall.2⟩)).mono
      (by unfold rowK; split_ifs <;> omega) (by omega) fun _ _ h => h

end Entry

end RvsPrep

theorem prepare_run {im : Image} (h : CodeAt im 0x5328 prepareCode)
    (ho : CodeAt im 0x2460 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hash_merge_m)
    (hn : CodeAt im 0x3924 ShrincsGolfCandidate.S2795.Machine.Img.CODE_hout_node_c1)
    (hH1 : CodeAt im 0x4644 prepH1) (hH2 : CodeAt im 0x1cd0 prepH2)
    (hH3 : CodeAt im 0x20e4 prepH3) (hH4 : CodeAt im 0x1428 prepH4)
    (hH5 : CodeAt im 0x4138 prepH5) (hH6 : CodeAt im 0x4190 prepH6)
    (hH7 : CodeAt im 0x4788 prepH7) (hH8 : CodeAt im 0x3c2c prepH8)
    (hMLQ : CodeAt im 0x1c04 prepMLQuot)
    (hS0 : CodeAt im 0x4c90 prepSyn0)
    (hS1 : CodeAt im 0x4c38 prepSyn1)
    (hS21 : CodeAt im 0x386c prepSyn2p1)
    (hS22 : CodeAt im 0x3134 prepSyn2p2)
    (hBody : CodeAt im 0x3068 prepBody)
    (hAdd : CodeAt im 0x423c prepAdd192)
    (hBD : CodeAt im 0x2e2c prepBodyD)
    (hLC : CodeAt im 0x2fcc prepLCall)
    (hRL : CodeAt im 0x5164 prepRawLoop) : RowRun im :=
  RvsPrep.prepare_main ⟨h, ho, hn, hH1, hH2, hH3, hH4, hH5, hH6, hH7, hH8, hMLQ, hS0, hS1, hS21, hS22, hBody, hAdd, hBD, hLC, hRL⟩

end ShrincsGolfCandidate.S2769.Machine.FtsSignP
