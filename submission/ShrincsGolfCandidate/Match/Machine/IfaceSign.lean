-- Modified 2026-12-18 (Yukon, X3: packer callees in the conversion pad): the conversion pad holds the packer's moved callees (`hlpPackTail`) and 6 NOPs (`convert_tail`).
-- Modified 2026-12-18 (Yukon, X3: packer callees in the conversion pad): X1a part: four 4-word conversion heads + one 6-word setup (0x1444..0x149c), digits at 0x149c, return at 0x1568, 38 NOPs before the NTT driver at 0x1604 (`coefConvert_init` new); PiHiker's shared conversion entry (ConvShare, 2026-12-16) ported from our link W2b.
-- Modified 2026-12-18 (Yukon, R1: packer route table): `routeTab` (148 words: 37 a route, the sign-extended `lui` operands of the old route code and a zero word) and `RouteTabAt` (the table at 0xfdf000); `PackSpec` takes `RouteTabAt`.
-- Modified 2026-12-16. Share signer coefficient conversion and embed the PR 978 NTT driver.
-- Update intermediate signer byte-size identities. Use the compact read-only data layout. Use the shortened NTT section size. Use the new symmetric table size.
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldPrf
import ShrincsGolfCandidate.Match.Machine.NttDispatch
import ShrincsGolfCandidate.Match.Machine.StrideRun
import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.BudSearch
import ShrincsGolfCandidate.Match.BudHard
import ShrincsGolfCandidate.Match.SearchUP

/-!
# Signer routine contracts for the eighth-nonce search

The batch search runs only on tree 3. Retryable searches stop on exhaustion
and leave the active states intact for deferred opening. The caller repeats
the winning message query once on a fresh success.
-/

namespace ShrincsGolfCandidate.S2769.Machine

-- Packer helpers from prasincs, PR 1043, MulAddCode.lean.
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

/-- Yukon R-g: the paths block's copy loop (`pathsCode` words 76..88, unchanged words: the loop branch is
relative and stays inside), written at 0x1ac8 in the last 13 words of the freed sort copy. -/
def hlpPathLoop : List (BitVec 32) := [
  0x00194293#32, 0x00529293#32, 0x005482b3#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32,
  0x00a9b023#32, 0x00b9b423#32, 0x00c9b823#32, 0x02098993#32, 0x00195913#32, 0xfc791ae3#32,
  0x000a8067#32]

theorem hlpPathLoop_length : hlpPathLoop.length = 13 := rfl

/-- Yukon R-g3: the paths block's words 61..65 (the nonce pointer step and the sibling's address and first
load) and a jump to 0x2308, at 0x1d00 behind `fOpen` in the 52-word batch slot. -/
def hlpPathHead : List (BitVec 32) := [
  0x008a0a13#32, 0x00194293#32, 0x00529293#32, 0x005482b3#32, 0x0002b503#32, 0x5f40006f#32]

theorem hlpPathHead_length : hlpPathHead.length = 6 := rfl

def hlpPackStub : List (BitVec 32) := hlpTailStub ++ hlpPackMain ++ hlpPathLoop

theorem hlpPackStub_length : hlpPackStub.length = 72 := rfl

/-- Yukon R-p2: the paths block's words from 15 on (relative jumps re-encoded where they leave the block), written at 0x6288 in the hole freed by R-p1. -/
def hlpPathBody : List (BitVec 32) := [
  -- [15..23) Layer 0 setup & call open_path_sub
  0x048bb483#32, -- 15: ld    s1, 0x048(s7)       -- recordAt 0 k0
  0x000202b7#32, -- 16: lui   t0, 0x20
  0x405484b3#32, -- 17: sub   s1, s1, t0          -- heap 0 k0
  0x0e8b3903#32, -- 18: ld    s2, 0x0e8(s6)       -- lf0
  0x20090913#32, -- 19: addi  s2, s2, 512         -- lfN 0 lf0
  0x0000b6b7#32, -- 20: lui   a3, 0xb
  0x7e068693#32, -- 21: addi  a3, a3, 2016        -- htCarryT 0 = 47072
  0x08c00aef#32, -- 22: jal   s5, +140            -- call open_path_sub
  -- [23..36) Layer 1 setup (deep/shallow branchless) & call open_path_sub
  0x050bb483#32, -- 23: ld    s1, 0x050(s7)       -- recordAt 1 k1
  0x000182b7#32, -- 24: lui   t0, 0x18
  0x10028293#32, -- 25: addi  t0, t0, 0x100
  0x405484b3#32, -- 26: sub   s1, s1, t0          -- heap 1 k1
  0x0f0b3283#32, -- 27: ld    t0, 0x0f0(s6)       -- lf1
  0x3c02b313#32, -- 28: sltiu t1, t0, 960
  0x40600333#32, -- 29: sub   t1, x0, t1
  0x3e037313#32, -- 30: andi  t1, t1, 992
  0x02028913#32, -- 31: addi  s2, t0, 32
  0x00690933#32, -- 32: add   s2, s2, t1          -- lfN 1 lf1
  0x0000e6b7#32, -- 33: lui   a3, 0xe
  0xdb768693#32, -- 34: addi  a3, a3, -585        -- htCarryT 1 = 56759
  0x05800aef#32, -- 35: jal   s5, +88             -- call open_path_sub
  -- [36..45) Layer 2 setup & call open_path_sub
  0x058bb483#32, -- 36: ld    s1, 0x058(s7)       -- recordAt 2 k2
  0x000082b7#32, -- 37: lui   t0, 0x8
  0x20028293#32, -- 38: addi  t0, t0, 0x200
  0x405484b3#32, -- 39: sub   s1, s1, t0          -- heap 2 k2
  0x0f8b3903#32, -- 40: ld    s2, 0x0f8(s6)       -- lf2
  0x20090913#32, -- 41: addi  s2, s2, 512         -- lfN 2 lf2
  0x0000b6b7#32, -- 42: lui   a3, 0xb
  0x7e068693#32, -- 43: addi  a3, a3, 2016        -- htCarryT 2 = 47072
  0x03400aef#32, -- 44: jal   s5, +52             -- call open_path_sub
  -- [45..55) Layer 3 setup (deep/shallow branchless) & call open_path_sub
  0x000204b7#32, -- 45: lui   s1, 0x20            -- heap 3 = 0x20000
  0x100b3283#32, -- 46: ld    t0, 0x100(s6)       -- lf3
  0x1382b313#32, -- 47: sltiu t1, t0, 312
  0x40600333#32, -- 48: sub   t1, x0, t1
  0x19c37313#32, -- 49: andi  t1, t1, 412
  0x06428913#32, -- 50: addi  s2, t0, 100
  0x00690933#32, -- 51: add   s2, s2, t1          -- lfN 3 lf3
  0x0000d6b7#32, -- 52: lui   a3, 0xd
  0x76368693#32, -- 53: addi  a3, a3, 1891        -- htCarryT 3 = 55139
  0x00c00aef#32, -- 54: jal   s5, +12             -- call open_path_sub
  -- [55..57) Epilogue: absolute jump to 0x20f8
  0x000022b7#32, -- 55: lui x5, 0x2 (Yukon R-e: the chains at 0x20f8)
  0x0f828067#32, -- 56: jalr x0, x5, 248
  -- [57..89) Subroutine open_path_sub
  0x00591293#32, -- 57: slli  t0, s2, 5
  0x005482b3#32, -- 58: add   t0, s1, t0
  0x0182b303#32, -- 59: ld    t1, 24(t0)          -- nonce
  0x006a3023#32, -- 60: sd    t1, 0(s4)           -- store nonce
  0x9c1fb06f#32 -- 61: jal   x0, 0x1d00          -- Yukon R-g3: words 61..65 sit at 0x1d00 (`hlpPathHead`) (Yukon R-p2: re-encoded at 0x6340)
]

theorem hlpPathBody_length : hlpPathBody.length = 47 := rfl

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


open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### Stack and tables -/

/-- `n` free bytes of stack above the memory of the search. -/
def StackMS (s : MachineState) (n : Nat) : Prop :=
  (s.getReg .x2).toNat % 8 = 0 ∧ MS_TAB_END + n ≤ (s.getReg .x2).toNat ∧ (s.getReg .x2).toNat ≤ MEMORY_BYTES
theorem StackMS.ok {s : MachineState} {n : Nat} (h : StackMS s n) : StackOK s n := ⟨h.1, by have := h.2.1; simp only [MS_TAB_END] at this; omega, h.2.2⟩

/-- A signer stack also clears the persistent sparse slots. -/
def StackSign (s : MachineState) (n : Nat) : Prop :=
  StackMS s n ∧ 0xfd0000 + n ≤ (s.getReg .x2).toNat

/-- Legacy image only. HT1 uses eleven rows. F6 fits in the nine rows following it.
The keygen slice starts at word 240 as before. -/
def msOffset (k : Nat) : Nat := if k = 2 then 480 else if k = 6 then 168 else 80 * k
def msCount (k : Nat) : Nat := if k = 1 then 88 else if k = 6 then 72 else 80
def MsTabAt (s : MachineState) (a : Word) (k : Nat) : Prop :=
  ∀ i < msCount k, s.getMem (a + BitVec.ofNat 64 (8 * i)) = msWords.getD (msOffset k + i) 0
def MsTabs (s : MachineState) : Prop :=
  ∀ k < 7, MsTabAt s (BitVec.ofNat 64 (RO_MS + 8 * msOffset k)) k

theorem ms_room : (∀ k < 7, msOffset k + msCount k ≤ 560 ∧
    8 * ((if k < 4 then htHeight k else k + 2) + 1) ≤ msCount k) ∧
    (∀ k < 7, ∀ j < k, msOffset k + msCount k ≤ msOffset j ∨
      msOffset j + msCount j ≤ msOffset k) := by decide +kernel

/-! ### A chosen tree in memory -/

/-- The chosen tree `x` has the shape `t`, its nonces are in range, and all values are Merkle nodes. -/
def Fit : Tr → VT → Prop
  | .tip r, .low v n _ => InMerkle v ∧ n < r
  | .join _ _ a b, .up v x y _ => InMerkle v ∧ Fit a x ∧ Fit b y
  | _, _ => False
/-- The same for the two children of the root. -/
def FitPair : Tr → VT × VT → Prop
  | .join _ _ a b, p => Fit a p.1 ∧ Fit b p.2
  | _, _ => False

def VTAt (s : MachineState) (heap : Word) : VT → Nat → Prop
  | .low v n _, i => NodeAt s (heap + BitVec.ofNat 64 (32 * i)) v ∧ s.getMem (heap + BitVec.ofNat 64 (32 * i + 24)) = BitVec.ofNat 64 n
  | .up v x y _, i => NodeAt s (heap + BitVec.ofNat 64 (32 * i)) v ∧ VTAt s heap x (2 * i) ∧ VTAt s heap y (2 * i + 1)
structure PairAt (s : MachineState) (heap : Word) (t : Tr) (p : VT × VT) : Prop where
  fit : FitPair t p
  left : VTAt s heap p.1 2
  right : VTAt s heap p.2 3

/-- HT inputs stay separate from the heap, including the shallow tips. -/
structure EndsAt (s : MachineState) (l : Nat) (nds : List (List Node)) : Prop where
  len : nds.length = htN l
  size : ∀ lf < htN l, (nds.getD lf []).length = 3
  lt : ∀ lf < htN l, ∀ x ∈ nds.getD lf [], InChain x
  mem : ∀ lf < htN l, ∀ j < 3, NodeAt s (BitVec.ofNat 64 (0x70000 + 96 * lf + 32 * j))
    ((nds.getD lf []).getD j 0)

def activeOff : Nat → Nat | 0 => 0 | 1 => 1134 | 2 => 2080 | _ => 3214
def activeBase (l : Nat) : Nat := 0x620000 + 32 * activeOff l
structure ActiveAt (s : MachineState) (l : Nat) (a : Active) : Prop where
  len : a.length = htL l
  size : ∀ c < htL l, (a.getD c []).length = htW l
  mem : ∀ c < htL l, ∀ j < htW l, NodeAt s (BitVec.ofNat 64
    (activeBase l + 32 * (c * htW l + j))) ((a.getD c []).getD j 0)

/-- The selected top tree. -/
structure TopTreeAt (s : MachineState) (t3 : Scheme.Top) : Prop where
  pair : PairAt s ADDR_L3_HEAP (htShape 3) t3.pair

/-! ### The search -/

/-- First nonce node of the old msWords image. New F tables use Survive.fTips. -/
def tip0 (k : Nat) : Nat := if k < 4 then htN k else 4 * 2 ^ k
def MsHeaders : Prop := ∀ k < 7, msWords.getD (msOffset k) 0 = BitVec.ofNat 64 (tip0 k) ∧
  msWords.getD (msOffset k + 3) 0 = (if k = 3 then 0#64 else 1#64)

theorem headers : MsHeaders := by unfold MsHeaders; decide +kernel
theorem tip0_tab (k : Nat) (hk : k < 7) :
    msWords.getD (msOffset k) 0 = BitVec.ofNat 64 (tip0 k) := (headers k hk).1
theorem flag_tab (k : Nat) (hk : k < 7) :
    msWords.getD (msOffset k + 3) 0 = (if k = 3 then 0#64 else 1#64) := (headers k hk).2

abbrev RETRY_END : Nat := 0x610000
theorem staging_room :
    (∀ l < 4, 0x70000 + 96 * htN l ≤ 0x87400 ∧ 64 * tip0 l ≤ 0x10000) ∧
    64 * tip0 3 ≤ 0x8000 ∧
    (∀ l < 3, activeBase l + 32 * htL l * htW l = activeBase (l + 1)) ∧
    activeBase 3 ≤ 0x640000 ∧ RETRY_END + 16 * 126 ≤ 0x611000 ∧
    0x611000 + 16 * 2048 ≤ activeBase 0 ∧ 0x640000 + 32 * 27392 ≤ 0x730000 ∧
    (∀ u < 7, 4 ≤ u → 64 * tip0 u ≤ 0x10000) ∧
    0x800000 + (REJ_CAP + 1) * 0x21000 ≤ 0xde0000 := by decide +kernel

/-- Search overheads excluding offers, guard steps and HASH. -/
def msCyc : Nat → Nat | 0 => 37041144 | 1 => 38446361 | 2 => 37724995 | 3 => 68491631 | _ => 28617537
def PC : Nat := 100

/-- The trees that are searched: hash context, shape, height, number of the table, second word of the hash blocks. -/
inductive MsCase : Ctx → Tr → Nat → Nat → Nat → Prop
  | ht (l tree : Nat) (nds : List (List Node)) (hl : l < 4) (ht : tree < 2 ^ 64) : MsCase (htCtx l tree nds) (htShape l) (htHeight l) l tree
  | fts (pos : Nat) (tops : List (Node × Node)) (ds : List Nat) (u : Nat) (h4 : 4 ≤ u) (h6 : u ≤ 6) (hp : pos < 2 ^ 40) : MsCase (ftsCtx pos tops ds) (ftsShape u) (u + 3) u pos

/-- Tree 3 uses the same search contract in both images. -/
def MsSpec3 (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (w : Nat) (nds : List (List Node)) (tab heap : Word), s.pc = pc → w < 2 ^ 64 →
    MsTabAt s tab 3 → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount 3 ≤ MEMORY_BYTES →
    (heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) → EndsAt s 3 nds →
    StackMS s 144 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 w →
    SimRun image s (searchP (htCtx 3 w nds) (htShape 3) (htHeight 3)) (msCyc 3 + (htShape 3).hard) (fun u r cst =>
      Ret s u callerClob [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3), (MS_STATE, MS_TAB_END), stk s 144] ∧
      Cost cst (msCyc 3) (htShape 3).hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape 3) p)

/-! ### The joint search of trees 0 to 2 -/

/-- Block of the message call, and the state of the offers. -/
abbrev ADDR_UB : Nat := 0x4900
def ubA (i : Nat) : Word := BitVec.ofNat 64 (ADDR_UB + i)
/-- What `ht_sign` writes before the search in tree `l`: leaf `lf` of tree `tr` of layer `l + 1`, its carry `cr`, its metadata row `m`; offers and refused words left. -/
structure UBAt (s : MachineState) (l tr lf cr : Nat) (m : Word) : Prop where
  hdr : s.getMem (ubA 0) = BitVec.ofNat 64 (4 + (l + 1) * 2 ^ 8 + lf * 2 ^ 12)
  tree : s.getMem (ubA 8) = BitVec.ofNat 64 tr
  z0 : s.getMem (ubA 48) = 0#64
  z1 : s.getMem (ubA 56) = 0#64
  carry : s.getMem (ubA 96) = BitVec.ofNat 64 cr
  row : s.getMem (ubA 104) = m
  offers : s.getMem (ubA 112) = BitVec.ofNat 64 (mTop l)
  refused : s.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K
  state : s.getMem (ubA 144) = 0#64
/-- The signer has a separate offer table. Word seven of the shared
metadata row now holds the chain cut. -/
theorem offers_tab :
    (∀ l < 3, Survive.signOffers.getD l 0 = mTop l) ∧
    Survive.signOffers.getD 3 0 = mTop 4 := by decide
/-- Metadata row and counting table of the layer above tree `l`. -/
structure UpAt (s : MachineState) (l : Nat) (m : Word) : Prop where
  row : MetaAt s m (l + 1)
  al : m.toNat % 8 = 0
  lo : (s.getReg .x2).toNat ≤ m.toNat
  hi : m.toNat + 128 ≤ MEMORY_BYTES
  dp : DpInMem s (dpA (l + 1)) (htW (l + 1)) (htV (l + 1))

/-- What a joint search writes besides heap, tables and stack: hash buffer, digits, `UB`. -/
def uMem : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (ADDR_UB, ADDR_UB + 0xb8)]

/-- `ms_search` for tree `l`, 0 to 2. It leaves the digits of the accepted word. 144 bytes of stack, and 48 for `unrank_wots`. -/
def MsUSpec : Prop :=
  ∀ (s : MachineState) (l tree tr lf cr : Nat) (nds : List (List Node)) (m tab heap : Word), s.pc = SG_PC_ms_search → l < 3 → tree < 2 ^ 64 → tr < 2 ^ 64 → lf < htN (l + 1) →
    cr < htCarryT (l + 1) → UBAt s l tr lf cr m → UpAt s l m →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount l ≤ MEMORY_BYTES →
    heap = ADDR_HT_HEAP → EndsAt s l nds →
    StackMS s 192 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 tree →
    SimRun signImage s (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
      (msCyc l + PC * mTop l + (mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l))) (fun u r cst =>
      Ret s u callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, RETRY_END), stk s 192]) ∧
      Cost cst (msCyc l + PC * mTop l) (mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l)) ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape l) p ∧ WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

/-! ### The joint search of the few-time top -/

/-- What `bgs_sign` writes before the search of the few-time top: leaf `lf` of tree `tr` of layer 0, its carry `cr`, metadata row 0 at `m`; `mTop 4` offers. -/
structure UBFAt (s : MachineState) (tr lf cr : Nat) (m : Word) : Prop where
  hdr : s.getMem (ubA 0) = BitVec.ofNat 64 (4 + lf * 2 ^ 12)
  tree : s.getMem (ubA 8) = BitVec.ofNat 64 tr
  z0 : s.getMem (ubA 48) = 0#64
  z1 : s.getMem (ubA 56) = 0#64
  carry : s.getMem (ubA 96) = BitVec.ofNat 64 cr
  row : s.getMem (ubA 104) = m
  offers : s.getMem (ubA 112) = BitVec.ofNat 64 (mTop 4)
  refused : s.getMem (ubA 120) = BitVec.ofNat 64 SKIP_K
  state : s.getMem (ubA 144) = 0#64

/-- Metadata row and counting table of layer 0. -/
structure Up0At (s : MachineState) (m : Word) : Prop where
  row : MetaAt s m 0
  al : m.toNat % 8 = 0
  lo : (s.getReg .x2).toNat ≤ m.toNat
  hi : m.toNat + 128 ≤ MEMORY_BYTES
  dp : DpInMem s (dpA 0) (htW 0) (htV 0)

/-- At heights zero through two the endpoint and the opening are both chain
values. Only the endpoint participates in equality testing. -/
def FFit : Nat → Tr → VT → Prop
  | 0, .tip r, .low v n mid => InChain v ∧ n < r ∧ InChain mid
  | h + 1, .join _ _ a b, .up v x y mid =>
    (if h ≤ 1 then InChain v ∧ InChain mid else InMerkle v) ∧ FFit h a x ∧ FFit h b y
  | _, _, _ => False
def MidAt (s : MachineState) : VT → Nat → Nat → Prop
  | .low _ _ m, _, i => NodeAt s (BitVec.ofNat 64 (0x70000 + 32 * i)) m
  | .up _ x y m, h, i => (h ≤ 2 → NodeAt s (BitVec.ofNat 64 (0x70000 + 32 * i)) m) ∧
      MidAt s x (h - 1) (2 * i) ∧ MidAt s y (h - 1) (2 * i + 1)
structure PairFAt (s : MachineState) (heap : Word) (u : Nat) (p : VT × VT) : Prop where
  fit : match ftsShape u with
    | .join _ _ a b => FFit (u + 2) a p.1 ∧ FFit (u + 2) b p.2
    | _ => False
  left : VTAt s heap p.1 2
  right : VTAt s heap p.2 3
  mids : MidAt s p.1 (u + 2) 2 ∧ MidAt s p.2 (u + 2) 3

def fCost (u : Nat) : Nat := mTop 4 + (ftsShape u).lazyHard ftsWeight (u + 3)
def fOwn : Nat := msCyc 4 + 40 * 26624 + PC * mTop 4

/-- Search and owner calls run under the controller spill frame.
The highest 320 bytes of stack suffice for the complete nested call. -/
def SFit.stack (s : MachineState) (n : Nat) : Prop :=
  (s.getReg .x2).toNat % 16 = 0 ∧ 0xf9fec0 + n ≤ (s.getReg .x2).toNat ∧
    (s.getReg .x2).toNat ≤ 0xfa0000

def MsUFSpec : Prop :=
  ∀ (s : MachineState) (pos tr lf cr u : Nat) (tops : List (Node × Node)) (ds : List Nat) (m tab heap : Word), s.pc = SG_PC_ms_search → 4 ≤ u → u ≤ 6 → pos < 2 ^ 40 → tr < 2 ^ 64 →
    lf < htN 0 → cr < htCarryT 0 → UBFAt s tr lf cr m → m = BitVec.ofNat 64 Survive.RO_META → Survive.RodataAt s →
    tab = BitVec.ofNat 64 (Survive.fAddr u) → Survive.DataAt (Survive.fTable u) (Survive.fAddr u) s →
    heap = 0x60000#64 →
    (∀ d < 3, ds.getD d 0 ≤ cap 0 d ∧ s.getMem (ubA (152 + 8 * d)) = BitVec.ofNat 64 (ds.getD d 0)) →
    (∀ i < Survive.fTips u, NodeAt s (BitVec.ofNat 64 (0xc0000 + 64 * i)) (tops.getD i 0).1 ∧
      NodeAt s (BitVec.ofNat 64 (0xc0020 + 64 * i)) (tops.getD i 0).2) →
    SFit.stack s 192 → s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 pos →
    SimRun signImage s (fullUP (upCtx (ftsCtx pos tops ds) (u + 3) 0 tr lf) (accU (skipOK 0) 0 cr) (ftsShape u) (u + 3))
      (fOwn + fCost u) (fun t r cst =>
      Ret s t callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * Survive.fTips u), (0x40000, 0x60000),
        (0x70000, 0x78000), (0x700000, 0xb40000), (0xeda000, 0xf80000), stk s 192]) ∧
      Cost cst fOwn (fCost u) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairFAt t heap u p ∧ WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0))

/-! ### One tree -/

/-- Own cycles of the leaves of a tree, and all its blocks. -/
def trCyc (l : Nat) : Nat := nGrps l * 1098550 + 1000
def trBl (l : Nat) : Nat := nGrps l * (12 * (htL l * (htW l - 1) + 1) + 13) +
  if l = 3 then (htShape l).hard else (htShape l).lazyHard (fun _ => 1) (htHeight l)

/-- The shared top-tree routine stages all folded ends and runs search once. -/
def HtTreeSpec3 (image : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree : Nat) (heap m tab : Word), s.pc = pc → l = 3 → tree < 2 ^ 64 →
    (heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) → MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount l ≤ MEMORY_BYTES → SkSeedInMem s seed →
    StackMS s 272 →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree → s.getReg .x12 = heap → s.getReg .x13 = (-1) →
    s.getReg .x14 = (-1) → s.getReg .x15 = m → s.getReg .x16 = tab →
    SimRun image s (htTreeS searchP seed l tree) (trCyc l + msCyc l + trBl l) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x70000, 0x87400), (heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk s 272] ∧
      Cost c (trCyc l + msCyc l) (trBl l) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t heap (htShape l) p)

/-- The active leaf is known when staging a retryable tree. Its word arrives later. -/
def HtTreeUSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree tr lf cr : Nat) (opn : Nat) (m mu tab : Word), s.pc = SG_PC_ht_tree → l < 3 → tree < 2 ^ 64 →
    tr < 2 ^ 64 → lf < htN (l + 1) → cr < htCarryT (l + 1) → UBAt s l tr lf cr mu → UpAt s l mu →
    MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount l ≤ MEMORY_BYTES → SkSeedInMem s seed →
    opn < htN l → StackMS s 304 →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree → s.getReg .x12 = ADDR_HT_HEAP → s.getReg .x13 = (-1) →
    s.getReg .x14 = BitVec.ofNat 64 opn → s.getReg .x15 = m → s.getReg .x16 = tab →
    SimRun signImage s (htTreeU fullUP seed l tree opn tr lf cr) (trCyc l + msCyc l + PC * mTop l + (trBl l + mTop l)) (fun t r c =>
      Ret s t callerClob (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x70000, 0x87400), (activeBase l, activeBase (l + 1)),
        (ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * tip0 l), (MS_STATE, RETRY_END), stk s 304]) ∧
      Cost c (trCyc l + msCyc l + PC * mTop l) (trBl l + mTop l) ∧ ActiveAt t l r.active ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_HT_HEAP (htShape l) p ∧ WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

/-! ### `bgs_sign` -/

/-- Nonce of tree `t` (layers 0 to 3, then the few-time top): small digit `4 + t`, at `0x1a20 + 8 t`. -/
def NonceAt (s : MachineState) (t n : Nat) : Prop := s.getMem (ADDR_SMALL_DIGS + BitVec.ofNat 64 (8 * (4 + t))) = BitVec.ofNat 64 n

structure FtsInMem (s : MachineState) (gd : GoodDigest) (f : FtsOut) : Prop where
  guard : NodeAt s (BitVec.ofNat 64 (slotA 0)) f.guard
  edges : ∀ i < 46, NodeAt s (BitVec.ofNat 64 (slotA (1 + i))) (f.edges.getD i 0)
  path : ∀ k < gd.pos.uLog, NodeAt s (BitVec.ofNat 64 (mnodeA k)) (f.path.getD k 0)
  nonce : NonceAt s 4 f.nonce

/-- The additional winning read is charged to the caller. -/
def SG_D : Nat := 32 * (2047 * 125) + 64 * 2048 + 10000
def BG_BASE : Nat := 896540 - 40 * 64 - 3072 - (1024 - D_CALLS)
def BG_BL : Nat := BG_BASE + 89038 + mTop 4
def BG_OWN : Nat := 90000000 + SG_D + 3072 * 100 + fOwn

theorem bg_bl (u : Nat) (lo : 4 ≤ u) (hi : u ≤ 6) : BG_BASE + fCost u ≤ BG_BL := by
  obtain ⟨-, -, -, -, e4, e5, e6⟩ := hard_vals
  unfold BG_BL fCost
  rcases (show u = 4 ∨ u = 5 ∨ u = 6 by omega) with rfl | rfl | rfl
  · rw [show 4 + 3 = 7 from rfl, e4]; decide +kernel
  · rw [show 5 + 3 = 8 from rfl, e5]; decide +kernel
  · rw [show 6 + 3 = 9 from rfl, e6]; decide +kernel

/-- `bgs_sign`, with the block `UB` of layer 0 in place. The result code is in a6; the word of the accepted pair is at `0x1260`. -/
def BgsSpec : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) (m : Word), s.pc = SG_PC_bgs_sign → RodataAt s → MsTabs s → DigestInMem s gd → SkSeedInMem s seed →
    UBFAt s (htTree 0 gd.pos.nat) (gd.pos.leafAt 0) (auth0Strip 0 sib).2 m → Up0At s m → StackMS s 272 → (s.getReg .x2).toNat ≤ RO_MS →
    SimRun signImage s (ftsOfferU fullUP seed gd sib) (BG_OWN + BG_BL) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1240, 0x1310), (0x1a40, 0x1a48), (slotA 0, slotA 47), (mnodeA 0, mnodeA gd.pos.uLog), (0x4500, 0x4540),
        (ADDR_UB, ADDR_UB + 0xb8), (0x5c200, 0x5c600), (0xa0000, 0xf0000), (MS_STATE, 0x620000), (0x640000, 0x740000), stk s 272] ∧
      Cost c BG_OWN BG_BL ∧
      match r with
      | none => t.getReg .x16 = 0#64
      | some (f, d0) => t.getReg .x16 = 1#64 ∧ NodeRegs t .x10 .x11 .x12 f.top.1 ∧ NodeRegs t .x13 .x14 .x15 f.top.2 ∧ FtsInMem t gd f ∧ WDigs t d0 (htL 0) ∧
          InMerkle f.top.1 ∧ InMerkle f.top.2)

/-! ### `ht_sign` -/

/-- What layer `l` leaves in memory. The sibling leaf is sent as `rem`; layer 3 also writes its top node, to slot 36. -/
structure LayerInMem (s : MachineState) (p : HTPos) (l : Nat) (o : LayerOut) : Prop where
  ctr : s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 o.ctr
  nonce : NonceAt s l o.nonce
  rem : W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (auth0Strip l (o.path.getD 0 0)).1
  chains : ∀ c < htL l, NodeAt s (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) (o.chains.getD c 0)
  path : ∀ j < pathLen l (p.leafAt l) - 1, NodeAt s (BitVec.ofNat 64 (mnodeA (laySlot p l + j))) (o.path.getD (j + 1) 0)

/-- Round 0 of `ht_sign`: the message call of the accepted pair of the few-time top, once more, with counter 0. The answer is not used. -/
def againS0 (p : HTPos) (msg : Node × Node) : OracleComp HashSpec Unit := do
  let _ ← ShrincsGolfCandidate.S2795.Scheme.hQuery (wireHWots 0 (htTree 0 p.nat) (p.leafAt 0) 0 msg.1 msg.2)
  pure ()

/-! ### `pack_sig` -/

/-- What `pack_sig` reads: salt, counters, carried parts, chains, nonces, and the 36 sent nodes `nds`. -/
structure PackMem (s : MachineState) (p : ParsedSig) (nds : List Node) : Prop where
  r0 : s.getMem ADDR_R97 = p.r.extractLsb' 0 64
  r1 : s.getMem (ADDR_R97 + 8#64) = (p.r.extractLsb' 64 SALT_HI).setWidth 64
  ctr : ∀ l < 4, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) = BitVec.ofNat 64 (if h : l < 4 then p.ctr ⟨l, h⟩ else 0)
  top : W2At s ADDR_CARRY p.authTopRem
  carried : ∀ l < 4, W2At s (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))) (p.carried l)
  chains : ∀ i < 133, NodeAt s (BitVec.ofNat 64 (slotA i)) (p.chainLike i)
  nonce : ∀ t < 5, NonceAt s t (p.non t)
  nodes : ∀ j < 36, NodeAt s (BitVec.ofNat 64 (mnodeA j)) (nds.getD j 0)

/-- Slot order and wire order differ. The high digits use the inverse
permutation and the odd part of each slot's modulus. -/
def PackFields (p : ParsedSig) (gd : GoodDigest) (nds : List Node) : Prop :=
  (∀ j : Fin N_MERKLE, p.hi j = highOf gd.pos nds j.val) ∧ p.stream = streamOf gd.pos nds

theorem packFields_mkSig (r : MRVal) (gd : GoodDigest) (f : FtsOut) (o : Nat → LayerOut) :
    PackFields (mkSig r gd.pos f o) gd (sentNodes f o) :=
  ⟨fun _ => rfl,rfl⟩

/-- Yukon R1: the packer's route operands, one word per slot (the sign-extended `lui` operand of
the old route code), 36 slots and a zero word per route (37 words a route).  The start-up copies
them from the packed data segment to `0xfdf000` (below the generated region); nothing writes there
afterwards. -/
def routeTab : List Nat := [
  30244864, 85196800, 169984000, 226820096, 293666816, 360775680, 423755776, 486801408,
  549978112, 613416960, 677380096, 767852544, 847253504, 893517824, 964755456, 1027735552,
  1111711744, 1153957888, 1217396736, 1281359872, 1380294656, 1434517504, 1501626368, 1564606464,
  1644412928, 1690828800, 1754267648, 1818230784, 1904541696, 1988104192, 2034368512, 2105606144,
  18446744071583170560, 18446744071662878720, 18446744071709392896, 18446744071772831744, 0, 30244864, 289538048, 85196800,
  169984000, 226820096, 360775680, 427884544, 490864640, 553910272, 617086976, 680525824,
  811597824, 767852544, 914362368, 964755456, 1027735552, 1111711744, 1153957888, 1217396736,
  1281359872, 1380294656, 1434517504, 1501626368, 1564606464, 1644412928, 1690828800, 1754267648,
  1818230784, 1904541696, 1988104192, 2034368512, 2105606144, 18446744071583170560, 18446744071662878720, 18446744071709392896,
  18446744071772831744, 0, 30244864, 289538048, 85196800, 169984000, 226820096, 360775680,
  427884544, 490864640, 553910272, 617086976, 680525824, 811597824, 767852544, 914362368,
  960626688, 1031864320, 1161953280, 1111711744, 1221066752, 1284505600, 1415577600, 1380294656,
  1501626368, 1568735232, 1698824192, 1644412928, 1757937664, 1821376512, 1952448512, 1904541696,
  2055213056, 2105606144, 18446744071583170560, 18446744071662878720, 18446744071709392896, 18446744071772831744, 0, 30244864,
  289538048, 356646912, 85196800, 169984000, 226820096, 427884544, 494993408, 557973504,
  621019136, 684195840, 814743552, 878706688, 767852544, 981471232, 1031864320, 1161953280,
  1111711744, 1221066752, 1284505600, 1415577600, 1380294656, 1501626368, 1568735232, 1698824192,
  1644412928, 1757937664, 1821376512, 1952448512, 1904541696, 2055213056, 2105606144, 18446744071583170560,
  18446744071662878720, 18446744071709392896, 18446744071772831744, 0]

theorem routeTab_length : routeTab.length = 148 := rfl

/-- The route table at `0xfdf000` (Yukon R1). -/
def RouteTabAt (s : MachineState) : Prop :=
  ∀ i < 148, s.getMem (BitVec.ofNat 64 (0xfdf000 + 8 * i)) = BitVec.ofNat 64 (routeTab.getD i 0)

theorem RouteTabAt.keep {s t : MachineState} (h : RouteTabAt s)
    (m : ∀ a : Word, 0xfdf000 ≤ a.toNat → a.toNat < 0xfdf4a0 → t.getMem a = s.getMem a) :
    RouteTabAt t := fun i hi =>
  (m _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).trans (h i hi)

theorem RouteTabAt.frame {s t : MachineState} {rs : List (Nat × Nat)} (h : RouteTabAt s)
    (m : MemEqOutside rs s t) (hr : ∀ r ∈ rs, r.2 ≤ 0xfdf000 ∨ 0xfdf4a0 ≤ r.1) : RouteTabAt t :=
  h.keep fun a lo hi => m a fun r hr' => by
    rcases hr r hr' with h1 | h1
    · exact Or.inr (by omega)
    · exact Or.inl (by omega)

/-- The signer supplies the linked image and the address of the packer.
The output interval is [80, 2834). The remaining writes are private scratch. -/
def PackSpec (image : Image) (entry : Word) : Prop :=
  ∀ (s : MachineState) (p : ParsedSig) (nds : List Node) (gd : GoodDigest),
    s.pc = entry → Encodable p → (∀ x ∈ nds, InMerkle x) → PackFields p gd nds →
    Survive.RodataAt s → RouteTabAt s → PackMem s p nds → DigestInMem s gd → SFit.stack s 80 →
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps image s k cyc t ∧
      Ret s t callerClob [(80,80+S_BYTES),(0x1800,0x1fd0),(0x3600,0x3810),stk s 80] ∧
      readBuffer t 80 S_BYTES = encodeSig p

theorem PackSpec.mkSig_run {image : Image} {entry : Word} (h : PackSpec image entry)
    (s : MachineState) (r : MRVal) (gd : GoodDigest) (f : FtsOut) (o : Nat → LayerOut)
    (pc : s.pc = entry) (ok : Encodable (mkSig r gd.pos f o))
    (valid : ∀ x ∈ sentNodes f o, InMerkle x) (ro : Survive.RodataAt s) (route : RouteTabAt s)
    (mem : PackMem s (mkSig r gd.pos f o) (sentNodes f o))
    (dig : DigestInMem s gd) (sp : SFit.stack s 80) :
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps image s k cyc t ∧
      Ret s t callerClob [(80,2834),(0x1800,0x1fd0),(0x3600,0x3810),stk s 80] ∧
      readBuffer t 80 2754 = encodeSig (mkSig r gd.pos f o) :=
  h s _ _ gd pc ok valid (packFields_mkSig r gd f o) ro route mem dig sp

/-- Legacy contract scoped to the old PackP implementation. -/
def PackP.PackSpec : Prop :=
  ∀ (s : MachineState) (p : ParsedSig) (nds : List Node) (gd : GoodDigest), s.pc = SG_PC_pack_sig → Encodable p → (∀ x ∈ nds, InMerkle x) →
    (∀ j : Fin N_MERKLE, p.hi j = (nds.getD j.val 0).toNat / 2 ^ 120) → p.stream = streamOf gd.pos nds → RodataAt s → PackMem s p nds → DigestInMem s gd →
    StackMS s 80 → (s.getReg .x2).toNat ≤ RO_MS →
    ∃ t k cyc, k ≤ 80000 ∧ cyc ≤ 80000 ∧ Steps signImage s k cyc t ∧ Ret s t callerClob [(80, 2856), (0x1800, 0x1fd0), (0x3600, 0x3810), stk s 80] ∧
      readBuffer t 80 S_BYTES = encodeSig p

/-! ### Survive cycle sheet
The component search caps come from Bud.hard_vals. The linked budget
uses the transform and fresh or cached tree allowances in SFit. -/
def SG_OFFERS : Nat := mTop 2 + mTop 1 + mTop 0 + mTop 4
def sgTreeBlocks (l hard : Nat) : Nat :=
  nGrps l * (12 * (htL l * (htW l - 1) + 1) + 13) + hard
theorem tr_prices : trBl 0 = sgTreeBlocks 0 85606 ∧ trBl 1 = sgTreeBlocks 1 90146 ∧
    trBl 2 = sgTreeBlocks 2 86164 ∧ trBl 3 = sgTreeBlocks 3 111744 := by
  obtain ⟨e0, e1, e2, e3, -⟩ := hard_vals
  simp only [trBl, sgTreeBlocks, if_neg (by decide : ¬ 0 = (3 : Nat)),
    if_neg (by decide : ¬ 1 = (3 : Nat)), if_neg (by decide : ¬ 2 = (3 : Nat)),
    ite_true, e0, e1, e2, e3, true_and]
def SG_ONCE : Nat := SFit.once
def SG_TRY : Nat := SFit.attempt

theorem sg_prices : SG_OFFERS = 4808321 ∧ SG_D = 8329072 ∧ SG_ONCE = 270018965 ∧
    SG_TRY = 1957298062 ∧ REJ_CAP + 1 = 26 ∧ M_FTS = 46563389 := by
  repeat' constructor <;> decide

namespace SFit

theorem sg_room :
    once + (REJ_CAP + 1) * attempt + M_FTS * trial + 5918860909 = CYCLE_LIMIT ∧
    once + (REJ_CAP + 1) * attempt + M_FTS * trial < CYCLE_LIMIT :=
  ⟨envelope, sg_sum (n := REJ_CAP + 1) (m := M_FTS) le_rfl (by decide)
    le_rfl le_rfl le_rfl⟩

theorem offers_table : Survive.signOffers = [mTop 0, mTop 1, mTop 2, mTop 4] := rfl

end SFit

theorem sg_sum : SG_ONCE + (REJ_CAP + 1) * SG_TRY + M_FTS * SFit.trial < CYCLE_LIMIT :=
  SFit.sg_room.2

/-- Up to 47 extra cycles per offer fit at the caps. -/
theorem sg_room :
    SG_ONCE + (REJ_CAP + 1) * SG_TRY + M_FTS * SFit.trial + 5918860909 = CYCLE_LIMIT ∧
    SG_ONCE + (REJ_CAP + 1) * (SG_TRY + 47 * SG_OFFERS) + M_FTS * SFit.trial < CYCLE_LIMIT ∧
    CYCLE_LIMIT ≤ SG_ONCE + (REJ_CAP + 1) * (SG_TRY + 48 * SG_OFFERS) + M_FTS * SFit.trial :=
  ⟨SFit.sg_room.1, by decide, by decide⟩

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- After the transform, jump over the callable coefficient PRF and its return.
The caller supplies the remaining signer text and private data. -/
abbrev coefPrfEntry : Word := 0x13e0#64
abbrev bodyEntry : Word := 0x1440#64

def driver (body : List (BitVec 32)) :=
  0x0640006f#32 :: (TreeField.prfCode ++ (0x00008067#32 :: body))

def signImage (body : List (BitVec 32)) (extra : List Byte) : Image :=
  signWithNTT Ntt.code (driver body) Ntt.data (extra ++ fTables)

variable (body : List (BitVec 32)) (extra : List Byte)

theorem coefPrf_code : CodeAt (signImage body extra) coefPrfEntry TreeField.prfCode := by
  refine ⟨by decide, by decide, ?_, ⟨0x00008067#32 :: body, rfl⟩⟩
  rw [show TreeField.prfCode.length = 23 by rfl]
  decide

theorem coefPrf_ret :
    CodeAt (signImage body extra) (coefPrfEntry + 92#64) [0x00008067#32] :=
  ⟨by decide, by decide, by decide, ⟨body, rfl⟩⟩

theorem body_code (h : body.length < 2 ^ 32) :
    CodeAt (signImage body extra) bodyEntry body :=
  ⟨by decide, by decide, by change 0x1440 + 4 * body.length < 2 ^ 64; omega, List.prefix_refl _⟩

theorem linked (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0) :
    let im := signImage body extra
    CodeAt im 0x1004#64 Ntt.code ∧ im.data.take Ntt.data.length = Ntt.data ∧
    0xfa2660 ≤ dataBase im ∧ dataBase im + 74624 + extra.length = RO_SEARCH_F ∧
    im.data.drop (74624 + extra.length) = fTables ++ signDataSections.flatMap Prod.snd := by
  have a := ntt_f_layout Ntt.code (driver body) Ntt.data extra Ntt.code_length Ntt.data_length he ha
  have len : (extra ++ fTables).length = extra.length + 1728 := by
    rw [List.length_append, fTables_length]
  have b := ntt_layout Ntt.code (driver body) Ntt.data (extra ++ fTables)
    Ntt.code_length Ntt.data_length (by omega) (by omega)
  exact ⟨a.1, b.2.1, a.2⟩

/-- Exact bytes before instantiating the remaining body and private tables. -/
theorem sign_byteSize :
    (signImage body extra).byteSize = 127504 + 4 * body.length + extra.length := by
  have hw : offerBytes.length = 32 := by rfl
  change 4 * (0x3dc0006f#32 :: (Ntt.code ++ driver body)).length +
    (((Ntt.data ++ List.replicate 8 (0 : Byte)) ++ (extra ++ fTables)) ++
      (offerBytes ++ verifyData)).length = _
  simp only [driver, List.length_cons, List.length_append, List.length_replicate,
    Ntt.code_length, Ntt.data_length, show TreeField.prfCode.length = 23 by rfl,
    fTables_length, hw, verifyData_length]
  omega

theorem sign_valid (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 127504 + 4 * body.length + extra.length < MAX_PROGRAM_BYTES) :
    (signImage body extra).Valid ⟨2754⟩ layout69 := by
  refine ⟨by rw [sign_byteSize]; exact hb, ?_, by decide⟩
  have h := (linked body extra he ha).2.2.1
  intro b mem
  simp only [layoutBuffers, layout69, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨by decide, Nat.le_trans (by decide) h⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Link
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Link

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv

/-- Four four-word entry heads jump to one six-word setup, the shared digit loop and its return
(PiHiker's ConvShare; Yukon X1a). After the return come the packer's moved callees (`hlpPackTail`,
Yukon X3) and six never-executed NOPs, then the relocated NTT startup driver. -/
abbrev coefConvertEntry (l : Fin 4) : Word := TreeField.sharedEntry l
abbrev mainEntry : Word := 0x1824#64

def conversionPost (body : List (BitVec 32)) :=
  hlpPackTail ++ (List.replicate 6 0x00000013#32 ++ (NttBoot.driver 0xcf1ff06f#32 ++ body))

def conversionShared (body : List (BitVec 32)) :=
  TreeField.conversionDigitCode ++ (0x00008067#32 :: conversionPost body)

def conversionBlock (l : Fin 4) (tail : List (BitVec 32)) :=
  TreeField.shortHead l ++ tail

def conversions (body : List (BitVec 32)) :=
  0x3e40006f#32 :: conversionBlock 0 (conversionBlock 1 (conversionBlock 2
    (conversionBlock 3 (TreeField.shortInit ++ conversionShared body))))

def convertImage (body : List (BitVec 32)) (extra : List Byte) :=
  signImage (conversions body) extra

variable (body : List (BitVec 32)) (extra : List Byte)

theorem conversions_length : (conversions body).length = 249 + body.length := by
  have headLen (l : Fin 4) : (TreeField.shortHead l).length = 4 := rfl
  have initLen : TreeField.shortInit.length = 6 := rfl
  simp only [conversions, conversionBlock, conversionShared, conversionPost,
    List.length_cons, List.length_append, List.length_replicate,
    headLen, initLen, TreeField.conversion_digit_length, hlpPackTail_length, NttBoot.driver_length]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_code (l : Fin 4) :
    CodeAt (convertImage body extra) (coefConvertEntry l) (TreeField.shortHead l) := by
  fin_cases l
  · exact ⟨by decide, by decide, by decide, ⟨conversionBlock 1 (conversionBlock 2
      (conversionBlock 3 (TreeField.shortInit ++ conversionShared body))), rfl⟩⟩
  · exact ⟨by decide, by decide, by decide, ⟨conversionBlock 2
      (conversionBlock 3 (TreeField.shortInit ++ conversionShared body)), rfl⟩⟩
  · exact ⟨by decide, by decide, by decide, ⟨conversionBlock 3 (TreeField.shortInit ++ conversionShared body), rfl⟩⟩
  · exact ⟨by decide, by decide, by decide, ⟨TreeField.shortInit ++ conversionShared body, rfl⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_init :
    CodeAt (convertImage body extra) 0x1484 TreeField.shortInit :=
  ⟨by decide, by decide, by decide, ⟨conversionShared body, rfl⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_digits :
    CodeAt (convertImage body extra) 0x149c TreeField.conversionDigitCode :=
  ⟨by decide, by decide, by decide, ⟨0x00008067#32 :: conversionPost body, rfl⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem coefConvert_ret :
    CodeAt (convertImage body extra) 0x1568 [0x00008067#32] :=
  ⟨by decide, by decide, by decide, ⟨conversionPost body, rfl⟩⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem convert_tail :
    CodeAt (convertImage body extra) 0x156c hlpPackTail :=
  ⟨by decide, by decide, by decide,
    ⟨List.replicate 6 0x00000013#32 ++ (NttBoot.driver 0xcf1ff06f#32 ++ body), rfl⟩⟩

set_option maxRecDepth 8000 in
theorem convert_driver :
    CodeAt (convertImage body extra) 0x1604 (NttBoot.driver 0xcf1ff06f#32) :=
  ⟨by decide, by decide, by decide, ⟨body, rfl⟩⟩

set_option maxRecDepth 4096 in
theorem main_code (h : body.length < 2 ^ 32) :
    CodeAt (convertImage body extra) mainEntry body :=
  ⟨by decide, by decide, by change 0x1824 + 4 * body.length < 2 ^ 64; omega, List.prefix_refl _⟩

theorem convert_byteSize :
    (convertImage body extra).byteSize = 128500 + 4 * body.length + extra.length := by
  rw [convertImage, sign_byteSize, conversions_length]
  omega

theorem convert_valid (he : extra.length ≤ 63776) (ha : extra.length % 16 = 0)
    (hb : 128500 + 4 * body.length + extra.length < MAX_PROGRAM_BYTES) :
    (convertImage body extra).Valid ⟨2754⟩ layout69 := by
  apply sign_valid _ _ he ha
  rw [conversions_length]
  omega

open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

private theorem skip {im : Image} {pc : Word} {w : BitVec 32}
    (hc : CodeAt im pc [w]) (d : BitVec 21)
    (hd : decodeInstruction w = some (.base (.JAL .x0 d)))
    (s : MachineState) (hp : s.pc = pc) :
    Steps im s 1 1 (s.setPC (pc + signExtend21 d)) := by
  have hf := (CodeAt.fetch_at hc 0 w rfl s (hp.trans (BitVec.add_zero pc).symm)).trans hd
  have hs := Steps.of_j hf
  rwa [hp] at hs

/-- The three entry jumps bypass NTT, PRF and conversion code with no
register or memory effects. -/
theorem main_run (s : MachineState) (hp : s.pc = 0x1000#64) :
    Steps (convertImage body extra) s 3 3 (s.setPC mainEntry) := by
  have h0 : CodeAt (convertImage body extra) 0x1000#64 [0x3dc0006f#32] :=
    ⟨by decide, by decide, by decide, ⟨Ntt.code ++ driver (conversions body), rfl⟩⟩
  have h1 : CodeAt (convertImage body extra) 0x13dc#64 [0x0640006f#32] :=
    ⟨by decide, by decide, by decide, ⟨TreeField.prfCode ++ (0x00008067#32 :: conversions body), rfl⟩⟩
  have h2 : CodeAt (convertImage body extra) bodyEntry [0x3e40006f#32] :=
    ⟨by decide, by decide, by decide, ⟨(conversions body).tail, rfl⟩⟩
  have a := skip h0 0x3dc#21 rfl s hp
  have b := skip h1 100#21 rfl (s.setPC 0x13dc#64) rfl
  have c := skip h2 996#21 rfl (s.setPC bodyEntry) rfl
  exact (a.trans b).trans c

end ShrincsGolfCandidate.S2769.Machine.Survive.Link
