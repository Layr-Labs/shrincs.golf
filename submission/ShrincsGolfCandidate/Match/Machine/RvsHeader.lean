-- Modified 2026-12-18 (Yukon, R-d header part: the header block moves into the freed third `CODE_sort` copy at 0x3dc4; idea: iwantaname21, submission b2b61243; extended by Yukon): the header block sits at 0x3dc4 (`HDR_BASE`); its scanner calls and its jump to the tail stub are re-encoded; `header_run` takes `hlpHeader` (`headerCode_eq`).
-- Modified 2026-12-18 (Yukon, R-b: packer and header tail in the freed `CODE_sort` copy at 0x19dc; idea: iwantaname21, submission b2b61243): 62 words; word 61 jumps to the stub at 0x19dc (`hlpTailStub`: store, `sp`, call of pack at 0x19f8, HALT).
-- Modified 2026-12-18 (Yukon, R1: packer route table): the route table (`RouteTabAt`, at 0xfdf000) is kept to the pack call and passed to `PackSpec`.
-- Modified 2026-12-17. Relink PR 1007 (184985bd) at 0x3dc4 with scanner at 0x5114
-- and PR 1008's packer moved to 0x6e30. The inherited PR 1006/1008 header slot
-- uses the shorter shared scanner from PR 1007. Earlier slot history follows.
-- Modified 2026-12-16. Share the two reconstruction instructions across all 41 header scan calls.
-- Modified 2026-12-16 (Yukon, link P1): never-executed sign nops filled with relocated code; base PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
-- Link the signer tail contiguously from reread through pack and prove the relocated transitions. Tighten the window after the twins routine and relink the out-of-line blocks. The exact bound follows by rewriting. Use the compact read-only data layout. Use the new symmetric table size.
-- Modified 2026-12-17 (Wave V34-A, shared scanRankCode at 0x5434): header relocated to 0x428c (69 words <= 72 words).
import ShrincsGolfCandidate.Match.Machine.SignTop

/-!
# Final header preparation and packing handoff (`RvsHeader.lean`)

Placed at `0x3dc4` (69 RV64IM instructions, immediately preceding the packer).
Performs:
1. Salt restoration from spill slots `0x1a000..0x1a008` into `ADDR_R97` (`0x1060..0x1068`).
2. Top-sibling stripping from slot 36 (`mnodeA 36 = 0x3520`) by `2^19 * 5 * 111237`
   into `ADDR_CARRY` (`0x1090..0x1098`).
3. In-place rank-to-plainNo conversion of `ADDR_BGS_RK` (`0x1500..0x1578`, 15 words) by calling
   `Loop.Row.scanRankCode` at `0x5114` on the existing rodata tables `RO_F_R0`, `RO_F_R1_RAW`,
   `RO_F_MID`, `RO_F_R14`.
4. (Yukon R-b) a jump to the stub at `0x19dc`: the r = 14 store, stack setup (`sp = 0xfa0000`),
   the call of `pack` at `0x19f8`, and a success `HALT` continuation (`x5 = 1`, `x10 = 0`, `ecall`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (Node nodeLo0 nodeLo1)
open Sr Sr.Packed Sr.UO Sr.UO.Guard.Grid
open Ntt.Pass (w)
open Starts (Parts)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace RvsHeaderP

/-! ============================================================================
    SECTION 1: Transition-Counting Rank Math (`plainNo` via `RO_F_*`)
    ============================================================================ -/

/-- Pack 4 rodata rank bytes into the unsigned 32-bit word read by `LWU`. -/
def u32Word (ds : List Nat) : Nat :=
  ds.getD 0 0 + 256 * (ds.getD 1 0 + 256 * (ds.getD 2 0 + 256 * ds.getD 3 0))

/-- Count distinct adjacent 32-bit words in `rankTable U ow r` up to index `j`. -/
def countTrans (U ow r : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => countTrans U ow r j +
      if u32Word (CodeW.digitsAt U ow r (j + 1)) == u32Word (CodeW.digitsAt U ow r j) then 0 else 1

def adj0 (c : Nat) : Nat :=
  let c1 := c + (if c < 97 then 0 else 1)
  c1 + (if c1 < 126 then 0 else 1)

def adj14 (c : Nat) : Nat :=
  c + (if c < 111 then 0 else 1)

theorem u32Word_lt {U ow r k : Nat} (hr : r < 15) (hk : k < CodeW.roundN r) :
    u32Word (CodeW.digitsAt U ow r k) < 2 ^ 32 := by
  have d0 := Survive.rankDigit_lt U ow r k 0 hr hk
  have d1 := Survive.rankDigit_lt U ow r k 1 hr hk
  have d2 := Survive.rankDigit_lt U ow r k 2 hr hk
  have d3 := Survive.rankDigit_lt U ow r k 3 hr hk
  unfold u32Word
  omega

theorem countTrans_le (U ow r k : Nat) : countTrans U ow r k ≤ k := by
  induction k with
  | zero => simp [countTrans]
  | succ k ih =>
    simp only [countTrans]
    split_ifs <;> omega

theorem plainNo_eq_r0 : ∀ k < 512, adj0 (countTrans 16 96 0 k) = CodeW.Dig.plainNo 0 k := by
  decide +kernel

theorem plainNo_eq_r1 : ∀ k < 512, countTrans 16 96 1 k = CodeW.Dig.plainNo 1 k := by
  decide +kernel

theorem plainNo_eq_mid2 : ∀ k < 255, countTrans 16 96 2 k = CodeW.Dig.plainNo 2 k := by
  decide +kernel

theorem plainNo_eq_r14 : ∀ k < 255, adj14 (countTrans 16 96 14 k) = CodeW.Dig.plainNo 14 k := by
  decide +kernel

theorem countTrans_mid_eq {r k : Nat} (hlo : 2 ≤ r) (hhi : r < 14) :
    countTrans 16 96 r k = countTrans 16 96 2 k := by
  have hd : ∀ j, CodeW.digitsAt 16 96 r j = CodeW.digitsAt 16 96 2 j := fun j => by
    simp only [CodeW.digitsAt, CodeW.wordsAt, CodeW.words, CodeW.caps, CodeW.roundE, CodeW.roundWt,
      if_neg (by omega : r ≠ 0), if_neg (by omega : r ≠ 1), if_neg (by omega : ¬r < 2), if_pos hhi]
    rfl
  induction k with
  | zero => rfl
  | succ k ih => simp only [countTrans, ih, hd]

theorem plainNo_eq_mid {r k : Nat} (hlo : 2 ≤ r) (hhi : r < 14) (hk : k < 255) :
    countTrans 16 96 r k = CodeW.Dig.plainNo r k := by
  rw [countTrans_mid_eq hlo hhi, plainNo_eq_mid2 k hk]
  unfold CodeW.Dig.plainNo
  simp only [if_neg (by omega : r ≠ 0), if_neg (by omega : r ≠ 1), if_pos hhi]
  rfl

/-! ============================================================================
    SECTION 2: Machine Code Definitions (69 words at `0x3dc4`)
    ============================================================================ -/

abbrev HDR_BASE : Word := 0x3dc4#64
abbrev SCAN_PC  : Word := 0x5114#64
abbrev pcH (i : Nat) : Word := HDR_BASE + BitVec.ofNat 64 (4 * i)
abbrev pcS (i : Nat) : Word := SCAN_PC + BitVec.ofNat 64 (4 * i)

/-- 6 words [0..6): copy salt from spill `0x1a000..0x1a008` to `ADDR_R97` (`0x1060..0x1068`), leaving `x5 = 0x1000`. -/
def saltCode : List (BitVec 32) := [
  0x0001a2b7#32,  -- lui  x5, 0x1a
  0x0002b303#32,  -- ld   x6, 0(x5)
  0x0082b383#32,  -- ld   x7, 8(x5)
  0x000012b7#32,  -- lui  x5, 0x1
  0x0662b023#32,  -- sd   x6, 0x60(x5)
  0x0672b423#32   -- sd   x7, 0x68(x5)
]

/-- 25 words [6..31): load top sibling at `mnodeA 36` (`0x3520`), divide `(nd / 2^19)` by `556185`, store to `ADDR_CARRY`. -/
def stripCode : List (BitVec 32) := [
  0x00003337#32,  --  0: lui  x6, 0x3
  0x52033383#32,  --  1: ld   x7, 0x520(x6)
  0x52833403#32,  --  2: ld   x8, 0x528(x6)
  0x0133d393#32,  --  3: srli x7, x7, 19
  0x02d41493#32,  --  4: slli x9, x8, 45
  0x009383b3#32,  --  5: add  x7, x7, x9
  0x01345413#32,  --  6: srli x8, x8, 19
  0x000884b7#32,  --  7: lui  x9, 0x88
  0xc9948493#32,  --  8: addi x9, x9, -871
  0x02945533#32,  --  9: divu x10, x8, x9
  0x029475b3#32,  -- 10: remu x11, x8, x9
  0x02059593#32,  -- 11: slli x11, x11, 32
  0x0203d613#32,  -- 12: srli x12, x7, 32
  0x00c585b3#32,  -- 13: add  x11, x11, x12
  0x0295d633#32,  -- 14: divu x12, x11, x9
  0x0295f5b3#32,  -- 15: remu x11, x11, x9
  0x02059593#32,  -- 16: slli x11, x11, 32
  0x02039393#32,  -- 17: slli x7, x7, 32
  0x0203d393#32,  -- 18: srli x7, x7, 32
  0x007585b3#32,  -- 19: add  x11, x11, x7
  0x0295d5b3#32,  -- 20: divu x11, x11, x9
  0x02061613#32,  -- 21: slli x12, x12, 32
  0x00b605b3#32,  -- 22: add  x11, x12, x11
  0x08b2b823#32,  -- 23: sd   x11, 0x90(x5)
  0x08a2bc23#32   -- 24: sd   x10, 0x98(x5)
]

/-- 12 words [31..43): convert r = 0 (`RO_F_R0 = 0xffefb0`) with two zero-weight adjustments and store at `0x1500`. -/
def r0Code : List (BitVec 32) := [
  0x00001937#32,  -- 31: lui   x18, 0x1
  0x50090913#32,  -- 32: addi  x18, x18, 0x500       (x18 = 0x1500)
  0x00fff637#32,  -- 33: lui   x12, 0xfff
  0xfb060613#32,  -- 34: addi  x12, x12, -80         (x12 = 0xffefb0 = RO_F_R0)
  0x2c401fef#32,  -- 35: jal   x31, 0x5114
  0x0615b313#32,  -- 36: sltiu x6, x11, 97
  0x00134313#32,  -- 37: xori  x6, x6, 1
  0x006585b3#32,  -- 38: add   x11, x11, x6
  0x07e5b313#32,  -- 39: sltiu x6, x11, 126
  0x00134313#32,  -- 40: xori  x6, x6, 1
  0x006585b3#32,  -- 41: add   x11, x11, x6
  0x00b93023#32   -- 42: sd    x11, 0(x18)
]

/-- 5 words [43..48): convert r = 1 (`RO_F_R1_RAW = 0xffe7b0`) and store at `0x1508`. -/
def r1Code : List (BitVec 32) := [
  0x00890913#32,  -- 43: addi  x18, x18, 8         (x18 = 0x1508)
  0x00ffe637#32,  -- 44: lui   x12, 0xffe
  0x7b060613#32,  -- 45: addi  x12, x12, 0x7b0       (x12 = 0xffe7b0 = RO_F_R1_RAW)
  0x29801fef#32,  -- 46: jal   x31, 0x5114
  0x00b93023#32   -- 47: sd    x11, 0(x18)
]

/-- 2 words [48..50): initialize mid loop pointers `x18 = 0x1510`, `x19 = 0x1570`. -/
def midInit : List (BitVec 32) := [
  0x00890913#32,  -- 48: addi  x18, x18, 8
  0x06090993#32   -- 49: addi  x19, x18, 0x60
]

/-- 6 words [50..56): convert r = 2..13 (`RO_F_MID = 0xffcf80`) and store to `0x1510..0x1568`. -/
def midLoop : List (BitVec 32) := [
  0x00ffd637#32,  -- 50: lui   x12, 0xffd
  0xf8060613#32,  -- 51: addi  x12, x12, -128        (x12 = 0xffcf80 = RO_F_MID)
  0x28001fef#32,  -- 52: jal   x31, 0x5114
  0x00b93023#32,  -- 53: sd    x11, 0(x18)
  0x00890913#32,  -- 54: addi  x18, x18, 8
  0xff3916e3#32   -- 55: bne   x18, x19, -20         (to 50)
]

/-- 5 words [56..61): convert r = 14 (`RO_F_R14 = 0xffd380`) with one zero-weight adjustment (Yukon R-b: its
final `add x11, x11, x6` is the first word of the stub at 0x19dc). -/
def r14Code : List (BitVec 32) := [
  0x00ffd637#32,  -- 56: lui   x12, 0xffd
  0x38060613#32,  -- 57: addi  x12, x12, 0x380       (x12 = 0xffd380 = RO_F_R14)
  0x26801fef#32,  -- 58: jal   x31, 0x5114
  0x06f5b313#32,  -- 59: sltiu x6, x11, 111
  0x00134313#32   -- 60: xori  x6, x6, 1
]

/-- 1 word [61..62) (Yukon R-b, idea: iwantaname21, submission b2b61243): jump to the stub at 0x19dc, which adds, stores
r = 14 at `0x1570`, sets `sp = 0xfa0000`, calls pack at `0x19f8` and halts. -/
def finishCode : List (BitVec 32) := [
  0xb25fd06f#32   -- 61: jal   x0, 0x19dc
]

def headerCodeImpl : List (BitVec 32) :=
  saltCode ++ stripCode ++ r0Code ++ r1Code ++ midInit ++ midLoop ++ r14Code ++ finishCode

theorem headerCodeImpl_len : headerCodeImpl.length = 62 := rfl

/-! ============================================================================
    SECTION 3: Symbolic Blocks & Address Alignment Helpers
    ============================================================================ -/

def strip0 : List (BitVec 32) := stripCode.take 11
def strip1 : List (BitVec 32) := (stripCode.drop 11).take 5
def strip2 : List (BitVec 32) := (stripCode.drop 16).take 9

shrincs_block saltBlk         := symRun {} saltCode       0x1000#64 6
shrincs_block strip0Blk       := symRun {} strip0         0x1000#64 11
shrincs_block strip1Blk       := symRun {} strip1         0x1000#64 5
shrincs_block strip2Blk       := symRun {} strip2         0x1000#64 9

shrincs_block scanProBlk      := symRun {} (Loop.Row.scanRankCode.take 2) (pcS 0) 2
shrincs_block scanZBlk        := symRun {} ((Loop.Row.scanRankCode.drop 3).take 1) (pcS 3) 1
shrincs_block scanPreBrBlk    := symRun {} ((Loop.Row.scanRankCode.drop 5).take 2) (pcS 5) 2
shrincs_block scanTailEqBlk   := symRun {} ((Loop.Row.scanRankCode.drop 8).take 3) (pcS 8) 3
shrincs_block scanTailNeBlk   := symRun {} ((Loop.Row.scanRankCode.drop 7).take 4) (pcS 7) 4

shrincs_block r0PreBlk        := symRun {} (r0Code.take 5) (pcH 31) 5
shrincs_block r0PostR1PreBlk  := symRun {} (r0Code.drop 5 ++ r1Code.take 4) (pcH 36) 11
shrincs_block r1PostMidPreBlk := symRun {} (r1Code.drop 4 ++ midInit ++ midLoop.take 3) (pcH 47) 6
shrincs_block midPreBlk       := symRun {} (midLoop.take 3) (pcH 50) 3
shrincs_block midLoopEndBlk   := symRun {} (midLoop.drop 3) (pcH 53) 3
shrincs_block r14PreBlk       := symRun {} (r14Code.take 3) (pcH 56) 3
shrincs_block r14PostFinBlk   := symRun {} (r14Code.drop 3 ++ finishCode) (pcH 59) 3
shrincs_block stubBlk         := symRun {} (ShrincsGolfCandidate.S2769.Machine.hlpTailStub.take 4) 0x19dc#64 4
shrincs_block haltPrepBlk     := symRun {} ((ShrincsGolfCandidate.S2769.Machine.hlpTailStub.drop 4).take 2) 0x19ec#64 2

theorem align4_mask (n : Nat) (_hn : 0x3dc4 + 4 * n < 2 ^ 64) :
    (HDR_BASE + BitVec.ofNat 64 (4 * n)) &&& ~~~1#64 = HDR_BASE + BitVec.ofNat 64 (4 * n) := by
  have heq : HDR_BASE + BitVec.ofNat 64 (4 * n) = BitVec.ofNat 64 (0x3dc4 + 4 * n) :=
    bv_ofNat_add 0x3dc4 (4 * n)
  rw [heq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one, BitVec.getLsbD_ofNat, hi,
    decide_true, Bool.true_and]
  cases i with
  | zero =>
    have h0 : (0x3dc4 + 4 * n).testBit 0 = false := by
      rw [Nat.testBit_zero]; simp; omega
    simp [h0]
  | succ j =>
    have h1 : (1 : Nat).testBit (j + 1) = false := by
      rw [Nat.testBit_succ]; simp
    simp [h1]

/-! ============================================================================
    SECTION 4: `scanRankCode` Verification on `RodataAt`
    ============================================================================ -/

private theorem getWord32_eq_bytes {s : MachineState} {a : Nat}
    (ha : a % 4 = 0) (hb : a + 4 ≤ MEMORY_BYTES) :
    (s.getWord32 (BitVec.ofNat 64 a)).toNat =
      (s.getByte (BitVec.ofNat 64 a)).toNat + 256 *
        ((s.getByte (BitVec.ofNat 64 (a + 1))).toNat + 256 *
          ((s.getByte (BitVec.ofNat 64 (a + 2))).toNat + 256 *
            (s.getByte (BitVec.ofNat 64 (a + 3))).toNat)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlt (j : Nat) (hj : j < 4) : a + j < 2 ^ 64 := by omega
  have halign (j : Nat) (hj : j < 4) :
      alignToDword (BitVec.ofNat 64 (a + j)) = alignToDword (BitVec.ofNat 64 a) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, alignToDword_toNat, bv_ofNat_toNat_of_lt (hlt j hj),
      bv_ofNat_toNat_of_lt (by omega : a < 2 ^ 64)]
    omega
  have hboff (j : Nat) (hj : j < 4) : byteOffset (BitVec.ofNat 64 (a + j)) = a % 8 + j := by
    rw [byteOffset_eq, bv_ofNat_toNat_of_lt (hlt j hj)]
    omega
  have hboff0 : byteOffset (BitVec.ofNat 64 a) = a % 8 := by
    simpa using hboff 0 (by omega)
  simp only [MachineState.getWord32, MachineState.getByte, halign 0 (by omega),
    halign 1 (by omega), halign 2 (by omega), halign 3 (by omega),
    hboff 0 (by omega), hboff 1 (by omega), hboff 2 (by omega), hboff 3 (by omega), hboff0]
  set w0 := s.getMem (alignToDword (BitVec.ofNat 64 a))
  have hbyte (k : Nat) (hk : k < 8) :
      (extractByte w0 k).toNat = (w0.toNat / 2 ^ (8 * k)) % 256 := by
    simp [extractByte, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_comm]
  have hword (q : Nat) (hq : q < 2) :
      (extractWord32 w0 q).toNat = (w0.toNat / 2 ^ (32 * q)) % 2 ^ 32 := by
    simp [extractWord32, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mul_comm]
  have hq : a % 8 = 0 ∨ a % 8 = 4 := by omega
  rcases hq with h0 | h4
  · rw [h0]
    simp only [Nat.zero_div, Nat.zero_add]
    rw [hword 0 (by omega), hbyte 0 (by omega), hbyte 1 (by omega), hbyte 2 (by omega),
      hbyte 3 (by omega)]
    omega
  · rw [h4]
    have hd : (4 : Nat) / 4 = 1 := rfl
    rw [hd, hword 1 (by omega), hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega),
      hbyte 7 (by omega)]
    have hb0 : 8 * 4 = 32 * 1 + 0 := rfl
    have hb1 : 8 * 5 = 32 * 1 + 8 := rfl
    have hb2 : 8 * 6 = 32 * 1 + 16 := rfl
    have hb3 : 8 * 7 = 32 * 1 + 24 := rfl
    rw [hb0, hb1, hb2, hb3, pow_add, pow_add, pow_add,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    simp only [pow_zero, Nat.mul_one]
    omega

private theorem rankWord32 {s : MachineState} (hro : Survive.RodataAt s) {r k : Nat}
    (hr : r < 15) (hk : k < CodeW.roundN r) :
    (s.getWord32 (BitVec.ofNat 64 (Survive.rankBase 16 96 r + 4 * k))).zeroExtend 64 =
      w (u32Word (CodeW.digitsAt 16 96 r k)) := by
  obtain ⟨ha, _, hu⟩ := Survive.rankBase_bounds 16 96 r
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hro_lim : RO_TOP_LIMIT ≤ MEMORY_BYTES := by decide
  have hk_bound : 4 * k + 4 ≤ 2048 := by
    unfold CodeW.roundN at hk
    split_ifs at hk <;> omega
  have hdiv : (Survive.rankBase 16 96 r + 4 * k) % 4 = 0 := by omega
  have hmem : (Survive.rankBase 16 96 r + 4 * k) + 4 ≤ MEMORY_BYTES := by omega
  have hb_eq := getWord32_eq_bytes (s := s) hdiv hmem
  have hdig (j : Nat) (hj : j < 4) :
      (s.getByte (BitVec.ofNat 64 (Survive.rankBase 16 96 r + 4 * k + j))).toNat =
        (CodeW.digitsAt 16 96 r k).getD j 0 := by
    have hd := hro.rankDigit 16 96 r k j hr hk hj
    rw [show Survive.rankBase 16 96 r + (4 * k + j) = Survive.rankBase 16 96 r + 4 * k + j by omega] at hd
    have hc := congrArg BitVec.toNat hd
    have hlt_d : (CodeW.digitsAt 16 96 r k).getD j 0 < 256 := Survive.rankDigit_lt 16 96 r k j hr hk
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hc
    have h1 : (s.getByte (BitVec.ofNat 64 (Survive.rankBase 16 96 r + 4 * k + j))).toNat < 2 ^ 8 :=
      BitVec.isLt _
    omega
  have hd0 := hdig 0 (by decide)
  have hd1 := hdig 1 (by decide)
  have hd2 := hdig 2 (by decide)
  have hd3 := hdig 3 (by decide)
  simp only [Nat.add_zero] at hd0
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, hb_eq, hd0, hd1, hd2, hd3]
  have hwlt := u32Word_lt (U := 16) (ow := 96) hr hk
  rw [w, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rfl

private theorem scanLoop_run {im : Image} (hc : CodeAt im SCAN_PC Loop.Row.scanRankCode)
    {r k : Nat} (hr : r < 15) (hk : k < CodeW.roundN r) :
    ∀ (m j acc : Nat) (s : MachineState),
      j + (m + 1) = k →
      s.pc = pcS 4 →
      Survive.RodataAt s →
      s.getReg .x6 = w (u32Word (CodeW.digitsAt 16 96 r j)) →
      s.getReg .x10 = w (m + 1) →
      s.getReg .x11 = w acc →
      s.getReg .x12 = BitVec.ofNat 64 (Survive.rankBase 16 96 r + 4 * j) →
      ∃ t ks, ks ≤ 7 * (m + 1) ∧ Steps im s ks ks t ∧
        t.pc = pcS 11 ∧
        t.getReg .x11 = w (acc + (countTrans 16 96 r k - countTrans 16 96 r j)) ∧
        t.getReg .x18 = s.getReg .x18 ∧
        t.getReg .x19 = s.getReg .x19 ∧
        t.getReg .x31 = s.getReg .x31 ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro m
  induction m with
  | zero =>
    intro j acc s hjm hpc hro hx6 hx10 hx11 hx12
    have hj1 : j + 1 = k := hjm
    have hlt_k : j + 1 < CodeW.roundN r := by omega
    obtain ⟨ha, _, hu⟩ := Survive.rankBase_bounds 16 96 r
    have hm : MEMORY_BYTES = 2 ^ 24 := rfl
    have hro_lim : RO_TOP_LIMIT ≤ MEMORY_BYTES := by decide
    have hk_bound : 4 * (j + 1) + 4 ≤ 2048 := by
      unfold CodeW.roundN at hlt_k; split_ifs at hlt_k <;> omega
    have haddr4 : s.getReg .x12 + 4#64 = BitVec.ofNat 64 (Survive.rankBase 16 96 r + 4 * (j + 1)) := by
      rw [hx12, bv_ofNat_add]; apply congrArg (BitVec.ofNat 64); omega
    have hacc4 : accessValid (BitVec.ofNat 64 (Survive.rankBase 16 96 r + 4 * (j + 1))) 4 = true :=
      accessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have hf : fetch im s = some (.base (.LWU .x7 .x12 4#12)) :=
      (CodeAt.fetch_at hc 4 0x00466383#32 (by decide) s (by simpa [pcS] using hpc)).trans rfl
    let u := (s.setReg .x7 ((s.getWord32 (s.getReg .x12 + 4#64)).zeroExtend 64)).setPC (pcS 5)
    have hstep4 : Steps im s 1 1 u := by
      refine Steps.step hf ?_ (Steps.refl _)
      have hsign : signExtend12 4#12 = 4#64 := rfl
      have hpc4 : s.pc + 4 = pcS 5 := by rw [hpc]; exact bv_ofNat_add _ 4
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hsign, haddr4, hacc4,
        if_true, u]
      rw [hpc4]
    have hu_pc : u.pc = pcS 5 := rfl
    have hu6 : u.getReg .x6 = w (u32Word (CodeW.digitsAt 16 96 r j)) := by
      simp only [u, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      rw [if_neg (by decide)]; exact hx6
    have hu7 : u.getReg .x7 = w (u32Word (CodeW.digitsAt 16 96 r (j + 1))) := by
      change (s.getWord32 (s.getReg .x12 + 4#64)).zeroExtend 64 = _
      rw [haddr4]
      exact rankWord32 hro hr hlt_k
    have hu10 : u.getReg .x10 = w 1 := by
      simp only [u, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      rw [if_neg (by decide)]; exact hx10
    have hu11 : u.getReg .x11 = w acc := by
      simp only [u, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      rw [if_neg (by decide)]; exact hx11
    have hpre := symRun_sound scanPreBrBlk (CodeAt.sub hc 5 2 (by decide)) u hu_pc (by
      simp only [Result.obligs, scanPreBrBlk.res, Oblig.all])
    set p := scanPreBrBlk.res.toState u
    have hp6 : p.getReg .x6 = w (u32Word (CodeW.digitsAt 16 96 r j)) := by
      simpa [p, Result.toState, SymState.toState_getReg, scanPreBrBlk.res, RegFile.get, E.eval] using hu6
    have hp7 : p.getReg .x7 = w (u32Word (CodeW.digitsAt 16 96 r (j + 1))) := by
      simpa [p, Result.toState, SymState.toState_getReg, scanPreBrBlk.res, RegFile.get, E.eval] using hu7
    have hp10 : p.getReg .x10 = w 1 := by
      simpa [p, Result.toState, SymState.toState_getReg, scanPreBrBlk.res, RegFile.get, E.eval] using hu10
    have hp11 : p.getReg .x11 = w acc := by
      simpa [p, Result.toState, SymState.toState_getReg, scanPreBrBlk.res, RegFile.get, E.eval] using hu11
    have hreg_p (rg : Reg) (hrg : rg ∈ [Reg.x18, Reg.x19, Reg.x31]) : p.getReg rg = s.getReg rg := by
      have h1 : p.getReg rg = u.getReg rg :=
        SymState.regsPreserved (clob := [.x12]) rfl u _ rg
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
              rcases hrg with rfl | rfl | rfl <;> decide)
      rw [h1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl | rfl <;>
        (simp only [u, MachineState.getReg, MachineState.setReg, MachineState.setPC]; rw [if_neg (by decide)])
    have hneq1 : ((w 1 : Word) + 0xffffffffffffffff#64 != 0#64) = false := by decide
    by_cases heq : u32Word (CodeW.digitsAt 16 96 r (j + 1)) = u32Word (CodeW.digitsAt 16 96 r j)
    · have hb : (w (u32Word (CodeW.digitsAt 16 96 r (j + 1))) ==
          w (u32Word (CodeW.digitsAt 16 96 r j))) = true := by simp [heq]
      have hp_pc : p.pc = pcS 8 := by
        simp only [p, Result.toState, SymState.toState_pc, scanPreBrBlk.res, E.eval, CmpOp.eval,
          hu6, hu7, hb]
        decide
      have htail := symRun_sound scanTailEqBlk (CodeAt.sub hc 8 3 (by decide)) p hp_pc (by
        simp only [Result.obligs, scanTailEqBlk.res, Oblig.all])
      set t := scanTailEqBlk.res.toState p
      have hpt : t.pc = pcS 11 := by
        simp only [t, Result.toState, SymState.toState_pc, scanTailEqBlk.res, E.eval, BinOp.eval,
          CmpOp.eval, hp10, hneq1]
        decide
      have hx11_t : t.getReg .x11 = w (acc + (countTrans 16 96 r k - countTrans 16 96 r j)) := by
        rw [← hj1]
        have hstep0 : countTrans 16 96 r (j + 1) = countTrans 16 96 r j := by
          simp only [countTrans, heq, beq_self_eq_true, ↓reduceIte, Nat.add_zero]
        rw [hstep0, Nat.sub_self, Nat.add_zero]
        simpa [t, Result.toState, SymState.toState_getReg, scanTailEqBlk.res, RegFile.get, E.eval] using hp11
      have hreg_t (rg : Reg) (hrg : rg ∈ [Reg.x18, Reg.x19, Reg.x31]) : t.getReg rg = s.getReg rg := by
        have h1 : t.getReg rg = p.getReg rg :=
          SymState.regsPreserved (clob := [.x6, .x10]) rfl p _ rg
            (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
                rcases hrg with rfl | rfl | rfl <;> decide)
        exact h1.trans (hreg_p rg hrg)
      refine ⟨t, 6, by omega, Steps.of_eq ((hstep4.trans hpre).trans htail) rfl rfl, hpt, hx11_t,
        hreg_t .x18 (by simp), hreg_t .x19 (by simp), hreg_t .x31 (by simp),
        fun a => (SymState.memEq_of_nil rfl p _ a).trans (SymState.memEq_of_nil rfl u _ a)⟩
    · have hwne : (w (u32Word (CodeW.digitsAt 16 96 r (j + 1))) ==
          w (u32Word (CodeW.digitsAt 16 96 r j))) = false := by
        rw [beq_eq_false_iff_ne]
        intro hweq
        have hcn := congrArg BitVec.toNat hweq
        have hl1 := u32Word_lt (U := 16) (ow := 96) hr hlt_k
        have hl0 : u32Word (CodeW.digitsAt 16 96 r j) < 2 ^ 32 :=
          u32Word_lt (U := 16) (ow := 96) hr (by omega)
        rw [w, w, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at hcn
        exact heq hcn
      have hp_pc : p.pc = pcS 7 := by
        simp only [p, Result.toState, SymState.toState_pc, scanPreBrBlk.res, E.eval, CmpOp.eval,
          hu6, hu7, hwne]
        decide
      have htail := symRun_sound scanTailNeBlk (CodeAt.sub hc 7 4 (by decide)) p hp_pc (by
        simp only [Result.obligs, scanTailNeBlk.res, Oblig.all])
      set t := scanTailNeBlk.res.toState p
      have hpt : t.pc = pcS 11 := by
        simp only [t, Result.toState, SymState.toState_pc, scanTailNeBlk.res, E.eval, BinOp.eval,
          CmpOp.eval, hp10, hneq1]
        decide
      have hx11_t : t.getReg .x11 = w (acc + (countTrans 16 96 r k - countTrans 16 96 r j)) := by
        rw [← hj1]
        have hbi : (if u32Word (CodeW.digitsAt 16 96 r (j + 1)) ==
            u32Word (CodeW.digitsAt 16 96 r j) then 0 else 1) = 1 := by
          rw [if_neg (by simp [heq])]
        have hstep1 : countTrans 16 96 r (j + 1) = countTrans 16 96 r j + 1 := by
          simp only [countTrans, hbi]
        rw [hstep1, show countTrans 16 96 r j + 1 - countTrans 16 96 r j = 1 by omega]
        simp only [t, Result.toState, SymState.toState_getReg, scanTailNeBlk.res, RegFile.get, E.eval,
          BinOp.eval, hp11, w]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hreg_t (rg : Reg) (hrg : rg ∈ [Reg.x18, Reg.x19, Reg.x31]) : t.getReg rg = s.getReg rg := by
        have h1 : t.getReg rg = p.getReg rg :=
          SymState.regsPreserved (clob := [.x6, .x10, .x11]) rfl p _ rg
            (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
                rcases hrg with rfl | rfl | rfl <;> decide)
        exact h1.trans (hreg_p rg hrg)
      refine ⟨t, 7, by omega, Steps.of_eq ((hstep4.trans hpre).trans htail) rfl rfl, hpt, hx11_t,
        hreg_t .x18 (by simp), hreg_t .x19 (by simp), hreg_t .x31 (by simp),
        fun a => (SymState.memEq_of_nil rfl p _ a).trans (SymState.memEq_of_nil rfl u _ a)⟩
  | succ m ih =>
    intro j acc s hjm hpc hro hx6 hx10 hx11 hx12
    have hj1 : j + 1 < k := by omega
    have hlt_j1 : j + 1 < CodeW.roundN r := by omega
    obtain ⟨ha, _, hu⟩ := Survive.rankBase_bounds 16 96 r
    have hm : MEMORY_BYTES = 2 ^ 24 := rfl
    have hro_lim : RO_TOP_LIMIT ≤ MEMORY_BYTES := by decide
    have hk_bound : 4 * (j + 1) + 4 ≤ 2048 := by
      unfold CodeW.roundN at hlt_j1; split_ifs at hlt_j1 <;> omega
    have haddr4 : s.getReg .x12 + 4#64 = BitVec.ofNat 64 (Survive.rankBase 16 96 r + 4 * (j + 1)) := by
      rw [hx12, bv_ofNat_add]; apply congrArg (BitVec.ofNat 64); omega
    have hacc4 : accessValid (BitVec.ofNat 64 (Survive.rankBase 16 96 r + 4 * (j + 1))) 4 = true :=
      accessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have hf : fetch im s = some (.base (.LWU .x7 .x12 4#12)) :=
      (CodeAt.fetch_at hc 4 0x00466383#32 (by decide) s (by simpa [pcS] using hpc)).trans rfl
    let u := (s.setReg .x7 ((s.getWord32 (s.getReg .x12 + 4#64)).zeroExtend 64)).setPC (pcS 5)
    have hstep4 : Steps im s 1 1 u := by
      refine Steps.step hf ?_ (Steps.refl _)
      have hsign : signExtend12 4#12 = 4#64 := rfl
      have hpc4 : s.pc + 4 = pcS 5 := by rw [hpc]; exact bv_ofNat_add _ 4
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hsign, haddr4, hacc4,
        if_true, u]
      rw [hpc4]
    have hu_pc : u.pc = pcS 5 := rfl
    have hu6 : u.getReg .x6 = w (u32Word (CodeW.digitsAt 16 96 r j)) := by
      simp only [u, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      rw [if_neg (by decide)]; exact hx6
    have hu7 : u.getReg .x7 = w (u32Word (CodeW.digitsAt 16 96 r (j + 1))) := by
      change (s.getWord32 (s.getReg .x12 + 4#64)).zeroExtend 64 = _
      rw [haddr4]
      exact rankWord32 hro hr hlt_j1
    have hm_lt : m + 1 < 512 := by
      have : CodeW.roundN r ≤ 512 := by unfold CodeW.roundN; split_ifs <;> decide
      omega
    have hu10 : u.getReg .x10 = w (m + 2) := by
      simp only [u, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      rw [if_neg (by decide)]; exact hx10
    have hu11 : u.getReg .x11 = w acc := by
      simp only [u, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      rw [if_neg (by decide)]; exact hx11
    have hu12 : u.getReg .x12 = BitVec.ofNat 64 (Survive.rankBase 16 96 r + 4 * j) := by
      simp only [u, MachineState.getReg, MachineState.setReg, MachineState.setPC]
      rw [if_neg (by decide)]; exact hx12
    have hpre := symRun_sound scanPreBrBlk (CodeAt.sub hc 5 2 (by decide)) u hu_pc (by
      simp only [Result.obligs, scanPreBrBlk.res, Oblig.all])
    set p := scanPreBrBlk.res.toState u
    have hp7 : p.getReg .x7 = w (u32Word (CodeW.digitsAt 16 96 r (j + 1))) := by
      simpa [p, Result.toState, SymState.toState_getReg, scanPreBrBlk.res, RegFile.get, E.eval] using hu7
    have hp10 : p.getReg .x10 = w (m + 2) := by
      simpa [p, Result.toState, SymState.toState_getReg, scanPreBrBlk.res, RegFile.get, E.eval] using hu10
    have hp11 : p.getReg .x11 = w acc := by
      simpa [p, Result.toState, SymState.toState_getReg, scanPreBrBlk.res, RegFile.get, E.eval] using hu11
    have hp12 : p.getReg .x12 = BitVec.ofNat 64 (Survive.rankBase 16 96 r + 4 * (j + 1)) := by
      simp only [p, Result.toState, SymState.toState_getReg, scanPreBrBlk.res, RegFile.get, E.eval,
        BinOp.eval, hu12, bv_ofNat_add]
      apply congrArg (BitVec.ofNat 64); omega
    have hreg_p (rg : Reg) (hrg : rg ∈ [Reg.x18, Reg.x19, Reg.x31]) : p.getReg rg = s.getReg rg := by
      have h1 : p.getReg rg = u.getReg rg :=
        SymState.regsPreserved (clob := [.x12]) rfl u _ rg
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
              rcases hrg with rfl | rfl | rfl <;> decide)
      rw [h1]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
      rcases hrg with rfl | rfl | rfl <;>
        (simp only [u, MachineState.getReg, MachineState.setReg, MachineState.setPC]; rw [if_neg (by decide)])
    have hneq : ((w (m + 2) : Word) + 0xffffffffffffffff#64 != 0#64) = true := by
      have hx5_sub : (w (m + 2) : Word) + 0xffffffffffffffff#64 = w (m + 1) := by
        rw [show (0xffffffffffffffff#64 : Word) = -1#64 from rfl, ← BitVec.sub_eq_add_neg]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, w, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          bv_ofNat_toNat_of_lt (by omega)]
        omega
      rw [hx5_sub, bne_iff_ne]
      intro hz
      have := congrArg BitVec.toNat hz
      rw [w, bv_ofNat_toNat_of_lt (by omega), BitVec.toNat_zero] at this
      omega
    have hcnt_mono : countTrans 16 96 r j ≤ countTrans 16 96 r (j + 1) := by
      simp only [countTrans]; split_ifs <;> omega
    have hcnt_le : countTrans 16 96 r (j + 1) ≤ countTrans 16 96 r k := by
      have aux : ∀ d, countTrans 16 96 r (j + 1) ≤ countTrans 16 96 r (j + 1 + d) := by
        intro d; induction d with
        | zero => exact le_rfl
        | succ d idh =>
          have hs : countTrans 16 96 r (j + 1 + d) ≤ countTrans 16 96 r (j + 1 + d + 1) := by
            simp only [countTrans, show j + 1 + d + 1 = (j + 1 + d) + 1 from rfl]; split_ifs <;> omega
          exact idh.trans hs
      simpa [show j + 1 + (m + 1) = k by omega] using aux (m + 1)
    let stepDelta := if u32Word (CodeW.digitsAt 16 96 r (j + 1)) == u32Word (CodeW.digitsAt 16 96 r j) then 0 else 1
    have hcnt_step : countTrans 16 96 r (j + 1) = countTrans 16 96 r j + stepDelta := rfl
    have harith : acc + stepDelta + (countTrans 16 96 r k - countTrans 16 96 r (j + 1)) =
        acc + (countTrans 16 96 r k - countTrans 16 96 r j) := by
      omega
    by_cases heq : u32Word (CodeW.digitsAt 16 96 r (j + 1)) = u32Word (CodeW.digitsAt 16 96 r j)
    · have hb : (w (u32Word (CodeW.digitsAt 16 96 r (j + 1))) ==
          w (u32Word (CodeW.digitsAt 16 96 r j))) = true := by simp [heq]
      have hp_pc : p.pc = pcS 8 := by
        simp only [p, Result.toState, SymState.toState_pc, scanPreBrBlk.res, E.eval, CmpOp.eval,
          hu6, hu7, hb]
        decide
      have htail := symRun_sound scanTailEqBlk (CodeAt.sub hc 8 3 (by decide)) p hp_pc (by
        simp only [Result.obligs, scanTailEqBlk.res, Oblig.all])
      set v := scanTailEqBlk.res.toState p
      have hv_pc : v.pc = pcS 4 := by
        simp only [v, Result.toState, SymState.toState_pc, scanTailEqBlk.res, E.eval, BinOp.eval,
          CmpOp.eval, hp10, hneq]
        decide
      have hv6 : v.getReg .x6 = w (u32Word (CodeW.digitsAt 16 96 r (j + 1))) := by
        simp only [v, Result.toState, SymState.toState_getReg, scanTailEqBlk.res, RegFile.get, E.eval]
        exact hp7
      have hv10 : v.getReg .x10 = w (m + 1) := by
        simp only [v, Result.toState, SymState.toState_getReg, scanTailEqBlk.res, RegFile.get, E.eval,
          BinOp.eval, hp10]
        rw [show (0xffffffffffffffff#64 : Word) = -1#64 from rfl, ← BitVec.sub_eq_add_neg]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, w, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          bv_ofNat_toNat_of_lt (by omega)]
        omega
      have hsd0 : stepDelta = 0 := by simp [stepDelta, heq]
      have hv11 : v.getReg .x11 = w (acc + stepDelta) := by
        rw [hsd0, Nat.add_zero]
        simpa [v, Result.toState, SymState.toState_getReg, scanTailEqBlk.res, RegFile.get, E.eval] using hp11
      have hv12 : v.getReg .x12 = BitVec.ofNat 64 (Survive.rankBase 16 96 r + 4 * (j + 1)) := by
        simpa [v, Result.toState, SymState.toState_getReg, scanTailEqBlk.res, RegFile.get, E.eval] using hp12
      have hv_mem : ∀ a, v.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil rfl p _ a).trans (SymState.memEq_of_nil rfl u _ a)
      have hv_ro : Survive.RodataAt v := fun idx hidx => (hv_mem _).trans (hro idx hidx)
      obtain ⟨t, ks_rec, hks_rec, ht_st, ht_pc, ht11, ht18, ht19, ht31, ht_mem⟩ :=
        ih (j + 1) (acc + stepDelta) v (by omega) hv_pc hv_ro hv6 hv10 hv11 hv12
      rw [harith] at ht11
      have hreg_v (rg : Reg) (hrg : rg ∈ [Reg.x18, Reg.x19, Reg.x31]) : v.getReg rg = s.getReg rg := by
        have h1 : v.getReg rg = p.getReg rg :=
          SymState.regsPreserved (clob := [.x6, .x10]) rfl p _ rg
            (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
                rcases hrg with rfl | rfl | rfl <;> decide)
        exact h1.trans (hreg_p rg hrg)
      refine ⟨t, 6 + ks_rec, by omega,
        Steps.of_eq (((hstep4.trans hpre).trans htail).trans ht_st) rfl rfl, ht_pc, ht11,
        ht18.trans (hreg_v .x18 (by simp)), ht19.trans (hreg_v .x19 (by simp)),
        ht31.trans (hreg_v .x31 (by simp)), fun a => (ht_mem a).trans (hv_mem a)⟩
    · have hwne : (w (u32Word (CodeW.digitsAt 16 96 r (j + 1))) ==
          w (u32Word (CodeW.digitsAt 16 96 r j))) = false := by
        rw [beq_eq_false_iff_ne]
        intro hweq
        have hcn := congrArg BitVec.toNat hweq
        have hl1 := u32Word_lt (U := 16) (ow := 96) hr hlt_j1
        have hl0 : u32Word (CodeW.digitsAt 16 96 r j) < 2 ^ 32 :=
          u32Word_lt (U := 16) (ow := 96) hr (by omega)
        rw [w, w, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at hcn
        exact heq hcn
      have hp_pc : p.pc = pcS 7 := by
        simp only [p, Result.toState, SymState.toState_pc, scanPreBrBlk.res, E.eval, CmpOp.eval,
          hu6, hu7, hwne]
        decide
      have htail := symRun_sound scanTailNeBlk (CodeAt.sub hc 7 4 (by decide)) p hp_pc (by
        simp only [Result.obligs, scanTailNeBlk.res, Oblig.all])
      set v := scanTailNeBlk.res.toState p
      have hv_pc : v.pc = pcS 4 := by
        simp only [v, Result.toState, SymState.toState_pc, scanTailNeBlk.res, E.eval, BinOp.eval,
          CmpOp.eval, hp10, hneq]
        decide
      have hv6 : v.getReg .x6 = w (u32Word (CodeW.digitsAt 16 96 r (j + 1))) := by
        simp only [v, Result.toState, SymState.toState_getReg, scanTailNeBlk.res, RegFile.get, E.eval]
        exact hp7
      have hv10 : v.getReg .x10 = w (m + 1) := by
        simp only [v, Result.toState, SymState.toState_getReg, scanTailNeBlk.res, RegFile.get, E.eval,
          BinOp.eval, hp10]
        rw [show (0xffffffffffffffff#64 : Word) = -1#64 from rfl, ← BitVec.sub_eq_add_neg]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, w, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
          bv_ofNat_toNat_of_lt (by omega)]
        omega
      have hsd1 : stepDelta = 1 := by simp [stepDelta, heq]
      have hv11 : v.getReg .x11 = w (acc + stepDelta) := by
        rw [hsd1]
        simp only [v, Result.toState, SymState.toState_getReg, scanTailNeBlk.res, RegFile.get, E.eval,
          BinOp.eval, hp11, w]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hv12 : v.getReg .x12 = BitVec.ofNat 64 (Survive.rankBase 16 96 r + 4 * (j + 1)) := by
        simpa [v, Result.toState, SymState.toState_getReg, scanTailNeBlk.res, RegFile.get, E.eval] using hp12
      have hv_mem : ∀ a, v.getMem a = s.getMem a := fun a =>
        (SymState.memEq_of_nil rfl p _ a).trans (SymState.memEq_of_nil rfl u _ a)
      have hv_ro : Survive.RodataAt v := fun idx hidx => (hv_mem _).trans (hro idx hidx)
      obtain ⟨t, ks_rec, hks_rec, ht_st, ht_pc, ht11, ht18, ht19, ht31, ht_mem⟩ :=
        ih (j + 1) (acc + stepDelta) v (by omega) hv_pc hv_ro hv6 hv10 hv11 hv12
      rw [harith] at ht11
      have hreg_v (rg : Reg) (hrg : rg ∈ [Reg.x18, Reg.x19, Reg.x31]) : v.getReg rg = s.getReg rg := by
        have h1 : v.getReg rg = p.getReg rg :=
          SymState.regsPreserved (clob := [.x6, .x10, .x11]) rfl p _ rg
            (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrg
                rcases hrg with rfl | rfl | rfl <;> decide)
        exact h1.trans (hreg_p rg hrg)
      refine ⟨t, 7 + ks_rec, by omega,
        Steps.of_eq (((hstep4.trans hpre).trans htail).trans ht_st) rfl rfl, ht_pc, ht11,
        ht18.trans (hreg_v .x18 (by simp)), ht19.trans (hreg_v .x19 (by simp)),
        ht31.trans (hreg_v .x31 (by simp)), fun a => (ht_mem a).trans (hv_mem a)⟩

theorem scanRank_run {im : Image} (hc : CodeAt im SCAN_PC Loop.Row.scanRankCode)
    {s : MachineState} {r k : Nat} {retPC : Word}
    (hr : r < 15) (hk : k < CodeW.roundN r)
    (hpc : s.pc = SCAN_PC) (hro : Survive.RodataAt s)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (Survive.rankBase 16 96 r))
    (hx18_val : s.getMem (s.getReg .x18) = w k)
    (hacc18 : accessValid (s.getReg .x18) 8 = true)
    (hx31 : s.getReg .x31 = retPC) (hret : retPC &&& ~~~1#64 = retPC) :
    ∃ t ks, ks ≤ 5 + 7 * k ∧ Steps im s ks ks t ∧
      t.pc = retPC ∧
      t.getReg .x11 = w (countTrans 16 96 r k) ∧
      t.getReg .x18 = s.getReg .x18 ∧
      t.getReg .x19 = s.getReg .x19 ∧
      t.mem = s.mem := by
  have hk_lt_64 : k < 2 ^ 64 := by
    have : CodeW.roundN r ≤ 512 := by unfold CodeW.roundN; split_ifs <;> decide
    omega
  obtain ⟨ha, _, hu⟩ := Survive.rankBase_bounds 16 96 r
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hro_lim : RO_TOP_LIMIT ≤ MEMORY_BYTES := by decide
  have hpos : 0 < CodeW.roundN r := by unfold CodeW.roundN; split_ifs <;> decide
  -- Steps 0..1: ld x10, 0(x18); addi x11, x0, 0
  have hst0 := symRun_sound scanProBlk (CodeAt.sub hc 0 2 (by decide)) s hpc (by
    simp only [Result.obligs, scanProBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BitVec.add_zero]
    exact hacc18)
  set u0 := scanProBlk.res.toState s
  have hu0_pc : u0.pc = pcS 2 := rfl
  have hu0_10 : u0.getReg .x10 = w k := by
    simpa [u0, Result.toState, SymState.toState_getReg, scanProBlk.res, RegFile.get, E.eval,
      Addr.eval] using hx18_val
  have hu0_11 : u0.getReg .x11 = w 0 := rfl
  have hu0_12 : u0.getReg .x12 = BitVec.ofNat 64 (Survive.rankBase 16 96 r) := hx12
  have hu0_18 : u0.getReg .x18 = s.getReg .x18 := rfl
  have hu0_19 : u0.getReg .x19 = s.getReg .x19 := rfl
  have hu0_31 : u0.getReg .x31 = retPC := hx31
  have hu0_mem : u0.mem = s.mem := funext fun a => SymState.memEq_of_nil rfl s _ a
  -- Step 2: lwu x6, 0(x12)
  have hacc0 : accessValid (BitVec.ofNat 64 (Survive.rankBase 16 96 r)) 4 = true :=
    accessValid_of_nat _ 4 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hf2 : fetch im u0 = some (.base (.LWU .x6 .x12 0#12)) :=
    (CodeAt.fetch_at hc 2 0x00066303#32 (by decide) u0 (by simpa [pcS] using hu0_pc)).trans rfl
  let u1 := (u0.setReg .x6 ((u0.getWord32 (u0.getReg .x12 + 0#64)).zeroExtend 64)).setPC (pcS 3)
  have hstep2 : Steps im u0 1 1 u1 := by
    refine Steps.step hf2 ?_ (Steps.refl _)
    have hsign : signExtend12 0#12 = 0#64 := rfl
    have hpc2 : u0.pc + 4 = pcS 3 := by rw [hu0_pc]; rfl
    have ha0 : u0.getReg .x12 + 0#64 = BitVec.ofNat 64 (Survive.rankBase 16 96 r) := by
      rw [hu0_12, BitVec.add_zero]
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hsign, ha0, hacc0,
      if_true, u1]
    rw [hpc2]
  have hu1_pc : u1.pc = pcS 3 := rfl
  have hu1_ro : Survive.RodataAt u1 := fun idx hidx => by
    change s.getMem _ = _; exact hro idx hidx
  have hu1_6 : u1.getReg .x6 = w (u32Word (CodeW.digitsAt 16 96 r 0)) := by
    have hraw : u1.getReg .x6 = (u0.getWord32 (u0.getReg .x12 + 0#64)).zeroExtend 64 := rfl
    rw [hraw, hu0_12, BitVec.add_zero]
    have hs := rankWord32 hro hr hpos
    simp only [MachineState.getWord32, MachineState.getMem, hu0_mem] at hs ⊢
    exact hs
  have hu1_10 : u1.getReg .x10 = w k := hu0_10
  have hu1_11 : u1.getReg .x11 = w 0 := hu0_11
  have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 (Survive.rankBase 16 96 r + 4 * 0) := by
    simp only [u1, MachineState.getReg, MachineState.setReg, MachineState.setPC]
    rw [if_neg (by decide)]
    change u0.getReg .x12 = _
    simpa [Nat.mul_zero, Nat.add_zero] using hu0_12
  have hu1_18 : u1.getReg .x18 = s.getReg .x18 := hu0_18
  have hu1_19 : u1.getReg .x19 = s.getReg .x19 := hu0_19
  have hu1_31 : u1.getReg .x31 = retPC := hu0_31
  -- Step 3: beq x10, x0, +32
  have hst3 := symRun_sound scanZBlk (CodeAt.sub hc 3 1 (by decide)) u1 hu1_pc (by
    simp only [Result.obligs, scanZBlk.res, Oblig.all])
  set u2 := scanZBlk.res.toState u1
  have hstep_ret {v : MachineState} (hv_pc : v.pc = pcS 11) (hv_31 : v.getReg .x31 = retPC) :
      ∃ t, Steps im v 1 1 t ∧ t.pc = retPC ∧
        t.getReg .x11 = v.getReg .x11 ∧ t.getReg .x18 = v.getReg .x18 ∧
        t.getReg .x19 = v.getReg .x19 ∧ t.mem = v.mem := by
    have hf11 : fetch im v = some (.base (.JALR .x0 .x31 0#12)) :=
      (CodeAt.fetch_at hc 11 0x000f8067#32 (by decide) v (by simpa [pcS] using hv_pc)).trans rfl
    let t := (v.setReg .x0 (v.pc + 4#64)).setPC ((v.getReg .x31 + signExtend12 0#12) &&& ~~~1#64)
    have hst : Steps im v 1 1 t := Steps.step hf11 rfl (Steps.refl _)
    have ht_pc : t.pc = retPC := by
      change ((v.getReg .x31 + 0#64) &&& ~~~1#64) = retPC
      rw [hv_31, BitVec.add_zero, hret]
    exact ⟨t, hst, ht_pc, rfl, rfl, rfl, rfl⟩
  cases k with
  | zero =>
    have hu2_pc : u2.pc = pcS 11 := by
      simp only [u2, Result.toState, SymState.toState_pc, scanZBlk.res, E.eval, CmpOp.eval, hu1_10]
      decide
    have hu2_11 : u2.getReg .x11 = w (countTrans 16 96 r 0) := hu1_11
    have hu2_31 : u2.getReg .x31 = retPC := hu1_31
    obtain ⟨t, ht_st, ht_pc, ht11, ht18, ht19, ht_mem⟩ := hstep_ret hu2_pc hu2_31
    refine ⟨t, 4 + 1, by omega, Steps.of_eq (((hst0.trans hstep2).trans hst3).trans ht_st) rfl rfl,
      ht_pc, ht11.trans hu2_11, ht18.trans hu1_18, ht19.trans hu1_19,
      funext fun a => (congrFun ht_mem a).trans
        ((SymState.memEq_of_nil rfl u1 _ a).trans (congrFun hu0_mem a))⟩
  | succ k' =>
    have hnz : (w (k' + 1) == 0#64) = false := by
      rw [beq_eq_false_iff_ne]
      intro hz
      have := congrArg BitVec.toNat hz
      rw [w, bv_ofNat_toNat_of_lt hk_lt_64] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hu2_pc : u2.pc = pcS 4 := by
      simp only [u2, Result.toState, SymState.toState_pc, scanZBlk.res, E.eval, CmpOp.eval, hu1_10,
        hnz]
      decide
    obtain ⟨u3, ks_loop, hks_loop, hloop, hu3_pc, hu3_11, hu3_18, hu3_19, hu3_31, hu3_mem⟩ :=
      scanLoop_run hc hr hk k' 0 0 u2 (Nat.zero_add _) hu2_pc hu1_ro hu1_6 hu1_10 hu1_11 hu1_12
    obtain ⟨t, ht_st, ht_pc, ht11, ht18, ht19, ht_mem⟩ := hstep_ret hu3_pc (hu3_31.trans hu1_31)
    have hu3_11' : u3.getReg .x11 = w (countTrans 16 96 r (k' + 1)) := by
      simpa [countTrans] using hu3_11
    refine ⟨t, 4 + ks_loop + 1, by omega,
      Steps.of_eq ((((hst0.trans hstep2).trans hst3).trans hloop).trans ht_st) rfl rfl,
      ht_pc, ht11.trans hu3_11',
      ht18.trans (hu3_18.trans hu1_18), ht19.trans (hu3_19.trans hu1_19),
      funext fun a => (congrArg (fun m => m a) ht_mem).trans ((hu3_mem a).trans (congrFun hu0_mem a))⟩

/-! ============================================================================
    SECTION 5: Salt Restoration & Top-Sibling Strip Correctness
    ============================================================================ -/

theorem salt_words_of_spill {s : MachineState} {x : BitVec 256} {fuel i j : Nat} {pos : HTPos}
    (hspill : Resume.Spill s x fuel i j pos) :
    let r := saltAt (saltSeed x) i
    s.getMem 0x1a000#64 = r.extractLsb' 0 64 ∧
    s.getMem 0x1a008#64 = (r.extractLsb' 64 SALT_HI).setWidth 64 := by
  intro r
  have he : StrideRun.value (s.getMem 0x1a000#64) (s.getMem 0x1a008#64) = r.toNat :=
    hspill.salt.trans (StrideRun.salt_eq x i).symm
  have hl := (s.getMem 0x1a000#64).isLt
  have hr : r.toNat < 2 ^ 91 := r.isLt
  unfold StrideRun.value at he
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      SALT_HI, SALT_BITS] <;> omega

theorem salt_run {im : Image} {pc : Word} (hc : CodeAt im pc saltCode)
    {s : MachineState} (hpc : s.pc = pc)
    {x : BitVec 256} {fuel i j : Nat} {pos : HTPos} (hspill : Resume.Spill s x fuel i j pos) :
    let r := saltAt (saltSeed x) i
    ∃ t, Steps im s 6 6 t ∧ t.pc = pc + 24#64 ∧ t.getReg .x5 = 0x1000#64 ∧
      t.getMem ADDR_R97 = r.extractLsb' 0 64 ∧
      t.getMem (ADDR_R97 + 8#64) = (r.extractLsb' 64 SALT_HI).setWidth 64 ∧
      MemEqOutside [(0x1060, 0x1070)] s t := by
  intro r
  obtain ⟨hw0, hw1⟩ := salt_words_of_spill hspill
  have hst := symRun_reloc saltBlk rfl hc s hpc (by
    simp only [Result.obligs, saltBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; try decide)
  set t := saltBlk.res.st.toState s (saltBlk.res.pc.eval s + (pc - 0x1000#64))
  have hm : MemEqOutside [(0x1060, 0x1070)] s t := by
    intro a ha
    have hout := ha (0x1060, 0x1070) List.mem_cons_self
    rw [show t = _ from rfl, SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv heq
    simp only [saltBlk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (subst a; simp [Addr.eval] at hout)
  refine ⟨t, hst, bv_reloc_pc0 pc 24#64, rfl, ?_, ?_, hm⟩
  · simpa [t, SymState.toState_getMem, saltBlk.res, memEval, Addr.eval, E.eval, ADDR_R97] using hw0
  · simpa [t, SymState.toState_getMem, saltBlk.res, memEval, Addr.eval, E.eval, ADDR_R97] using hw1

private theorem getLastD_indep {α : Type} (y : α) (ys : List α) (d₁ d₂ : α) :
    (y :: ys).getLastD d₁ = (y :: ys).getLastD d₂ := by
  induction ys generalizing y d₁ d₂ with
  | nil => rfl
  | cons z zs ih => exact ih z y d₂

private theorem getD_last_eq_getLastD {α : Type} (xs : List α) (d : α) (hne : xs ≠ []) :
    xs.getD (xs.length - 1) d = xs.getLastD d ∧ xs.getLastD d ∈ xs := by
  induction xs generalizing d with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil => simp [List.getLastD]
    | cons y ys =>
      obtain ⟨h1, h2⟩ := ih d (List.cons_ne_nil y ys)
      have hsame := getLastD_indep y ys x d
      change (y :: ys).getD ((y :: ys).length - 1) d = (y :: ys).getLastD x ∧
        (y :: ys).getLastD x ∈ x :: y :: ys
      rw [hsame]
      exact ⟨h1, List.mem_cons_of_mem x h2⟩

/-- Slot 36 (`mnodeA 36 = 0x3520`) holds the last node of layer 3's path, which is `InMerkle`. -/
theorem top_slot_of_layers {s : MachineState} {gd : GoodDigest} {f : FtsOut} {os : Nat → LayerOut}
    (hlim : Limits gd f os) (hl : ∀ l < 4, LayerInMem s gd.pos l (os l)) :
    NodeAt s 0x3520#64 ((os 3).path.getLastD 0) ∧ InMerkle ((os 3).path.getLastD 0) := by
  have h0 : shallow 0 gd.pos.lf0.val = 0 := if_neg (Nat.not_le.mpr gd.pos.lf0.isLt)
  have h2 : shallow 2 gd.pos.lf2.val = 0 := if_neg (Nat.not_le.mpr gd.pos.lf2.isLt)
  have flags (l x : Nat) : shallow l x = 0 ∨ shallow l x = 1 := by unfold shallow; split <;> simp
  have hslot : laySlot gd.pos 3 + layLen gd.pos 3 = 36 ∧ 8 ≤ pathLen 3 (gd.pos.leafAt 3) := by
    simp only [laySlot, layLen, pathLen, HTPos.uLog, HTPos.sh, HTPos.leafAt, h0, h2]
    rcases flags 1 gd.pos.lf1.val with h1 | h1 <;> rcases flags 3 gd.pos.lf3.val with h3 | h3 <;>
      rw [h1, h3] <;> decide
  have hlen : (os 3).path.length = pathLen 3 (gd.pos.leafAt 3) := hlim.lengths 3 (by decide)
  have hne : (os 3).path ≠ [] := by
    intro hemp; rw [hemp] at hlen; simp at hlen; omega
  have hidx_lt : layLen gd.pos 3 < pathLen 3 (gd.pos.leafAt 3) - 1 := by
    unfold layLen; simp; omega
  have hidx_last : layLen gd.pos 3 + 1 = (os 3).path.length - 1 := by
    rw [hlen]; unfold layLen; simp; omega
  obtain ⟨hgetLast0, hmem⟩ := getD_last_eq_getLastD (os 3).path 0 hne
  have hgetLast : (os 3).path.getD (layLen gd.pos 3 + 1) 0 = (os 3).path.getLastD 0 := by
    rw [hidx_last]; exact hgetLast0
  have hnode := (hl 3 (by decide)).path (layLen gd.pos 3) hidx_lt
  rw [hslot.1, hgetLast] at hnode
  exact ⟨hnode, hlim.values 3 (by decide) _ hmem⟩

/-- Pure arithmetic for dividing `(nd / 2^19)` by `D = 556185 = 5 * 111237` in 3 chunks (`45 + 32 + 32` bits). -/
private theorem strip_div_math (nd : Node) (hnd : InMerkle nd) :
    let lo := (nodeLo0 nd).toNat
    let hi := (nodeLo1 nd).toNat
    let xLo := lo / 2 ^ 19 + (hi % 2 ^ 19) * 2 ^ 45
    let xHi := hi / 2 ^ 19
    let D := 556185
    let qHi := xHi / D
    let rHi := xHi % D
    let v1 := rHi * 2 ^ 32 + xLo / 2 ^ 32
    let q1 := v1 / D
    let r1 := v1 % D
    let v0 := r1 * 2 ^ 32 + xLo % 2 ^ 32
    let q0 := v0 / D
    xLo < 2 ^ 64 ∧ xHi < 2 ^ 64 ∧ v1 < 2 ^ 64 ∧ v0 < 2 ^ 64 ∧
    qHi < 2 ^ 64 ∧ q1 < 2 ^ 32 ∧ q0 < 2 ^ 32 ∧
    (authTopStrip nd).1 % 2 ^ 64 = q1 * 2 ^ 32 + q0 ∧
    (authTopStrip nd).1 / 2 ^ 64 = qHi := by
  intro lo hi xLo xHi D qHi rHi v1 q1 r1 v0 q0
  have h128 : nd.toNat < 2 ^ 128 := lt_of_lt_of_le hnd (by decide)
  have hlo : lo = nd.toNat % 2 ^ 64 := by
    simp [lo, nodeLo0, BitVec.extractLsb'_toNat]
  have hhi : hi = nd.toNat / 2 ^ 64 := by
    simp only [hi, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by exact h128))
  have hlo_lt : lo < 2 ^ 64 := (nodeLo0 nd).isLt
  have hhi_lt : hi < 2 ^ 64 := (nodeLo1 nd).isLt
  have hDpos : 0 < D := by decide
  have hxLo_lt : xLo < 2 ^ 64 := by
    have h1 : lo / 2 ^ 19 < 2 ^ 45 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hlo_lt (by decide))
    have h2 : hi % 2 ^ 19 < 2 ^ 19 := Nat.mod_lt _ (by decide)
    have h3 : (hi % 2 ^ 19 + 1) * 2 ^ 45 ≤ 2 ^ 19 * 2 ^ 45 := Nat.mul_le_mul_right _ h2
    have h4 : (2 : Nat) ^ 19 * 2 ^ 45 = 2 ^ 64 := by decide
    dsimp only [xLo]; linarith
  have hxHi_lt : xHi < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hhi_lt
  have hrHi_lt : rHi < D := Nat.mod_lt _ hDpos
  have hr1_lt : r1 < D := Nat.mod_lt _ hDpos
  have hr0_lt : v0 % D < D := Nat.mod_lt _ hDpos
  have hxLo_div : xLo / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hxLo_lt (by decide))
  have hxLo_mod : xLo % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hv1_ltD : v1 < D * 2 ^ 32 := by
    have h1 : (rHi + 1) * 2 ^ 32 ≤ D * 2 ^ 32 := Nat.mul_le_mul_right _ hrHi_lt
    dsimp only [v1]; linarith
  have hv0_ltD : v0 < D * 2 ^ 32 := by
    have h1 : (r1 + 1) * 2 ^ 32 ≤ D * 2 ^ 32 := Nat.mul_le_mul_right _ hr1_lt
    dsimp only [v0]; linarith
  have hv1_64 : v1 < 2 ^ 64 := lt_of_lt_of_le hv1_ltD (by decide)
  have hv0_64 : v0 < 2 ^ 64 := lt_of_lt_of_le hv0_ltD (by decide)
  have hqHi_64 : qHi < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hxHi_lt
  have hq1_32 : q1 < 2 ^ 32 := Nat.div_lt_of_lt_mul hv1_ltD
  have hq0_32 : q0 < 2 ^ 32 := Nat.div_lt_of_lt_mul hv0_ltD
  have hX : nd.toNat / 2 ^ 19 = xHi * 2 ^ 64 + xLo := by
    have hsplit : nd.toNat = 2 ^ 19 * (xHi * 2 ^ 64 + xLo) + lo % 2 ^ 19 := by
      have hdm := Nat.div_add_mod nd.toNat (2 ^ 64)
      have hdm_lo := Nat.div_add_mod lo (2 ^ 19)
      have hdm_hi := Nat.div_add_mod hi (2 ^ 19)
      have hp1 : (2 : Nat) ^ 64 = 2 ^ 45 * 2 ^ 19 := by decide
      dsimp only [xHi, xLo]
      rw [← hlo, ← hhi] at hdm
      nlinarith
    rw [hsplit, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.add_zero]
  have hQ_eq : (authTopStrip nd).1 = qHi * 2 ^ 64 + (q1 * 2 ^ 32 + q0) := by
    have hstrip : (authTopStrip nd).1 = (nd.toNat / 2 ^ 19) / D := by
      unfold authTopStrip
      dsimp only
      rw [Nat.div_div_eq_div_mul]
      rfl
    rw [hstrip, hX]
    have hdm_hi := Nat.div_add_mod xHi D
    have hdm_v1 := Nat.div_add_mod v1 D
    have hdm_v0 := Nat.div_add_mod v0 D
    have hdm_xLo := Nat.div_add_mod xLo (2 ^ 32)
    have hp64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    have hdecomp : xHi * 2 ^ 64 + xLo = D * (qHi * 2 ^ 64 + (q1 * 2 ^ 32 + q0)) + v0 % D := by
      have hv1_def : v1 = rHi * 2 ^ 32 + xLo / 2 ^ 32 := rfl
      have hv0_def : v0 = r1 * 2 ^ 32 + xLo % 2 ^ 32 := rfl
      have hqHi_def : D * qHi + rHi = xHi := hdm_hi
      have hq1_def : D * q1 + r1 = v1 := hdm_v1
      have hq0_def : D * q0 + v0 % D = v0 := hdm_v0
      nlinarith
    rw [hdecomp, Nat.mul_add_div hDpos, Nat.div_eq_of_lt hr0_lt, Nat.add_zero]
  have hlow_lt : q1 * 2 ^ 32 + q0 < 2 ^ 64 := by
    have h1 : (q1 + 1) * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ hq1_32
    have h2 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
    linarith
  refine ⟨hxLo_lt, hxHi_lt, hv1_64, hv0_64, hqHi_64, hq1_32, hq0_32, ?_, ?_⟩
  · rw [hQ_eq, Nat.add_comm (qHi * 2 ^ 64), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlow_lt]
  · rw [hQ_eq, Nat.add_comm (qHi * 2 ^ 64), Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hlow_lt, Nat.zero_add]

private theorem bv_shl_toNat' (x : Word) (k : Nat) (hk : k < 64) :
    (x <<< k).toNat = (x.toNat % 2 ^ (64 - k)) * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  have h64 : (2 : Nat) ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
  rw [h64, Nat.mul_mod_mul_right]

private theorem bv_shr_toNat' (x : Word) (k : Nat) :
    (x >>> k).toNat = x.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem strip_run {im : Image} {pc : Word} (hc : CodeAt im pc stripCode)
    {s : MachineState} (hpc : s.pc = pc) (hx5 : s.getReg .x5 = 0x1000#64)
    {nd : Node} (hnd : InMerkle nd) (hnode : NodeAt s 0x3520#64 nd) :
    ∃ t, Steps im s 25 40 t ∧ t.pc = pc + 100#64 ∧
      W2At t ADDR_CARRY (authTopStrip nd).1 ∧
      MemEqOutside [(0x1090, 0x10a0)] s t := by
  set lo := (nodeLo0 nd).toNat
  set hi := (nodeLo1 nd).toNat
  set xLo := lo / 2 ^ 19 + (hi % 2 ^ 19) * 2 ^ 45
  set xHi := hi / 2 ^ 19
  set D : Nat := 556185
  set qHi := xHi / D
  set rHi := xHi % D
  set v1 := rHi * 2 ^ 32 + xLo / 2 ^ 32
  set q1 := v1 / D
  set r1 := v1 % D
  set v0 := r1 * 2 ^ 32 + xLo % 2 ^ 32
  set q0 := v0 / D
  obtain ⟨hxLo_64, hxHi_64, hv1_64, hv0_64, hqHi_64, hq1_32, hq0_32, hQ_mod, hQ_div⟩ :=
    strip_div_math nd hnd
  have hDne : (BitVec.ofNat 64 D : Word) ≠ 0#64 := by decide
  have hrHi_64 : rHi < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)
  have hr1_64 : r1 < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)
  have hq1_64 : q1 < 2 ^ 64 := lt_trans hq1_32 (by decide)
  have hq0_64 : q0 < 2 ^ 64 := lt_trans hq0_32 (by decide)
  have hc0 : CodeAt im pc strip0 := by simpa [strip0] using CodeAt.sub hc 0 11 (by decide)
  have hs0 := symRun_reloc strip0Blk rfl hc0 s hpc (by
    simp only [Result.obligs, strip0Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; try decide)
  set u1 := strip0Blk.res.st.toState s (strip0Blk.res.pc.eval s + (pc - 0x1000#64)) with hu1_def
  have hu1_pc : u1.pc = pc + 44#64 := bv_reloc_pc0 pc 44#64
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_x5 : u1.getReg .x5 = 0x1000#64 :=
    (SymState.regsPreserved (clob := [.x6, .x7, .x8, .x9, .x10, .x11]) rfl s _ .x5 (by decide)).trans hx5
  have hxLo_bv : (nodeLo0 nd >>> 19) + (nodeLo1 nd <<< 45) = w xLo := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_shr_toNat', bv_shl_toNat' _ 45 (by decide), w,
      bv_ofNat_toNat_of_lt hxLo_64, Nat.mod_eq_of_lt hxLo_64]
  have hxHi_bv : nodeLo1 nd >>> 19 = w xHi := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shr_toNat', w, bv_ofNat_toNat_of_lt hxHi_64]
  have hu1_x7 : u1.getReg .x7 = w xLo := by
    have h0 := hnode.1; have h1 := hnode.2.1
    change s.getMem 0x3520#64 = nodeLo0 nd at h0
    change s.getMem 0x3528#64 = nodeLo1 nd at h1
    simp only [hu1_def, SymState.toState_getReg, strip0Blk.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, h0, h1]
    exact hxLo_bv
  have hu1_x9 : u1.getReg .x9 = w D := rfl
  have hu1_x10 : u1.getReg .x10 = w qHi := by
    have h1 := hnode.2.1; change s.getMem 0x3528#64 = nodeLo1 nd at h1
    simp only [hu1_def, SymState.toState_getReg, strip0Blk.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, h1]
    change rv64_divu (nodeLo1 nd >>> 19) (w D) = w qHi
    rw [hxHi_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_divu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hxHi_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hqHi_64]
  have hu1_x11 : u1.getReg .x11 = w rHi := by
    have h1 := hnode.2.1; change s.getMem 0x3528#64 = nodeLo1 nd at h1
    simp only [hu1_def, SymState.toState_getReg, strip0Blk.res, RegFile.get, E.eval, BinOp.eval,
      Addr.eval, h1]
    change rv64_remu (nodeLo1 nd >>> 19) (w D) = w rHi
    rw [hxHi_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_remu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hxHi_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hrHi_64]
  have hc1 : CodeAt im (pc + 44#64) strip1 := by simpa [strip1] using CodeAt.sub hc 11 5 (by decide)
  have hs1 := symRun_reloc strip1Blk rfl hc1 u1 hu1_pc (by simp [Result.obligs, strip1Blk.res, Oblig.all])
  set u2 := strip1Blk.res.st.toState u1 (strip1Blk.res.pc.eval u1 + ((pc + 44#64) - 0x1000#64)) with hu2_def
  have hu2_pc : u2.pc = pc + 64#64 := by
    simp only [hu2_def, SymState.toState_pc, strip1Blk.res, E.eval]
    exact bv_reloc_off pc 44#64 _ 64#64 rfl
  have hu2_reg : RegsPreserved [.x11, .x12] u1 u2 := SymState.regsPreserved rfl u1 _
  have hu2_mem : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have hv1_bv : (w rHi <<< 32) + (w xLo >>> 32) = w v1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [BitVec.toNat_add, bv_shl_toNat' _ 32 (by decide), bv_shr_toNat',
      bv_ofNat_toNat_of_lt hrHi_64, bv_ofNat_toNat_of_lt hxLo_64, bv_ofNat_toNat_of_lt hv1_64,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)),
      Nat.mod_eq_of_lt hv1_64]
  have hu2_x12 : u2.getReg .x12 = w q1 := by
    simp only [hu2_def, SymState.toState_getReg, strip1Blk.res, RegFile.get, E.eval, BinOp.eval,
      hu1_x7, hu1_x9, hu1_x11]
    change rv64_divu ((w rHi <<< 32) + (w xLo >>> 32)) (w D) = w q1
    rw [hv1_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_divu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hv1_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hq1_64]
  have hu2_x11 : u2.getReg .x11 = w r1 := by
    simp only [hu2_def, SymState.toState_getReg, strip1Blk.res, RegFile.get, E.eval, BinOp.eval,
      hu1_x7, hu1_x9, hu1_x11]
    change rv64_remu ((w rHi <<< 32) + (w xLo >>> 32)) (w D) = w r1
    rw [hv1_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_remu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hv1_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hr1_64]
  have hu2_x5 : u2.getReg .x5 = 0x1000#64 := (hu2_reg .x5 (by decide)).trans hu1_x5
  have hu2_x7 : u2.getReg .x7 = w xLo := (hu2_reg .x7 (by decide)).trans hu1_x7
  have hu2_x9 : u2.getReg .x9 = w D := (hu2_reg .x9 (by decide)).trans hu1_x9
  have hu2_x10 : u2.getReg .x10 = w qHi := (hu2_reg .x10 (by decide)).trans hu1_x10
  have hc2 : CodeAt im (pc + 64#64) strip2 := by simpa [strip2] using CodeAt.sub hc 16 9 (by decide)
  have hs2 := symRun_reloc strip2Blk rfl hc2 u2 hu2_pc (by
    simp only [Result.obligs, strip2Blk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu2_x5]; try decide)
  set u3 := strip2Blk.res.st.toState u2 (strip2Blk.res.pc.eval u2 + ((pc + 64#64) - 0x1000#64)) with hu3_def
  have hu3_pc : u3.pc = pc + 100#64 := by
    simp only [hu3_def, SymState.toState_pc, strip2Blk.res, E.eval]
    exact bv_reloc_off pc 64#64 _ 100#64 rfl
  have hv0_bv : (w r1 <<< 32) + ((w xLo <<< 32) >>> 32) = w v0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [BitVec.toNat_add, bv_shl_toNat' _ 32 (by decide), bv_shr_toNat', bv_shl_toNat' _ 32 (by decide),
      bv_ofNat_toNat_of_lt hr1_64, bv_ofNat_toNat_of_lt hxLo_64, bv_ofNat_toNat_of_lt hv0_64,
      Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide : 0 < D)) (by decide)),
      Nat.mul_div_cancel _ (by decide), Nat.mod_eq_of_lt hv0_64]
  have hq0_bv : rv64_divu ((w r1 <<< 32) + ((w xLo <<< 32) >>> 32)) (w D) = w q0 := by
    rw [hv0_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [w]
    rw [rv64_divu_toNat _ _ hDne, bv_ofNat_toNat_of_lt hv0_64,
      bv_ofNat_toNat_of_lt (by decide : D < 2 ^ 64), bv_ofNat_toNat_of_lt hq0_64]
  have hQLo_bv : (w q1 <<< 32) + w q0 = BitVec.ofNat 64 (authTopStrip nd).1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv_shl_toNat' _ 32 (by decide), w, w,
      bv_ofNat_toNat_of_lt hq1_64, bv_ofNat_toNat_of_lt hq0_64,
      Nat.mod_eq_of_lt hq1_32, BitVec.toNat_ofNat, hQ_mod]
    have hlow : q1 * 2 ^ 32 + q0 < 2 ^ 64 := by
      have hq0' : q0 < 2 ^ 32 := hq0_32
      have h1 : (q1 + 1) * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul_right _ hq1_32
      have h2 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      linarith [hq0']
    exact Nat.mod_eq_of_lt hlow
  have hW2 : W2At u3 ADDR_CARRY (authTopStrip nd).1 := by
    constructor
    · simp only [hu3_def, SymState.toState_getMem, strip2Blk.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hu2_x5, hu2_x7, hu2_x9, hu2_x11, hu2_x12, ADDR_CARRY]
      change (if (0x1090#64 : Word) = 0x1098#64 then _ else if (0x1090#64 : Word) = 0x1090#64 then
        (w q1 <<< 32) + rv64_divu ((w r1 <<< 32) + ((w xLo <<< 32) >>> 32)) (w D) else _) = _
      rw [if_neg (by decide), if_pos rfl, hq0_bv, hQLo_bv]
    · simp only [hu3_def, SymState.toState_getMem, strip2Blk.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hu2_x5, hu2_x10, ADDR_CARRY]
      change (if (0x1098#64 : Word) = 0x1098#64 then w qHi else _) = BitVec.ofNat 64 ((authTopStrip nd).1 / 2 ^ 64)
      rw [if_pos rfl, hQ_div]
  have hm : MemEqOutside [(0x1090, 0x10a0)] s u3 := by
    intro a ha
    have hout := ha (0x1090, 0x10a0) List.mem_cons_self
    rw [hu3_def, SymState.toState_getMem, memEval_eq_of_ne]
    · exact (hu2_mem a).trans (hu1_mem a)
    · intro kv hkv heq
      simp only [strip2Blk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl <;>
        (simp only [Addr.eval, E.eval, hu2_x5] at heq; subst a; revert hout; decide)
  exact ⟨u3, Steps.of_eq ((hs0.trans hs1).trans hs2)
    (by simp [strip0Blk.res, strip1Blk.res, strip2Blk.res])
    (by simp [strip0Blk.res, strip1Blk.res, strip2Blk.res]), hu3_pc, hW2, hm⟩

/-! ============================================================================
    SECTION 6: Full `plainNo` Conversion & Packing Handoff
    ============================================================================ -/

private theorem wd_lt_512 (gd : GoodDigest) (r : Fin 15) (hr : r.val = 0 ∨ r.val = 1) :
    (gd.ch.wd r).val < 512 := by
  have h := (gd.ch.wd r).isLt
  rcases hr with hr | hr <;> (unfold CodeW.roundN at h; simp [hr] at h; exact h)

private theorem wd_lt_255 (gd : GoodDigest) (r : Fin 15) (hr : 2 ≤ r.val) :
    (gd.ch.wd r).val < 255 := by
  have h := (gd.ch.wd r).isLt
  have heq : CodeW.roundN r.val = 255 := by
    unfold CodeW.roundN
    rw [if_neg (by omega)]
  omega

private theorem mid_loop_run {im : Image}
    (hcMidPre : CodeAt im (pcH 50) (midLoop.take 3))
    (hcMidEnd : CodeAt im (pcH 53) (midLoop.drop 3))
    (hcScan : CodeAt im SCAN_PC Loop.Row.scanRankCode)
    {gd : GoodDigest} :
    ∀ (m r0 : Nat) (s : MachineState),
      2 ≤ r0 → r0 + (m + 1) = 14 →
      s.pc = SCAN_PC →
      Survive.RodataAt s →
      s.getReg .x12 = BitVec.ofNat 64 RO_F_MID →
      s.getReg .x18 = BitVec.ofNat 64 (0x1500 + 8 * r0) →
      s.getReg .x19 = 0x1570#64 →
      s.getReg .x31 = pcH 53 →
      (∀ r : Fin 15, r0 ≤ r.val → r.val < 14 →
        s.getMem (BitVec.ofNat 64 (0x1500 + 8 * r.val)) = w (gd.ch.wd r).val) →
      ∃ t k, k ≤ 1800 * (m + 1) ∧ Steps im s k k t ∧
        t.pc = pcH 56 ∧
        t.getReg .x18 = 0x1570#64 ∧
        t.getReg .x19 = 0x1570#64 ∧
        (∀ r : Fin 15, r0 ≤ r.val → r.val < 14 →
          t.getMem (BitVec.ofNat 64 (0x1500 + 8 * r.val)) =
            w (CodeW.Dig.plainNo r.val (gd.ch.wd r).val)) ∧
        MemEqOutside [(0x1500 + 8 * r0, 0x1570)] s t := by
  intro m
  induction m with
  | zero =>
    intro r0 s hlo hm hpc hro hx12 hx18 hx19 hx31 hwords
    have hr0_eq : r0 = 13 := by omega
    subst r0
    let k13 := (gd.ch.wd ⟨13, by decide⟩).val
    have hk13 : k13 < CodeW.roundN 13 := (gd.ch.wd ⟨13, by decide⟩).isLt
    have hk13_255 : k13 < 255 := wd_lt_255 gd ⟨13, by decide⟩ (by decide)
    have hacc18 : accessValid (s.getReg .x18) 8 = true := by
      rw [hx18]; decide
    have hx18_val : s.getMem (s.getReg .x18) = w k13 := by
      rw [hx18]; exact hwords ⟨13, by decide⟩ (by decide) (by decide)
    have hx12' : s.getReg .x12 = BitVec.ofNat 64 (Survive.rankBase 16 96 13) := by
      rw [hx12]; rfl
    obtain ⟨u, ks13, hks13, hscan, hu_pc, hu11, hu18, hu19, hu_mem⟩ :=
      scanRank_run hcScan (by decide) hk13 hpc hro hx12' hx18_val hacc18 hx31 rfl
    have hu18' : u.getReg .x18 = 0x1568#64 := hu18.trans hx18
    have hu19' : u.getReg .x19 = 0x1570#64 := hu19.trans hx19
    have hstep := symRun_sound midLoopEndBlk hcMidEnd u hu_pc (by
      simp only [Result.obligs, midLoopEndBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hu18']
      decide)
    set t := midLoopEndBlk.res.toState u
    have ht_pc : t.pc = pcH 56 := by
      simp only [t, Result.toState, SymState.toState_pc, midLoopEndBlk.res, E.eval, BinOp.eval,
        CmpOp.eval, hu18', hu19']
      decide
    have ht18 : t.getReg .x18 = 0x1570#64 := by
      simp only [t, Result.toState, SymState.toState_getReg, midLoopEndBlk.res, RegFile.get, E.eval,
        BinOp.eval, hu18']
      rfl
    have ht19 : t.getReg .x19 = 0x1570#64 := hu19'
    have ht_w13 : t.getMem 0x1568#64 = w (CodeW.Dig.plainNo 13 k13) := by
      simp only [t, Result.toState, SymState.toState_getMem, midLoopEndBlk.res, memEval, Addr.eval,
        E.eval, hu18', hu11, BitVec.add_zero, ↓reduceIte]
      rw [plainNo_eq_mid (by decide) (by decide) hk13_255]
    have ht_frame : MemEqOutside [(0x1500 + 8 * 13, 0x1570)] s t := by
      intro a ha
      have hout := ha (0x1500 + 8 * 13, 0x1570) List.mem_cons_self
      have hne : a ≠ 0x1568#64 := by
        intro eq; subst a; revert hout; decide
      have hm1 : t.getMem a = u.getMem a := by
        simp only [t, Result.toState, SymState.toState_getMem, midLoopEndBlk.res, memEval, Addr.eval,
          E.eval, hu18', BitVec.add_zero, if_neg hne]
      exact hm1.trans (congrFun hu_mem a)
    refine ⟨t, ks13 + 3, by omega, (hscan.trans hstep), ht_pc, ht18, ht19, ?_, ht_frame⟩
    intro r hrlo hrhi
    have hrv : r.val = 13 := by omega
    have r_eq : r = ⟨13, by decide⟩ := Fin.ext hrv
    subst r_eq
    exact ht_w13
  | succ m ih =>
    intro r0 s hlo hm hpc hro hx12 hx18 hx19 hx31 hwords
    have hr0_hi : r0 < 13 := by omega
    have hacc18 : accessValid (s.getReg .x18) 8 = true := by
      rw [hx18]
      apply accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    let kr := (gd.ch.wd ⟨r0, by omega⟩).val
    have hkr : kr < CodeW.roundN r0 := (gd.ch.wd ⟨r0, by omega⟩).isLt
    have hkr_255 : kr < 255 := wd_lt_255 gd ⟨r0, by omega⟩ (by omega)
    have hx18_val : s.getMem (s.getReg .x18) = w kr := by
      have hr0_14 : r0 < 14 := by omega
      rw [hx18]; exact hwords ⟨r0, by omega⟩ le_rfl hr0_14
    have hx12' : s.getReg .x12 = BitVec.ofNat 64 (Survive.rankBase 16 96 r0) := by
      rw [hx12]
      unfold Survive.rankBase
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    obtain ⟨u, ks_r, hks_r, hscan, hu_pc, hu11, hu18, hu19, hu_mem⟩ :=
      scanRank_run hcScan (by omega) hkr hpc hro hx12' hx18_val hacc18 hx31 rfl
    have hu18' : u.getReg .x18 = BitVec.ofNat 64 (0x1500 + 8 * r0) := hu18.trans hx18
    have hu19' : u.getReg .x19 = 0x1570#64 := hu19.trans hx19
    have hstep := symRun_sound midLoopEndBlk hcMidEnd u hu_pc (by
      simp only [Result.obligs, midLoopEndBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hu18']
      rw [hx18] at hacc18
      simpa [BitVec.add_zero] using hacc18)
    set v := midLoopEndBlk.res.toState u
    have hv18 : v.getReg .x18 = BitVec.ofNat 64 (0x1500 + 8 * (r0 + 1)) := by
      simp only [v, Result.toState, SymState.toState_getReg, midLoopEndBlk.res, RegFile.get, E.eval,
        BinOp.eval, hu18', bv_ofNat_add]
      apply congrArg (BitVec.ofNat 64); omega
    have hv19 : v.getReg .x19 = 0x1570#64 := hu19'
    have hne : (BitVec.ofNat 64 (0x1500 + 8 * (r0 + 1)) != 0x1570#64) = true := by
      rw [bne_iff_ne]
      intro eq; have := congrArg BitVec.toNat eq
      rw [bv_ofNat_toNat_of_lt (by omega)] at this
      change 0x1500 + 8 * (r0 + 1) = 0x1570 at this; omega
    have hv_pc : v.pc = pcH 50 := by
      simp only [v, Result.toState, SymState.toState_pc, midLoopEndBlk.res, E.eval, BinOp.eval,
        CmpOp.eval, hu18', hu19']
      have heq8 : BitVec.ofNat 64 (0x1500 + 8 * r0) + 8#64 = BitVec.ofNat 64 (0x1500 + 8 * (r0 + 1)) := by
        rw [bv_ofNat_add]; apply congrArg (BitVec.ofNat 64); omega
      rw [heq8, hne]
      decide
    have hpre := symRun_sound midPreBlk hcMidPre v hv_pc (by
      simp only [Result.obligs, midPreBlk.res, Oblig.all])
    set z := midPreBlk.res.toState v
    have hz_pc : z.pc = SCAN_PC := rfl
    have hz12 : z.getReg .x12 = BitVec.ofNat 64 RO_F_MID := by
      change (0xffd000#64 : Word) + 0xffffffffffffff80#64 = _
      decide
    have hz18 : z.getReg .x18 = BitVec.ofNat 64 (0x1500 + 8 * (r0 + 1)) := hv18
    have hz19 : z.getReg .x19 = 0x1570#64 := hv19
    have hz31 : z.getReg .x31 = pcH 53 := by
      change pcH 50 + 12#64 = pcH 53
      rw [pcH, bv_ofNat_add]; rfl
    have hmem_ne (a : Word) (ha : a ≠ BitVec.ofNat 64 (0x1500 + 8 * r0)) :
        z.getMem a = s.getMem a := by
      have h1 : z.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _ a
      have h2 : v.getMem a = u.getMem a := by
        simp only [v, Result.toState, SymState.toState_getMem, midLoopEndBlk.res, memEval, Addr.eval,
          E.eval, hu18', BitVec.add_zero, if_neg ha]
      rw [h1, h2, MachineState.getMem, hu_mem]; rfl
    have hz_ro : Survive.RodataAt z := fun idx hidx => by
      have hlen : verifyData.length = 50032 := verifyData_length
      have hidx' := hidx
      rw [hlen] at hidx'
      refine (hmem_ne _ ?_).trans (hro idx hidx)
      intro eq; have := congrArg BitVec.toNat eq
      have hro_lt : RO_FOLD_ODD + 8 * idx < 2 ^ 64 := by unfold RO_FOLD_ODD; omega
      have hslot_lt : 5376 + 8 * r0 < 2 ^ 64 := by omega
      rw [bv_ofNat_toNat_of_lt hro_lt, bv_ofNat_toNat_of_lt hslot_lt] at this
      unfold RO_FOLD_ODD at this; omega
    have hz_wr0 : z.getMem (BitVec.ofNat 64 (0x1500 + 8 * r0)) = w (CodeW.Dig.plainNo r0 kr) := by
      have h1 : z.getMem (BitVec.ofNat 64 (0x1500 + 8 * r0)) = v.getMem (BitVec.ofNat 64 (0x1500 + 8 * r0)) :=
        SymState.memEq_of_nil rfl v _ _
      rw [h1]
      simp only [v, Result.toState, SymState.toState_getMem, midLoopEndBlk.res, memEval, Addr.eval,
        E.eval, hu18', hu11, BitVec.add_zero, ↓reduceIte]
      rw [plainNo_eq_mid (by omega) (by omega) hkr_255]
    have hz_words : ∀ r : Fin 15, r0 + 1 ≤ r.val → r.val < 14 →
        z.getMem (BitVec.ofNat 64 (0x1500 + 8 * r.val)) = w (gd.ch.wd r).val := by
      intro r hrlo hrhi
      have hne_r : BitVec.ofNat 64 (0x1500 + 8 * r.val) ≠ BitVec.ofNat 64 (0x1500 + 8 * r0) := by
        intro eq; have := congrArg BitVec.toNat eq
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      rw [hmem_ne _ hne_r]
      exact hwords r (by omega) hrhi
    obtain ⟨t, k_rec, hk_rec, ht_st, ht_pc, ht18, ht19, ht_words, ht_frame⟩ :=
      ih (r0 + 1) z (by omega) (by omega) hz_pc hz_ro hz12 hz18 hz19 hz31 hz_words
    refine ⟨t, ks_r + 3 + 3 + k_rec, by omega,
      Steps.of_eq (((hscan.trans hstep).trans hpre).trans ht_st) rfl rfl,
      ht_pc, ht18, ht19, ?_, ?_⟩
    · intro r hrlo hrhi
      by_cases eq : r.val = r0
      · have req : r = ⟨r0, by omega⟩ := Fin.ext eq
        rw [req, ht_frame _ (by
          intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
          left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact hz_wr0
      · exact ht_words r (by omega) hrhi
    · intro a ha
      have hout := ha (0x1500 + 8 * r0, 0x1570) List.mem_cons_self
      have ha1 : a ≠ BitVec.ofNat 64 (0x1500 + 8 * r0) := by
        intro eq; subst a; rw [bv_ofNat_toNat_of_lt (by omega)] at hout; omega
      have htf := ht_frame a (by
        intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng; omega)
      rw [htf, hmem_ne a ha1]

theorem plain_and_call_run {im : Image} (hc : CodeAt im HDR_BASE headerCodeImpl)
    (hscan : CodeAt im SCAN_PC Loop.Row.scanRankCode)
    (hstub : CodeAt im 0x19dc ShrincsGolfCandidate.S2769.Machine.hlpTailStub)
    {s : MachineState} {gd : GoodDigest}
    (hpc : s.pc = pcH 31) (hro : Survive.RodataAt s)
    (hwords : ∀ r : Fin 15, s.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) = w (gd.ch.wd r).val) :
    ∃ t k, k ≤ 50000 ∧ Steps im s k k t ∧
      t.pc = 0x19f8#64 ∧
      t.getReg .x1 = 0x19ec#64 ∧
      t.getReg .x2 = 0xfa0000#64 ∧
      (∀ r : Fin 15, t.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) =
        w (CodeW.Dig.plainNo r.val (gd.ch.wd r).val)) ∧
      MemEqOutside [(0x1500, 0x1578)] s t := by
  have hc_r0Pre : CodeAt im (pcH 31) (r0Code.take 5) :=
    CodeAt.sub hc 31 5 (by rw [headerCodeImpl_len]; decide)
  have hc_r0PostR1Pre : CodeAt im (pcH 36) (r0Code.drop 5 ++ r1Code.take 4) := by
    have h := CodeAt.sub hc 36 11 (by rw [headerCodeImpl_len]; decide)
    have heq : (headerCodeImpl.drop 36).take 11 = r0Code.drop 5 ++ r1Code.take 4 := rfl
    rwa [heq] at h
  have hc_r1PostMidPre : CodeAt im (pcH 47) (r1Code.drop 4 ++ midInit ++ midLoop.take 3) := by
    have h := CodeAt.sub hc 47 6 (by rw [headerCodeImpl_len]; decide)
    have heq : (headerCodeImpl.drop 47).take 6 = r1Code.drop 4 ++ midInit ++ midLoop.take 3 := rfl
    rwa [heq] at h
  have hc_midPre : CodeAt im (pcH 50) (midLoop.take 3) := by
    have h := CodeAt.sub hc 50 3 (by rw [headerCodeImpl_len]; decide)
    have heq : (headerCodeImpl.drop 50).take 3 = midLoop.take 3 := rfl
    rwa [heq] at h
  have hc_midEnd : CodeAt im (pcH 53) (midLoop.drop 3) := by
    have h := CodeAt.sub hc 53 3 (by rw [headerCodeImpl_len]; decide)
    have heq : (headerCodeImpl.drop 53).take 3 = midLoop.drop 3 := rfl
    rwa [heq] at h
  have hc_r14Pre : CodeAt im (pcH 56) (r14Code.take 3) := by
    have h := CodeAt.sub hc 56 3 (by rw [headerCodeImpl_len]; decide)
    have heq : (headerCodeImpl.drop 56).take 3 = r14Code.take 3 := rfl
    rwa [heq] at h
  have hc_r14PostFin : CodeAt im (pcH 59) (r14Code.drop 3 ++ finishCode) := by
    have h := CodeAt.sub hc 59 3 (by rw [headerCodeImpl_len] <;> decide)
    have heq : (headerCodeImpl.drop 59).take 3 = r14Code.drop 3 ++ finishCode := rfl
    rwa [heq] at h
  have hc_stub : CodeAt im 0x19dc#64 (ShrincsGolfCandidate.S2769.Machine.hlpTailStub.take 4) := CodeAt.sub hstub 0 4 (by decide)
  have haddr_eq (r : Nat) : ADDR_BGS_RK + BitVec.ofNat 64 (8 * r) = BitVec.ofNat 64 (0x1500 + 8 * r) :=
    bv_ofNat_add 0x1500 (8 * r)
  -- r = 0 pre (5 steps) + scanRank
  have hst0 := symRun_sound r0PreBlk hc_r0Pre s hpc (by
    simp only [Result.obligs, r0PreBlk.res, Oblig.all])
  set s0 := r0PreBlk.res.toState s
  have hs0_pc : s0.pc = SCAN_PC := rfl
  have hs0_18 : s0.getReg .x18 = 0x1500#64 := rfl
  have hs0_12 : s0.getReg .x12 = BitVec.ofNat 64 (Survive.rankBase 16 96 0) := by
    change (0xfff000#64 : Word) + 0xffffffffffffffb0#64 = _
    decide
  have hs0_31 : s0.getReg .x31 = pcH 36 := by
    change pcH 31 + 20#64 = pcH 36
    rw [pcH, bv_ofNat_add]; rfl
  have hs0_mem : ∀ a, s0.getMem a = s.getMem a := fun a => SymState.memEq_of_nil rfl s _ a
  have hs0_ro : Survive.RodataAt s0 := fun idx hidx => (hs0_mem _).trans (hro idx hidx)
  let k0 := (gd.ch.wd ⟨0, by decide⟩).val
  have hk0 : k0 < CodeW.roundN 0 := (gd.ch.wd ⟨0, by decide⟩).isLt
  have hk0_512 : k0 < 512 := wd_lt_512 gd ⟨0, by decide⟩ (Or.inl rfl)
  have hs0_val0 : s0.getMem (s0.getReg .x18) = w k0 := by
    rw [hs0_18, hs0_mem]
    have hw0 := hwords ⟨0, by decide⟩
    rw [haddr_eq 0] at hw0
    exact hw0
  obtain ⟨s1, ks0, hks0, hs1_st, hs1_pc, hs1_11, hs1_18, _, hs1_mem⟩ :=
    scanRank_run hscan (by decide) hk0 hs0_pc hs0_ro hs0_12 hs0_val0 (by rw [hs0_18]; decide) hs0_31 rfl
  have hs1_18' : s1.getReg .x18 = 0x1500#64 := hs1_18.trans hs0_18
  -- r0 post + r1 pre (11 steps)
  have hst2 := symRun_sound r0PostR1PreBlk hc_r0PostR1Pre s1 hs1_pc (by
    simp only [Result.obligs, r0PostR1PreBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hs1_18']
    decide)
  set s2 := r0PostR1PreBlk.res.toState s1
  have hs2_pc : s2.pc = SCAN_PC := rfl
  have hs2_18 : s2.getReg .x18 = 0x1508#64 := by
    simp only [s2, Result.toState, SymState.toState_getReg, r0PostR1PreBlk.res, RegFile.get, E.eval,
      BinOp.eval, hs1_18']
    rfl
  have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 (Survive.rankBase 16 96 1) := by
    change (0xffe000#64 : Word) + 0x7b0#64 = _
    decide
  have hs2_31 : s2.getReg .x31 = pcH 47 := by
    change pcH 36 + 44#64 = pcH 47
    rw [pcH, bv_ofNat_add]; rfl
  let c0 := countTrans 16 96 0 k0
  have hc0_le : c0 ≤ 511 := by have := countTrans_le 16 96 0 k0; omega
  have hs2_w0 : s2.getMem 0x1500#64 = w (CodeW.Dig.plainNo 0 k0) := by
    have hs1_11' : s1.getReg .x11 = w c0 := hs1_11
    simp only [s2, Result.toState, SymState.toState_getMem, r0PostR1PreBlk.res, memEval, Addr.eval,
      E.eval, BinOp.eval, CmpOp.eval, hs1_18', hs1_11', BitVec.add_zero, ↓reduceIte]
    have hult1 : (w c0).ult 97#64 = decide (c0 < 97) := by
      simp [BitVec.ult, w, bv_ofNat_toNat_of_lt (by omega : c0 < 2 ^ 64)]
    have hc1_nat : (if c0 < 97 then 0 else 1) + c0 < 513 := by split_ifs <;> omega
    rw [hult1]
    by_cases h97 : c0 < 97
    · simp only [h97, decide_true, ite_true]
      rw [show ((1 : Word) ^^^ 1#64) = 0#64 from by decide, BitVec.add_zero]
      have hult2 : (w c0).ult 126#64 = true := by
        simp [BitVec.ult, w, bv_ofNat_toNat_of_lt (by omega : c0 < 2 ^ 64)]; omega
      rw [hult2]
      rw [show ((if true = true then (1 : Word) else 0) ^^^ 1#64) = 0#64 from by decide, BitVec.add_zero]
      have h97' : countTrans 16 96 0 k0 < 97 := h97
      have h126' : countTrans 16 96 0 k0 < 126 := by omega
      have hpe := plainNo_eq_r0 k0 hk0_512
      simp only [adj0, h97', h126', ↓reduceIte, Nat.add_zero] at hpe
      exact congrArg w hpe
    · simp only [h97, decide_false, Bool.false_eq_true, ite_false]
      rw [show ((0 : Word) ^^^ 1#64) = w 1 from by decide]
      have hw1 : w c0 + w 1 = w (c0 + 1) := by unfold w; exact bv_ofNat_add c0 1
      rw [hw1]
      have h97' : ¬ countTrans 16 96 0 k0 < 97 := h97
      by_cases h126 : c0 + 1 < 126
      · have hult2 : (w (c0 + 1)).ult 126#64 = true := by
          simp [BitVec.ult, w, bv_ofNat_toNat_of_lt (by omega : c0 + 1 < 2 ^ 64)]; omega
        rw [hult2]
        rw [show ((if true = true then (1 : Word) else 0) ^^^ 1#64) = 0#64 from by decide, BitVec.add_zero]
        have h126' : countTrans 16 96 0 k0 + 1 < 126 := h126
        have hpe := plainNo_eq_r0 k0 hk0_512
        simp only [adj0, h97', h126', ↓reduceIte, Nat.add_zero] at hpe
        exact congrArg w hpe
      · have hult2 : (w (c0 + 1)).ult 126#64 = false := by
          simp [BitVec.ult, w, bv_ofNat_toNat_of_lt (by omega : c0 + 1 < 2 ^ 64)]; omega
        rw [hult2]
        rw [show ((if false = true then (1 : Word) else 0) ^^^ 1#64) = w 1 from by decide]
        rw [show w (c0 + 1) + w 1 = w (c0 + 1 + 1) by unfold w; exact bv_ofNat_add (c0 + 1) 1]
        have h126' : ¬ countTrans 16 96 0 k0 + 1 < 126 := h126
        have hpe := plainNo_eq_r0 k0 hk0_512
        simp only [adj0, h97', h126', ↓reduceIte] at hpe
        exact congrArg w hpe
  have hs2_mem_ne {a : Word} (ha : a ≠ 0x1500#64) : s2.getMem a = s.getMem a := by
    have h1 : s2.getMem a = s1.getMem a := by
      simp only [s2, Result.toState, SymState.toState_getMem, r0PostR1PreBlk.res, memEval, Addr.eval,
        E.eval, hs1_18', BitVec.add_zero, if_neg ha]
    rw [h1, MachineState.getMem, hs1_mem]; exact hs0_mem a
  have hs2_ro : Survive.RodataAt s2 := fun idx hidx => by
    have hlen : verifyData.length = 50032 := verifyData_length
    have hidx' := hidx
    rw [hlen] at hidx'
    refine (hs2_mem_ne ?_).trans (hro idx hidx)
    intro eq; have := congrArg BitVec.toNat eq
    have hro_lt : RO_FOLD_ODD + 8 * idx < 2 ^ 64 := by unfold RO_FOLD_ODD; omega
    rw [bv_ofNat_toNat_of_lt hro_lt, show (0x1500#64 : Word).toNat = 0x1500 from rfl] at this
    unfold RO_FOLD_ODD at this; omega
  -- r = 1 scanRank
  let k1 := (gd.ch.wd ⟨1, by decide⟩).val
  have hk1 : k1 < CodeW.roundN 1 := (gd.ch.wd ⟨1, by decide⟩).isLt
  have hk1_512 : k1 < 512 := wd_lt_512 gd ⟨1, by decide⟩ (Or.inr rfl)
  have hs2_val1 : s2.getMem (s2.getReg .x18) = w k1 := by
    rw [hs2_18, hs2_mem_ne (by decide)]
    have hw1 := hwords ⟨1, by decide⟩
    rw [haddr_eq 1] at hw1
    exact hw1
  obtain ⟨s3, ks1, hks1, hs3_st, hs3_pc, hs3_11, hs3_18, _, hs3_mem⟩ :=
    scanRank_run hscan (by decide) hk1 hs2_pc hs2_ro hs2_12 hs2_val1 (by rw [hs2_18]; decide) hs2_31 rfl
  have hs3_18' : s3.getReg .x18 = 0x1508#64 := hs3_18.trans hs2_18
  -- r1 post + midInit + midPre (6 steps)
  have hst4 := symRun_sound r1PostMidPreBlk hc_r1PostMidPre s3 hs3_pc (by
    simp only [Result.obligs, r1PostMidPreBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      hs3_18']
    decide)
  set s4 := r1PostMidPreBlk.res.toState s3
  have hs4_pc : s4.pc = SCAN_PC := rfl
  have hs4_18 : s4.getReg .x18 = 0x1510#64 := by
    simp only [s4, Result.toState, SymState.toState_getReg, r1PostMidPreBlk.res, RegFile.get, E.eval,
      BinOp.eval, hs3_18']
    rfl
  have hs4_19 : s4.getReg .x19 = 0x1570#64 := by
    simp only [s4, Result.toState, SymState.toState_getReg, r1PostMidPreBlk.res, RegFile.get, E.eval,
      BinOp.eval, hs3_18']
    rfl
  have hs4_12 : s4.getReg .x12 = BitVec.ofNat 64 RO_F_MID := by
    change (0xffd000#64 : Word) + 0xffffffffffffff80#64 = _
    decide
  have hs4_31 : s4.getReg .x31 = pcH 53 := by
    change pcH 47 + 24#64 = pcH 53
    rw [pcH, bv_ofNat_add]; rfl
  have hs4_w1 : s4.getMem 0x1508#64 = w (CodeW.Dig.plainNo 1 k1) := by
    have hs3_11' : s3.getReg .x11 = w (countTrans 16 96 1 k1) := hs3_11
    simp only [s4, Result.toState, SymState.toState_getMem, r1PostMidPreBlk.res, memEval, Addr.eval,
      E.eval, hs3_18', hs3_11', BitVec.add_zero, ↓reduceIte]
    exact congrArg w (plainNo_eq_r1 k1 hk1_512)
  have hs4_mem_ne {a : Word} (ha : a ≠ 0x1508#64) : s4.getMem a = s2.getMem a := by
    have h1 : s4.getMem a = s3.getMem a := by
      simp only [s4, Result.toState, SymState.toState_getMem, r1PostMidPreBlk.res, memEval, Addr.eval,
        E.eval, hs3_18', BitVec.add_zero, if_neg ha]
    rw [h1, MachineState.getMem, hs3_mem]; rfl
  have hs4_ro : Survive.RodataAt s4 := fun idx hidx => by
    have hlen : verifyData.length = 50032 := verifyData_length
    have hidx' := hidx
    rw [hlen] at hidx'
    refine (hs4_mem_ne ?_).trans (hs2_ro idx hidx)
    intro eq; have := congrArg BitVec.toNat eq
    have hro_lt : RO_FOLD_ODD + 8 * idx < 2 ^ 64 := by unfold RO_FOLD_ODD; omega
    rw [bv_ofNat_toNat_of_lt hro_lt, show (0x1508#64 : Word).toNat = 0x1508 from rfl] at this
    unfold RO_FOLD_ODD at this; omega
  have hs4_words : ∀ r : Fin 15, 2 ≤ r.val → r.val < 14 →
      s4.getMem (BitVec.ofNat 64 (0x1500 + 8 * r.val)) = w (gd.ch.wd r).val := by
    intro r hrlo hrhi
    have hne1 : BitVec.ofNat 64 (0x1500 + 8 * r.val) ≠ 0x1508#64 := by
      intro eq; have := congrArg BitVec.toNat eq
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; change 0x1500 + 8 * r.val = 0x1508 at this; omega
    have hne0 : BitVec.ofNat 64 (0x1500 + 8 * r.val) ≠ 0x1500#64 := by
      intro eq; have := congrArg BitVec.toNat eq
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; change 0x1500 + 8 * r.val = 0x1500 at this; omega
    rw [hs4_mem_ne hne1, hs2_mem_ne hne0, ← haddr_eq r.val]
    exact hwords r
  -- r = 2..13 mid loop
  obtain ⟨s5, k_mid, hk_mid, hs5_st, hs5_pc, hs5_18, _, hs5_words, hs5_frame⟩ :=
    mid_loop_run hc_midPre hc_midEnd hscan 11 2 s4 le_rfl rfl hs4_pc hs4_ro hs4_12
      hs4_18 hs4_19 hs4_31 hs4_words
  -- r = 14 pre (3 steps) + scanRank + r14 post + finish (7 steps)
  have hst6 := symRun_sound r14PreBlk hc_r14Pre s5 hs5_pc (by
    simp only [Result.obligs, r14PreBlk.res, Oblig.all])
  set s6 := r14PreBlk.res.toState s5
  have hs6_pc : s6.pc = SCAN_PC := rfl
  have hs6_18 : s6.getReg .x18 = 0x1570#64 := hs5_18
  have hs6_12 : s6.getReg .x12 = BitVec.ofNat 64 (Survive.rankBase 16 96 14) := by
    change (0xffd000#64 : Word) + 0x380#64 = _
    decide
  have hs6_31 : s6.getReg .x31 = pcH 59 := by
    change pcH 56 + 12#64 = pcH 59
    rw [pcH, bv_ofNat_add]; rfl
  have hs6_mem : ∀ a, s6.getMem a = s5.getMem a := fun a => SymState.memEq_of_nil rfl s5 _ a
  have hs6_ro : Survive.RodataAt s6 := fun idx hidx => by
    have hlen : verifyData.length = 50032 := verifyData_length
    have hidx' := hidx
    rw [hlen] at hidx'
    refine (hs6_mem _).trans ((hs5_frame _ ?_).trans (hs4_ro idx hidx))
    intro rng hrng; simp only [List.mem_singleton] at hrng; subst hrng
    right; rw [bv_ofNat_toNat_of_lt (by unfold RO_FOLD_ODD; omega)]
    unfold RO_FOLD_ODD; omega
  let k14 := (gd.ch.wd ⟨14, by decide⟩).val
  have hk14 : k14 < CodeW.roundN 14 := (gd.ch.wd ⟨14, by decide⟩).isLt
  have hk14_255 : k14 < 255 := wd_lt_255 gd ⟨14, by decide⟩ (by decide)
  have hs6_val14 : s6.getMem (s6.getReg .x18) = w k14 := by
    rw [hs6_18, hs6_mem, hs5_frame 0x1570#64 (by simp), hs4_mem_ne (by decide),
      hs2_mem_ne (by decide)]
    have hw14 := hwords ⟨14, by decide⟩
    rw [haddr_eq 14] at hw14
    exact hw14
  obtain ⟨s7, ks14, hks14, hs7_st, hs7_pc, hs7_11, hs7_18, _, hs7_mem⟩ :=
    scanRank_run hscan (by decide) hk14 hs6_pc hs6_ro hs6_12 hs6_val14 (by rw [hs6_18]; decide) hs6_31 rfl
  have hs7_18' : s7.getReg .x18 = 0x1570#64 := hs7_18.trans hs6_18
  have hst8a := symRun_sound r14PostFinBlk hc_r14PostFin s7 hs7_pc (by
    simp only [Result.obligs, r14PostFinBlk.res, Oblig.all])
  set t8 := r14PostFinBlk.res.toState s7 with ht8
  have ht8_pc : t8.pc = 0x19dc#64 := rfl
  have ht8_18 : t8.getReg .x18 = 0x1570#64 := by
    simp only [ht8, SymState.toState_getReg, Result.toState, r14PostFinBlk.res, RegFile.get, E.eval]
    exact hs7_18'
  have hst8 := symRun_sound stubBlk hc_stub t8 ht8_pc (by
    simp only [Result.obligs, stubBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      ht8_18]
    decide)
  set t := stubBlk.res.toState t8
  have ht_pc : t.pc = 0x19f8#64 := rfl
  have ht_x1 : t.getReg .x1 = 0x19ec#64 := rfl
  have ht_x2 : t.getReg .x2 = 0xfa0000#64 := rfl
  let c14 := countTrans 16 96 14 k14
  have hc14_le : c14 ≤ 254 := by have := countTrans_le 16 96 14 k14; omega
  have ht_w14 : t.getMem 0x1570#64 = w (CodeW.Dig.plainNo 14 k14) := by
    have hs7_11' : s7.getReg .x11 = w c14 := hs7_11
    simp only [t, Result.toState, SymState.toState_getMem, stubBlk.res, memEval, Addr.eval,
      E.eval, ht8_18, BitVec.add_zero, ↓reduceIte]
    simp only [ht8, SymState.toState_getReg, Result.toState, r14PostFinBlk.res, RegFile.get,
      E.eval, BinOp.eval, CmpOp.eval, hs7_11', BitVec.add_zero, ↓reduceIte]
    have hult : (w c14).ult 111#64 = decide (c14 < 111) := by
      simp [BitVec.ult, w, bv_ofNat_toNat_of_lt (by omega : c14 < 2 ^ 64)]
    rw [hult]
    by_cases h111 : c14 < 111
    · simp only [h111, decide_true, ite_true]
      rw [show ((1 : Word) ^^^ 1#64) = 0#64 from by decide, BitVec.add_zero]
      have h111' : countTrans 16 96 14 k14 < 111 := h111
      have hpe := plainNo_eq_r14 k14 hk14_255
      simp only [adj14, h111', ↓reduceIte, Nat.add_zero] at hpe
      exact congrArg w hpe
    · simp only [h111, decide_false, Bool.false_eq_true, ite_false]
      rw [show ((0 : Word) ^^^ 1#64) = w 1 from by decide]
      rw [show w c14 + w 1 = w (c14 + 1) by unfold w; exact bv_ofNat_add c14 1]
      have h111' : ¬ countTrans 16 96 14 k14 < 111 := h111
      have hpe := plainNo_eq_r14 k14 hk14_255
      simp only [adj14, h111', ↓reduceIte] at hpe
      exact congrArg w hpe
  have ht_mem_ne {a : Word} (ha : a ≠ 0x1570#64) : t.getMem a = s5.getMem a := by
    have h1 : t.getMem a = t8.getMem a := by
      simp only [t, Result.toState, SymState.toState_getMem, stubBlk.res, memEval, Addr.eval,
        E.eval, ht8_18, BitVec.add_zero, if_neg ha]
    have h2 : t8.getMem a = s7.getMem a := SymState.memEq_of_nil rfl s7 _ a
    rw [h1, h2, MachineState.getMem, hs7_mem]; exact hs6_mem a
  have ht_words : ∀ r : Fin 15, t.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) =
      w (CodeW.Dig.plainNo r.val (gd.ch.wd r).val) := by
    intro r
    rw [haddr_eq r.val]
    rcases r with ⟨rv, hrv⟩
    dsimp only
    by_cases h0 : rv = 0
    · subst h0
      rw [ht_mem_ne (by decide), hs5_frame 0x1500#64 (by simp), hs4_mem_ne (by decide)]
      exact hs2_w0
    · by_cases h1 : rv = 1
      · subst h1
        rw [ht_mem_ne (by decide), hs5_frame 0x1508#64 (by simp)]
        exact hs4_w1
      · by_cases h14 : rv = 14
        · subst h14; exact ht_w14
        · have hne : BitVec.ofNat 64 (0x1500 + 8 * rv) ≠ 0x1570#64 := by
            intro heq; have := congrArg BitVec.toNat heq
            rw [bv_ofNat_toNat_of_lt (by omega)] at this
            change 0x1500 + 8 * rv = 0x1570 at this; omega
          rw [ht_mem_ne hne]
          exact hs5_words ⟨rv, hrv⟩ (by dsimp only; omega) (by dsimp only; omega)
  have ht_frame : MemEqOutside [(0x1500, 0x1578)] s t := by
    intro a ha
    have hout := ha (0x1500, 0x1578) List.mem_cons_self
    have hne14 : a ≠ 0x1570#64 := by rintro rfl; revert hout; decide
    have hne1 : a ≠ 0x1508#64 := by rintro rfl; revert hout; decide
    have hne0 : a ≠ 0x1500#64 := by rintro rfl; revert hout; decide
    rw [ht_mem_ne hne14, hs5_frame a (by simp; omega), hs4_mem_ne hne1, hs2_mem_ne hne0]
  have hsteps_all :=
    ((((((((hst0.trans hs1_st).trans hst2).trans hs3_st).trans hst4).trans hs5_st).trans
      hst6).trans hs7_st).trans hst8a).trans hst8
  refine ⟨t, 5 + ks0 + 11 + ks1 + 6 + k_mid + 3 + ks14 + 3 + 4,
    by omega, hsteps_all, ht_pc, ht_x1, ht_x2, ht_words, ht_frame⟩

theorem halt_tail_run {im : Image} (hs : CodeAt im 0x19dc ShrincsGolfCandidate.S2769.Machine.hlpTailStub)
    {u : MachineState} (hpc : u.pc = 0x19ec#64) :
    ∃ t, Steps im u 2 2 t ∧
      fetch im t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 0#64 ∧
      t.mem = u.mem := by
  have hcPrep : CodeAt im 0x19ec#64 ((ShrincsGolfCandidate.S2769.Machine.hlpTailStub.drop 4).take 2) := CodeAt.sub hs 4 2 (by decide)
  have hcEcall : CodeAt im 0x19f4#64 [0x00000073#32] := CodeAt.sub hs 6 1 (by decide)
  have hst := symRun_sound haltPrepBlk hcPrep u hpc (by simp [Result.obligs, haltPrepBlk.res, Oblig.all])
  set t := haltPrepBlk.res.toState u
  have ht_pc : t.pc = 0x19f4#64 := by
    simp only [t, Result.toState, SymState.toState_pc, haltPrepBlk.res, E.eval] <;> rfl
  have hf : fetch im t = some (.base .ECALL) :=
    (hcEcall.fetch t ht_pc).trans decode_ecall
  exact ⟨t, hst, hf, rfl, rfl, funext fun a => SymState.memEq_of_nil rfl u _ a⟩

end RvsHeaderP

/-! ============================================================================
    SECTION 7: Required Exports (`headerCode`, `header_fits`, `header_run`)
    ============================================================================ -/

def headerCode : List (BitVec 32) := RvsHeaderP.headerCodeImpl

theorem header_fits : headerCode.length ≤ 62 := by
  rw [headerCode, RvsHeaderP.headerCodeImpl_len]

/-- Yukon R-d: the header block is the moved block `hlpHeader`. -/
theorem headerCode_eq : headerCode = ShrincsGolfCandidate.S2769.Machine.hlpHeader := by decide

theorem header_run {im : Image} (hc0 : CodeAt im 0x3dc4 ShrincsGolfCandidate.S2769.Machine.hlpHeader) : HeaderSpec im := by
  have hc : CodeAt im 0x3dc4 headerCode := by rw [headerCode_eq]; exact hc0
  intro hfields hpack hstub hscan s gd f os x fuel i j hpc hro hroute hspill hdig hlim hfts hlayers
  have hc' : CodeAt im RvsHeaderP.HDR_BASE RvsHeaderP.headerCodeImpl := hc
  have hcSalt : CodeAt im 0x3dc4#64 RvsHeaderP.saltCode := by
    unfold RvsHeaderP.headerCodeImpl at hc'
    simp only [List.append_assoc] at hc'
    exact RvsPackP.CodeAt.append_left hc'
  have hcStrip : CodeAt im (0x3dc4#64 + 24#64) RvsHeaderP.stripCode := by
    unfold RvsHeaderP.headerCodeImpl at hc'
    simp only [List.append_assoc] at hc'
    have h := RvsPackP.CodeAt.append_right (a := RvsHeaderP.saltCode) hc'
    rw [show RvsHeaderP.saltCode.length = 6 from rfl] at h
    exact RvsPackP.CodeAt.append_left h
  -- Step 1: Restore salt into ADDR_R97
  obtain ⟨s1, hs1, hs1_pc, hs1_x5, hs1_r0, hs1_r1, hs1_fr⟩ :=
    RvsHeaderP.salt_run hcSalt hpc hspill
  -- Step 2: Strip top sibling from slot 36 into ADDR_CARRY
  obtain ⟨htop_node, htop_merkle⟩ := RvsHeaderP.top_slot_of_layers hlim hlayers
  have htop_node1 : NodeAt s1 0x3520#64 ((os 3).path.getLastD 0) :=
    ⟨(hs1_fr _ (by simp)).trans htop_node.1,
     (hs1_fr _ (by simp)).trans htop_node.2.1,
     (hs1_fr _ (by simp)).trans htop_node.2.2⟩
  obtain ⟨s2, hs2, hs2_pc, hs2_carry, hs2_fr⟩ :=
    RvsHeaderP.strip_run hcStrip hs1_pc hs1_x5 htop_merkle htop_node1
  -- Step 3: Convert ADDR_BGS_RK (15 words), set sp = 0xfa0000, call pack at 0x6e30
  have hs2_pc' : s2.pc = RvsHeaderP.pcH 31 := by
    rw [hs2_pc]; rfl
  have hs2_ro : Survive.RodataAt s2 := by
    intro idx hidx
    have hlen : verifyData.length = 50032 := verifyData_length
    rw [hlen] at hidx
    have hkeep := across hs1_fr hs2_fr
    refine (hkeep _ ?_).trans (hro idx (by rw [hlen]; exact hidx))
    rw [bv_ofNat_toNat_of_lt (by unfold RO_FOLD_ODD; omega)]
    simp; unfold RO_FOLD_ODD; omega
  have hs2_words : ∀ r : Fin 15, s2.getMem (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)) = w (gd.ch.wd r).val := by
    intro r
    have ha : (ADDR_BGS_RK + BitVec.ofNat 64 (8 * r.val)).toNat = 0x1500 + 8 * r.val := by
      rw [show (ADDR_BGS_RK : Word) = BitVec.ofNat 64 0x1500 from rfl, bv_ofNat_add]
      exact bv_ofNat_toNat_of_lt (by omega)
    rw [hs2_fr _ (by simp [ha]; omega), hs1_fr _ (by simp [ha]; omega)]
    exact hdig.words r
  obtain ⟨s3, k_conv, hk_conv, hs3, hs3_pc, hs3_x1, hs3_x2, hs3_words, hs3_fr⟩ :=
    RvsHeaderP.plain_and_call_run hc' hscan hstub hs2_pc' hs2_ro hs2_words
  -- Combined write frame from `s` to `s3`: `[(0x1060, 0x1070), (0x1090, 0x10a0), (0x1500, 0x1578)]`
  have hfr_all : MemEqOutside [(0x1060, 0x1070), (0x1090, 0x10a0), (0x1500, 0x1578)] s s3 :=
    across (across hs1_fr hs2_fr) hs3_fr
  have hkeep_ge (a : Word) (ha : 0x1578 ≤ a.toNat) : s3.getMem a = s.getMem a :=
    hfr_all a (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl <;> omega)
  have hnode_ge {n : Nat} {y : Node} (hn : 0x1578 ≤ n) (hhi : n + 16 < 2 ^ 64)
      (h : NodeAt s (BitVec.ofNat 64 n) y) : NodeAt s3 (BitVec.ofNat 64 n) y := by
    have h0 : (BitVec.ofNat 64 n).toNat = n := bv_ofNat_toNat_of_lt (by omega)
    have h8 : (BitVec.ofNat 64 n + 8#64).toNat = n + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    have h16 : (BitVec.ofNat 64 n + 16#64).toNat = n + 16 := by
      rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact ⟨(hkeep_ge _ (by omega)).trans h.1, (hkeep_ge _ (by omega)).trans h.2.1,
           (hkeep_ge _ (by omega)).trans h.2.2⟩
  have hro3 : Survive.RodataAt s3 := by
    intro idx hidx
    have hlen : verifyData.length = 50032 := verifyData_length
    rw [hlen] at hidx
    refine (hkeep_ge _ ?_).trans (hro idx (by rw [hlen]; exact hidx))
    rw [bv_ofNat_toNat_of_lt (by unfold RO_FOLD_ODD; omega)]
    unfold RO_FOLD_ODD; omega
  have hfts3 : FtsInMem s3 gd f := by
    have hlg := FtsSignP.uLog_mem gd.pos
    refine ⟨hnode_ge (by decide) (by decide) hfts.guard,
      fun idx hidx => hnode_ge (by unfold slotA; omega) (by unfold slotA; omega) (hfts.edges idx hidx),
      fun k hk => hnode_ge (by unfold mnodeA; omega) (by unfold mnodeA; omega) (hfts.path k hk),
      ?_⟩
    unfold NonceAt
    exact (hkeep_ge _ (by decide)).trans hfts.nonce
  have hlayers3 : ∀ l < 4, LayerInMem s3 gd.pos l (os l) := by
    intro l hl
    have hl_s := hlayers l hl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine (hfr_all _ ?_).trans hl_s.ctr
      have ha : (ADDR_CTRS + BitVec.ofNat 64 (8 * l)).toNat = 0x1070 + 8 * l := by
        rw [show (ADDR_CTRS : Word) = BitVec.ofNat 64 0x1070 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      simp [ha]; omega
    · unfold NonceAt
      refine (hkeep_ge _ ?_).trans hl_s.nonce
      rw [show (ADDR_SMALL_DIGS : Word) = BitVec.ofNat 64 0x1a00 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by omega)]
      omega
    · have ha0 : (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1))).toNat = 0x1090 + 16 * (l + 1) := by
        rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      have ha8 : (ADDR_CARRY + BitVec.ofNat 64 (16 * (l + 1)) + 8#64).toNat = 0x1090 + 16 * (l + 1) + 8 := by
        rw [show (ADDR_CARRY : Word) = BitVec.ofNat 64 0x1090 from rfl,
          show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      exact ⟨(hfr_all _ (by simp [ha0]; omega)).trans hl_s.rem.1,
             (hfr_all _ (by simp [ha8]; omega)).trans hl_s.rem.2⟩
    · intro c hc_lt
      have hbound : 1 + htChainOff l + c < 200 := by
        interval_cases l <;> simp only [htL, htChainOff] at hc_lt ⊢ <;> omega
      exact hnode_ge (by unfold slotA; omega) (by unfold slotA; omega) (hl_s.chains c hc_lt)
    · intro k hk
      have hlg := FtsSignP.uLog_mem gd.pos
      have hbound : laySlot gd.pos l + k < 64 := by
        interval_cases l <;> simp [laySlot, layLen, pathLen, htHeight] at hk ⊢ <;> omega
      exact hnode_ge (by unfold mnodeA; omega) (by unfold mnodeA; omega) (hl_s.path k hk)
  have hs3_r0 : s3.getMem ADDR_R97 = (saltAt (saltSeed x) i).extractLsb' 0 64 := by
    rw [hs3_fr _ (by simp [ADDR_R97]), hs2_fr _ (by simp [ADDR_R97])]
    exact hs1_r0
  have hs3_r1 : s3.getMem (ADDR_R97 + 8#64) =
      ((saltAt (saltSeed x) i).extractLsb' 64 SALT_HI).setWidth 64 := by
    rw [hs3_fr _ (by simp [ADDR_R97]), hs2_fr _ (by simp [ADDR_R97])]
    exact hs1_r1
  have hs3_carry : W2At s3 ADDR_CARRY (authTopStrip ((os 3).path.getLastD 0)).1 :=
    ⟨(hs3_fr _ (by simp [ADDR_CARRY])).trans hs2_carry.1,
     (hs3_fr _ (by simp [ADDR_CARRY])).trans hs2_carry.2⟩
  have hdig3 : DigestInMem s3 gd := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hs3_words⟩
    · exact (hfr_all _ (by simp [ADDR_POS])).trans hdig.pos
    · intro l hl
      have ha : (ADDR_POS + BitVec.ofNat 64 (8 + 8 * l)).toNat = 0x10e0 + (8 + 8 * l) := by
        rw [show (ADDR_POS : Word) = BitVec.ofNat 64 0x10e0 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      exact (hfr_all _ (by simp [ha]; omega)).trans (hdig.leaf l hl)
    · exact (hfr_all _ (by simp [ADDR_UINIT])).trans hdig.own0
    · exact (hfr_all _ (by simp [ADDR_UINIT])).trans hdig.uLog
    · intro r hr
      have ha : (ADDR_LEAVES + BitVec.ofNat 64 (8 * r)).toNat = 0x1400 + 8 * r := by
        rw [show (ADDR_LEAVES : Word) = BitVec.ofNat 64 0x1400 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      exact (hfr_all _ (by simp [ha]; omega)).trans (hdig.leaves r hr)
    · intro r hr
      have ha : (ADDR_OWNERS + BitVec.ofNat 64 (8 * r)).toNat = 0x1480 + 8 * r := by
        rw [show (ADDR_OWNERS : Word) = BitVec.ofNat 64 0x1480 from rfl, bv_ofNat_add]
        exact bv_ofNat_toNat_of_lt (by omega)
      exact (hfr_all _ (by simp [ha]; omega)).trans (hdig.owners r hr)
  -- Step 4: Invoke `FieldsSpec` and `PackSpec.mkSig_run`
  obtain ⟨henc, hmerkle, hpackmem⟩ :=
    hfields hlim (saltAt_lt (saltSeed x) i) hfts3 hlayers3 hs3_r0 hs3_r1 hs3_carry
  have hsp3 : SFit.stack s3 80 := by
    unfold SFit.stack; rw [hs3_x2]; decide
  obtain ⟨u, kp, cp, hkp, hcp, hpack_steps, hret, hbuf⟩ :=
    hpack.mkSig_run s3 (saltAt (saltSeed x) i) gd f os hs3_pc henc hmerkle hro3
      (hroute.keep fun a lo _ => hkeep_ge a (by omega)) hpackmem hdig3 hsp3
  have hu_pc : u.pc = 0x19ec#64 := by
    rw [hret.1, hs3_x1]
    decide
  -- Step 5: Execute success HALT continuation (`addi x5, 1; addi x10, 0`) landing on `ecall`
  obtain ⟨t, ht_st, ht_fetch, ht_x5, ht_x10, ht_mem⟩ := RvsHeaderP.halt_tail_run hstub hu_pc
  have hbuf_t : readBuffer t 80 S_BYTES = encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos f os) := by
    have hmem_eq : ∀ a, t.getMem a = u.getMem a := fun a => by simp [MachineState.getMem, ht_mem]
    have hrb : readBuffer t 80 S_BYTES = readBuffer u 80 S_BYTES := by
      simp only [readBuffer, MachineState.getByte, hmem_eq]
    rw [hrb]
    exact hbuf
  refine ⟨t, 6 + 25 + k_conv + kp + 2, 6 + 40 + k_conv + cp + 2,
    by omega, by omega,
    (((hs1.trans hs2).trans hs3).trans hpack_steps).trans ht_st,
    ht_fetch, ht_x5, ht_x10, fun sig hsig => Option.some.inj hsig ▸ hbuf_t⟩

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row.Final
