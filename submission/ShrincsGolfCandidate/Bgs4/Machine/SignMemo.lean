import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.BgsTree

/-!
# Memo & rejection-cap stubs of the Wave 9B (`S = 2,888 B`) signer (`SignMemo.lean`)

`signCode[1718..1773)` (`0x2d8c..0x2e68`), 55 words:
- `memo_hmsg` (`0x2d8c`, words `0..32`): calls `bgs_check_hmsg`, checks Joint `X49` target carry against
  `ADDR_TC0` / `ADDR_TC1`, checks `BAD_L3[leaf3]` (`0x1D000`) and `BAD_L2[pos >> 18]` (`0x10000`, reading `pos`
  from `ADDR_POS = 0x1388`), returns `a0 = 1` iff `memoAccept l3Cache m ans`.
- `memo_reject` (`0x2e10`, words `33..46`): sets `BAD_L2[tp]` (`gp = 2`) or `BAD_L3[tp]` (`gp = 3`), then `j rej_cap`.
- `rej_cap` (`0x2e48`, words `47..54`): compares `REJ_CNT` (`0x1D038`) to `REJ_CAP = 19`; if equal jumps to
  `sign_fail`, else increments and jumps to `sign_reject`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignMemo

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. Code slice, blocks -/

/-- `signCode[1718..1773)`: `memo_hmsg` (`0..32`), `memo_reject` (`33..46`), `rej_cap` (`47..54`). -/
def memoCode : List (BitVec 32) := [
  0x00008893#32, 0xc35fe0ef#32, 0x06050a63#32, 0x000012b7#32, 0x39028293#32,
  0x10000313#32, 0x00666463#32, 0x00828293#32, 0x0002b283#32, 0x04559a63#32,
  0x00665293#32, 0x00329293#32, 0x0001d5b7#32, 0x00b282b3#32, 0x0002b283#32,
  0x00c2d2b3#32, 0x0012f293#32, 0x02029a63#32, 0x000012b7#32, 0x38828293#32,
  0x0002b303#32, 0x01235393#32, 0x0063d293#32, 0x00329293#32, 0x000105b7#32,
  0x00b282b3#32, 0x0002b283#32, 0x0072d2b3#32, 0x0012f293#32, 0x00028463#32,
  0x00000513#32, 0x00088093#32, 0x00008067#32, 0x00200293#32, 0x0251c863#32,
  0x00010337#32, 0x00518463#32, 0x0001d337#32, 0x00625393#32, 0x00339393#32,
  0x00730333#32, 0x00033383#32, 0x00100e13#32, 0x004e1e33#32, 0x01c3e3b3#32,
  0x00733023#32, 0x0040006f#32, 0x0001d337#32, 0x03833383#32, 0x01300e13#32,
  0x01c39463#32, 0xdd8fe06f#32, 0x00138393#32, 0x02733c23#32, 0xdd8fe06f#32]

theorem memoCode_len : memoCode.length = 55 := rfl

/-- `PC` of `memoCode[0]` (`AutoLayout.SG_PC_memo_hmsg`). -/
abbrev MH0 : Word := 0x2ad8#64

theorem MH0_eq : MH0 = AutoLayout.SG_PC_memo_hmsg := rfl
theorem MR0_eq : MH0 + BitVec.ofNat 64 (4 * 33) = AutoLayout.SG_PC_memo_reject := by decide

set_option maxRecDepth 8000 in
private theorem memoCode_take_eq :
    (signImage.code.drop ((MH0.toNat - 0x1000) / 4)).take memoCode.length = memoCode := by
  change (signCode.drop 1718).take 55 = memoCode
  rfl

theorem codeAt_memo : CodeAt signImage MH0 memoCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [memoCode_len]; decide) memoCode_take_eq

theorem memoSub (i len : Nat) (h : i + len ≤ 55) :
    CodeAt signImage (MH0 + BitVec.ofNat 64 (4 * i)) ((memoCode.drop i).take len) :=
  CodeAt.sub codeAt_memo i len (by rw [memoCode_len]; exact h)

def mBlkA     : List (BitVec 32) := (memoCode.drop 0).take 1
def mBlkB     : List (BitVec 32) := (memoCode.drop 2).take 1
def mBlkTc0   : List (BitVec 32) := (memoCode.drop 3).take 4
def mBlkTc1   : List (BitVec 32) := (memoCode.drop 7).take 1
def mBlkTcCmp : List (BitVec 32) := (memoCode.drop 8).take 2
def mBlkL3    : List (BitVec 32) := (memoCode.drop 10).take 8
def mBlkL2    : List (BitVec 32) := (memoCode.drop 18).take 12
def mBlkSkip  : List (BitVec 32) := (memoCode.drop 30).take 1
def mBlkRet   : List (BitVec 32) := (memoCode.drop 31).take 1
def mBlkR0    : List (BitVec 32) := (memoCode.drop 33).take 2
def mBlkR1    : List (BitVec 32) := (memoCode.drop 35).take 2
def mBlkR2    : List (BitVec 32) := (memoCode.drop 37).take 1
def mBlkSet   : List (BitVec 32) := (memoCode.drop 38).take 8
def mBlkJ     : List (BitVec 32) := (memoCode.drop 46).take 1

shrincs_block mSymA     := symRun {} mBlkA     0x1000#64 4
shrincs_block mSymB     := symRun {} mBlkB     0x1000#64 4
shrincs_block mSymTc0   := symRun {} mBlkTc0   0x1000#64 8
shrincs_block mSymTc1   := symRun {} mBlkTc1   0x1000#64 4
shrincs_block mSymTcCmp := symRun {} mBlkTcCmp 0x1000#64 6
shrincs_block mSymL3    := symRun {} mBlkL3    0x1000#64 12
shrincs_block mSymL2    := symRun {} mBlkL2    0x1000#64 16
shrincs_block mSymSkip  := symRun {} mBlkSkip  0x1000#64 4
shrincs_block mSymRet   := symRun {} mBlkRet   0x1000#64 4
shrincs_block mSymR0    := symRun {} mBlkR0    0x1000#64 6
shrincs_block mSymR1    := symRun {} mBlkR1    0x1000#64 6
shrincs_block mSymR2    := symRun {} mBlkR2    0x1000#64 4
shrincs_block mSymSet   := symRun {} mBlkSet   0x1000#64 12
shrincs_block mSymJ     := symRun {} mBlkJ     0x1000#64 4

theorem mIndepA     : allPcIndep mBlkA     = true := rfl
theorem mIndepB     : allPcIndep mBlkB     = true := rfl
theorem mIndepTc0   : allPcIndep mBlkTc0   = true := rfl
theorem mIndepTc1   : allPcIndep mBlkTc1   = true := rfl
theorem mIndepTcCmp : allPcIndep mBlkTcCmp = true := rfl
theorem mIndepL3    : allPcIndep mBlkL3    = true := rfl
theorem mIndepL2    : allPcIndep mBlkL2    = true := rfl
theorem mIndepSkip  : allPcIndep mBlkSkip  = true := rfl
theorem mIndepRet   : allPcIndep mBlkRet   = true := rfl
theorem mIndepR0    : allPcIndep mBlkR0    = true := rfl
theorem mIndepR1    : allPcIndep mBlkR1    = true := rfl
theorem mIndepR2    : allPcIndep mBlkR2    = true := rfl
theorem mIndepSet   : allPcIndep mBlkSet   = true := rfl
theorem mIndepJ     : allPcIndep mBlkJ     = true := rfl

theorem mPresA     : regFilePreserved [.x17] mSymA.res.st.regs = true := rfl
theorem mPresB     : regFilePreserved [] mSymB.res.st.regs = true := rfl
theorem mPresTc0   : regFilePreserved [.x5, .x6] mSymTc0.res.st.regs = true := rfl
theorem mPresTc1   : regFilePreserved [.x5] mSymTc1.res.st.regs = true := rfl
theorem mPresTcCmp : regFilePreserved [.x5] mSymTcCmp.res.st.regs = true := rfl
theorem mPresL3    : regFilePreserved [.x5, .x11] mSymL3.res.st.regs = true := rfl
theorem mPresL2    : regFilePreserved [.x5, .x6, .x7, .x11] mSymL2.res.st.regs = true := rfl
theorem mPresSkip  : regFilePreserved [.x10] mSymSkip.res.st.regs = true := rfl
theorem mPresRet   : regFilePreserved [.x1] mSymRet.res.st.regs = true := rfl
theorem mPresR0    : regFilePreserved [.x5] mSymR0.res.st.regs = true := rfl
theorem mPresR1    : regFilePreserved [.x6] mSymR1.res.st.regs = true := rfl
theorem mPresR2    : regFilePreserved [.x6] mSymR2.res.st.regs = true := rfl
theorem mPresSet   : regFilePreserved [.x6, .x7, .x28] mSymSet.res.st.regs = true := rfl
theorem mPresJ     : regFilePreserved [] mSymJ.res.st.regs = true := rfl

theorem mMemNilA     : mSymA.res.st.mem = [] := rfl
theorem mMemNilB     : mSymB.res.st.mem = [] := rfl
theorem mMemNilTc0   : mSymTc0.res.st.mem = [] := rfl
theorem mMemNilTc1   : mSymTc1.res.st.mem = [] := rfl
theorem mMemNilTcCmp : mSymTcCmp.res.st.mem = [] := rfl
theorem mMemNilL3    : mSymL3.res.st.mem = [] := rfl
theorem mMemNilL2    : mSymL2.res.st.mem = [] := rfl
theorem mMemNilSkip  : mSymSkip.res.st.mem = [] := rfl
theorem mMemNilRet   : mSymRet.res.st.mem = [] := rfl
theorem mMemNilR0    : mSymR0.res.st.mem = [] := rfl
theorem mMemNilR1    : mSymR1.res.st.mem = [] := rfl
theorem mMemNilR2    : mSymR2.res.st.mem = [] := rfl
theorem mMemNilJ     : mSymJ.res.st.mem = [] := rfl

/-! SIGN-CAP `rej_cap` (words `47..54`): `lui t1, 0x1d; ld t2, 56(t1); li t3, 19; bne t2, t3, rc_inc; j sign_fail;
`rc_inc: addi t2, t2, 1; sd t2, 56(t1); j sign_reject`. -/
def rBlkA : List (BitVec 32) := (memoCode.drop 47).take 4
def rBlkF : List (BitVec 32) := (memoCode.drop 51).take 1
def rBlkI : List (BitVec 32) := (memoCode.drop 52).take 3

shrincs_block rSymA := symRun {} rBlkA 0x1000#64 8
shrincs_block rSymF := symRun {} rBlkF 0x1000#64 4
shrincs_block rSymI := symRun {} rBlkI 0x1000#64 7

theorem rIndepA : allPcIndep rBlkA = true := rfl
theorem rIndepF : allPcIndep rBlkF = true := rfl
theorem rIndepI : allPcIndep rBlkI = true := rfl
theorem rPresA : regFilePreserved [.x6, .x7, .x28] rSymA.res.st.regs = true := rfl
theorem rPresF : regFilePreserved [] rSymF.res.st.regs = true := rfl
theorem rPresI : regFilePreserved [.x7] rSymI.res.st.regs = true := rfl
theorem rMemNilA : rSymA.res.st.mem = [] := rfl
theorem rMemNilF : rSymF.res.st.mem = [] := rfl

/-! ### 2. The memo bitmaps & target-carry slots -/

def BAD_L2_BASE : Nat := 0x10000
def BAD_L3_BASE : Nat := 0x1D000
def BAD_L2_BITS : Nat := 416 * 1024
def BAD_L3_BITS : Nat := 448

/-- Precomputed `H_msg` target carry for `leaf3 < 256` (`ADDR_TC0`) and `leaf3 ≥ 256` (`ADDR_TC1`). -/

def TargetCarryAt (s : MachineState) (l3Cache : MerkleTree) : Prop :=
  s.getMem ADDR_TC0 = BitVec.ofNat 64 (l3CarryFn l3Cache 0) ∧
  s.getMem ADDR_TC1 = BitVec.ofNat 64 (l3CarryFn l3Cache 256)

theorem TargetCarryAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {l3 : MerkleTree}
    (hm : MemEqOutside ranges s t) (hr : ∀ r ∈ ranges, r.2 ≤ 0x1390 ∨ 0x13A0 ≤ r.1)
    (h : TargetCarryAt s l3) : TargetCarryAt t l3 := by
  refine ⟨?_, ?_⟩
  · rw [hm ADDR_TC0 fun r hrr => by
      have h0 : ADDR_TC0.toNat = 0x1390 := rfl
      rcases hr r hrr with h1 | h1 <;> [right; left] <;> omega]; exact h.1
  · rw [hm ADDR_TC1 fun r hrr => by
      have h1' : ADDR_TC1.toNat = 0x1398 := rfl
      rcases hr r hrr with h1 | h1 <;> [right; left] <;> omega]; exact h.2

/-- 64-bit word `k` of the bitmap at byte base `b`. -/
def memoW (b k : Nat) : Word := BitVec.ofNat 64 (b + 8 * k)

/-- Bit `i` of the bitmap at byte base `b`. -/
def memoBit (s : MachineState) (b i : Nat) : Bool := (s.getMem (memoW b (i / 64))).getLsbD (i % 64)

/-- The machine bitmaps represent the memo `m`. -/
structure MemoAt (s : MachineState) (m : MemoPR) : Prop where
  l2 : ∀ i, i < BAD_L2_BITS → memoBit s BAD_L2_BASE i = decide (i ∈ m.b2)
  l3 : ∀ i, i < BAD_L3_BITS → memoBit s BAD_L3_BASE i = decide (i ∈ m.b3)

/-- The memo RAM `[0x10000, 0x1D038)`. -/
def memoRange : Nat × Nat := (0x10000, 0x1D038)

theorem memoW_toNat {b k : Nat} (h : b + 8 * k < 2 ^ 64) : (memoW b k).toNat = b + 8 * k := by
  unfold memoW; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem memoW_l2_toNat {i : Nat} (hi : i < BAD_L2_BITS) :
    (memoW BAD_L2_BASE (i / 64)).toNat = 0x10000 + 8 * (i / 64) ∧ 0x10000 + 8 * (i / 64) + 8 ≤ 0x1D000 := by
  unfold BAD_L2_BITS at hi
  refine ⟨memoW_toNat (by unfold BAD_L2_BASE; omega), by omega⟩

theorem memoW_l3_toNat {i : Nat} (hi : i < BAD_L3_BITS) :
    (memoW BAD_L3_BASE (i / 64)).toNat = 0x1D000 + 8 * (i / 64) ∧ 0x1D000 + 8 * (i / 64) + 8 ≤ 0x1D038 := by
  unfold BAD_L3_BITS at hi
  refine ⟨memoW_toNat (by unfold BAD_L3_BASE; omega), by omega⟩

/-- Any change that keeps every word of `[0x10000, 0x1D038)` keeps the memo. -/
theorem MemoAt.of_getMem_eq {s t : MachineState} {m : MemoPR} (h : MemoAt s m)
    (heq : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x1D038 → t.getMem a = s.getMem a) : MemoAt t m := by
  constructor
  · intro i hi
    have ⟨h1, h2⟩ := memoW_l2_toNat hi
    unfold memoBit; rw [heq _ (by omega) (by omega)]
    exact h.l2 i hi
  · intro i hi
    have ⟨h1, h2⟩ := memoW_l3_toNat hi
    unfold memoBit; rw [heq _ (by omega) (by omega)]
    exact h.l3 i hi

theorem MemoAt.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState} {m : MemoPR}
    (hm : MemEqOutside ranges s t) (hr : ∀ r ∈ ranges, r.2 ≤ 0x10000 ∨ 0x1D038 ≤ r.1) (h : MemoAt s m) :
    MemoAt t m :=
  h.of_getMem_eq fun a h1 h2 => hm a fun r hrr => by
    rcases hr r hrr with h3 | h3
    · right; omega
    · left; omega

theorem MemoAt.empty {s : MachineState}
    (hz : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x1D038 → s.getMem a = 0#64) : MemoAt s MemoPR.empty := by
  constructor
  · intro i hi
    have ⟨h1, _⟩ := memoW_l2_toNat hi
    unfold memoBit; rw [hz _ (by omega) (by omega)]
    simp [MemoPR.empty]
  · intro i hi
    have ⟨h1, _⟩ := memoW_l3_toNat hi
    unfold memoBit; rw [hz _ (by omega) (by omega)]
    simp [MemoPR.empty]

/-! ### 3. Bit-level & Joint `X49` helpers -/

theorem bit_extract (w : Word) (n : Nat) (hn : n < 64) :
    (w >>> n) &&& 1#64 = if w.getLsbD n then 1#64 else 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hb : w.getLsbD n <;> by_cases hi0 : i = 0 <;>
    simp_all [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_one]

theorem bit_set (w : Word) (n j : Nat) (hn : n < 64) (hj : j < 64) :
    (w ||| (1#64 <<< n)).getLsbD j = (w.getLsbD j || decide (j = n)) := by
  by_cases hjn : j = n
  · subst hjn; simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hj]
  · have : ¬ (j - n = 0 ∧ n ≤ j) := by omega
    simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hj, hjn]
    intro _ _; omega

/-- `((x >>> 6) <<< 3) + b = memoW b (x / 64)` (no wrap-around for a small base). -/
theorem memo_addr (x : Word) (b : Nat) (hb : b < 2 ^ 32) :
    ((x >>> (6 : Nat)) <<< (3 : Nat)) + BitVec.ofNat 64 b = memoW b (x.toNat / 64) := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  rw [memoW_toNat (by omega), BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have h1 : x.toNat / 2 ^ 6 * 2 ^ 3 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem memo_addr_comm (x : Word) (b : Nat) (hb : b < 2 ^ 32) :
    BitVec.ofNat 64 b + ((x >>> (6 : Nat)) <<< (3 : Nat)) = memoW b (x.toNat / 64) := by
  rw [BitVec.add_comm]; exact memo_addr x b hb

theorem memoIdx_lt {l pos : Nat} (hp : pos < POS_LIMIT) :
    (l = 2 → memoIdx l pos < BAD_L2_BITS) ∧ (l = 3 → memoIdx l pos < 416) := by
  unfold POS_LIMIT HT_INST at hp
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;>
    simp only [memoIdx, htBitOffset, BAD_L2_BITS] <;> omega

theorem mkGoodDigest_pos_toNat (ans : BitVec 256) :
    (mkGoodDigestOfAns ans).pos.toNat =
      (extractPosLo28 ans).toNat + ((hMsgX49 ans / T_GATE) % htN 3) * 2 ^ 28 := by
  unfold mkGoodDigestOfAns
  dsimp only
  have hlf : (hMsgX49 ans / T_GATE) % htN 3 < htN 3 := Nat.mod_lt _ (by decide)
  have hlo := (extractPosLo28 ans).isLt
  have h1 : (hMsgX49 ans / T_GATE) % htN 3 * 2 ^ 28 + 2 ^ 28 ≤ htN 3 * 2 ^ 28 := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlf
  have h2 : htN 3 * 2 ^ 28 = POS_LIMIT := by decide
  have hlt : (extractPosLo28 ans).toNat + (hMsgX49 ans / T_GATE) % htN 3 * 2 ^ 28 < 2 ^ 37 :=
    lt_of_lt_of_le (by omega) posLimit_le
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem memoIdx3_mkGoodDigest (ans : BitVec 256) :
    memoIdx 3 (mkGoodDigestOfAns ans).pos.toNat = (hMsgX49 ans / T_GATE) % htN 3 := by
  unfold memoIdx
  rw [show htBitOffset 3 = 28 from rfl, mkGoodDigest_pos_toNat]
  have hlo := (extractPosLo28 ans).isLt
  omega

theorem htLeaf3_mkGoodDigest (ans : BitVec 256) :
    htLeaf 3 (mkGoodDigestOfAns ans).pos.toNat = (hMsgX49 ans / T_GATE) % htN 3 := by
  unfold htLeaf
  rw [show htBitOffset 3 = 28 from rfl, show htHeight 3 = 9 from rfl, mkGoodDigest_pos_toNat]
  have hlo := (extractPosLo28 ans).isLt
  have hlf : (hMsgX49 ans / T_GATE) % htN 3 < 416 := Nat.mod_lt _ (by decide)
  omega

theorem l3CarryFn_eq_branch (l3Cache : MerkleTree) (lf : Nat) :
    l3CarryFn l3Cache lf = if lf < 256 then l3CarryFn l3Cache 0 else l3CarryFn l3Cache 256 := by
  unfold l3CarryFn l3TopCarryFn
  by_cases h : lf < 256 <;> simp [h]

/-! ### 4. `memo_hmsg` -/

def memoHMsgClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x17, .x28, .x29, .x30]

/-- Accepted by `decodeHMsgTarget (l3CarryFn l3Cache)` and not memo-skipped. -/
def memoAccept (l3Cache : MerkleTree) (m : MemoPR) (ans : BitVec 256) : Prop :=
  hmsgGateOk ans ∧
  (hMsgX49 ans / T_GATE) / htN 3 = l3CarryFn l3Cache ((hMsgX49 ans / T_GATE) % htN 3) ∧
  memoSkip m (mkGoodDigestOfAns ans).pos.toNat = false

instance (l3Cache : MerkleTree) (m : MemoPR) (ans : BitVec 256) : Decidable (memoAccept l3Cache m ans) := by
  unfold memoAccept; infer_instance

theorem memoAccept_iff (l3Cache : MerkleTree) (m : MemoPR) (ans : BitVec 256) :
    memoAccept l3Cache m ans ↔
      ∃ gd, decodeHMsgTarget (l3CarryFn l3Cache) ans = some gd ∧ memoSkip m gd.pos.toNat = false := by
  unfold memoAccept
  constructor
  · rintro ⟨hg, hc, hs⟩
    have hdec : decodeHMsgCarry ans = some (mkGoodDigestOfAns ans, (hMsgX49 ans / T_GATE) / htN 3) := by
      unfold decodeHMsgCarry; exact if_pos hg
    refine ⟨mkGoodDigestOfAns ans, ?_, hs⟩
    unfold decodeHMsgTarget
    rw [hdec]; dsimp only
    rw [htLeaf3_mkGoodDigest, if_pos hc]
  · rintro ⟨gd, hgd, hs⟩
    unfold decodeHMsgTarget at hgd
    cases h : decodeHMsgCarry ans with
    | none => rw [h] at hgd; cases hgd
    | some p =>
      rcases p with ⟨gd', c⟩
      rw [h] at hgd
      dsimp only at hgd
      split_ifs at hgd with hc
      injection hgd with hge
      subst hge
      unfold decodeHMsgCarry at h
      split_ifs at h with hg
      rcases Prod.mk.inj (Option.some.inj h) with ⟨hgd', hcc⟩
      subst hgd'; subst hcc
      rw [htLeaf3_mkGoodDigest] at hc
      exact ⟨hg, hc, hs⟩

/-- Return tail `mh_ret` (`mv ra, a7; ret`): 2 steps. -/
private theorem memo_ret (u : MachineState) (hpc : u.pc = MH0 + BitVec.ofNat 64 (4 * 31)) :
    ∃ t : MachineState, Steps signImage u 2 2 t ∧ t.pc = u.getReg .x17 &&& ~~~1#64 ∧
      t.getReg .x1 = u.getReg .x17 ∧ RegsPreserved [.x1] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hst := symRun_reloc mSymRet mIndepRet (memoSub 31 1 (by decide)) u hpc trivial
  set u1 := mSymRet.res.st.toState u (mSymRet.res.pc.eval u + (MH0 + BitVec.ofNat 64 (4 * 31) - 0x1000#64))
  have hpc1 : u1.pc = MH0 + BitVec.ofNat 64 (4 * 32) := by
    simp only [u1, SymState.toState_pc, mSymRet.res, E.eval]; decide
  have hx1 : u1.getReg .x1 = u.getReg .x17 := by simp [u1, mSymRet.res, RegFile.get, E.eval]
  have hregs1 : RegsPreserved [.x1] u u1 := SymState.regsPreserved mPresRet u _
  have hmem1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil mMemNilRet u _
  have hret := Steps.of_ret codeAt_memo 32 rfl u1 hpc1
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hx1], ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC, hx1]
  · exact hregs1.trans (setPC_regsPreserved [] u1 _) (fun _ h => h) (by simp)
  · intro a; rw [MachineState.getMem_setPC, hmem1]

theorem memoHMsg_spec (ans : BitVec 256) (l3Cache : MerkleTree) (m : MemoPR) (s : MachineState)
    (hpc : s.pc = AutoLayout.SG_PC_memo_hmsg)
    (hm0 : s.getMem ADDR_DIG = hMsgW0 ans)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (htc : TargetCarryAt s l3Cache)
    (hmemo : MemoAt s m) (hsp : s.getReg .x2 = SEL_BASE) (hsel : SelTableAt s) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 79 ∧ c ≤ 88 ∧
      Steps signImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if memoAccept l3Cache m ans then 1#64 else 0#64) ∧
      (hmsgGateOk ans → t.getMem ADDR_POS = BitVec.ofNat 64 (mkGoodDigestOfAns ans).pos.toNat) ∧
      RegsPreserved memoHMsgClob s t ∧
      MemEqOutside bgsCheckHMsgMem s t := by
  -- 1. `mv a7, ra`
  have hpc0 : s.pc = MH0 + BitVec.ofNat 64 (4 * 0) := by rw [hpc]; decide
  have hst0 := symRun_reloc mSymA mIndepA (memoSub 0 1 (by decide)) s hpc0 trivial
  set s1 := mSymA.res.st.toState s (mSymA.res.pc.eval s + (MH0 + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
  have hpc1 : s1.pc = MH0 + BitVec.ofNat 64 (4 * 1) := by
    simp only [s1, SymState.toState_pc, mSymA.res, E.eval]; decide
  have hs1_x17 : s1.getReg .x17 = s.getReg .x1 := by simp [s1, mSymA.res, RegFile.get, E.eval]
  have hregs1 : RegsPreserved [.x17] s s1 := SymState.regsPreserved mPresA s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil mMemNilA s _
  -- 2. `call bgs_check_hmsg`
  have hjal : Steps signImage s1 1 1
      ((s1.setReg .x1 (MH0 + BitVec.ofNat 64 (4 * 2))).setPC AutoLayout.SG_PC_bgs_check_hmsg) :=
    Steps.of_jal_ra_code codeAt_memo 1 0xc35fe0ef#32 _ rfl rfl _ _ rfl (by decide) s1 hpc1
  set s2 := (s1.setReg .x1 (MH0 + BitVec.ofNat 64 (4 * 2))).setPC AutoLayout.SG_PC_bgs_check_hmsg
  have hs2_mem : ∀ a, s2.getMem a = s.getMem a := fun a => by
    simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem1 a
  obtain ⟨k3, c3, s3, hk3, hc3, hst3, hpc3, hx10_3, hok3, _, hregs3, hmem3⟩ :=
    bgsCheckHMsg_spec codeAt_bgsCheckHMsg_sign ans s2 rfl
      ((hs2_mem _).trans hm0) ((hs2_mem _).trans hm1) ((hs2_mem _).trans hm2) ((hs2_mem _).trans hm3)
      (by simp only [s2, MachineState.getReg_setPC]
          rw [MachineState.getReg_setReg_ne _ .x1 .x2 _ (by decide), hregs1 .x2 (by decide), hsp])
      (hsel.of_getMem_eq fun a _ => hs2_mem a)
  have hpc3' : s3.pc = MH0 + BitVec.ofNat 64 (4 * 2) := by
    rw [hpc3]; simp only [s2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hs3_x17 : s3.getReg .x17 = s.getReg .x1 := by
    rw [hregs3 .x17 (by decide)]
    simp only [s2, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x1 .x17 _ (by decide), hs1_x17]
  have hmem3_out : MemEqOutside bgsCheckHMsgMem s s3 := fun a ha => (hmem3 a ha).trans (hs2_mem a)
  have hregs3' : ∀ r, r ∉ memoHMsgClob → r ≠ .x1 → s3.getReg r = s.getReg r := by
    intro r hr hr1
    rw [hregs3 r (fun h => hr (by
      simp [bgsCheckHMsgClob, memoHMsgClob] at h ⊢
      rcases h with h | h | h | h | h | h | h | h | h <;> simp [h]))]
    simp only [s2, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr1),
      hregs1 r (fun h => hr (by simp at h; simp [h, memoHMsgClob]))]
  -- generic finish from `mh_ret` (word 31)
  have finish : ∀ (u : MachineState) (k c : Nat), u.pc = MH0 + BitVec.ofNat 64 (4 * 31) →
      Steps signImage s k c u → k ≤ 77 → c ≤ 86 →
      u.getReg .x17 = s.getReg .x1 →
      (∀ r, r ∉ memoHMsgClob → r ≠ .x1 → u.getReg r = s.getReg r) →
      (∀ a, u.getMem a = s3.getMem a) →
      u.getReg .x10 = (if memoAccept l3Cache m ans then 1#64 else 0#64) →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 79 ∧ c ≤ 88 ∧ Steps signImage s k c t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = (if memoAccept l3Cache m ans then 1#64 else 0#64) ∧
        (hmsgGateOk ans → t.getMem ADDR_POS = BitVec.ofNat 64 (mkGoodDigestOfAns ans).pos.toNat) ∧
        RegsPreserved memoHMsgClob s t ∧ MemEqOutside bgsCheckHMsgMem s t := by
    intro u k c hpcu hstu hk hc hx17 hrg hmu hx10
    obtain ⟨t, hstt, hpct, hx1t, hrgt, hmt⟩ := memo_ret u hpcu
    refine ⟨k + 2, c + 2, t, by omega, by omega, hstu.trans hstt, by rw [hpct, hx17], ?_, ?_, ?_, ?_⟩
    · rw [hrgt .x10 (by decide), hx10]
    · intro hg; rw [hmt, hmu]; exact (hok3 hg).2.2
    · intro r hr
      by_cases hr1 : r = .x1
      · subst hr1; rw [hx1t, hx17]
      · rw [hrgt r (by simp [hr1]), hrg r hr hr1]
    · intro a ha; rw [hmt, hmu, hmem3_out a ha]
  -- generic skip from `mh_skip` (word 30)
  have finishSkip : ∀ (u : MachineState) (k c : Nat), u.pc = MH0 + BitVec.ofNat 64 (4 * 30) →
      Steps signImage s k c u → k ≤ 76 → c ≤ 85 →
      u.getReg .x17 = s.getReg .x1 →
      (∀ r, r ∉ memoHMsgClob → r ≠ .x1 → u.getReg r = s.getReg r) →
      (∀ a, u.getMem a = s3.getMem a) →
      ¬ memoAccept l3Cache m ans →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 79 ∧ c ≤ 88 ∧ Steps signImage s k c t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = (if memoAccept l3Cache m ans then 1#64 else 0#64) ∧
        (hmsgGateOk ans → t.getMem ADDR_POS = BitVec.ofNat 64 (mkGoodDigestOfAns ans).pos.toNat) ∧
        RegsPreserved memoHMsgClob s t ∧ MemEqOutside bgsCheckHMsgMem s t := by
    intro u k c hpcu hstu hk hc hx17 hrg hmu hnot
    have hstSk := symRun_reloc mSymSkip mIndepSkip (memoSub 30 1 (by decide)) u hpcu trivial
    set u1 := mSymSkip.res.st.toState u (mSymSkip.res.pc.eval u + (MH0 + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
    have hpcu1 : u1.pc = MH0 + BitVec.ofNat 64 (4 * 31) := by
      simp only [u1, SymState.toState_pc, mSymSkip.res, E.eval]; decide
    have hregsSk : RegsPreserved [.x10] u u1 := SymState.regsPreserved mPresSkip u _
    refine finish u1 (k + 1) (c + 1) hpcu1
      (Steps.of_eq (hstu.trans hstSk) (by simp [mSymSkip.res]) (by simp [mSymSkip.res]))
      (by omega) (by omega) ((hregsSk .x17 (by simp)).trans hx17)
      (fun r hr hr1 => (hregsSk r (fun h => hr (by simp at h; simp [h, memoHMsgClob]))).trans (hrg r hr hr1))
      (fun a => (SymState.memEq_of_nil mMemNilSkip u _ a).trans (hmu a)) ?_
    simp [u1, mSymSkip.res, RegFile.get, E.eval, hnot]
  -- 3. `beqz a0, mh_ret`
  have hst4 := symRun_reloc mSymB mIndepB (memoSub 2 1 (by decide)) s3 hpc3' trivial
  set s4 := mSymB.res.st.toState s3 (mSymB.res.pc.eval s3 + (MH0 + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
  have hregs4 : RegsPreserved [] s3 s4 := SymState.regsPreserved mPresB s3 _
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil mMemNilB s3 _
  have hrg4 : ∀ r, r ∉ memoHMsgClob → r ≠ .x1 → s4.getReg r = s.getReg r := fun r hr hr1 =>
    (hregs4 r (by simp)).trans (hregs3' r hr hr1)
  have hs4_x17 : s4.getReg .x17 = s.getReg .x1 := (hregs4 .x17 (by simp)).trans hs3_x17
  have hs4_x10 : s4.getReg .x10 = s3.getReg .x10 := hregs4 .x10 (by simp)
  by_cases hg : hmsgGateOk ans
  swap
  · have hpc4 : s4.pc = MH0 + BitVec.ofNat 64 (4 * 31) := by
      simp only [s4, SymState.toState_pc, mSymB.res, E.eval, CmpOp.eval, hx10_3, hg, ↓reduceIte]; decide
    refine finish s4 (k3 + 3) (c3 + 3) hpc4
      (Steps.of_eq ((hst0.trans hjal).trans (hst3.trans hst4))
        (by simp [mSymA.res, mSymB.res]; omega) (by simp [mSymA.res, mSymB.res]; omega))
      (by omega) (by omega) hs4_x17 hrg4 hmem4 ?_
    rw [hs4_x10, hx10_3]; simp [memoAccept, hg]
  · obtain ⟨hx11_3, hx12_3, hpos_3⟩ := hok3 hg
    have hpc4 : s4.pc = MH0 + BitVec.ofNat 64 (4 * 3) := by
      simp only [s4, SymState.toState_pc, mSymB.res, E.eval, CmpOp.eval, hx10_3, hg, ↓reduceIte]; decide
    set carry := (hMsgX49 ans / T_GATE) / htN 3
    set leaf3 := (hMsgX49 ans / T_GATE) % htN 3
    have hlf_lt : leaf3 < 416 := Nat.mod_lt _ (by decide)
    have hcarry_lt : carry < HMSG_CARRY_T := by
      have hq : hMsgX49 ans / T_GATE < htN 3 * HMSG_CARRY_T :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < T_GATE)).mpr (by simpa [HMSG_X49_LIM] using hg.1)
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < htN 3)).mpr (by rw [Nat.mul_comm]; exact hq)
    have hs4_x10_1 : s4.getReg .x10 = 1#64 := by rw [hs4_x10, hx10_3]; simp [hg]
    have hs4_x11 : s4.getReg .x11 = BitVec.ofNat 64 carry := (hregs4 .x11 (by simp)).trans hx11_3
    have hs4_x12 : s4.getReg .x12 = BitVec.ofNat 64 leaf3 := (hregs4 .x12 (by simp)).trans hx12_3
    have htc4 : TargetCarryAt s4 l3Cache :=
      (htc.of_memEqOutside hmem3_out (by intro r hr; simp [bgsCheckHMsgMem] at hr; subst hr; decide)).of_memEqOutside
        (ranges := []) (fun a _ => hmem4 a) (by simp)
    -- 4. Target carry check `[3..9]`
    have hstTc0 := symRun_reloc mSymTc0 mIndepTc0 (memoSub 3 4 (by decide)) s4 hpc4 trivial
    set s4a := mSymTc0.res.st.toState s4 (mSymTc0.res.pc.eval s4 + (MH0 + BitVec.ofNat 64 (4 * 3) - 0x1000#64))
    have hregs4a : RegsPreserved [.x5, .x6] s4 s4a := SymState.regsPreserved mPresTc0 s4 _
    have hmem4a : ∀ a, s4a.getMem a = s3.getMem a := fun a => (SymState.memEq_of_nil mMemNilTc0 s4 _ a).trans (hmem4 a)
    have hult256 : BitVec.ult (BitVec.ofNat 64 leaf3) 256#64 = decide (leaf3 < 256) := by
      have h1 : (BitVec.ofNat 64 leaf3 : Word).toNat = leaf3 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [BitVec.ult, h1]; rfl
    have htcSel : ∃ (kTc : Nat) (s4b : MachineState), kTc ≤ 5 ∧ Steps signImage s4 kTc kTc s4b ∧
        s4b.pc = MH0 + BitVec.ofNat 64 (4 * 8) ∧
        s4b.getReg .x5 = (if leaf3 < 256 then ADDR_TC0 else ADDR_TC1) ∧
        RegsPreserved [.x5, .x6] s4 s4b ∧ (∀ a, s4b.getMem a = s3.getMem a) := by
      by_cases hlt : leaf3 < 256
      · have hpc4a : s4a.pc = MH0 + BitVec.ofNat 64 (4 * 8) := by
          simp only [s4a, SymState.toState_pc, mSymTc0.res, E.eval, CmpOp.eval, hs4_x12, hult256,
            hlt, decide_true, ↓reduceIte]
          decide
        refine ⟨4, s4a, by omega, Steps.of_eq hstTc0 (by simp [mSymTc0.res]) (by simp [mSymTc0.res]),
          hpc4a, ?_, hregs4a, hmem4a⟩
        rw [if_pos hlt]; simp only [s4a, SymState.toState_getReg, mSymTc0.res, RegFile.get, E.eval, ADDR_TC0]
      · have hpc4a : s4a.pc = MH0 + BitVec.ofNat 64 (4 * 7) := by
          simp only [s4a, SymState.toState_pc, mSymTc0.res, E.eval, CmpOp.eval, hs4_x12, hult256,
            hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
          decide
        have hstTc1 := symRun_reloc mSymTc1 mIndepTc1 (memoSub 7 1 (by decide)) s4a hpc4a trivial
        set s4b := mSymTc1.res.st.toState s4a (mSymTc1.res.pc.eval s4a + (MH0 + BitVec.ofNat 64 (4 * 7) - 0x1000#64))
        have hregs4b : RegsPreserved [.x5] s4a s4b := SymState.regsPreserved mPresTc1 s4a _
        refine ⟨5, s4b, le_rfl,
          Steps.of_eq (hstTc0.trans hstTc1) (by simp [mSymTc0.res, mSymTc1.res]) (by simp [mSymTc0.res, mSymTc1.res]),
          by simp only [s4b, SymState.toState_pc, mSymTc1.res, E.eval]; decide,
          ?_, hregs4a.trans hregs4b (fun _ h => h) (by decide),
          fun a => (SymState.memEq_of_nil mMemNilTc1 s4a _ a).trans (hmem4a a)⟩
        rw [if_neg hlt]
        have hs4a_x5 : s4a.getReg .x5 = ADDR_TC0 := by
          simp only [s4a, SymState.toState_getReg, mSymTc0.res, RegFile.get, E.eval, ADDR_TC0]
        simp only [s4b, SymState.toState_getReg, mSymTc1.res, RegFile.get, E.eval, BinOp.eval, hs4a_x5]; decide
    obtain ⟨kTc, s4b, hkTc, hstTc, hpc4b, hs4b_x5, hregs4b, hmem4b⟩ := htcSel
    have htcVal : s4b.getMem (s4b.getReg .x5) = BitVec.ofNat 64 (l3CarryFn l3Cache leaf3) := by
      rw [hs4b_x5, l3CarryFn_eq_branch]
      by_cases hlt : leaf3 < 256
      · rw [if_pos hlt, if_pos hlt, hmem4b, ← hmem4]; exact htc4.1
      · rw [if_neg hlt, if_neg hlt, hmem4b, ← hmem4]; exact htc4.2
    have hoblTc : mSymTcCmp.res.obligs s4b := by
      simp only [Result.obligs, mSymTcCmp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs4b_x5]
      by_cases hlt : leaf3 < 256 <;> simp [hlt] <;> decide
    have hstTcCmp := symRun_reloc mSymTcCmp mIndepTcCmp (memoSub 8 2 (by decide)) s4b hpc4b hoblTc
    set s4c := mSymTcCmp.res.st.toState s4b (mSymTcCmp.res.pc.eval s4b + (MH0 + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
    have hregs4c : RegsPreserved [.x5] s4b s4c := SymState.regsPreserved mPresTcCmp s4b _
    have hregs4_4c : RegsPreserved [.x5, .x6] s4 s4c := hregs4b.trans hregs4c (fun _ h => h) (by decide)
    have hmem4c : ∀ a, s4c.getMem a = s3.getMem a := fun a => (SymState.memEq_of_nil mMemNilTcCmp s4b _ a).trans (hmem4b a)
    have hrg4c : ∀ r, r ∉ memoHMsgClob → r ≠ .x1 → s4c.getReg r = s.getReg r := fun r hr hr1 =>
      (hregs4_4c r (fun h => hr (by simp at h; rcases h with h | h <;> simp [h, memoHMsgClob]))).trans (hrg4 r hr hr1)
    have hs4c_x17 : s4c.getReg .x17 = s.getReg .x1 := (hregs4_4c .x17 (by decide)).trans hs4_x17
    have hs4c_x10 : s4c.getReg .x10 = 1#64 := (hregs4_4c .x10 (by decide)).trans hs4_x10_1
    have hs4c_x12 : s4c.getReg .x12 = BitVec.ofNat 64 leaf3 := (hregs4_4c .x12 (by decide)).trans hs4_x12
    have hst_to_4c : Steps signImage s (k3 + 3 + kTc + 2) (c3 + 3 + kTc + 2) s4c :=
      Steps.of_eq (((hst0.trans hjal).trans (hst3.trans hst4)).trans (hstTc.trans hstTcCmp))
        (by simp [mSymA.res, mSymB.res, mSymTcCmp.res]; omega)
        (by simp [mSymA.res, mSymB.res, mSymTcCmp.res]; omega)
    have hcarry_eq_iff : (BitVec.ofNat 64 carry != BitVec.ofNat 64 (l3CarryFn l3Cache leaf3)) =
        decide (carry ≠ l3CarryFn l3Cache leaf3) := by
      have hc1 : (BitVec.ofNat 64 carry : Word).toNat = carry := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hcarry_lt (by decide))]
      have hc2 : (BitVec.ofNat 64 (l3CarryFn l3Cache leaf3) : Word).toNat = l3CarryFn l3Cache leaf3 := by
        have hlt : l3CarryFn l3Cache leaf3 < HMSG_CARRY_T := l3TopCarryFn_lt _ _ _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hlt (by decide))]
      by_cases hceq : carry = l3CarryFn l3Cache leaf3
      · simp [hceq]
      · simp only [hceq, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]
        intro heq; exact hceq (by have := congrArg BitVec.toNat heq; rw [hc1, hc2] at this; exact this)
    by_cases hcm : carry = l3CarryFn l3Cache leaf3
    swap
    · have hpc4c : s4c.pc = MH0 + BitVec.ofNat 64 (4 * 30) := by
        simp only [s4c, SymState.toState_pc, mSymTcCmp.res, E.eval, CmpOp.eval, Addr.eval, BinOp.eval,
          BitVec.add_zero, hregs4b .x11 (by decide), hs4_x11, htcVal, hcarry_eq_iff, hcm, ne_eq,
          not_false_eq_true, decide_true, ↓reduceIte]
        decide
      exact finishSkip s4c (k3 + 3 + kTc + 2) (c3 + 3 + kTc + 2) hpc4c hst_to_4c (by omega) (by omega)
        hs4c_x17 hrg4c hmem4c (fun h => hcm h.2.1)
    · have hpc4c : s4c.pc = MH0 + BitVec.ofNat 64 (4 * 10) := by
        have hne_f : (BitVec.ofNat 64 carry != BitVec.ofNat 64 (l3CarryFn l3Cache leaf3)) = false := by
          rw [hcarry_eq_iff]; simp [hcm]
        simp only [s4c, SymState.toState_pc, mSymTcCmp.res, E.eval, CmpOp.eval, Addr.eval, BinOp.eval,
          BitVec.add_zero, hregs4b .x11 (by decide), hs4_x11, htcVal, hne_f, Bool.false_eq_true, ↓reduceIte]
        decide
      -- 5. layer-3 test `BAD_L3[leaf3]` (`[10..17]`)
      have hlf_w : (BitVec.ofNat 64 leaf3 : Word).toNat = leaf3 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hi3 : leaf3 < BAD_L3_BITS := by unfold BAD_L3_BITS; omega
      have haddr3 : ((BitVec.ofNat 64 leaf3 >>> (6 : Nat)) <<< (3 : Nat)) + 118784#64 =
          memoW BAD_L3_BASE (leaf3 / 64) := by
        have h := memo_addr (BitVec.ofNat 64 leaf3) BAD_L3_BASE (by decide)
        rw [hlf_w] at h; exact h
      have ⟨ha3n, ha3e⟩ := memoW_l3_toNat hi3
      have hobl3 : mSymL3.res.obligs s4c := by
        simp only [Result.obligs, mSymL3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs4c_x12,
          show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl, haddr3]
        exact accessValid_of_nat _ 8 (by rw [ha3n]; unfold MEMORY_BYTES; omega) (by rw [ha3n]; omega)
      have hst5 := symRun_reloc mSymL3 mIndepL3 (memoSub 10 8 (by decide)) s4c hpc4c hobl3
      set s5 := mSymL3.res.st.toState s4c (mSymL3.res.pc.eval s4c + (MH0 + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
      have hregs5 : RegsPreserved [.x5, .x11] s4c s5 := SymState.regsPreserved mPresL3 s4c _
      have hmem5 : ∀ a, s5.getMem a = s3.getMem a := fun a => (SymState.memEq_of_nil mMemNilL3 s4c _ a).trans (hmem4c a)
      have hmemo4c : MemoAt s4c m :=
        (hmemo.of_memEqOutside hmem3_out (by intro r hr; simp [bgsCheckHMsgMem] at hr; subst hr; decide)).of_getMem_eq
          fun a _ _ => hmem4c a
      have hbit3 : memoBit s4c BAD_L3_BASE leaf3 = decide (memoIdx 3 (mkGoodDigestOfAns ans).pos.toNat ∈ m.b3) := by
        rw [hmemo4c.l3 leaf3 hi3, memoIdx3_mkGoodDigest]
      have hval3 : (s4c.getMem (memoW BAD_L3_BASE (leaf3 / 64)) >>> (leaf3 % 64)) &&& 1#64 =
          if decide (memoIdx 3 (mkGoodDigestOfAns ans).pos.toNat ∈ m.b3) then 1#64 else 0#64 := by
        rw [bit_extract _ _ (Nat.mod_lt _ (by decide)), ← hbit3]; rfl
      have hrg5 : ∀ r, r ∉ memoHMsgClob → r ≠ .x1 → s5.getReg r = s.getReg r := fun r hr hr1 =>
        (hregs5 r (fun h => hr (by simp at h; rcases h with h | h <;> simp [h, memoHMsgClob]))).trans (hrg4c r hr hr1)
      have hs5_x17 : s5.getReg .x17 = s.getReg .x1 := (hregs5 .x17 (by decide)).trans hs4c_x17
      have hs5_x10 : s5.getReg .x10 = 1#64 := (hregs5 .x10 (by decide)).trans hs4c_x10
      have hst_to_5 : Steps signImage s (k3 + 3 + kTc + 2 + 8) (c3 + 3 + kTc + 2 + 8) s5 :=
        Steps.of_eq (hst_to_4c.trans hst5) (by simp [mSymL3.res]) (by simp [mSymL3.res])
      by_cases hb3 : memoIdx 3 (mkGoodDigestOfAns ans).pos.toNat ∈ m.b3
      · have hpc5 : s5.pc = MH0 + BitVec.ofNat 64 (4 * 30) := by
          simp only [s5, SymState.toState_pc, mSymL3.res, E.eval, BinOp.eval, CmpOp.eval, hs4c_x12,
            show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
            haddr3, hlf_w, hval3, hb3, decide_true, ↓reduceIte]
          decide
        exact finishSkip s5 (k3 + 3 + kTc + 2 + 8) (c3 + 3 + kTc + 2 + 8) hpc5 hst_to_5 (by omega) (by omega)
          hs5_x17 hrg5 hmem5 (fun h => by have := h.2.2; simp [memoSkip, hb3] at this)
      · have hpc5 : s5.pc = MH0 + BitVec.ofNat 64 (4 * 18) := by
          simp only [s5, SymState.toState_pc, mSymL3.res, E.eval, BinOp.eval, CmpOp.eval, hs4c_x12,
            show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
            haddr3, hlf_w, hval3, hb3, decide_false, ↓reduceIte]
          decide
        -- 6. layer-2 test `BAD_L2[pos >> 18]` (`[18..29]`)
        set posNat := (mkGoodDigestOfAns ans).pos.toNat
        have hposlt : posNat < POS_LIMIT := (mkGoodDigestOfAns ans).inRange
        have hpos5 : s5.getMem 0x1388#64 = BitVec.ofNat 64 posNat := (hmem5 _).trans hpos_3
        have hpos_shr18 : (BitVec.ofNat 64 posNat >>> (18 : Nat)).toNat = posNat / 2 ^ 18 := by
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (lt_of_lt_of_le hposlt (by unfold POS_LIMIT HT_INST; omega)),
            Nat.shiftRight_eq_div_pow]
        have hi2 : (BitVec.ofNat 64 posNat >>> (18 : Nat)).toNat < BAD_L2_BITS := by
          rw [hpos_shr18]; unfold BAD_L2_BITS; unfold POS_LIMIT HT_INST at hposlt; omega
        have haddr2 : ((BitVec.ofNat 64 posNat >>> (18 : Nat)) >>> (6 : Nat) <<< (3 : Nat)) + 65536#64 =
            memoW BAD_L2_BASE ((BitVec.ofNat 64 posNat >>> (18 : Nat)).toNat / 64) :=
          memo_addr _ BAD_L2_BASE (by decide)
        have ⟨ha2n, ha2e⟩ := memoW_l2_toNat hi2
        have hobl2 : mSymL2.res.obligs s5 := by
          simp only [Result.obligs, mSymL2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            BitVec.add_zero, show (5000#64 : Word) = 0x1388#64 by decide, hpos5,
            show (18#64 : Word).toNat % 64 = 18 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
            show (3#64 : Word).toNat % 64 = 3 from rfl, haddr2]
          exact accessValid_of_nat _ 8 (by rw [ha2n]; unfold MEMORY_BYTES; omega) (by rw [ha2n]; omega)
        have hst6 := symRun_reloc mSymL2 mIndepL2 (memoSub 18 12 (by decide)) s5 hpc5 hobl2
        set s6 := mSymL2.res.st.toState s5 (mSymL2.res.pc.eval s5 + (MH0 + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
        have hregs6 : RegsPreserved [.x5, .x6, .x7, .x11] s5 s6 := SymState.regsPreserved mPresL2 s5 _
        have hmem6 : ∀ a, s6.getMem a = s3.getMem a := fun a => (SymState.memEq_of_nil mMemNilL2 s5 _ a).trans (hmem5 a)
        have hmemo5 : MemoAt s5 m := hmemo4c.of_getMem_eq fun a _ _ => (hmem5 a).trans (hmem4c a).symm
        have hbit2 : memoBit s5 BAD_L2_BASE ((BitVec.ofNat 64 posNat >>> (18 : Nat)).toNat) =
            decide (memoIdx 2 posNat ∈ m.b2) := by
          rw [hmemo5.l2 _ hi2, hpos_shr18]; rfl
        have hval2 : (s5.getMem (memoW BAD_L2_BASE ((BitVec.ofNat 64 posNat >>> (18 : Nat)).toNat / 64)) >>>
            ((BitVec.ofNat 64 posNat >>> (18 : Nat)).toNat % 64)) &&& 1#64 =
            if decide (memoIdx 2 posNat ∈ m.b2) then 1#64 else 0#64 := by
          rw [bit_extract _ _ (Nat.mod_lt _ (by decide)), ← hbit2]; rfl
        have hrg6 : ∀ r, r ∉ memoHMsgClob → r ≠ .x1 → s6.getReg r = s.getReg r := fun r hr hr1 =>
          (hregs6 r (fun h => hr (by simp at h; rcases h with h | h | h | h <;> simp [h, memoHMsgClob]))).trans
            (hrg5 r hr hr1)
        have hs6_x17 : s6.getReg .x17 = s.getReg .x1 := (hregs6 .x17 (by decide)).trans hs5_x17
        have hs6_x10 : s6.getReg .x10 = 1#64 := (hregs6 .x10 (by decide)).trans hs5_x10
        have hst_to_6 : Steps signImage s (k3 + 3 + kTc + 2 + 8 + 12) (c3 + 3 + kTc + 2 + 8 + 12) s6 :=
          Steps.of_eq (hst_to_5.trans hst6) (by simp [mSymL2.res]) (by simp [mSymL2.res])
        by_cases hb2 : memoIdx 2 posNat ∈ m.b2
        · have hpc6 : s6.pc = MH0 + BitVec.ofNat 64 (4 * 30) := by
            simp only [s6, SymState.toState_pc, mSymL2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
              BitVec.add_zero, show (5000#64 : Word) = 0x1388#64 by decide, hpos5,
              show (18#64 : Word).toNat % 64 = 18 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
              show (3#64 : Word).toNat % 64 = 3 from rfl, haddr2, hval2, hb2, decide_true, ↓reduceIte]
            decide
          exact finishSkip s6 (k3 + 3 + kTc + 2 + 8 + 12) (c3 + 3 + kTc + 2 + 8 + 12) hpc6 hst_to_6
            (by omega) (by omega) hs6_x17 hrg6 hmem6
            (fun h => by have := h.2.2; simp only [memoSkip, show (mkGoodDigestOfAns ans).pos.toNat = posNat from rfl, hb2, decide_true, Bool.or_true] at this; cases this)
        · have hpc6 : s6.pc = MH0 + BitVec.ofNat 64 (4 * 31) := by
            simp only [s6, SymState.toState_pc, mSymL2.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval,
              BitVec.add_zero, show (5000#64 : Word) = 0x1388#64 by decide, hpos5,
              show (18#64 : Word).toNat % 64 = 18 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
              show (3#64 : Word).toNat % 64 = 3 from rfl, haddr2, hval2, hb2, decide_false, ↓reduceIte]
            decide
          refine finish s6 (k3 + 3 + kTc + 2 + 8 + 12) (c3 + 3 + kTc + 2 + 8 + 12) hpc6 hst_to_6
            (by omega) (by omega) hs6_x17 hrg6 hmem6 ?_
          have hacc : memoAccept l3Cache m ans := ⟨hg, hcm, by
            simp only [memoSkip, show (mkGoodDigestOfAns ans).pos.toNat = posNat from rfl, hb3, hb2, decide_false, Bool.or_self]⟩
          simp [hs6_x10, hacc]

/-! ### 5. `memo_reject` -/

def memoRejectClob : List Reg := [.x5, .x6, .x7, .x28]

/-- Set bit `i` of the bitmap at `b` in `s` (`mBlkSet` + `mBlkJ`). -/
private theorem memo_setBit (s : MachineState) (b i : Nat) (hb : b < 2 ^ 32) (hb8 : b % 8 = 0)
    (hi : b + 8 * (i / 64) + 8 ≤ MEMORY_BYTES)
    (hpc : s.pc = MH0 + BitVec.ofNat 64 (4 * 38))
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 b) (hx4 : s.getReg .x4 = BitVec.ofNat 64 i) (hi64 : i < 2 ^ 64) :
    ∃ t : MachineState, Steps signImage s 9 9 t ∧ t.pc = AutoLayout.SG_PC_rej_cap ∧
      RegsPreserved [.x6, .x7, .x28] s t ∧
      (∀ a, t.getMem a = if a = memoW b (i / 64) then s.getMem a ||| (1#64 <<< (i % 64)) else s.getMem a) := by
  have hiw : (BitVec.ofNat 64 i : Word).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hi64
  have haddr : BitVec.ofNat 64 b + ((BitVec.ofNat 64 i >>> (6 : Nat)) <<< (3 : Nat)) = memoW b (i / 64) := by
    have := memo_addr_comm (BitVec.ofNat 64 i) b hb; rwa [hiw] at this
  have hwa : (memoW b (i / 64)).toNat = b + 8 * (i / 64) :=
    memoW_toNat (lt_of_le_of_lt (by omega : b + 8 * (i / 64) ≤ MEMORY_BYTES) (by unfold MEMORY_BYTES; decide))
  have hobl : mSymSet.res.obligs s := by
    simp only [Result.obligs, mSymSet.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx6, hx4,
      BitVec.add_zero, show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl, haddr,
      and_self]
    exact accessValid_of_nat _ 8 (by rw [hwa]; omega) (by rw [hwa]; omega)
  have hst0 := symRun_reloc mSymSet mIndepSet (memoSub 38 8 (by decide)) s hpc hobl
  set s1 := mSymSet.res.st.toState s (mSymSet.res.pc.eval s + (MH0 + BitVec.ofNat 64 (4 * 38) - 0x1000#64))
  have hpc1 : s1.pc = MH0 + BitVec.ofNat 64 (4 * 46) := by
    simp only [s1, SymState.toState_pc, mSymSet.res, E.eval]; decide
  have hst1 := symRun_reloc mSymJ mIndepJ (memoSub 46 1 (by decide)) s1 hpc1 trivial
  set t := mSymJ.res.st.toState s1 (mSymJ.res.pc.eval s1 + (MH0 + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
  refine ⟨t, Steps.of_eq (hst0.trans hst1) (by simp [mSymSet.res, mSymJ.res]) (by simp [mSymSet.res, mSymJ.res]),
    ?_, ?_, ?_⟩
  · simp only [t, SymState.toState_pc, mSymJ.res, E.eval]; decide
  · exact (SymState.regsPreserved mPresSet s _).trans (SymState.regsPreserved mPresJ s1 _) (fun _ h => h) (by simp)
  · intro a
    rw [SymState.memEq_of_nil mMemNilJ s1 _ a]
    simp only [s1, SymState.toState_getMem, mSymSet.res, memEval, Addr.eval, E.eval, BinOp.eval, hx6, hx4,
      show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl, haddr, hiw]
    by_cases ha : a = memoW b (i / 64)
    · subst ha; simp
    · simp [ha]

/-- Effect of setting bit `i` in `BAD_L2` or `BAD_L3` on `MemoAt`. -/
private theorem memoAt_setBit {s t : MachineState} {m : MemoPR} (hm : MemoAt s m) (l pos : Nat)
    (hl : l = 2 ∨ l = 3) (hp : pos < POS_LIMIT)
    (hmem : ∀ a, t.getMem a =
      if a = memoW (if l = 2 then BAD_L2_BASE else BAD_L3_BASE) (memoIdx l pos / 64) then
        s.getMem a ||| (1#64 <<< (memoIdx l pos % 64)) else s.getMem a) :
    MemoAt t (memoAdd m l pos) := by
  rcases hl with rfl | rfl
  · simp only [↓reduceIte] at hmem
    have hi := (memoIdx_lt hp).1 rfl
    have ⟨ha, _⟩ := memoW_l2_toNat hi
    constructor
    · intro j hj
      have ⟨haj, _⟩ := memoW_l2_toNat hj
      unfold memoBit; rw [hmem]
      by_cases hq : j / 64 = memoIdx 2 pos / 64
      · have heq : memoW BAD_L2_BASE (j / 64) = memoW BAD_L2_BASE (memoIdx 2 pos / 64) := by rw [hq]
        rw [if_pos heq, bit_set _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
        have hbase : (s.getMem (memoW BAD_L2_BASE (j / 64))).getLsbD (j % 64) = decide (j ∈ m.b2) := hm.l2 j hj
        rw [hbase]; simp only [memoAdd, ↓reduceIte, Finset.mem_insert]
        by_cases hjr : j % 64 = memoIdx 2 pos % 64
        · have : j = memoIdx 2 pos := by omega
          simp [this, hjr]
        · have : j ≠ memoIdx 2 pos := by omega
          simp [this, hjr]
      · have hne : memoW BAD_L2_BASE (j / 64) ≠ memoW BAD_L2_BASE (memoIdx 2 pos / 64) := by
          intro h; have := congrArg BitVec.toNat h; rw [haj, ha] at this; omega
        rw [if_neg hne]
        have : j ≠ memoIdx 2 pos := by omega
        simpa [memoBit, memoAdd, this] using hm.l2 j hj
    · intro j hj
      have ⟨haj, _⟩ := memoW_l3_toNat hj
      unfold memoBit; rw [hmem, if_neg]
      · simpa [memoBit, memoAdd] using hm.l3 j hj
      · intro h; have := congrArg BitVec.toNat h; rw [haj, ha] at this; omega
  · simp only [show (3 : Nat) ≠ 2 by decide, ↓reduceIte] at hmem
    have hi : memoIdx 3 pos < BAD_L3_BITS := by have := (memoIdx_lt hp).2 rfl; unfold BAD_L3_BITS; omega
    have ⟨ha, _⟩ := memoW_l3_toNat hi
    constructor
    · intro j hj
      have ⟨haj, _⟩ := memoW_l2_toNat hj
      unfold memoBit; rw [hmem, if_neg]
      · simpa [memoBit, memoAdd] using hm.l2 j hj
      · intro h; have := congrArg BitVec.toNat h; rw [haj, ha] at this; omega
    · intro j hj
      have ⟨haj, _⟩ := memoW_l3_toNat hj
      unfold memoBit; rw [hmem]
      by_cases hq : j / 64 = memoIdx 3 pos / 64
      · have heq : memoW BAD_L3_BASE (j / 64) = memoW BAD_L3_BASE (memoIdx 3 pos / 64) := by rw [hq]
        rw [if_pos heq, bit_set _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
        have hbase : (s.getMem (memoW BAD_L3_BASE (j / 64))).getLsbD (j % 64) = decide (j ∈ m.b3) := hm.l3 j hj
        rw [hbase]; simp only [memoAdd, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, Finset.mem_insert]
        by_cases hjr : j % 64 = memoIdx 3 pos % 64
        · have : j = memoIdx 3 pos := by omega
          simp [this, hjr]
        · have : j ≠ memoIdx 3 pos := by omega
          simp [this, hjr]
      · have hne : memoW BAD_L3_BASE (j / 64) ≠ memoW BAD_L3_BASE (memoIdx 3 pos / 64) := by
          intro h; have := congrArg BitVec.toNat h; rw [haj, ha] at this; omega
        rw [if_neg hne]
        have : j ≠ memoIdx 3 pos := by omega
        simpa [memoBit, memoAdd, this] using hm.l3 j hj

/-- `memo_reject` at layer `l < 4` (`gp = l`, `tp = memoIdx l pos`): updates `MemoAt s m` to `memoAdd m l pos`,
    touches only `[0x10000, 0x1D038)`, and jumps to `rej_cap` in at most `14` steps. -/
theorem memoReject_spec (l pos : Nat) (m : MemoPR) (s : MachineState) (hl : l < 4) (hp : pos < POS_LIMIT)
    (hpc : s.pc = AutoLayout.SG_PC_memo_reject)
    (hx3 : s.getReg .x3 = BitVec.ofNat 64 l) (hx4 : s.getReg .x4 = BitVec.ofNat 64 (memoIdx l pos))
    (hmemo : MemoAt s m) :
    ∃ (k : Nat) (t : MachineState), k ≤ 14 ∧ Steps signImage s k k t ∧
      t.pc = AutoLayout.SG_PC_rej_cap ∧
      MemoAt t (memoAdd m l pos) ∧
      RegsPreserved memoRejectClob s t ∧
      MemEqOutside [memoRange] s t := by
  have hpc0 : s.pc = MH0 + BitVec.ofNat 64 (4 * 33) := by rw [hpc]; decide
  have hst1 := symRun_reloc mSymR0 mIndepR0 (memoSub 33 2 (by decide)) s hpc0 trivial
  set s1 := mSymR0.res.st.toState s (mSymR0.res.pc.eval s + (MH0 + BitVec.ofNat 64 (4 * 33) - 0x1000#64))
  have hregs1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved mPresR0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil mMemNilR0 s _
  have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 l := (hregs1 .x3 (by decide)).trans hx3
  have hs1_x4 : s1.getReg .x4 = BitVec.ofNat 64 (memoIdx l pos) := (hregs1 .x4 (by decide)).trans hx4
  have hlt : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hlt with rfl | rfl | rfl | rfl
  · -- `l = 0`: `blt` taken → `mr_done` (`j rej_cap`)
    have hpc1 : s1.pc = MH0 + BitVec.ofNat 64 (4 * 46) := by
      simp only [s1, SymState.toState_pc, mSymR0.res, E.eval, CmpOp.eval, hx3]; decide
    have hst2 := symRun_reloc mSymJ mIndepJ (memoSub 46 1 (by decide)) s1 hpc1 trivial
    set t := mSymJ.res.st.toState s1 (mSymJ.res.pc.eval s1 + (MH0 + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
    refine ⟨3, t, by omega, Steps.of_eq (hst1.trans hst2) (by simp [mSymR0.res, mSymJ.res]) (by simp [mSymR0.res, mSymJ.res]),
      by simp only [t, SymState.toState_pc, mSymJ.res, E.eval]; decide, ?_, ?_, ?_⟩
    · simpa [memoAdd] using hmemo.of_getMem_eq fun a _ _ => (SymState.memEq_of_nil mMemNilJ s1 _ a).trans (hmem1 a)
    · exact (hregs1.mono (by decide)).trans (SymState.regsPreserved mPresJ s1 _) (fun _ h => h) (by simp)
    · intro a _; exact (SymState.memEq_of_nil mMemNilJ s1 _ a).trans (hmem1 a)
  · -- `l = 1`: `blt` taken → `mr_done`
    have hpc1 : s1.pc = MH0 + BitVec.ofNat 64 (4 * 46) := by
      simp only [s1, SymState.toState_pc, mSymR0.res, E.eval, CmpOp.eval, hx3]; decide
    have hst2 := symRun_reloc mSymJ mIndepJ (memoSub 46 1 (by decide)) s1 hpc1 trivial
    set t := mSymJ.res.st.toState s1 (mSymJ.res.pc.eval s1 + (MH0 + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
    refine ⟨3, t, by omega, Steps.of_eq (hst1.trans hst2) (by simp [mSymR0.res, mSymJ.res]) (by simp [mSymR0.res, mSymJ.res]),
      by simp only [t, SymState.toState_pc, mSymJ.res, E.eval]; decide, ?_, ?_, ?_⟩
    · simpa [memoAdd] using hmemo.of_getMem_eq fun a _ _ => (SymState.memEq_of_nil mMemNilJ s1 _ a).trans (hmem1 a)
    · exact (hregs1.mono (by decide)).trans (SymState.regsPreserved mPresJ s1 _) (fun _ h => h) (by simp)
    · intro a _; exact (SymState.memEq_of_nil mMemNilJ s1 _ a).trans (hmem1 a)
  · -- `l = 2`: `beq` taken → `mr_set` with `t1 = 0x10000`
    have hpc1 : s1.pc = MH0 + BitVec.ofNat 64 (4 * 35) := by
      simp only [s1, SymState.toState_pc, mSymR0.res, E.eval, CmpOp.eval, hx3]; decide
    have hs1_x5 : s1.getReg .x5 = 2#64 := by simp [s1, mSymR0.res, RegFile.get, E.eval]
    have hst2 := symRun_reloc mSymR1 mIndepR1 (memoSub 35 2 (by decide)) s1 hpc1 trivial
    set s2 := mSymR1.res.st.toState s1 (mSymR1.res.pc.eval s1 + (MH0 + BitVec.ofNat 64 (4 * 35) - 0x1000#64))
    have hpc2 : s2.pc = MH0 + BitVec.ofNat 64 (4 * 38) := by
      simp only [s2, SymState.toState_pc, mSymR1.res, E.eval, CmpOp.eval, hs1_x3, hs1_x5]; decide
    have hregs2 : RegsPreserved [.x6] s1 s2 := SymState.regsPreserved mPresR1 s1 _
    have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil mMemNilR1 s1 _
    have hi := (memoIdx_lt hp).1 rfl
    have ⟨ha, hb⟩ := memoW_l2_toNat hi
    obtain ⟨t, hst3, hpct, hrgt, hmt⟩ := memo_setBit s2 BAD_L2_BASE (memoIdx 2 pos) (by decide) (by decide)
      (by unfold BAD_L2_BASE MEMORY_BYTES; omega) hpc2 (by simp [s2, mSymR1.res, RegFile.get, E.eval]; rfl)
      ((hregs2 .x4 (by decide)).trans hs1_x4) (by unfold BAD_L2_BITS at hi; omega)
    refine ⟨13, t, by omega, Steps.of_eq ((hst1.trans hst2).trans hst3)
      (by simp [mSymR0.res, mSymR1.res]) (by simp [mSymR0.res, mSymR1.res]), hpct, ?_, ?_, ?_⟩
    · exact memoAt_setBit hmemo 2 pos (Or.inl rfl) hp (fun a => by rw [hmt, hmem2, hmem1]; rfl)
    · exact ((hregs1.mono (by decide)).trans (hregs2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hrgt.mono (by decide)) (fun _ h => h) (fun _ h => h)
    · intro a ha'
      have hout := ha' memoRange (by simp)
      rw [hmt, if_neg, hmem2, hmem1]
      intro heq; rw [heq, ha] at hout; unfold memoRange at hout; simp at hout; omega
  · -- `l = 3`: `beq` not taken → `lui t1, 0x1D` → `mr_set`
    have hpc1 : s1.pc = MH0 + BitVec.ofNat 64 (4 * 35) := by
      simp only [s1, SymState.toState_pc, mSymR0.res, E.eval, CmpOp.eval, hx3]; decide
    have hs1_x5 : s1.getReg .x5 = 2#64 := by simp [s1, mSymR0.res, RegFile.get, E.eval]
    have hst2 := symRun_reloc mSymR1 mIndepR1 (memoSub 35 2 (by decide)) s1 hpc1 trivial
    set s2 := mSymR1.res.st.toState s1 (mSymR1.res.pc.eval s1 + (MH0 + BitVec.ofNat 64 (4 * 35) - 0x1000#64))
    have hpc2 : s2.pc = MH0 + BitVec.ofNat 64 (4 * 37) := by
      simp only [s2, SymState.toState_pc, mSymR1.res, E.eval, CmpOp.eval, hs1_x3, hs1_x5]; decide
    have hregs2 : RegsPreserved [.x6] s1 s2 := SymState.regsPreserved mPresR1 s1 _
    have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil mMemNilR1 s1 _
    have hst3 := symRun_reloc mSymR2 mIndepR2 (memoSub 37 1 (by decide)) s2 hpc2 trivial
    set s3 := mSymR2.res.st.toState s2 (mSymR2.res.pc.eval s2 + (MH0 + BitVec.ofNat 64 (4 * 37) - 0x1000#64))
    have hpc3 : s3.pc = MH0 + BitVec.ofNat 64 (4 * 38) := by
      simp only [s3, SymState.toState_pc, mSymR2.res, E.eval]; decide
    have hregs3 : RegsPreserved [.x6] s2 s3 := SymState.regsPreserved mPresR2 s2 _
    have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil mMemNilR2 s2 _
    have hi : memoIdx 3 pos < BAD_L3_BITS := by have := (memoIdx_lt hp).2 rfl; unfold BAD_L3_BITS; omega
    have ⟨ha, hb⟩ := memoW_l3_toNat hi
    obtain ⟨t, hst4, hpct, hrgt, hmt⟩ := memo_setBit s3 BAD_L3_BASE (memoIdx 3 pos) (by decide) (by decide)
      (by unfold BAD_L3_BASE MEMORY_BYTES; omega) hpc3 (by simp [s3, mSymR2.res, RegFile.get, E.eval]; rfl)
      ((hregs3 .x4 (by decide)).trans ((hregs2 .x4 (by decide)).trans hs1_x4)) (by unfold BAD_L3_BITS at hi; omega)
    refine ⟨14, t, le_rfl, Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4)
      (by simp [mSymR0.res, mSymR1.res, mSymR2.res]) (by simp [mSymR0.res, mSymR1.res, mSymR2.res]), hpct, ?_, ?_, ?_⟩
    · exact memoAt_setBit hmemo 3 pos (Or.inr rfl) hp (fun a => by rw [hmt, hmem3, hmem2, hmem1]; rfl)
    · exact (((hregs1.mono (by decide)).trans (hregs2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregs3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hrgt.mono (by decide)) (fun _ h => h) (fun _ h => h)
    · intro a ha'
      have hout := ha' memoRange (by simp)
      rw [hmt, if_neg, hmem3, hmem2, hmem1]
      intro heq; rw [heq, ha] at hout; unfold memoRange at hout; simp at hout; omega

/-! ### SIGN-CAP: the rejection counter -/

/-- `REJ_CNT`: the `u64` count of non-skipped path rejections (`0x1D038`, zero at sign entry). -/
abbrev REJ_CNT : Word := 0x1D038#64

theorem RC0_eq : MH0 + BitVec.ofNat 64 (4 * 47) = AutoLayout.SG_PC_rej_cap := by decide

/-- `rej_cap` with `REJ_CNT = k ≤ REJ_CAP` (`19`): at `k = REJ_CAP` it jumps to `sign_fail`, otherwise it stores
    `k + 1` and jumps to `sign_reject`. -/
theorem rejCap_spec (k : Nat) (s : MachineState) (hpc : s.pc = AutoLayout.SG_PC_rej_cap) (hk : k ≤ REJ_CAP)
    (hcnt : s.getMem REJ_CNT = BitVec.ofNat 64 k) :
    ∃ (n : Nat) (t : MachineState), n ≤ 7 ∧ Steps signImage s n n t ∧
      (if k = REJ_CAP then t.pc = AutoLayout.SG_PC_sign_fail
        else t.pc = AutoLayout.SG_PC_sign_reject ∧ t.getMem REJ_CNT = BitVec.ofNat 64 (k + 1)) ∧
      RegsPreserved [.x6, .x7, .x28] s t ∧ MemEqOutside [(0x1D038, 0x1D040)] s t := by
  have hpc0 : s.pc = MH0 + BitVec.ofNat 64 (4 * 47) := by rw [hpc]; decide
  have hobl : rSymA.res.obligs s := by
    simp only [Result.obligs, rSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    all_goals first
      | decide
      | exact accessValid_of_nat _ 8 (by decide) (by decide)
      | simp
  have hst0 := symRun_reloc rSymA rIndepA (memoSub 47 4 (by decide)) s hpc0 hobl
  set s1 := rSymA.res.st.toState s (rSymA.res.pc.eval s + (MH0 + BitVec.ofNat 64 (4 * 47) - 0x1000#64)) with hs1
  have hregs1 : RegsPreserved [.x6, .x7, .x28] s s1 := SymState.regsPreserved rPresA s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rMemNilA s _
  have hcnt' : s.getMem 118840#64 = BitVec.ofNat 64 k := hcnt
  have hx6 : s1.getReg .x6 = 118784#64 := by simp [s1, rSymA.res, RegFile.get, E.eval]
  have hx7 : s1.getReg .x7 = BitVec.ofNat 64 k := by
    simp [s1, rSymA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hcnt']
  have hklt : k < 2 ^ 64 := by unfold REJ_CAP at hk; omega
  by_cases hkc : k = REJ_CAP
  · have hk19 : k = 19 := hkc
    have hpc1 : s1.pc = MH0 + BitVec.ofNat 64 (4 * 51) := by
      simp only [s1, SymState.toState_pc, rSymA.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hcnt', hk19]
      decide
    have hstF := symRun_reloc rSymF rIndepF (memoSub 51 1 (by decide)) s1 hpc1 trivial
    refine ⟨5, _, by omega, Steps.of_eq (hst0.trans hstF) rfl rfl, ?_, ?_, ?_⟩
    · rw [if_pos hkc]; simp only [SymState.toState_pc, rSymF.res, E.eval]; decide
    · exact hregs1.trans (SymState.regsPreserved rPresF s1 _) (fun _ h => h) (by simp)
    · intro a _; rw [SymState.memEq_of_nil rMemNilF s1 _ a, hmem1]
  · have hne : BitVec.ofNat 64 k ≠ 19#64 := by
      intro h; have h2 := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt hklt] at h2; exact hkc (by unfold REJ_CAP; simpa using h2)
    have hpc1 : s1.pc = MH0 + BitVec.ofNat 64 (4 * 52) := by
      simp only [s1, SymState.toState_pc, rSymA.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hcnt', hne,
        bne_iff_ne, ne_eq, not_false_eq_true, decide_true, decide_false, ↓reduceIte]
      first | decide | (simp [hne]; decide) | simp [hne]
    have hoblI : rSymI.res.obligs s1 := by
      simp only [Result.obligs, rSymI.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx6]
      all_goals first
        | decide
        | exact accessValid_of_nat _ 8 (by decide) (by decide)
        | simp
    have hstI := symRun_reloc rSymI rIndepI (memoSub 52 3 (by decide)) s1 hpc1 hoblI
    set s2 := rSymI.res.st.toState s1 (rSymI.res.pc.eval s1 + (MH0 + BitVec.ofNat 64 (4 * 52) - 0x1000#64)) with hs2
    have hmem2 : ∀ a, s2.getMem a = if a = 118840#64 then BitVec.ofNat 64 (k + 1) else s1.getMem a := by
      intro a
      simp only [s2, SymState.toState_getMem, rSymI.res, memEval, Addr.eval, E.eval, BinOp.eval, hx6, hx7]
      first
        | (rw [bv_ofNat_add]; rfl)
        | (simp [bv_ofNat_add])
        | rfl
    refine ⟨7, s2, le_rfl, Steps.of_eq (hst0.trans hstI) rfl rfl, ?_, ?_, ?_⟩
    · rw [if_neg hkc]
      refine ⟨?_, ?_⟩
      · simp only [s2, SymState.toState_pc, rSymI.res, E.eval]; decide
      · rw [hmem2]; simp
    · exact hregs1.trans (SymState.regsPreserved rPresI s1 _) (fun _ h => h) (by simp)
    · intro a ha
      have h0 := ha (0x1D038, 0x1D040) (by simp)
      rw [hmem2, if_neg, hmem1]
      intro heq; rw [heq] at h0; simp at h0

end ShrincsGolfCandidate.Bgs4.Machine.SignMemo
