import ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt
import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.CarryMachine.BgsTree

/-!
# EXT-11 memo stubs of the `S = 2,899 B` signer (`SignMemo.lean`)

`signCode[1447..1488)` (`0x269c..0x2740`), appended by EXT-11 after every pre-existing routine:

- `memo_hmsg` (`0x269c`, called from `_start` word 55 in place of `bgs_check_hmsg`):
  `a0 ← bgs_check_hmsg() ∧ ¬(BAD_L3[w0 >> 55] ∨ BAD_L2[w0 >> 45])`, where `w0 >> 55 = pos >> 28` and
  `w0 >> 45 = pos >> 18` (`pos = w0 >> 27`). This is `decodeHMsg ans ≠ none ∧ ¬ memoSkip m pos`.
- `memo_reject` (`0x2708`, jumped to from `_start` word 269 when layer `gp`'s counter range is exhausted, with
  `tp = memoIdx gp pos`): sets `BAD_L2[tp]` (`gp = 2`) or `BAD_L3[tp]` (`gp = 3`), then `j sign_reject`.
  This is `memoAdd m gp pos`.

`MemoAt s m` ties the zero-initialised bitmaps `BAD_L2 = 0x10000` (`416·1024` bits) and `BAD_L3 = 0x1D000`
(`448` bits, `7` words) to `Scheme.MemoPR`.
-/

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.SignMemo

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.CarryMachine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.CarryMachine.BgsTree (Steps.of_jal_ra_code)

open ShrincsGolfCandidate.Bgs4.CarryMachine.CodeAt

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ### 1. Code slice, blocks -/

/-- `signCode[1447..1496)`: `memo_hmsg` (words `0..26`), `memo_reject` (words `27..40`) and the SIGN-CAP `rej_cap`
    stub (words `41..48`). -/
def memoCode : List (BitVec 32) := [
  0x00008893#32, 0x9c4ff0ef#32, 0x04050e63#32, 0x000012b7#32, 0x24028293#32,
  0x0002b303#32, 0x03735393#32, 0x0063d293#32, 0x00329293#32, 0x0001d5b7#32, 0x00b282b3#32,
  0x0002b283#32, 0x0072d2b3#32, 0x0012f293#32, 0x02029463#32, 0x02d35393#32, 0x0063d293#32,
  0x00329293#32, 0x000105b7#32, 0x00b282b3#32, 0x0002b283#32, 0x0072d2b3#32, 0x0012f293#32,
  0x00028463#32, 0x00000513#32, 0x00088093#32, 0x00008067#32, 0x00200293#32, 0x0251c863#32,
  0x00010337#32, 0x00518463#32, 0x0001d337#32, 0x00625393#32, 0x00339393#32, 0x00730333#32,
  0x00033383#32, 0x00100e13#32, 0x004e1e33#32, 0x01c3e3b3#32, 0x00733023#32, 0x0040006f#32,
  0x0001d337#32, 0x03833383#32, 0x00e00e13#32, 0x01c39463#32, 0x85dfe06f#32, 0x00138393#32, 0x02733c23#32,
  0x85dfe06f#32]

theorem memoCode_len : memoCode.length = 49 := rfl

/-- `PC` of `memoCode[0]` (`Machine.AutoLayout.SG_PC_memo_hmsg`). -/
abbrev MH0 : Word := 0x27f0#64

theorem MH0_eq : MH0 = Machine.AutoLayout.SG_PC_memo_hmsg := rfl
theorem MR0_eq : MH0 + BitVec.ofNat 64 (4 * 27) = Machine.AutoLayout.SG_PC_memo_reject := by decide

set_option maxRecDepth 8000 in
private theorem memoCode_take_eq :
    (signImage.code.drop ((MH0.toNat - 0x1000) / 4)).take memoCode.length = memoCode := by
  change (signCode.drop 1532).take 49 = memoCode
  rfl

theorem codeAt_memo : CodeAt signImage MH0 memoCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [memoCode_len]; decide) memoCode_take_eq

theorem memoSub (i len : Nat) (h : i + len ≤ 49) :
    CodeAt signImage (MH0 + BitVec.ofNat 64 (4 * i)) ((memoCode.drop i).take len) :=
  CodeAt.sub codeAt_memo i len (by rw [memoCode_len]; exact h)

def mBlkA : List (BitVec 32) := (memoCode.drop 0).take 1
def mBlkB : List (BitVec 32) := (memoCode.drop 2).take 1
def mBlkL3 : List (BitVec 32) := (memoCode.drop 3).take 12
def mBlkL2 : List (BitVec 32) := (memoCode.drop 15).take 9
def mBlkSkip : List (BitVec 32) := (memoCode.drop 24).take 1
def mBlkRet : List (BitVec 32) := (memoCode.drop 25).take 1
def mBlkR0 : List (BitVec 32) := (memoCode.drop 27).take 2
def mBlkR1 : List (BitVec 32) := (memoCode.drop 29).take 2
def mBlkR2 : List (BitVec 32) := (memoCode.drop 31).take 1
def mBlkSet : List (BitVec 32) := (memoCode.drop 32).take 8
def mBlkJ : List (BitVec 32) := (memoCode.drop 40).take 1

shrincs_block mSymA := symRun {} mBlkA 0x1000#64 4
shrincs_block mSymB := symRun {} mBlkB 0x1000#64 4
shrincs_block mSymL3 := symRun {} mBlkL3 0x1000#64 16
shrincs_block mSymL2 := symRun {} mBlkL2 0x1000#64 14
shrincs_block mSymSkip := symRun {} mBlkSkip 0x1000#64 4
shrincs_block mSymRet := symRun {} mBlkRet 0x1000#64 4
shrincs_block mSymR0 := symRun {} mBlkR0 0x1000#64 6
shrincs_block mSymR1 := symRun {} mBlkR1 0x1000#64 6
shrincs_block mSymR2 := symRun {} mBlkR2 0x1000#64 4
shrincs_block mSymSet := symRun {} mBlkSet 0x1000#64 12
shrincs_block mSymJ := symRun {} mBlkJ 0x1000#64 4

theorem mIndepA : allPcIndep mBlkA = true := rfl
theorem mIndepB : allPcIndep mBlkB = true := rfl
theorem mIndepL3 : allPcIndep mBlkL3 = true := rfl
theorem mIndepL2 : allPcIndep mBlkL2 = true := rfl
theorem mIndepSkip : allPcIndep mBlkSkip = true := rfl
theorem mIndepRet : allPcIndep mBlkRet = true := rfl
theorem mIndepR0 : allPcIndep mBlkR0 = true := rfl
theorem mIndepR1 : allPcIndep mBlkR1 = true := rfl
theorem mIndepR2 : allPcIndep mBlkR2 = true := rfl
theorem mIndepSet : allPcIndep mBlkSet = true := rfl
theorem mIndepJ : allPcIndep mBlkJ = true := rfl

theorem mPresA : regFilePreserved [.x17] mSymA.res.st.regs = true := rfl
theorem mPresB : regFilePreserved [] mSymB.res.st.regs = true := rfl
theorem mPresL3 : regFilePreserved [.x5, .x6, .x7, .x11] mSymL3.res.st.regs = true := rfl
theorem mPresL2 : regFilePreserved [.x5, .x7, .x11] mSymL2.res.st.regs = true := rfl
theorem mPresSkip : regFilePreserved [.x10] mSymSkip.res.st.regs = true := rfl
theorem mPresRet : regFilePreserved [.x1] mSymRet.res.st.regs = true := rfl
theorem mPresR0 : regFilePreserved [.x5] mSymR0.res.st.regs = true := rfl
theorem mPresR1 : regFilePreserved [.x6] mSymR1.res.st.regs = true := rfl
theorem mPresR2 : regFilePreserved [.x6] mSymR2.res.st.regs = true := rfl
theorem mPresSet : regFilePreserved [.x6, .x7, .x28] mSymSet.res.st.regs = true := rfl
theorem mPresJ : regFilePreserved [] mSymJ.res.st.regs = true := rfl

theorem mMemNilA : mSymA.res.st.mem = [] := rfl
theorem mMemNilB : mSymB.res.st.mem = [] := rfl
theorem mMemNilL3 : mSymL3.res.st.mem = [] := rfl
theorem mMemNilL2 : mSymL2.res.st.mem = [] := rfl
theorem mMemNilSkip : mSymSkip.res.st.mem = [] := rfl
theorem mMemNilRet : mSymRet.res.st.mem = [] := rfl
theorem mMemNilR0 : mSymR0.res.st.mem = [] := rfl
theorem mMemNilR1 : mSymR1.res.st.mem = [] := rfl
theorem mMemNilR2 : mSymR2.res.st.mem = [] := rfl
theorem mMemNilJ : mSymJ.res.st.mem = [] := rfl

/-! SIGN-CAP `rej_cap` (words `41..48`): `lui t1, 0x1d; ld t2, 56(t1); li t3, 14; bne t2, t3, rc_inc; j sign_fail;
`rc_inc: addi t2, t2, 1; sd t2, 56(t1); j sign_reject`. -/
def rBlkA : List (BitVec 32) := (memoCode.drop 41).take 4
def rBlkF : List (BitVec 32) := (memoCode.drop 45).take 1
def rBlkI : List (BitVec 32) := (memoCode.drop 46).take 3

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

/-! ### 2. The memo bitmaps -/

def BAD_L2_BASE : Nat := 0x10000
def BAD_L3_BASE : Nat := 0x1D000
def BAD_L2_BITS : Nat := 416 * 1024
def BAD_L3_BITS : Nat := 448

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

/-! ### 3. Bit-level helpers -/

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

theorem w0_shr55 (ans : BitVec 256) : (hMsgW0 ans >>> (55 : Nat)).toNat = (extractPos ans).toNat / 2 ^ 28 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold hMsgW0 extractPos
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have hA := ans.isLt
  generalize ans.toNat = A at *
  omega

theorem w0_shr45 (ans : BitVec 256) : (hMsgW0 ans >>> (45 : Nat)).toNat = (extractPos ans).toNat / 2 ^ 18 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold hMsgW0 extractPos
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
  have hA := ans.isLt
  generalize ans.toNat = A at *
  omega

theorem memoIdx_lt {l pos : Nat} (hp : pos < POS_LIMIT) :
    (l = 2 → memoIdx l pos < BAD_L2_BITS) ∧ (l = 3 → memoIdx l pos < 416) := by
  unfold POS_LIMIT HT_INST at hp
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;>
    simp only [memoIdx, htBitOffset, BAD_L2_BITS] <;> omega

/-! ### 4. `memo_hmsg` -/

def memoHMsgClob : List Reg := [.x5, .x6, .x7, .x10, .x11, .x17]

/-- Return tail `mh_ret` (`mv ra, a7; ret`): 2 steps. -/
private theorem memo_ret (u : MachineState) (hpc : u.pc = MH0 + BitVec.ofNat 64 (4 * 25)) :
    ∃ t : MachineState, Steps signImage u 2 2 t ∧ t.pc = u.getReg .x17 &&& ~~~1#64 ∧
      t.getReg .x1 = u.getReg .x17 ∧ RegsPreserved [.x1] u t ∧ (∀ a, t.getMem a = u.getMem a) := by
  have hst := symRun_reloc mSymRet mIndepRet (memoSub 25 1 (by decide)) u hpc trivial
  set u1 := mSymRet.res.st.toState u (mSymRet.res.pc.eval u + (MH0 + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
  have hpc1 : u1.pc = MH0 + BitVec.ofNat 64 (4 * 26) := by
    simp only [u1, SymState.toState_pc, mSymRet.res, E.eval]; decide
  have hx1 : u1.getReg .x1 = u.getReg .x17 := by simp [u1, mSymRet.res, RegFile.get, E.eval]
  have hregs1 : RegsPreserved [.x1] u u1 := SymState.regsPreserved mPresRet u _
  have hmem1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil mMemNilRet u _
  have hret := Steps.of_ret codeAt_memo 26 rfl u1 hpc1
  refine ⟨_, Steps.of_eq (hst.trans hret) rfl rfl, by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hx1], ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC, hx1]
  · exact hregs1.trans (setPC_regsPreserved [] u1 _) (fun _ h => h) (by simp)
  · intro a; rw [MachineState.getMem_setPC, hmem1]

theorem memoHMsg_spec (ans : BitVec 256) (m : MemoPR) (s : MachineState)
    (hpc : s.pc = Machine.AutoLayout.SG_PC_memo_hmsg)
    (hm0 : s.getMem ADDR_DIG = hMsgW0 ans)
    (hm1 : s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans)
    (hm2 : s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans)
    (hm3 : s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans)
    (hmemo : MemoAt s m) :
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 69 ∧ c ≤ 69 ∧
      Steps signImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 =
        (if hmsgGateOk ans ∧ memoSkip m (extractPos ans).toNat = false then 1#64 else 0#64) ∧
      RegsPreserved memoHMsgClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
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
      ((s1.setReg .x1 (MH0 + BitVec.ofNat 64 (4 * 2))).setPC Machine.AutoLayout.SG_PC_bgs_check_hmsg) :=
    Steps.of_jal_ra_code codeAt_memo 1 0x9c4ff0ef#32 _ rfl rfl _ _ rfl (by decide) s1 hpc1
  set s2 := (s1.setReg .x1 (MH0 + BitVec.ofNat 64 (4 * 2))).setPC Machine.AutoLayout.SG_PC_bgs_check_hmsg
  have hs2_mem : ∀ a, s2.getMem a = s.getMem a := fun a => by
    simp only [s2, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem1 a
  obtain ⟨k3, c3, s3, hk3, hc3, hst3, hpc3, hx10_3, hregs3, hmem3⟩ :=
    bgsCheckHMsg_spec CarryMachine.CodeAt.codeAt_bgsCheckHMsg_sign ans s2 rfl
      ((hs2_mem _).trans hm0) ((hs2_mem _).trans hm1) ((hs2_mem _).trans hm2) ((hs2_mem _).trans hm3)
  have hpc3' : s3.pc = MH0 + BitVec.ofNat 64 (4 * 2) := by
    rw [hpc3]; simp only [s2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hs3_x17 : s3.getReg .x17 = s.getReg .x1 := by
    rw [hregs3 .x17 (by decide)]
    simp only [s2, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ .x1 .x17 _ (by decide), hs1_x17]
  have hmem3' : ∀ a, s3.getMem a = s.getMem a := fun a => (hmem3 a).trans (hs2_mem a)
  -- registers other than the clobber list are unchanged from `s` to `s3`, except `x1` (restored later)
  have hregs3' : ∀ r, r ∉ memoHMsgClob → r ≠ .x1 → s3.getReg r = s.getReg r := by
    intro r hr hr1
    rw [hregs3 r (fun h => hr (by simp [bgsCheckHMsgClob, memoHMsgClob] at h ⊢; rcases h with h | h | h | h <;>
      simp [h]))]
    simp only [s2, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr1), hregs1 r (fun h => hr (by simp at h; simp [h, memoHMsgClob]))]
  -- generic finish from a state at `mh_ret`
  have finish : ∀ (u : MachineState) (k c : Nat), u.pc = MH0 + BitVec.ofNat 64 (4 * 25) →
      Steps signImage s k c u → k ≤ 67 → c ≤ 67 →
      u.getReg .x17 = s.getReg .x1 →
      (∀ r, r ∉ memoHMsgClob → r ≠ .x1 → u.getReg r = s.getReg r) →
      (∀ a, u.getMem a = s.getMem a) →
      u.getReg .x10 = (if hmsgGateOk ans ∧ memoSkip m (extractPos ans).toNat = false then 1#64 else 0#64) →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 69 ∧ c ≤ 69 ∧ Steps signImage s k c t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = (if hmsgGateOk ans ∧ memoSkip m (extractPos ans).toNat = false then 1#64 else 0#64) ∧
        RegsPreserved memoHMsgClob s t ∧ (∀ a, t.getMem a = s.getMem a) := by
    intro u k c hpcu hstu hk hc hx17 hrg hmu hx10
    obtain ⟨t, hstt, hpct, hx1t, hrgt, hmt⟩ := memo_ret u hpcu
    refine ⟨k + 2, c + 2, t, by omega, by omega, hstu.trans hstt, by rw [hpct, hx17], ?_, ?_, ?_⟩
    · rw [hrgt .x10 (by decide), hx10]
    · intro r hr
      by_cases hr1 : r = .x1
      · subst hr1; rw [hx1t, hx17]
      · rw [hrgt r (by simp [hr1]), hrg r hr hr1]
    · intro a; rw [hmt, hmu]
  -- 3. `beqz a0, mh_ret`
  have hst4 := symRun_reloc mSymB mIndepB (memoSub 2 1 (by decide)) s3 hpc3' trivial
  set s4 := mSymB.res.st.toState s3 (mSymB.res.pc.eval s3 + (MH0 + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
  have hregs4 : RegsPreserved [] s3 s4 := SymState.regsPreserved mPresB s3 _
  have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil mMemNilB s3 _
  have hrg4 : ∀ r, r ∉ memoHMsgClob → r ≠ .x1 → s4.getReg r = s.getReg r := fun r hr hr1 =>
    (hregs4 r (by simp)).trans (hregs3' r hr hr1)
  have hmem4' : ∀ a, s4.getMem a = s.getMem a := fun a => (hmem4 a).trans (hmem3' a)
  have hs4_x17 : s4.getReg .x17 = s.getReg .x1 := (hregs4 .x17 (by simp)).trans hs3_x17
  have hs4_x10 : s4.getReg .x10 = s3.getReg .x10 := hregs4 .x10 (by simp)
  by_cases hg : hmsgGateOk ans
  swap
  · -- gate fails: `a0 = 0`, straight to `mh_ret`
    have hpc4 : s4.pc = MH0 + BitVec.ofNat 64 (4 * 25) := by
      simp only [s4, SymState.toState_pc, mSymB.res, E.eval, CmpOp.eval, hx10_3, hg, ↓reduceIte]; decide
    refine finish s4 (k3 + 3) (c3 + 3) hpc4 (Steps.of_eq ((hst0.trans hjal).trans (hst3.trans hst4))
      (by simp [mSymA.res, mSymB.res]; omega) (by simp [mSymA.res, mSymB.res]; omega))
      (by omega) (by omega) hs4_x17 hrg4 hmem4' ?_
    rw [hs4_x10, hx10_3]; simp [hg]
  · have hpc4 : s4.pc = MH0 + BitVec.ofNat 64 (4 * 3) := by
      simp only [s4, SymState.toState_pc, mSymB.res, E.eval, CmpOp.eval, hx10_3, hg, ↓reduceIte]; decide
    have hposlt : (extractPos ans).toNat < POS_LIMIT := hg.2.2.2
    have hdig : s4.getMem 0x1240#64 = hMsgW0 ans := (hmem4' _).trans hm0
    -- 4. layer-3 test `BAD_L3[w0 >> 55]`
    have hi3 : (hMsgW0 ans >>> (55 : Nat)).toNat < BAD_L3_BITS := by
      rw [w0_shr55]; unfold BAD_L3_BITS; unfold POS_LIMIT HT_INST at hposlt; omega
    have haddr3 : ((hMsgW0 ans >>> (55 : Nat)) >>> (6 : Nat) <<< (3 : Nat)) + 118784#64 =
        memoW BAD_L3_BASE ((hMsgW0 ans >>> (55 : Nat)).toNat / 64) := memo_addr _ BAD_L3_BASE (by decide)
    have ⟨ha3n, ha3e⟩ := memoW_l3_toNat hi3
    have hobl3 : mSymL3.res.obligs s4 := by
      simp only [Result.obligs, mSymL3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hdig,
        show (55#64 : Word).toNat % 64 = 55 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
        show (3#64 : Word).toNat % 64 = 3 from rfl, haddr3]
      exact accessValid_of_nat _ 8 (by rw [ha3n]; unfold MEMORY_BYTES; omega) (by rw [ha3n]; omega)
    have hst5 := symRun_reloc mSymL3 mIndepL3 (memoSub 3 12 (by decide)) s4 hpc4 hobl3
    set s5 := mSymL3.res.st.toState s4 (mSymL3.res.pc.eval s4 + (MH0 + BitVec.ofNat 64 (4 * 3) - 0x1000#64))
    have hregs5 : RegsPreserved [.x5, .x6, .x7, .x11] s4 s5 := SymState.regsPreserved mPresL3 s4 _
    have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil mMemNilL3 s4 _
    have hbit3 : memoBit s4 BAD_L3_BASE ((hMsgW0 ans >>> (55 : Nat)).toNat) =
        decide (memoIdx 3 (extractPos ans).toNat ∈ m.b3) := by
      have hmemo4 : MemoAt s4 m := hmemo.of_getMem_eq fun a _ _ => hmem4' a
      rw [hmemo4.l3 _ hi3, w0_shr55]; rfl
    have hval3 : (s4.getMem (memoW BAD_L3_BASE ((hMsgW0 ans >>> (55 : Nat)).toNat / 64)) >>>
        ((hMsgW0 ans >>> (55 : Nat)).toNat % 64)) &&& 1#64 =
        if decide (memoIdx 3 (extractPos ans).toNat ∈ m.b3) then 1#64 else 0#64 := by
      rw [bit_extract _ _ (Nat.mod_lt _ (by decide)), ← hbit3]; rfl
    have hs5_x6 : s5.getReg .x6 = hMsgW0 ans := by
      simp [s5, mSymL3.res, RegFile.get, E.eval, hdig]
    have hrg5 : ∀ r, r ∉ memoHMsgClob → r ≠ .x1 → s5.getReg r = s.getReg r := fun r hr hr1 =>
      (hregs5 r (fun h => hr (by simp at h; rcases h with h | h | h | h <;> simp [h, memoHMsgClob]))).trans
        (hrg4 r hr hr1)
    have hmem5' : ∀ a, s5.getMem a = s.getMem a := fun a => (hmem5 a).trans (hmem4' a)
    have hs5_x17 : s5.getReg .x17 = s.getReg .x1 := (hregs5 .x17 (by simp)).trans hs4_x17
    have hs5_x10 : s5.getReg .x10 = 1#64 := by
      rw [hregs5 .x10 (by simp), hs4_x10, hx10_3]; simp [hg]
    by_cases hb3 : memoIdx 3 (extractPos ans).toNat ∈ m.b3
    · -- skip: `mh_skip` (`li a0, 0`) then `mh_ret`
      have hpc5 : s5.pc = MH0 + BitVec.ofNat 64 (4 * 24) := by
        simp only [s5, SymState.toState_pc, mSymL3.res, E.eval, BinOp.eval, CmpOp.eval, hdig,
          show (55#64 : Word).toNat % 64 = 55 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
          show (3#64 : Word).toNat % 64 = 3 from rfl, haddr3, hval3, hb3, decide_true, ↓reduceIte]
        decide
      have hst6 := symRun_reloc mSymSkip mIndepSkip (memoSub 24 1 (by decide)) s5 hpc5 trivial
      set s6 := mSymSkip.res.st.toState s5
        (mSymSkip.res.pc.eval s5 + (MH0 + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
      have hpc6 : s6.pc = MH0 + BitVec.ofNat 64 (4 * 25) := by
        simp only [s6, SymState.toState_pc, mSymSkip.res, E.eval]; decide
      have hregs6 : RegsPreserved [.x10] s5 s6 := SymState.regsPreserved mPresSkip s5 _
      refine finish s6 (k3 + 16) (c3 + 16) hpc6
        (Steps.of_eq ((hst0.trans hjal).trans (hst3.trans (hst4.trans (hst5.trans hst6))))
          (by simp [mSymA.res, mSymB.res, mSymL3.res, mSymSkip.res]; omega)
          (by simp [mSymA.res, mSymB.res, mSymL3.res, mSymSkip.res]; omega))
        (by omega) (by omega) ((hregs6 .x17 (by simp)).trans hs5_x17)
        (fun r hr hr1 => (hregs6 r (fun h => hr (by simp at h; simp [h, memoHMsgClob]))).trans (hrg5 r hr hr1))
        (fun a => (SymState.memEq_of_nil mMemNilSkip s5 _ a).trans (hmem5' a)) ?_
      have : memoSkip m (extractPos ans).toNat = true := by simp [memoSkip, hb3]
      simp [s6, mSymSkip.res, RegFile.get, E.eval, this]
    · have hpc5 : s5.pc = MH0 + BitVec.ofNat 64 (4 * 15) := by
        simp only [s5, SymState.toState_pc, mSymL3.res, E.eval, BinOp.eval, CmpOp.eval, hdig,
          show (55#64 : Word).toNat % 64 = 55 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
          show (3#64 : Word).toNat % 64 = 3 from rfl, haddr3, hval3, hb3, decide_false, ↓reduceIte]
        decide
      -- 5. layer-2 test `BAD_L2[w0 >> 45]`
      have hi2 : (hMsgW0 ans >>> (45 : Nat)).toNat < BAD_L2_BITS := by
        rw [w0_shr45]; unfold BAD_L2_BITS; unfold POS_LIMIT HT_INST at hposlt; omega
      have haddr2 : ((hMsgW0 ans >>> (45 : Nat)) >>> (6 : Nat) <<< (3 : Nat)) + 65536#64 =
          memoW BAD_L2_BASE ((hMsgW0 ans >>> (45 : Nat)).toNat / 64) := memo_addr _ BAD_L2_BASE (by decide)
      have ⟨ha2n, ha2e⟩ := memoW_l2_toNat hi2
      have hobl2 : mSymL2.res.obligs s5 := by
        simp only [Result.obligs, mSymL2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs5_x6,
          show (45#64 : Word).toNat % 64 = 45 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
          show (3#64 : Word).toNat % 64 = 3 from rfl, haddr2]
        exact accessValid_of_nat _ 8 (by rw [ha2n]; unfold MEMORY_BYTES; omega) (by rw [ha2n]; omega)
      have hst6 := symRun_reloc mSymL2 mIndepL2 (memoSub 15 9 (by decide)) s5 hpc5 hobl2
      set s6 := mSymL2.res.st.toState s5 (mSymL2.res.pc.eval s5 + (MH0 + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
      have hregs6 : RegsPreserved [.x5, .x7, .x11] s5 s6 := SymState.regsPreserved mPresL2 s5 _
      have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil mMemNilL2 s5 _
      have hbit2 : memoBit s5 BAD_L2_BASE ((hMsgW0 ans >>> (45 : Nat)).toNat) =
          decide (memoIdx 2 (extractPos ans).toNat ∈ m.b2) := by
        have hmemo5 : MemoAt s5 m := hmemo.of_getMem_eq fun a _ _ => hmem5' a
        rw [hmemo5.l2 _ hi2, w0_shr45]; rfl
      have hval2 : (s5.getMem (memoW BAD_L2_BASE ((hMsgW0 ans >>> (45 : Nat)).toNat / 64)) >>>
          ((hMsgW0 ans >>> (45 : Nat)).toNat % 64)) &&& 1#64 =
          if decide (memoIdx 2 (extractPos ans).toNat ∈ m.b2) then 1#64 else 0#64 := by
        rw [bit_extract _ _ (Nat.mod_lt _ (by decide)), ← hbit2]; rfl
      have hrg6 : ∀ r, r ∉ memoHMsgClob → r ≠ .x1 → s6.getReg r = s.getReg r := fun r hr hr1 =>
        (hregs6 r (fun h => hr (by simp at h; rcases h with h | h | h <;> simp [h, memoHMsgClob]))).trans
          (hrg5 r hr hr1)
      have hmem6' : ∀ a, s6.getMem a = s.getMem a := fun a => (hmem6 a).trans (hmem5' a)
      have hs6_x17 : s6.getReg .x17 = s.getReg .x1 := (hregs6 .x17 (by simp)).trans hs5_x17
      by_cases hb2 : memoIdx 2 (extractPos ans).toNat ∈ m.b2
      · have hpc6 : s6.pc = MH0 + BitVec.ofNat 64 (4 * 24) := by
          simp only [s6, SymState.toState_pc, mSymL2.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x6,
            show (45#64 : Word).toNat % 64 = 45 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
            show (3#64 : Word).toNat % 64 = 3 from rfl, haddr2, hval2, hb2, decide_true, ↓reduceIte]
          decide
        have hst7 := symRun_reloc mSymSkip mIndepSkip (memoSub 24 1 (by decide)) s6 hpc6 trivial
        set s7 := mSymSkip.res.st.toState s6
          (mSymSkip.res.pc.eval s6 + (MH0 + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
        have hpc7 : s7.pc = MH0 + BitVec.ofNat 64 (4 * 25) := by
          simp only [s7, SymState.toState_pc, mSymSkip.res, E.eval]; decide
        have hregs7 : RegsPreserved [.x10] s6 s7 := SymState.regsPreserved mPresSkip s6 _
        refine finish s7 (k3 + 25) (c3 + 25) hpc7
          (Steps.of_eq ((hst0.trans hjal).trans (hst3.trans (hst4.trans (hst5.trans (hst6.trans hst7)))))
            (by simp [mSymA.res, mSymB.res, mSymL3.res, mSymL2.res, mSymSkip.res]; omega)
            (by simp [mSymA.res, mSymB.res, mSymL3.res, mSymL2.res, mSymSkip.res]; omega))
          (by omega) (by omega) ((hregs7 .x17 (by simp)).trans hs6_x17)
          (fun r hr hr1 => (hregs7 r (fun h => hr (by simp at h; simp [h, memoHMsgClob]))).trans (hrg6 r hr hr1))
          (fun a => (SymState.memEq_of_nil mMemNilSkip s6 _ a).trans (hmem6' a)) ?_
        have : memoSkip m (extractPos ans).toNat = true := by simp [memoSkip, hb2]
        simp [s7, mSymSkip.res, RegFile.get, E.eval, this]
      · have hpc6 : s6.pc = MH0 + BitVec.ofNat 64 (4 * 25) := by
          simp only [s6, SymState.toState_pc, mSymL2.res, E.eval, BinOp.eval, CmpOp.eval, hs5_x6,
            show (45#64 : Word).toNat % 64 = 45 from rfl, show (6#64 : Word).toNat % 64 = 6 from rfl,
            show (3#64 : Word).toNat % 64 = 3 from rfl, haddr2, hval2, hb2, decide_false, ↓reduceIte]
          decide
        refine finish s6 (k3 + 24) (c3 + 24) hpc6
          (Steps.of_eq ((hst0.trans hjal).trans (hst3.trans (hst4.trans (hst5.trans hst6))))
            (by simp [mSymA.res, mSymB.res, mSymL3.res, mSymL2.res]; omega)
            (by simp [mSymA.res, mSymB.res, mSymL3.res, mSymL2.res]; omega))
          (by omega) (by omega) hs6_x17 hrg6 hmem6' ?_
        have : memoSkip m (extractPos ans).toNat = false := by simp [memoSkip, hb2, hb3]
        rw [hregs6 .x10 (by simp), hs5_x10]; simp [hg, this]

/-! ### 5. `memo_reject` -/

def memoRejectClob : List Reg := [.x5, .x6, .x7, .x28]

theorem memoW_ne {b k k' : Nat} (h : b + 8 * k < 2 ^ 64) (h' : b + 8 * k' < 2 ^ 64) (hne : k ≠ k') :
    memoW b k ≠ memoW b k' := by
  intro heq; have := congrArg BitVec.toNat heq; rw [memoW_toNat h, memoW_toNat h'] at this; omega

/-- Setting bit `idx` of `BAD_L2` records `idx` in `m.b2`. -/
theorem MemoAt.set2 {s t : MachineState} {m : MemoPR} {idx : Nat} (hidx : idx < BAD_L2_BITS) (h : MemoAt s m)
    (ht : ∀ a, t.getMem a = if a = memoW BAD_L2_BASE (idx / 64) then
      s.getMem (memoW BAD_L2_BASE (idx / 64)) ||| (1#64 <<< (idx % 64)) else s.getMem a) :
    MemoAt t { m with b2 := insert idx m.b2 } := by
  have hidx' := hidx; unfold BAD_L2_BITS at hidx'
  constructor
  · intro i hi
    have hi' := hi; unfold BAD_L2_BITS at hi'
    unfold memoBit; rw [ht]
    by_cases hq : i / 64 = idx / 64
    · rw [if_pos (by rw [hq]), bit_set _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
      have hb := h.l2 i hi; unfold memoBit at hb; rw [hq] at hb; rw [hb]
      by_cases hii : i = idx
      · subst hii; simp
      · have hmod : i % 64 ≠ idx % 64 := by omega
        simp [Finset.mem_insert, hii, hmod]
    · rw [if_neg (memoW_ne (by unfold BAD_L2_BASE; omega) (by unfold BAD_L2_BASE; omega) hq)]
      have hb := h.l2 i hi; unfold memoBit at hb; rw [hb]
      have hii : i ≠ idx := fun e => hq (by rw [e])
      simp [Finset.mem_insert, hii]
  · intro i hi
    unfold memoBit; rw [ht, if_neg]
    · exact h.l3 i hi
    · intro heq; have := congrArg BitVec.toNat heq
      rw [(memoW_l3_toNat hi).1, (memoW_l2_toNat hidx).1] at this
      have := (memoW_l2_toNat hidx).2; omega

/-- Setting bit `idx` of `BAD_L3` records `idx` in `m.b3`. -/
theorem MemoAt.set3 {s t : MachineState} {m : MemoPR} {idx : Nat} (hidx : idx < BAD_L3_BITS) (h : MemoAt s m)
    (ht : ∀ a, t.getMem a = if a = memoW BAD_L3_BASE (idx / 64) then
      s.getMem (memoW BAD_L3_BASE (idx / 64)) ||| (1#64 <<< (idx % 64)) else s.getMem a) :
    MemoAt t { m with b3 := insert idx m.b3 } := by
  have hidx' := hidx; unfold BAD_L3_BITS at hidx'
  constructor
  · intro i hi
    unfold memoBit; rw [ht, if_neg]
    · exact h.l2 i hi
    · intro heq; have := congrArg BitVec.toNat heq
      rw [(memoW_l2_toNat hi).1, (memoW_l3_toNat hidx).1] at this
      have := (memoW_l2_toNat hi).2; omega
  · intro i hi
    have hi' := hi; unfold BAD_L3_BITS at hi'
    unfold memoBit; rw [ht]
    by_cases hq : i / 64 = idx / 64
    · rw [if_pos (by rw [hq]), bit_set _ _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
      have hb := h.l3 i hi; unfold memoBit at hb; rw [hq] at hb; rw [hb]
      by_cases hii : i = idx
      · subst hii; simp
      · have hmod : i % 64 ≠ idx % 64 := by omega
        simp [Finset.mem_insert, hii, hmod]
    · rw [if_neg (memoW_ne (by unfold BAD_L3_BASE; omega) (by unfold BAD_L3_BASE; omega) hq)]
      have hb := h.l3 i hi; unfold memoBit at hb; rw [hb]
      have hii : i ≠ idx := fun e => hq (by rw [e])
      simp [Finset.mem_insert, hii]

/-- `mr_set` + `mr_done` (`memoCode[32..41)`): set bit `idx` of the bitmap word at `c + 8 (idx / 64)`,
    then `j sign_reject`. -/
private theorem memo_set_tail (u : MachineState) (c : Word) (idx b : Nat)
    (hpc : u.pc = MH0 + BitVec.ofNat 64 (4 * 32))
    (hx6 : u.getReg .x6 = c) (hx4 : u.getReg .x4 = BitVec.ofNat 64 idx) (hidx : idx < 2 ^ 32)
    (haddr : c + ((BitVec.ofNat 64 idx >>> (6 : Nat)) <<< (3 : Nat)) = memoW b (idx / 64))
    (hav : accessValid (memoW b (idx / 64)) 8 = true) :
    ∃ t : MachineState, Steps signImage u 9 9 t ∧ t.pc = Machine.AutoLayout.SG_PC_rej_cap ∧
      RegsPreserved [.x6, .x7, .x28] u t ∧
      (∀ a, t.getMem a = if a = memoW b (idx / 64) then
        u.getMem (memoW b (idx / 64)) ||| (1#64 <<< (idx % 64)) else u.getMem a) := by
  have hix : (BitVec.ofNat 64 idx).toNat = idx := bv_ofNat_toNat_of_lt (by omega)
  have hobl : mSymSet.res.obligs u := by
    simp only [Result.obligs, mSymSet.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx6, hx4,
      show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
      BitVec.add_zero, haddr]
    simp [hav]
  have hst := symRun_reloc mSymSet mIndepSet (memoSub 32 8 (by decide)) u hpc hobl
  set u1 := mSymSet.res.st.toState u (mSymSet.res.pc.eval u + (MH0 + BitVec.ofNat 64 (4 * 32) - 0x1000#64))
  have hpc1 : u1.pc = MH0 + BitVec.ofNat 64 (4 * 40) := by
    simp only [u1, SymState.toState_pc, mSymSet.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x6, .x7, .x28] u u1 := SymState.regsPreserved mPresSet u _
  have hmem1 : ∀ a, u1.getMem a = if a = memoW b (idx / 64) then
      u.getMem (memoW b (idx / 64)) ||| (1#64 <<< (idx % 64)) else u.getMem a := by
    intro a
    simp only [u1, SymState.toState_getMem, mSymSet.res, memEval, Addr.eval, E.eval, BinOp.eval, hx6, hx4,
      show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
      BitVec.add_zero, haddr, hix]
  have hstJ := symRun_reloc mSymJ mIndepJ (memoSub 40 1 (by decide)) u1 hpc1 trivial
  refine ⟨_, Steps.of_eq (hst.trans hstJ) rfl rfl, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, mSymJ.res, E.eval]; decide
  · exact hregs1.trans (SymState.regsPreserved mPresJ u1 _) (fun _ h => h) (by simp)
  · intro a; rw [SymState.memEq_of_nil mMemNilJ u1 _ a, hmem1]

theorem memoAdd_lt2 (m : MemoPR) (l pos : Nat) (hl : l < 2) : memoAdd m l pos = m := by
  unfold memoAdd; rw [if_neg (by omega), if_neg (by omega)]

/-- `memo_reject` with `gp = l < 4`, `tp = memoIdx l pos`: records the failure and jumps to `sign_reject`. -/
theorem memoReject_spec (m : MemoPR) (l pos : Nat) (s : MachineState)
    (hpc : s.pc = Machine.AutoLayout.SG_PC_memo_reject) (hl : l < 4) (hpos : pos < POS_LIMIT)
    (hgp : s.getReg .x3 = BitVec.ofNat 64 l)
    (htp : s.getReg .x4 = BitVec.ofNat 64 (memoIdx l pos))
    (hmemo : MemoAt s m) :
    ∃ (k : Nat) (t : MachineState), k ≤ 14 ∧ Steps signImage s k k t ∧
      t.pc = Machine.AutoLayout.SG_PC_rej_cap ∧
      MemoAt t (memoAdd m l pos) ∧
      RegsPreserved memoRejectClob s t ∧
      MemEqOutside [memoRange] s t := by
  have hpc0 : s.pc = MH0 + BitVec.ofNat 64 (4 * 27) := by rw [hpc]; decide
  have hst0 := symRun_reloc mSymR0 mIndepR0 (memoSub 27 2 (by decide)) s hpc0 trivial
  set s1 := mSymR0.res.st.toState s (mSymR0.res.pc.eval s + (MH0 + BitVec.ofNat 64 (4 * 27) - 0x1000#64))
  have hregs1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved mPresR0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil mMemNilR0 s _
  -- the final `j sign_reject` from a state at word 40
  have jump : ∀ u : MachineState, u.pc = MH0 + BitVec.ofNat 64 (4 * 40) →
      ∃ v : MachineState, Steps signImage u 1 1 v ∧ v.pc = Machine.AutoLayout.SG_PC_rej_cap ∧
        RegsPreserved [] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
    intro u hu
    have hst := symRun_reloc mSymJ mIndepJ (memoSub 40 1 (by decide)) u hu trivial
    refine ⟨_, hst, ?_, SymState.regsPreserved mPresJ u _, SymState.memEq_of_nil mMemNilJ u _⟩
    simp only [SymState.toState_pc, mSymJ.res, E.eval]; decide
  have hl' : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl' with rfl | rfl | rfl | rfl
  -- `gp < 2`: no write
  · have hpc1 : s1.pc = MH0 + BitVec.ofNat 64 (4 * 40) := by
      simp only [s1, SymState.toState_pc, mSymR0.res, E.eval, CmpOp.eval, hgp]; decide
    obtain ⟨v, hstv, hpcv, hrgv, hmv⟩ := jump s1 hpc1
    refine ⟨3, v, by omega, Steps.of_eq (hst0.trans hstv) rfl rfl, hpcv, ?_, ?_, ?_⟩
    · rw [memoAdd_lt2 m 0 pos (by decide)]
      exact hmemo.of_getMem_eq fun a _ _ => (hmv a).trans (hmem1 a)
    · exact hregs1.trans hrgv (by intro r hr; simp at hr; simp [hr, memoRejectClob]) (by simp)
    · intro a _; rw [hmv, hmem1]
  · have hpc1 : s1.pc = MH0 + BitVec.ofNat 64 (4 * 40) := by
      simp only [s1, SymState.toState_pc, mSymR0.res, E.eval, CmpOp.eval, hgp]; decide
    obtain ⟨v, hstv, hpcv, hrgv, hmv⟩ := jump s1 hpc1
    refine ⟨3, v, by omega, Steps.of_eq (hst0.trans hstv) rfl rfl, hpcv, ?_, ?_, ?_⟩
    · rw [memoAdd_lt2 m 1 pos (by decide)]
      exact hmemo.of_getMem_eq fun a _ _ => (hmv a).trans (hmem1 a)
    · exact hregs1.trans hrgv (by intro r hr; simp at hr; simp [hr, memoRejectClob]) (by simp)
    · intro a _; rw [hmv, hmem1]
  -- `gp = 2`: `BAD_L2[tp] := 1`
  · have hpc1 : s1.pc = MH0 + BitVec.ofNat 64 (4 * 29) := by
      simp only [s1, SymState.toState_pc, mSymR0.res, E.eval, CmpOp.eval, hgp]; decide
    have hst1 := symRun_reloc mSymR1 mIndepR1 (memoSub 29 2 (by decide)) s1 hpc1 trivial
    set s2 := mSymR1.res.st.toState s1 (mSymR1.res.pc.eval s1 + (MH0 + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
    have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 2 := (hregs1 .x3 (by decide)).trans hgp
    have hs1_x5 : s1.getReg .x5 = 2#64 := by simp [s1, mSymR0.res, RegFile.get, E.eval]
    have hpc2 : s2.pc = MH0 + BitVec.ofNat 64 (4 * 32) := by
      simp only [s2, SymState.toState_pc, mSymR1.res, E.eval, CmpOp.eval, hs1_x3, hs1_x5]; decide
    have hregs2 : RegsPreserved [.x6] s1 s2 := SymState.regsPreserved mPresR1 s1 _
    have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil mMemNilR1 s1 _
    have hx6 : s2.getReg .x6 = 65536#64 := by simp [s2, mSymR1.res, RegFile.get, E.eval]
    have hidx := (memoIdx_lt (l := 2) hpos).1 rfl
    have hx4 : s2.getReg .x4 = BitVec.ofNat 64 (memoIdx 2 pos) :=
      (hregs2 .x4 (by decide)).trans ((hregs1 .x4 (by decide)).trans htp)
    have ⟨ha, hb⟩ := memoW_l2_toNat hidx
    have haddr : (65536#64 : Word) + ((BitVec.ofNat 64 (memoIdx 2 pos) >>> (6 : Nat)) <<< (3 : Nat)) =
        memoW BAD_L2_BASE (memoIdx 2 pos / 64) := by
      have := memo_addr_comm (BitVec.ofNat 64 (memoIdx 2 pos)) BAD_L2_BASE (by decide)
      rw [bv_ofNat_toNat_of_lt (by unfold BAD_L2_BITS at hidx; omega)] at this; exact this
    obtain ⟨t, hstt, hpct, hrgt, hmt⟩ := memo_set_tail s2 _ (memoIdx 2 pos) BAD_L2_BASE hpc2 hx6 hx4
      (by unfold BAD_L2_BITS at hidx; omega) haddr
      (accessValid_of_nat _ 8 (by rw [ha]; unfold MEMORY_BYTES; omega) (by rw [ha]; omega))
    refine ⟨13, t, by omega, Steps.of_eq (hst0.trans (hst1.trans hstt)) rfl rfl, hpct, ?_, ?_, ?_⟩
    · have hm : memoAdd m 2 pos = { m with b2 := insert (memoIdx 2 pos) m.b2 } := by simp [memoAdd]
      rw [hm]
      refine MemoAt.set2 hidx hmemo fun a => ?_
      rw [hmt, hmem2, hmem1, hmem2, hmem1]
    · exact (hregs1.trans hregs2 (by intro r hr; simp at hr; simp [hr, memoRejectClob])
        (by intro r hr; simp at hr; simp [hr, memoRejectClob])).trans hrgt (fun _ h => h)
        (by intro r hr; simp at hr; rcases hr with h | h | h <;> simp [h, memoRejectClob])
    · intro a ha'
      have hout := ha' memoRange (by simp)
      rw [hmt, if_neg, hmem2, hmem1]
      intro heq; rw [heq, ha] at hout; unfold memoRange at hout; simp at hout; omega
  -- `gp = 3`: `BAD_L3[tp] := 1`
  · have hpc1 : s1.pc = MH0 + BitVec.ofNat 64 (4 * 29) := by
      simp only [s1, SymState.toState_pc, mSymR0.res, E.eval, CmpOp.eval, hgp]; decide
    have hst1 := symRun_reloc mSymR1 mIndepR1 (memoSub 29 2 (by decide)) s1 hpc1 trivial
    set s2 := mSymR1.res.st.toState s1 (mSymR1.res.pc.eval s1 + (MH0 + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
    have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 3 := (hregs1 .x3 (by decide)).trans hgp
    have hs1_x5 : s1.getReg .x5 = 2#64 := by simp [s1, mSymR0.res, RegFile.get, E.eval]
    have hpc2 : s2.pc = MH0 + BitVec.ofNat 64 (4 * 31) := by
      simp only [s2, SymState.toState_pc, mSymR1.res, E.eval, CmpOp.eval, hs1_x3, hs1_x5]; decide
    have hregs2 : RegsPreserved [.x6] s1 s2 := SymState.regsPreserved mPresR1 s1 _
    have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil mMemNilR1 s1 _
    have hst2 := symRun_reloc mSymR2 mIndepR2 (memoSub 31 1 (by decide)) s2 hpc2 trivial
    set s3 := mSymR2.res.st.toState s2 (mSymR2.res.pc.eval s2 + (MH0 + BitVec.ofNat 64 (4 * 31) - 0x1000#64))
    have hpc3 : s3.pc = MH0 + BitVec.ofNat 64 (4 * 32) := by
      simp only [s3, SymState.toState_pc, mSymR2.res, E.eval]; decide
    have hregs3 : RegsPreserved [.x6] s2 s3 := SymState.regsPreserved mPresR2 s2 _
    have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil mMemNilR2 s2 _
    have hx6 : s3.getReg .x6 = 118784#64 := by simp [s3, mSymR2.res, RegFile.get, E.eval]
    have hidx3 := (memoIdx_lt (l := 3) hpos).2 rfl
    have hidx : memoIdx 3 pos < BAD_L3_BITS := by unfold BAD_L3_BITS; omega
    have hx4 : s3.getReg .x4 = BitVec.ofNat 64 (memoIdx 3 pos) :=
      (hregs3 .x4 (by decide)).trans ((hregs2 .x4 (by decide)).trans ((hregs1 .x4 (by decide)).trans htp))
    have ⟨ha, hb⟩ := memoW_l3_toNat hidx
    have haddr : (118784#64 : Word) + ((BitVec.ofNat 64 (memoIdx 3 pos) >>> (6 : Nat)) <<< (3 : Nat)) =
        memoW BAD_L3_BASE (memoIdx 3 pos / 64) := by
      have := memo_addr_comm (BitVec.ofNat 64 (memoIdx 3 pos)) BAD_L3_BASE (by decide)
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact this
    obtain ⟨t, hstt, hpct, hrgt, hmt⟩ := memo_set_tail s3 _ (memoIdx 3 pos) BAD_L3_BASE hpc3 hx6 hx4
      (by omega) haddr
      (accessValid_of_nat _ 8 (by rw [ha]; unfold MEMORY_BYTES; omega) (by rw [ha]; omega))
    refine ⟨14, t, by omega, Steps.of_eq (hst0.trans (hst1.trans (hst2.trans hstt))) rfl rfl, hpct, ?_, ?_, ?_⟩
    · have hm : memoAdd m 3 pos = { m with b3 := insert (memoIdx 3 pos) m.b3 } := by simp [memoAdd]
      rw [hm]
      refine MemoAt.set3 hidx hmemo fun a => ?_
      rw [hmt, hmem3, hmem2, hmem1, hmem3, hmem2, hmem1]
    · exact ((hregs1.trans hregs2 (by intro r hr; simp at hr; simp [hr, memoRejectClob])
        (by intro r hr; simp at hr; simp [hr, memoRejectClob])).trans hregs3 (fun _ h => h)
        (by intro r hr; simp at hr; simp [hr, memoRejectClob])).trans hrgt (fun _ h => h)
        (by intro r hr; simp at hr; rcases hr with h | h | h <;> simp [h, memoRejectClob])
    · intro a ha'
      have hout := ha' memoRange (by simp)
      rw [hmt, if_neg, hmem3, hmem2, hmem1]
      intro heq; rw [heq, ha] at hout; unfold memoRange at hout; simp at hout; omega

/-! ### SIGN-CAP: the rejection counter -/

/-- `REJ_CNT`: the `u64` count of non-skipped path rejections (`0x1D038`, zero at sign entry). -/
abbrev REJ_CNT : Word := 0x1D038#64

theorem RC0_eq : MH0 + BitVec.ofNat 64 (4 * 41) = Machine.AutoLayout.SG_PC_rej_cap := by decide

/-- `rej_cap` with `REJ_CNT = k ≤ REJ_CAP`: at `k = REJ_CAP` it jumps to `sign_fail`, otherwise it stores `k + 1`
    and jumps to `sign_reject`. -/
theorem rejCap_spec (k : Nat) (s : MachineState) (hpc : s.pc = Machine.AutoLayout.SG_PC_rej_cap) (hk : k ≤ REJ_CAP)
    (hcnt : s.getMem REJ_CNT = BitVec.ofNat 64 k) :
    ∃ (n : Nat) (t : MachineState), n ≤ 7 ∧ Steps signImage s n n t ∧
      (if k = REJ_CAP then t.pc = Machine.AutoLayout.SG_PC_sign_fail
        else t.pc = Machine.AutoLayout.SG_PC_sign_reject ∧ t.getMem REJ_CNT = BitVec.ofNat 64 (k + 1)) ∧
      RegsPreserved [.x6, .x7, .x28] s t ∧ MemEqOutside [(0x1D038, 0x1D040)] s t := by
  have hpc0 : s.pc = MH0 + BitVec.ofNat 64 (4 * 41) := by rw [hpc]; decide
  have hobl : rSymA.res.obligs s := by
    simp only [Result.obligs, rSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    all_goals first
      | decide
      | exact accessValid_of_nat _ 8 (by decide) (by decide)
      | simp
  have hst0 := symRun_reloc rSymA rIndepA (memoSub 41 4 (by decide)) s hpc0 hobl
  set s1 := rSymA.res.st.toState s (rSymA.res.pc.eval s + (MH0 + BitVec.ofNat 64 (4 * 41) - 0x1000#64)) with hs1
  have hregs1 : RegsPreserved [.x6, .x7, .x28] s s1 := SymState.regsPreserved rPresA s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rMemNilA s _
  have hcnt' : s.getMem 118840#64 = BitVec.ofNat 64 k := hcnt
  have hx6 : s1.getReg .x6 = 118784#64 := by simp [s1, rSymA.res, RegFile.get, E.eval]
  have hx7 : s1.getReg .x7 = BitVec.ofNat 64 k := by
    simp [s1, rSymA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hcnt']
  have hklt : k < 2 ^ 64 := by unfold REJ_CAP at hk; omega
  by_cases hkc : k = REJ_CAP
  · -- `bne` not taken: `j sign_fail`
    have hk14 : k = 14 := hkc
    have hpc1 : s1.pc = MH0 + BitVec.ofNat 64 (4 * 45) := by
      simp only [s1, SymState.toState_pc, rSymA.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hcnt', hk14]
      decide
    have hstF := symRun_reloc rSymF rIndepF (memoSub 45 1 (by decide)) s1 hpc1 trivial
    refine ⟨5, _, by omega, Steps.of_eq (hst0.trans hstF) rfl rfl, ?_, ?_, ?_⟩
    · rw [if_pos hkc]; simp only [SymState.toState_pc, rSymF.res, E.eval]; decide
    · exact hregs1.trans (SymState.regsPreserved rPresF s1 _) (fun _ h => h) (by simp)
    · intro a _; rw [SymState.memEq_of_nil rMemNilF s1 _ a, hmem1]
  · -- `bne` taken: `rc_inc`
    have hne : BitVec.ofNat 64 k ≠ 14#64 := by
      intro h; have h2 := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt hklt] at h2; exact hkc (by unfold REJ_CAP; simpa using h2)
    have hpc1 : s1.pc = MH0 + BitVec.ofNat 64 (4 * 46) := by
      simp only [s1, SymState.toState_pc, rSymA.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, hcnt', hne,
        bne_iff_ne, ne_eq, not_false_eq_true, decide_true, decide_false, ↓reduceIte]
      first | decide | (simp [hne]; decide) | simp [hne]
    have hoblI : rSymI.res.obligs s1 := by
      simp only [Result.obligs, rSymI.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx6]
      all_goals first
        | decide
        | exact accessValid_of_nat _ 8 (by decide) (by decide)
        | simp
    have hstI := symRun_reloc rSymI rIndepI (memoSub 46 3 (by decide)) s1 hpc1 hoblI
    set s2 := rSymI.res.st.toState s1 (rSymI.res.pc.eval s1 + (MH0 + BitVec.ofNat 64 (4 * 46) - 0x1000#64)) with hs2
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

end ShrincsGolfCandidate.Bgs4.CarryMachine.SignMemo
