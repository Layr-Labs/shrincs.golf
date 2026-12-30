-- Source: Sikloon-btc, public shrincs.golf PR 983, blob 7bea4d94b2ef2157892c88de7907c6189ccc59ad.
import ShrincsGolfCandidate.S2795.Machine.Base
import ShrincsGolfCandidate.S2795.Machine.MemPreds
import ShrincsGolfCandidate.Match.Machine.Defs
set_option debug.skipKernelTC true
-- Added 2026-12-16 (Yukon, packed data): data segments are stored packed and unpacked in place at startup; base hashsmasher420 PR 979, itself from matejbester PR 974.
namespace ShrincsGolfCandidate.S2769.Machine.Lz
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt)
set_option maxRecDepth 8000
def byteOf (M i : Nat) : Nat := (M >>> (8 * i)) % 256
def setB (M i b : Nat) : Nat := M ^^^ ((byteOf M i ^^^ b) <<< (8 * i))
theorem byteOf_lt (M i : Nat) : byteOf M i < 256 := Nat.mod_lt _ (by decide)
theorem testBit_byteOf (M i k : Nat) :
    (byteOf M i).testBit k = (decide (k < 8) && M.testBit (8 * i + k)) := by
  unfold byteOf
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
theorem testBit_small {x k : Nat} (hx : x < 256) (hk : 8 ≤ k) : x.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx
    (by rw [show (256 : Nat) = 2 ^ 8 from rfl]; exact Nat.pow_le_pow_right (by decide) hk))
theorem byteOf_setB_eq (M i b : Nat) (hb : b < 256) : byteOf (setB M i b) i = b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_byteOf, setB, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor,
    Nat.add_sub_cancel_left, testBit_byteOf]
  by_cases hk : k < 8
  · have h1 : decide (8 * i + k ≥ 8 * i) = true := decide_eq_true (Nat.le_add_right _ _)
    rw [h1, decide_eq_true hk]
    cases M.testBit (8 * i + k) <;> cases b.testBit k <;> rfl
  · rw [decide_eq_false hk, testBit_small hb (by omega)]; rfl
theorem byteOf_setB_ne (M i b j : Nat) (hb : b < 256) (hj : j ≠ i) :
    byteOf (setB M i b) j = byteOf M j := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [testBit_byteOf, testBit_byteOf, setB, Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hk : k < 8
  · have hx : (byteOf M i ^^^ b) < 256 := Nat.xor_lt_two_pow (n := 8) (byteOf_lt M i) hb
    have h0 : (decide (8 * j + k ≥ 8 * i) && (byteOf M i ^^^ b).testBit (8 * j + k - 8 * i)) = false := by
      by_cases hlt : j < i
      · rw [decide_eq_false (by omega)]; rfl
      · rw [testBit_small hx (by omega)]; exact Bool.and_false _
    rw [h0, Bool.xor_false]
  · rw [decide_eq_false hk]; rfl
theorem byteOf_shiftLeft (N k i : Nat) :
    byteOf (N <<< (8 * k)) i = if i < k then 0 else byteOf N (i - k) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_byteOf, Nat.testBit_shiftLeft]
  by_cases hj : j < 8
  · by_cases hik : i < k
    · rw [if_pos hik, decide_eq_false (show ¬ (8 * i + j ≥ 8 * k) by omega), Nat.zero_testBit,
        Bool.false_and, Bool.and_false]
    · rw [if_neg hik, testBit_byteOf, decide_eq_true hj,
        decide_eq_true (show 8 * i + j ≥ 8 * k by omega),
        show 8 * i + j - 8 * k = 8 * (i - k) + j by omega]
      rfl
  · rw [decide_eq_false hj]
    split
    · rw [Nat.zero_testBit]; rfl
    · rw [testBit_byteOf, decide_eq_false hj]; rfl
def natBytes : Nat → Nat → List Byte
  | 0, _ => []
  | k + 1, N => BitVec.ofNat 8 N :: natBytes k (N / 256)
theorem natBytes_length : ∀ k N, (natBytes k N).length = k
  | 0, _ => rfl
  | k + 1, N => by rw [natBytes, List.length_cons, natBytes_length k]
theorem ofNat8_mod (x : Nat) : BitVec.ofNat 8 (x % 256) = BitVec.ofNat 8 x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]
theorem natBytes_getElem? : ∀ (k N i : Nat), i < k →
    (natBytes k N)[i]? = some (BitVec.ofNat 8 (byteOf N i))
  | 0, _, _, h => by omega
  | k + 1, N, 0, _ => by
    rw [natBytes, List.getElem?_cons_zero, byteOf, Nat.mul_zero, Nat.shiftRight_zero, ofNat8_mod]
  | k + 1, N, i + 1, h => by
    rw [natBytes, List.getElem?_cons_succ, natBytes_getElem? k (N / 256) i (by omega)]
    have : byteOf (N / 256) i = byteOf N (i + 1) := by
      unfold byteOf
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add]
    rw [this]
def lzCopy (n : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0, M, _, _ => some M
  | k + 1, M, src, w =>
    if src < n ∧ w < n then lzCopy n k (setB M w (byteOf M src)) (src + 1) (w + 1) else none
def lzHead (n M r w : Nat) : Option (Nat × Nat × Nat) :=
  if r < n then
    if byteOf M r < 32 then some (byteOf M r + 1, r + 1, r + 1 + (byteOf M r + 1))
    else if byteOf M r < 144 then
      if r + 1 < n ∧ byteOf M (r + 1) ≤ w then
        some (byteOf M r - 30, w - byteOf M (r + 1), r + 2) else none
    else
      if r + 2 < n ∧ byteOf M (r + 1) + 256 * byteOf M (r + 2) ≤ w then
        some (byteOf M r - 142, w - (byteOf M (r + 1) + 256 * byteOf M (r + 2)), r + 3) else none
  else none
def lzRun (n : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | f + 1, M, r, w =>
    match lzHead n M r w with
    | none => none
    | some (L, src, r') =>
      match lzCopy n L M src w with
      | none => none
      | some M' => if w + L = n then some M' else lzRun n f M' r' (w + L)
def bytesMatch : List Byte → Nat → Nat → Bool
  | [], _, _ => true
  | b :: bs, M, i => (byteOf M i == b.toNat) && bytesMatch bs M (i + 1)
theorem bytesMatch_append : ∀ (l₁ l₂ : List Byte) (M i : Nat),
    bytesMatch (l₁ ++ l₂) M i = (bytesMatch l₁ M i && bytesMatch l₂ M (i + l₁.length))
  | [], l₂, M, i => by simp [bytesMatch]
  | b :: l₁, l₂, M, i => by
    rw [List.cons_append, bytesMatch, bytesMatch, bytesMatch_append l₁ l₂ M (i + 1), Bool.and_assoc,
      List.length_cons, show i + 1 + l₁.length = i + (l₁.length + 1) by omega]
theorem bytesMatch_get : ∀ (l : List Byte) (M i : Nat), bytesMatch l M i = true →
    ∀ j, j < l.length → l[j]? = some (BitVec.ofNat 8 (byteOf M (i + j)))
  | [], _, _, _, j, hj => by simp at hj
  | b :: bs, M, i, h, j, hj => by
    rw [bytesMatch, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero =>
      rw [List.getElem?_cons_zero, Nat.add_zero, h.1]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]; exact (Nat.mod_eq_of_lt b.isLt).symm
    | succ j =>
      rw [List.getElem?_cons_succ, bytesMatch_get bs M (i + 1) h.2 j (by simpa using hj),
        show i + 1 + j = i + (j + 1) by omega]
theorem lzCopy_bounds {n : Nat} : ∀ (cnt M src w M' : Nat), 1 ≤ cnt →
    lzCopy n cnt M src w = some M' → src + cnt ≤ n ∧ w + cnt ≤ n
  | 0, _, _, _, _, h, _ => by omega
  | k + 1, M, src, w, M', _, h => by
    rw [lzCopy] at h
    split at h
    · rename_i hc
      cases k with
      | zero => omega
      | succ k =>
        have := lzCopy_bounds (k + 1) _ _ _ _ (by omega) h
        omega
    · cases h
def lzLoopCode : List (BitVec 32) := [
  0x00054283#32, 0x00150513#32, 0xfe028313#32, 0x00035a63#32,
  0x00128313#32, 0x00050393#32, 0x00650533#32, 0x0300006f#32,
  0x00054383#32, 0x00150513#32, 0xf9030e13#32, 0x000e4c63#32,
  0x000e0313#32, 0x00054e03#32, 0x00150513#32, 0x008e1e13#32, 0x01c3e3b3#32,
  0x00230313#32, 0x407583b3#32,
  0x0003ce03#32, 0x01c58023#32, 0x00138393#32, 0x00158593#32, 0xfff30313#32, 0xfe0316e3#32,
  0xf8c59ee3#32]
theorem lzLoopCode_length : lzLoopCode.length = 26 := rfl
abbrev lzD1Code : List (BitVec 32) := (lzLoopCode.drop 1).take 3
abbrev lzLitCode : List (BitVec 32) := (lzLoopCode.drop 4).take 4
abbrev lzM1Code : List (BitVec 32) := (lzLoopCode.drop 9).take 3
abbrev lzLongACode : List (BitVec 32) := (lzLoopCode.drop 12).take 1
abbrev lzLongBCode : List (BitVec 32) := (lzLoopCode.drop 14).take 3
abbrev lzM2Code : List (BitVec 32) := (lzLoopCode.drop 17).take 2
abbrev lzCpTailCode : List (BitVec 32) := (lzLoopCode.drop 21).take 4
abbrev lzEndCode : List (BitVec 32) := (lzLoopCode.drop 25).take 1
shrincs_block lzD1Block := symRun {} lzD1Code 0x1000#64 3
shrincs_block lzLitBlock := symRun {} lzLitCode 0x1000#64 4
shrincs_block lzM1Block := symRun {} lzM1Code 0x1000#64 3
shrincs_block lzLongABlock := symRun {} lzLongACode 0x1000#64 1
shrincs_block lzLongBBlock := symRun {} lzLongBCode 0x1000#64 3
shrincs_block lzM2Block := symRun {} lzM2Code 0x1000#64 2
shrincs_block lzCpTailBlock := symRun {} lzCpTailCode 0x1000#64 4
shrincs_block lzEndBlock := symRun {} lzEndCode 0x1000#64 1
abbrev W := BitVec.ofNat 64
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this
theorem zext8 {x : Nat} (hx : x < 256) : (BitVec.ofNat 8 x).zeroExtend 64 = W x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega
theorem trunc8 (x : Nat) : (W x).truncate 8 = BitVec.ofNat 8 x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega
theorem W_add_neg {c k : Nat} (hk : k ≤ c) (hc : c < 2 ^ 64) (hk1 : 1 ≤ k) :
    W c + W (2 ^ 64 - k) = W (c - k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt hc, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega)]
  omega
theorem slt_add_neg {c k : Nat} (hc : c < 2 ^ 62) (hk : k < 2 ^ 62) (hk1 : 1 ≤ k) :
    BitVec.slt (W c + W (2 ^ 64 - k)) 0#64 = decide (c < k) := by
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide, BitVec.toNat_add,
    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
  exact decide_eq_decide.mpr (by omega)
theorem W_or_shl {a b : Nat} (ha : a < 256) (hb : b < 256) :
    W a ||| (W b <<< 8) = W (a + 256 * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega),
    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq,
    nat_lor_eq_add_of_shift (show a < 2 ^ 8 by omega)]
  omega
theorem pc_add (base : Word) (i k : Nat) : base + W (4 * i) + W (4 * k) = base + W (4 * (i + k)) := by
  rw [BitVec.add_assoc, bv_ofNat_add, Nat.mul_add]
def BytesAt (s : MachineState) (B n M : Nat) : Prop :=
  ∀ i < n, s.getByte (W (B + i)) = BitVec.ofNat 8 (byteOf M i)
theorem getByte_congr {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (a : Word) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte; rw [h]
theorem BytesAt.congr {s t : MachineState} {B n M : Nat} (hb : BytesAt s B n M)
    (h : ∀ a, t.getMem a = s.getMem a) : BytesAt t B n M :=
  fun i hi => (getByte_congr h _).trans (hb i hi)
theorem BytesAt.store {s : MachineState} {B n M : Nat} (hb : BytesAt s B n M)
    (hBn : B + n < 2 ^ 64) {w : Nat} (hw : w < n) {x : Nat} (hx : x < 256) :
    BytesAt (s.setByte (W (B + w)) (BitVec.ofNat 8 x)) B n (setB M w x) := by
  intro i hi
  by_cases h : i = w
  · subst h; rw [getByte_setByte_eq, byteOf_setB_eq _ _ _ hx]
  · rw [getByte_setByte_ne _ _ _ _ (fun e => h (by
        have := W_inj (by omega) (by omega) e; omega)),
      byteOf_setB_ne _ _ _ _ hx h, hb i hi]
theorem setByte_outside (s : MachineState) {B n w : Nat} (hB : B % 8 = 0) (hBn : B + n < 2 ^ 64)
    (hw : w < n) (b : BitVec 8) :
    MemEqOutside [(B, B + n)] s (s.setByte (W (B + w)) b) := by
  intro a ha
  have h1 := ha (B, B + n) (List.mem_singleton.mpr rfl)
  apply getMem_setByte_ne
  intro e
  have h2 := congrArg BitVec.toNat e
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)] at h2
  dsimp only at h1
  omega
theorem lbu_step {im : Image} {pc : Word} {code : List (BitVec 32)} (hc : CodeAt im pc code)
    (idx : Nat) {w : BitVec 32} (hw : code[idx]? = some w) {rd rs : Reg}
    (hd : decodeInstruction w = some (.base (.LBU rd rs 0#12)))
    {s : MachineState} (hpc : s.pc = pc + BitVec.ofNat 64 (4 * idx))
    {B n M i : Nat} (hBn : B + n ≤ MEMORY_BYTES) (hb : BytesAt s B n M) (hi : i < n)
    (hrs : s.getReg rs = W (B + i)) :
    Steps im s 1 1 ((s.setReg rd (W (byteOf M i))).setPC (s.pc + 4#64)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have ha : s.getReg rs + signExtend12 0#12 = W (B + i) := by
    rw [hrs, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg rs + signExtend12 0#12) 1 = true := by
    rw [ha]
    exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (Nat.mod_one _)
  have st := Steps.of_lbu ((CodeAt.fetch_at hc idx w hw s hpc).trans hd) hv
  rwa [ha, hb i hi, zext8 (byteOf_lt M i)] at st
theorem sb_step {im : Image} {pc : Word} {code : List (BitVec 32)} (hc : CodeAt im pc code)
    (idx : Nat) {w : BitVec 32} (hw : code[idx]? = some w) {rs1 rs2 : Reg}
    (hd : decodeInstruction w = some (.base (.SB rs1 rs2 0#12)))
    {s : MachineState} (hpc : s.pc = pc + BitVec.ofNat 64 (4 * idx))
    {B n i x : Nat} (hBn : B + n ≤ MEMORY_BYTES) (hi : i < n)
    (hrs1 : s.getReg rs1 = W (B + i)) (hrs2 : s.getReg rs2 = W x) :
    Steps im s 1 1 ((s.setByte (W (B + i)) (BitVec.ofNat 8 x)).setPC (s.pc + 4#64)) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have ha : s.getReg rs1 + signExtend12 0#12 = W (B + i) := by
    rw [hrs1, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hv : accessValid (s.getReg rs1 + signExtend12 0#12) 1 = true := by
    rw [ha]
    exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (Nat.mod_one _)
  have st := Steps.of_sb ((CodeAt.fetch_at hc idx w hw s hpc).trans hd) hv
  rwa [ha, hrs2, trunc8] at st
theorem d1_run {im : Image} {pc : Word} (hc : CodeAt im pc lzD1Code) (s : MachineState)
    (hp : s.pc = pc) {c : Nat} (hc256 : c < 256) (h5 : s.getReg .x5 = W c) :
    ∃ u, Steps im s 3 3 u ∧
      u.pc = (if 32 ≤ c then pc + W (4 * 7) else pc + W (4 * 3)) ∧
      u.getReg .x10 = s.getReg .x10 + 1#64 ∧
      u.getReg .x6 = W c + W (2 ^ 64 - 32) ∧
      u.getReg .x5 = W c ∧ u.getReg .x11 = s.getReg .x11 ∧
      u.getReg .x12 = s.getReg .x12 ∧ u.getReg .x2 = s.getReg .x2 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lzD1Block (by decide) hc s hp
    (by simp [Result.obligs, lzD1Block.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzD1Block.res.pc.eval s =
        if (!BitVec.slt (W c + W (2 ^ 64 - 32)) 0#64) = true then 4124#64 else 4108#64 := by
      simp only [lzD1Block.res, E.eval, CmpOp.eval, BinOp.eval, h5]; rfl
    rw [hev, slt_add_neg (by omega) (by decide) (by decide)]
    by_cases h : 32 ≤ c
    · rw [if_pos h, if_pos (by simpa using h)]; exact bv_reloc_eq pc _ _ rfl
    · rw [if_neg h, if_neg (by simpa using h)]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, lzD1Block.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getReg, lzD1Block.res, RegFile.get, E.eval, BinOp.eval, h5]; rfl
  · simp only [SymState.toState_getReg, lzD1Block.res, RegFile.get, E.eval, h5]
  · simp only [SymState.toState_getReg, lzD1Block.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzD1Block.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzD1Block.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _
theorem lit_run {im : Image} {pc : Word} (hc : CodeAt im pc lzLitCode) (s : MachineState)
    (hp : s.pc = pc) {c a : Nat} (h5 : s.getReg .x5 = W c) (h10 : s.getReg .x10 = W a) :
    ∃ u, Steps im s 4 4 u ∧ u.pc = pc + W (4 * 15) ∧
      u.getReg .x6 = W (c + 1) ∧ u.getReg .x7 = W a ∧ u.getReg .x10 = W (a + (c + 1)) ∧
      u.getReg .x11 = s.getReg .x11 ∧ u.getReg .x12 = s.getReg .x12 ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lzLitBlock (by decide) hc s hp
    (by simp [Result.obligs, lzLitBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzLitBlock.res.pc.eval s = 4156#64 := by simp only [lzLitBlock.res, E.eval]
    rw [hev]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, lzLitBlock.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, lzLitBlock.res, RegFile.get, E.eval, h10]
  · simp only [SymState.toState_getReg, lzLitBlock.res, RegFile.get, E.eval, BinOp.eval, h5, h10]
    rw [bv_ofNat_add, bv_ofNat_add, Nat.add_assoc]
  · simp only [SymState.toState_getReg, lzLitBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzLitBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzLitBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _
theorem m1_run {im : Image} {pc : Word} (hc : CodeAt im pc lzM1Code) (s : MachineState)
    (hp : s.pc = pc) {x : Nat} (hx : x < 224) (h6 : s.getReg .x6 = W x) :
    ∃ u, Steps im s 3 3 u ∧
      u.pc = (if x < 112 then pc + W (4 * 8) else pc + W (4 * 3)) ∧
      u.getReg .x10 = s.getReg .x10 + 1#64 ∧
      u.getReg .x28 = W x + W (2 ^ 64 - 112) ∧
      u.getReg .x6 = W x ∧ u.getReg .x7 = s.getReg .x7 ∧ u.getReg .x11 = s.getReg .x11 ∧
      u.getReg .x12 = s.getReg .x12 ∧ u.getReg .x2 = s.getReg .x2 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lzM1Block (by decide) hc s hp
    (by simp [Result.obligs, lzM1Block.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzM1Block.res.pc.eval s =
        if (BitVec.slt (W x + W (2 ^ 64 - 112)) 0#64) = true then 4128#64 else 4108#64 := by
      simp only [lzM1Block.res, E.eval, CmpOp.eval, BinOp.eval, h6]; rfl
    rw [hev, slt_add_neg (by omega) (by decide) (by decide)]
    by_cases h : x < 112
    · rw [if_pos h, if_pos (by simpa using h)]; exact bv_reloc_eq pc _ _ rfl
    · rw [if_neg h, if_neg (by simpa using h)]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, lzM1Block.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getReg, lzM1Block.res, RegFile.get, E.eval, BinOp.eval, h6]; rfl
  · simp only [SymState.toState_getReg, lzM1Block.res, RegFile.get, E.eval, h6]
  · simp only [SymState.toState_getReg, lzM1Block.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzM1Block.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzM1Block.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzM1Block.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _
theorem longA_run {im : Image} {pc : Word} (hc : CodeAt im pc lzLongACode) (s : MachineState)
    (hp : s.pc = pc) :
    ∃ u, Steps im s 1 1 u ∧ u.pc = pc + W (4 * 1) ∧
      u.getReg .x6 = s.getReg .x28 ∧ u.getReg .x7 = s.getReg .x7 ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = s.getReg .x11 ∧
      u.getReg .x12 = s.getReg .x12 ∧ u.getReg .x2 = s.getReg .x2 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lzLongABlock (by decide) hc s hp
    (by simp [Result.obligs, lzLongABlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzLongABlock.res.pc.eval s = 4100#64 := by simp only [lzLongABlock.res, E.eval]
    rw [hev]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, lzLongABlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzLongABlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzLongABlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzLongABlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzLongABlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzLongABlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _
theorem longB_run {im : Image} {pc : Word} (hc : CodeAt im pc lzLongBCode) (s : MachineState)
    (hp : s.pc = pc) {d0 d1 : Nat} (hd0 : d0 < 256) (hd1 : d1 < 256)
    (h7 : s.getReg .x7 = W d0) (h28 : s.getReg .x28 = W d1) :
    ∃ u, Steps im s 3 3 u ∧ u.pc = pc + W (4 * 3) ∧
      u.getReg .x10 = s.getReg .x10 + 1#64 ∧ u.getReg .x7 = W (d0 + 256 * d1) ∧
      u.getReg .x6 = s.getReg .x6 ∧ u.getReg .x11 = s.getReg .x11 ∧
      u.getReg .x12 = s.getReg .x12 ∧ u.getReg .x2 = s.getReg .x2 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lzLongBBlock (by decide) hc s hp
    (by simp [Result.obligs, lzLongBBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzLongBBlock.res.pc.eval s = 4108#64 := by simp only [lzLongBBlock.res, E.eval]
    rw [hev]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, lzLongBBlock.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getReg, lzLongBBlock.res, RegFile.get, E.eval, BinOp.eval, h7, h28]
    exact W_or_shl hd0 hd1
  · simp only [SymState.toState_getReg, lzLongBBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzLongBBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzLongBBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzLongBBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _
theorem m2_run {im : Image} {pc : Word} (hc : CodeAt im pc lzM2Code) (s : MachineState)
    (hp : s.pc = pc) {x a d : Nat} (hda : d ≤ a) (ha : a < 2 ^ 64)
    (h6 : s.getReg .x6 = W x) (h11 : s.getReg .x11 = W a) (h7 : s.getReg .x7 = W d) :
    ∃ u, Steps im s 2 2 u ∧ u.pc = pc + W (4 * 2) ∧
      u.getReg .x6 = W (x + 2) ∧ u.getReg .x7 = W (a - d) ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = W a ∧
      u.getReg .x12 = s.getReg .x12 ∧ u.getReg .x2 = s.getReg .x2 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lzM2Block (by decide) hc s hp
    (by simp [Result.obligs, lzM2Block.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzM2Block.res.pc.eval s = 4104#64 := by simp only [lzM2Block.res, E.eval]
    rw [hev]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, lzM2Block.res, RegFile.get, E.eval, BinOp.eval, h6]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, lzM2Block.res, RegFile.get, E.eval, BinOp.eval, h7, h11]
    exact bv_ofNat_sub hda ha
  · simp only [SymState.toState_getReg, lzM2Block.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzM2Block.res, RegFile.get, E.eval, h11]
  · simp only [SymState.toState_getReg, lzM2Block.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzM2Block.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _
theorem cpTail_run {im : Image} {cp : Word} (hc : CodeAt im (cp + W (4 * 2)) lzCpTailCode)
    (s : MachineState) (hp : s.pc = cp + W (4 * 2)) {cnt a b : Nat}
    (hc1 : 1 ≤ cnt) (hc2 : cnt < 2 ^ 62)
    (h6 : s.getReg .x6 = W cnt) (h7 : s.getReg .x7 = W a) (h11 : s.getReg .x11 = W b) :
    ∃ u, Steps im s 4 4 u ∧ u.pc = (if cnt = 1 then cp + W (4 * 6) else cp) ∧
      u.getReg .x6 = W (cnt - 1) ∧ u.getReg .x7 = W (a + 1) ∧ u.getReg .x11 = W (b + 1) ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x12 = s.getReg .x12 ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  have hpred : W cnt + 18446744073709551615#64 = W (cnt - 1) :=
    W_add_neg (k := 1) hc1 (by omega) (by decide)
  refine ⟨_, symRun_reloc lzCpTailBlock (by decide) hc s hp
    (by simp [Result.obligs, lzCpTailBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzCpTailBlock.res.pc.eval s =
        if (W (cnt - 1) != 0#64) = true then 4088#64 else 4112#64 := by
      simp only [lzCpTailBlock.res, E.eval, CmpOp.eval, BinOp.eval, h6, hpred]
    rw [hev]
    by_cases h : cnt = 1
    · subst h
      rw [if_pos rfl, if_neg (by decide)]
      exact bv_reloc_off cp (W (4 * 2)) 4112#64 (W (4 * 6)) (by decide)
    · have hne : (W (cnt - 1) != 0#64) = true := by
        rw [bne_iff_ne]; intro e
        have := W_inj (a := cnt - 1) (b := 0) (by omega) (by decide) e
        omega
      rw [if_neg h, if_pos hne]
      exact (bv_reloc_off cp (W (4 * 2)) 4088#64 0#64 (by decide)).trans (BitVec.add_zero _)
  · simp only [SymState.toState_getReg, lzCpTailBlock.res, RegFile.get, E.eval, BinOp.eval, h6, hpred]
  · simp only [SymState.toState_getReg, lzCpTailBlock.res, RegFile.get, E.eval, BinOp.eval, h7]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, lzCpTailBlock.res, RegFile.get, E.eval, BinOp.eval, h11]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, lzCpTailBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzCpTailBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzCpTailBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _
theorem end_run {im : Image} {base : Word} (hc : CodeAt im (base + W (4 * 25)) lzEndCode)
    (s : MachineState) (hp : s.pc = base + W (4 * 25)) {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h11 : s.getReg .x11 = W a) (h12 : s.getReg .x12 = W b) :
    ∃ u, Steps im s 1 1 u ∧ u.pc = (if a = b then base + W (4 * 26) else base) ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = W a ∧ u.getReg .x12 = W b ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lzEndBlock (by decide) hc s hp
    (by simp [Result.obligs, lzEndBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzEndBlock.res.pc.eval s =
        if (W a != W b) = true then 3996#64 else 4100#64 := by
      simp only [lzEndBlock.res, E.eval, CmpOp.eval, h11, h12]
    rw [hev]
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, if_neg (by simp)]
      exact bv_reloc_off base (W (4 * 25)) 4100#64 (W (4 * 26)) (by decide)
    · have hne : (W a != W b) = true := by
        rw [bne_iff_ne]; exact fun e => h (W_inj ha hb e)
      rw [if_neg h, if_pos hne]
      exact (bv_reloc_off base (W (4 * 25)) 3996#64 0#64 (by decide)).trans (BitVec.add_zero _)
  · simp only [SymState.toState_getReg, lzEndBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzEndBlock.res, RegFile.get, E.eval, h11]
  · simp only [SymState.toState_getReg, lzEndBlock.res, RegFile.get, E.eval, h12]
  · simp only [SymState.toState_getReg, lzEndBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _
theorem step_frame (s : MachineState) {rd : Reg} (v : Word) (hrd : rd ≠ .x0) :
    ((s.setReg rd v).setPC (s.pc + 4#64)).pc = s.pc + 4#64 ∧
      ((s.setReg rd v).setPC (s.pc + 4#64)).getReg rd = v ∧
      (∀ q : Reg, q ≠ rd → ((s.setReg rd v).setPC (s.pc + 4#64)).getReg q = s.getReg q) ∧
      (∀ a, ((s.setReg rd v).setPC (s.pc + 4#64)).getMem a = s.getMem a) :=
  ⟨rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd],
    fun q hq => by
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hq)],
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]⟩
abbrev lzCopyCode : List (BitVec 32) := (lzLoopCode.drop 19).take 6
theorem copy_iter {im : Image} {cp : Word} (hc : CodeAt im cp lzCopyCode)
    {B n : Nat} (hB : B % 8 = 0) (hBn : B + n ≤ MEMORY_BYTES)
    {M src w cnt : Nat} {s : MachineState} (hsrc : src < n) (hw : w < n)
    (hc1 : 1 ≤ cnt) (hc2 : cnt ≤ 256)
    (hp : s.pc = cp) (h7 : s.getReg .x7 = W (B + src)) (h11 : s.getReg .x11 = W (B + w))
    (h6 : s.getReg .x6 = W cnt) (hb : BytesAt s B n M) :
    ∃ u, Steps im s 6 6 u ∧ u.pc = (if cnt = 1 then cp + W (4 * 6) else cp) ∧
      u.getReg .x7 = W (B + (src + 1)) ∧ u.getReg .x11 = W (B + (w + 1)) ∧
      u.getReg .x6 = W (cnt - 1) ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x12 = s.getReg .x12 ∧
      u.getReg .x2 = s.getReg .x2 ∧
      BytesAt u B n (setB M w (byteOf M src)) ∧ MemEqOutside [(B, B + n)] s u := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have st1 := lbu_step hc 0 (w := 0x0003ce03#32) (rd := .x28) (rs := .x7) rfl rfl (hp.trans (BitVec.add_zero _).symm)
    hBn hb hsrc h7
  obtain ⟨h1pc, h1_28, h1r, h1mem⟩ := step_frame s (rd := .x28) (W (byteOf M src)) (by decide)
  generalize (s.setReg .x28 (W (byteOf M src))).setPC (s.pc + 4#64) = s1 at st1 h1pc h1_28 h1r h1mem
  have h1pc' : s1.pc = cp + W (4 * 1) := by rw [h1pc, hp]
  have st2 := sb_step hc 1 (w := 0x01c58023#32) (rs1 := .x11) (rs2 := .x28) rfl rfl h1pc' hBn hw
    ((h1r _ (by decide)).trans h11) h1_28
  have h2pc : ((s1.setByte (W (B + w)) (BitVec.ofNat 8 (byteOf M src))).setPC (s1.pc + 4#64)).pc =
      cp + W (4 * 2) := by
    show s1.pc + 4#64 = _
    rw [h1pc']; exact pc_add cp 1 1
  have h2r : ∀ q : Reg,
      ((s1.setByte (W (B + w)) (BitVec.ofNat 8 (byteOf M src))).setPC (s1.pc + 4#64)).getReg q =
        s1.getReg q := fun q => by cases q <;> rfl
  have h2b : BytesAt ((s1.setByte (W (B + w)) (BitVec.ofNat 8 (byteOf M src))).setPC (s1.pc + 4#64))
      B n (setB M w (byteOf M src)) :=
    ((hb.congr h1mem).store (by omega) hw (byteOf_lt M src)).congr
      (fun a => MachineState.getMem_setPC)
  have h2out : MemEqOutside [(B, B + n)] s
      ((s1.setByte (W (B + w)) (BitVec.ofNat 8 (byteOf M src))).setPC (s1.pc + 4#64)) :=
    fun a ha => by
      rw [MachineState.getMem_setPC, setByte_outside s1 hB (by omega) hw _ a ha, h1mem]
  generalize (s1.setByte (W (B + w)) (BitVec.ofNat 8 (byteOf M src))).setPC (s1.pc + 4#64) = s2
    at st2 h2pc h2r h2b h2out
  obtain ⟨u, st3, hupc, hu6, hu7, hu11, hu10, hu12, hu2, humem⟩ :=
    cpTail_run (CodeAt.sub hc 2 4 (by decide)) s2 h2pc hc1 (by omega)
      ((h2r _).trans ((h1r _ (by decide)).trans h6))
      ((h2r _).trans ((h1r _ (by decide)).trans h7))
      ((h2r _).trans ((h1r _ (by decide)).trans h11))
  refine ⟨u, Steps.of_eq ((st1.trans st2).trans st3) rfl rfl, hupc, ?_, ?_, hu6, ?_, ?_, ?_,
    h2b.congr humem, fun a ha => (humem a).trans (h2out a ha)⟩
  · rw [hu7, Nat.add_assoc]
  · rw [hu11, Nat.add_assoc]
  · rw [hu10, h2r, h1r _ (by decide)]
  · rw [hu12, h2r, h1r _ (by decide)]
  · rw [hu2, h2r, h1r _ (by decide)]
theorem copy_run {im : Image} {cp : Word} (hc : CodeAt im cp lzCopyCode)
    {B n : Nat} (hB : B % 8 = 0) (hBn : B + n ≤ MEMORY_BYTES) :
    ∀ (cnt M src w M' : Nat) (s : MachineState), 1 ≤ cnt → cnt ≤ 256 →
      lzCopy n cnt M src w = some M' →
      s.pc = cp → s.getReg .x7 = W (B + src) → s.getReg .x11 = W (B + w) →
      s.getReg .x6 = W cnt → BytesAt s B n M →
      ∃ t, Steps im s (6 * cnt) (6 * cnt) t ∧ t.pc = cp + W (4 * 6) ∧
        t.getReg .x11 = W (B + (w + cnt)) ∧
        t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x12 = s.getReg .x12 ∧
        t.getReg .x2 = s.getReg .x2 ∧
        BytesAt t B n M' ∧ MemEqOutside [(B, B + n)] s t := by
  intro cnt
  induction cnt with
  | zero => intro M src w M' s h; omega
  | succ k ih =>
    intro M src w M' s _ hk hcopy hp h7 h11 h6 hb
    rw [lzCopy] at hcopy
    split at hcopy
    · rename_i hcond
      obtain ⟨u, hst, hupc, hu7, hu11, hu6, hu10, hu12, hu2, hub, hout⟩ :=
        copy_iter hc hB hBn hcond.1 hcond.2 (by omega) hk hp h7 h11 h6 hb
      cases k with
      | zero =>
        rw [lzCopy] at hcopy
        cases hcopy
        exact ⟨u, hst, by rw [hupc, if_pos rfl], hu11, hu10, hu12, hu2, hub, hout⟩
      | succ k =>
        rw [if_neg (by omega)] at hupc
        obtain ⟨t, hst2, htpc, ht11, ht10, ht12, ht2, htb, htout⟩ :=
          ih _ _ _ M' u (by omega) (by omega) hcopy hupc hu7 hu11 hu6 hub
        refine ⟨t, Steps.of_eq (hst.trans hst2) (by omega) (by omega), htpc, ?_,
          ht10.trans hu10, ht12.trans hu12, ht2.trans hu2, htb,
          fun a ha => (htout a ha).trans (hout a ha)⟩
        rw [ht11]; congr 2; omega
    · cases hcopy
theorem head_run {im : Image} {base : Word} (hc : CodeAt im base lzLoopCode)
    {B n : Nat} (hBn : B + n ≤ MEMORY_BYTES)
    {M r w L src r' : Nat} {s : MachineState} (hhead : lzHead n M r w = some (L, src, r'))
    (hw : w ≤ n) (hp : s.pc = base) (h10 : s.getReg .x10 = W (B + r))
    (h11 : s.getReg .x11 = W (B + w)) (hb : BytesAt s B n M) :
    ∃ u k, k + 1 ≤ 8 * (r' - r) ∧ r < r' ∧ (r' ≤ n ∨ r' = src + L) ∧ 1 ≤ L ∧ L ≤ 256 ∧
      Steps im s k k u ∧ u.pc = base + W (4 * 19) ∧
      u.getReg .x7 = W (B + src) ∧ u.getReg .x6 = W L ∧ u.getReg .x10 = W (B + r') ∧
      u.getReg .x11 = W (B + w) ∧ u.getReg .x12 = s.getReg .x12 ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hc256 := byteOf_lt M r
  unfold lzHead at hhead
  split at hhead
  swap
  · cases hhead
  rename_i hr
  have st1 := lbu_step hc 0 (w := 0x00054283#32) (rd := .x5) (rs := .x10) rfl rfl
    (hp.trans (BitVec.add_zero _).symm) hBn hb hr h10
  obtain ⟨h1pc, h1_5, h1r, h1mem⟩ := step_frame s (rd := .x5) (W (byteOf M r)) (by decide)
  generalize (s.setReg .x5 (W (byteOf M r))).setPC (s.pc + 4#64) = s1 at st1 h1pc h1_5 h1r h1mem
  have h1pc' : s1.pc = base + W (4 * 1) := by rw [h1pc, hp]
  obtain ⟨u1, st2, hu1pc, hu1_10, hu1_6, hu1_5, hu1_11, hu1_12, hu1_2, hu1mem⟩ :=
    d1_run (CodeAt.sub hc 1 3 (by decide)) s1 h1pc' hc256 h1_5
  have hu1_10' : u1.getReg .x10 = W (B + (r + 1)) := by
    rw [hu1_10, h1r _ (by decide), h10, bv_ofNat_add, Nat.add_assoc]
  have hu1_11' : u1.getReg .x11 = W (B + w) := by rw [hu1_11, h1r _ (by decide), h11]
  have hu1_12' : u1.getReg .x12 = s.getReg .x12 := by rw [hu1_12, h1r _ (by decide)]
  have hu1_2' : u1.getReg .x2 = s.getReg .x2 := by rw [hu1_2, h1r _ (by decide)]
  have hu1mem' : ∀ a, u1.getMem a = s.getMem a := fun a => (hu1mem a).trans (h1mem a)
  have hu1b : BytesAt u1 B n M := hb.congr hu1mem'
  split at hhead
  · -- literal run
    rename_i hlt
    cases hhead
    rw [if_neg (by omega), pc_add] at hu1pc
    obtain ⟨u2, st3, hu2pc, hu2_6, hu2_7, hu2_10, hu2_11, hu2_12, hu2_2, hu2mem⟩ :=
      lit_run (CodeAt.sub hc 4 4 (by decide)) u1 hu1pc hu1_5 hu1_10'
    refine ⟨u2, 8, by omega, by omega, Or.inr rfl, by omega, by omega,
      Steps.of_eq ((st1.trans st2).trans st3) rfl rfl, by rw [hu2pc, pc_add], hu2_7, hu2_6,
      ?_, hu2_11.trans hu1_11', hu2_12.trans hu1_12', hu2_2.trans hu1_2',
      fun a => (hu2mem a).trans (hu1mem' a)⟩
    rw [hu2_10]; congr 1; omega
  · rename_i hge
    rw [if_pos (by omega), pc_add] at hu1pc
    have hu1_6' : u1.getReg .x6 = W (byteOf M r - 32) := by
      rw [hu1_6]; exact W_add_neg (by omega) (by omega) (by decide)
    split at hhead
    · -- match with a one-byte distance
      rename_i hlt
      split at hhead
      swap
      · cases hhead
      rename_i hcond
      cases hhead
      have st3 := lbu_step hc 8 (w := 0x00054383#32) (rd := .x7) (rs := .x10) rfl rfl
        hu1pc hBn hu1b hcond.1 hu1_10'
      obtain ⟨h3pc, h3_7, h3r, h3mem⟩ :=
        step_frame u1 (rd := .x7) (W (byteOf M (r + 1))) (by decide)
      generalize (u1.setReg .x7 (W (byteOf M (r + 1)))).setPC (u1.pc + 4#64) = s3
        at st3 h3pc h3_7 h3r h3mem
      have h3pc' : s3.pc = base + W (4 * 9) := by rw [h3pc, hu1pc]; exact pc_add base 8 1
      obtain ⟨u3, st4, hu3pc, hu3_10, hu3_28, hu3_6, hu3_7, hu3_11, hu3_12, hu3_2, hu3mem⟩ :=
        m1_run (CodeAt.sub hc 9 3 (by decide)) s3 h3pc' (x := byteOf M r - 32) (by omega)
          ((h3r _ (by decide)).trans hu1_6')
      rw [if_pos (by omega), pc_add] at hu3pc
      obtain ⟨u4, st5, hu4pc, hu4_6, hu4_7, hu4_10, hu4_11, hu4_12, hu4_2, hu4mem⟩ :=
        m2_run (CodeAt.sub hc 17 2 (by decide)) u3 hu3pc (x := byteOf M r - 32) (a := B + w)
          (d := byteOf M (r + 1)) (by omega) (by omega) hu3_6
          (hu3_11.trans ((h3r _ (by decide)).trans hu1_11')) (hu3_7.trans h3_7)
      refine ⟨u4, 10, by omega, by omega, Or.inl (by omega), by omega, by omega,
        Steps.of_eq ((((st1.trans st2).trans st3).trans st4).trans st5) rfl rfl,
        by rw [hu4pc, pc_add], ?_, ?_, ?_, hu4_11, ?_, ?_,
        fun a => (hu4mem a).trans ((hu3mem a).trans ((h3mem a).trans (hu1mem' a)))⟩
      · rw [hu4_7]; congr 1; omega
      · rw [hu4_6]; congr 1; omega
      · rw [hu4_10, hu3_10, h3r _ (by decide), hu1_10', bv_ofNat_add]
        exact congrArg W (by omega)
      · rw [hu4_12, hu3_12, h3r _ (by decide), hu1_12']
      · rw [hu4_2, hu3_2, h3r _ (by decide), hu1_2']
    · -- match with a two-byte distance
      rename_i hge144
      split at hhead
      swap
      · cases hhead
      rename_i hcond
      cases hhead
      have st3 := lbu_step hc 8 (w := 0x00054383#32) (rd := .x7) (rs := .x10) rfl rfl
        hu1pc hBn hu1b (by omega) hu1_10'
      obtain ⟨h3pc, h3_7, h3r, h3mem⟩ :=
        step_frame u1 (rd := .x7) (W (byteOf M (r + 1))) (by decide)
      generalize (u1.setReg .x7 (W (byteOf M (r + 1)))).setPC (u1.pc + 4#64) = s3
        at st3 h3pc h3_7 h3r h3mem
      have h3pc' : s3.pc = base + W (4 * 9) := by rw [h3pc, hu1pc]; exact pc_add base 8 1
      obtain ⟨u3, st4, hu3pc, hu3_10, hu3_28, hu3_6, hu3_7, hu3_11, hu3_12, hu3_2, hu3mem⟩ :=
        m1_run (CodeAt.sub hc 9 3 (by decide)) s3 h3pc' (x := byteOf M r - 32) (by omega)
          ((h3r _ (by decide)).trans hu1_6')
      rw [if_neg (by omega), pc_add] at hu3pc
      have hu3_28' : u3.getReg .x28 = W (byteOf M r - 144) := by
        rw [hu3_28, W_add_neg (by omega) (by omega) (by decide)]
        exact congrArg W (by omega)
      have hu3_10' : u3.getReg .x10 = W (B + (r + 2)) := by
        rw [hu3_10, h3r _ (by decide), hu1_10', bv_ofNat_add]
        exact congrArg W (by omega)
      have hu3mem' : ∀ a, u3.getMem a = s.getMem a :=
        fun a => (hu3mem a).trans ((h3mem a).trans (hu1mem' a))
      obtain ⟨u5, st5, hu5pc, hu5_6, hu5_7, hu5_10, hu5_11, hu5_12, hu5_2, hu5mem⟩ :=
        longA_run (CodeAt.sub hc 12 1 (by decide)) u3 hu3pc
      rw [pc_add] at hu5pc
      have hu5b : BytesAt u5 B n M := hb.congr (fun a => (hu5mem a).trans (hu3mem' a))
      have st6 := lbu_step hc 13 (w := 0x00054e03#32) (rd := .x28) (rs := .x10) rfl rfl
        hu5pc hBn hu5b hcond.1 (hu5_10.trans hu3_10')
      obtain ⟨h6pc, h6_28, h6r, h6mem⟩ :=
        step_frame u5 (rd := .x28) (W (byteOf M (r + 2))) (by decide)
      generalize (u5.setReg .x28 (W (byteOf M (r + 2)))).setPC (u5.pc + 4#64) = s6
        at st6 h6pc h6_28 h6r h6mem
      have h6pc' : s6.pc = base + W (4 * 14) := by rw [h6pc, hu5pc]; exact pc_add base 13 1
      obtain ⟨u7, st7, hu7pc, hu7_10, hu7_7, hu7_6, hu7_11, hu7_12, hu7_2, hu7mem⟩ :=
        longB_run (CodeAt.sub hc 14 3 (by decide)) s6 h6pc' (byteOf_lt M (r + 1))
          (byteOf_lt M (r + 2)) ((h6r _ (by decide)).trans (hu5_7.trans (hu3_7.trans h3_7))) h6_28
      rw [pc_add] at hu7pc
      obtain ⟨u8, st8, hu8pc, hu8_6, hu8_7, hu8_10, hu8_11, hu8_12, hu8_2, hu8mem⟩ :=
        m2_run (CodeAt.sub hc 17 2 (by decide)) u7 hu7pc (x := byteOf M r - 144) (a := B + w)
          (d := byteOf M (r + 1) + 256 * byteOf M (r + 2)) (by omega) (by omega)
          (hu7_6.trans ((h6r _ (by decide)).trans (hu5_6.trans hu3_28')))
          (hu7_11.trans ((h6r _ (by decide)).trans (hu5_11.trans
            (hu3_11.trans ((h3r _ (by decide)).trans hu1_11'))))) hu7_7
      refine ⟨u8, 15, by omega, by omega, Or.inl (by omega), by omega, by omega,
        Steps.of_eq (((((((st1.trans st2).trans st3).trans st4).trans st5).trans st6).trans
          st7).trans st8) rfl rfl,
        by rw [hu8pc, pc_add], ?_, ?_, ?_, hu8_11, ?_, ?_,
        fun a => (hu8mem a).trans ((hu7mem a).trans ((h6mem a).trans
          ((hu5mem a).trans (hu3mem' a))))⟩
      · rw [hu8_7]; congr 1; omega
      · rw [hu8_6]; congr 1; omega
      · rw [hu8_10, hu7_10, h6r _ (by decide), hu5_10, hu3_10', bv_ofNat_add]
        exact congrArg W (by omega)
      · rw [hu8_12, hu7_12, h6r _ (by decide), hu5_12, hu3_12, h3r _ (by decide), hu1_12']
      · rw [hu8_2, hu7_2, h6r _ (by decide), hu5_2, hu3_2, h3r _ (by decide), hu1_2']
theorem loop_run {im : Image} {base : Word} (hc : CodeAt im base lzLoopCode)
    {B n : Nat} (hB : B % 8 = 0) (hBn : B + n ≤ MEMORY_BYTES) :
    ∀ (f M r w Mf : Nat) (s : MachineState), w ≤ n → r ≤ n →
      lzRun n f M r w = some Mf →
      s.pc = base → s.getReg .x10 = W (B + r) → s.getReg .x11 = W (B + w) →
      s.getReg .x12 = W (B + n) → BytesAt s B n M →
      ∃ t k, k ≤ 6 * (n - w) + 8 * (n - r) ∧ Steps im s k k t ∧ t.pc = base + W (4 * 26) ∧
        t.getReg .x2 = s.getReg .x2 ∧ BytesAt t B n Mf ∧ MemEqOutside [(B, B + n)] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  intro f
  induction f with
  | zero => intro M r w Mf s _ _ h; rw [lzRun] at h; cases h
  | succ f ih =>
    intro M r w Mf s hw hr hrun hp h10 h11 h12 hb
    rw [lzRun] at hrun
    split at hrun
    · cases hrun
    · rename_i L src r' hhead
      split at hrun
      · cases hrun
      · rename_i M' hcopy
        obtain ⟨u, k1, hk1, hrr, hr', hL1, hL2, st1, hupc, hu7, hu6, hu10, hu11, hu12, hu2, humem⟩ :=
          head_run hc hBn hhead hw hp h10 h11 hb
        obtain ⟨hsrcL, hwL⟩ := lzCopy_bounds L M src w M' hL1 hcopy
        have hr'n : r' ≤ n := by rcases hr' with h | h <;> omega
        obtain ⟨v, st2, hvpc, hv11, hv10, hv12, hv2, hvb, hvout⟩ :=
          copy_run (CodeAt.sub hc 19 6 (by decide)) hB hBn L M src w M' u hL1 hL2 hcopy hupc
            hu7 hu11 hu6 (hb.congr humem)
        rw [pc_add] at hvpc
        obtain ⟨x, st3, hxpc, hx10, hx11, hx12, hx2, hxmem⟩ :=
          end_run (CodeAt.sub hc 25 1 (by decide)) v hvpc (a := B + (w + L)) (b := B + n)
            (by omega) (by omega) hv11 (hv12.trans (hu12.trans h12))
        have hxb : BytesAt x B n M' := hvb.congr hxmem
        have hxout : MemEqOutside [(B, B + n)] s x := fun a ha =>
          (hxmem a).trans ((hvout a ha).trans (humem a))
        have hx2' : x.getReg .x2 = s.getReg .x2 := by rw [hx2, hv2, hu2]
        split at hrun
        · rename_i hdone
          cases hrun
          rw [if_pos (by omega)] at hxpc
          exact ⟨x, k1 + 6 * L + 1, by omega, (st1.trans st2).trans st3, hxpc, hx2', hxb, hxout⟩
        · rename_i hmore
          rw [if_neg (by omega)] at hxpc
          obtain ⟨t, k2, hk2, st4, htpc, ht2, htb, htout⟩ :=
            ih M' r' (w + L) Mf x hwL hr'n hrun hxpc (hx10.trans (hv10.trans hu10)) hx11 hx12 hxb
          exact ⟨t, k1 + 6 * L + 1 + k2, by omega, ((st1.trans st2).trans st3).trans st4, htpc,
            ht2.trans hx2', htb, fun a ha => (htout a ha).trans (hxout a ha)⟩
theorem word_ext {a b : Word} (h : ∀ j < 8, extractByte a j = extractByte b j) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [extractByte_getLsbD, show i % 8 < 8 by omega, decide_true, Bool.true_and,
    show i / 8 * 8 + i % 8 = i by omega] at h1
  exact h1
theorem getByte_of_word (s : MachineState) {B : Nat} (hB : B % 8 = 0) (i : Nat) (hi : B + i < 2 ^ 64) :
    s.getByte (W (B + i)) = extractByte (s.getMem (W (B + 8 * (i / 8)))) (i % 8) := by
  have e : (W B).toNat = B := bv_ofNat_toNat_of_lt (by omega)
  have h := getByte_aligned_eq s (W B) (by rw [e]; exact hB) (i / 8) (i % 8) (by omega)
    (by rw [e]; omega)
  rw [e, show 8 * (i / 8) + i % 8 = i by omega] at h
  rw [h, bv_ofNat_add]
theorem getByte_of_dataAt {s : MachineState} {data : List Byte} {D : Nat} (hD : D % 8 = 0)
    (h : DataAt data D s) (i : Nat) (hi : 8 * (i / 8) < data.length) (hb : D + i < 2 ^ 64) :
    s.getByte (W (D + i)) = data[i]?.getD 0 := by
  rw [getByte_of_word s hD i hb, h (i / 8) hi, extractByte_bytesToWordLE _ _ (by omega),
    List.getElem?_take_of_lt (by omega), List.getElem?_drop, show 8 * (i / 8) + i % 8 = i by omega]
theorem extractByte_zero (j : Nat) : extractByte 0#64 j = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [extractByte_getLsbD]; simp
theorem byteOf_of_lt {N k : Nat} (h : N < 2 ^ (8 * k)) {i : Nat} (hi : k ≤ i) : byteOf N i = 0 := by
  unfold byteOf
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h
    (Nat.pow_le_pow_right (by decide) (by omega)))]
theorem BytesAt.init {s : MachineState} {B n k c N : Nat} (hB : B % 8 = 0) (hk : k % 8 = 0)
    (hBn : B + n < 2 ^ 64) (hN : N < 2 ^ (8 * c))
    (hdata : DataAt (natBytes c N) (B + k) s)
    (hzero : ∀ a : Word, B ≤ a.toNat → a.toNat < B + n → (a.toNat < B + k ∨ B + k + c ≤ a.toNat) →
      s.getMem a = 0#64) :
    BytesAt s B n (N <<< (8 * k)) := by
  intro i hi
  rw [byteOf_shiftLeft]
  by_cases h1 : i < k
  · rw [if_pos h1, getByte_of_word s hB i (by omega),
      hzero _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
        (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), extractByte_zero]
  · rw [if_neg h1]
    by_cases h2 : 8 * ((i - k) / 8) < c
    · have h3 := getByte_of_dataAt (s := s) (D := B + k) (by omega) hdata (i - k)
        (by rw [natBytes_length]; exact h2) (by omega)
      rw [show B + k + (i - k) = B + i by omega] at h3
      rw [h3]
      by_cases h4 : i - k < c
      · rw [natBytes_getElem? c N (i - k) h4]; rfl
      · rw [List.getElem?_eq_none (by rw [natBytes_length]; omega), byteOf_of_lt hN (by omega)]; rfl
    · rw [byteOf_of_lt hN (by omega), getByte_of_word s hB i (by omega),
        hzero _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), extractByte_zero]
theorem BytesAt.dataAt {s : MachineState} {B n M : Nat} {target : List Byte} (hb : BytesAt s B n M)
    (hB : B % 8 = 0) (hn : n % 8 = 0) (hBn : B + n < 2 ^ 64) (hlen : target.length = n)
    (hm : bytesMatch target M 0 = true) : DataAt target B s := by
  intro i hi
  apply word_ext; intro j hj
  have h1 := getByte_of_word s hB (8 * i + j) (by omega)
  rw [show 8 * ((8 * i + j) / 8) = 8 * i by omega, show (8 * i + j) % 8 = j by omega] at h1
  rw [← h1, hb (8 * i + j) (by omega), extractByte_bytesToWordLE _ j hj,
    List.getElem?_take_of_lt hj, List.getElem?_drop,
    bytesMatch_get target M 0 hm (8 * i + j) (by omega), Nat.zero_add]
  rfl
theorem bytesMatch_split (l : List Byte) (k M i : Nat) (hk : k ≤ l.length) :
    bytesMatch l M i = (bytesMatch (l.take k) M i && bytesMatch (l.drop k) M (i + k)) := by
  conv_lhs => rw [← List.take_append_drop k l]
  rw [bytesMatch_append, List.length_take, Nat.min_eq_left hk]
theorem bytesMatch_pieces (M k : Nat) : ∀ (m : Nat) (l : List Byte) (i : Nat),
    l.length ≤ k * m →
    (∀ j < m, bytesMatch ((l.drop (k * j)).take k) M (i + k * j) = true) →
    bytesMatch l M i = true := by
  intro m
  induction m with
  | zero =>
    intro l i hl _
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; rfl
  | succ m ih =>
    intro l i hl h
    have h0 := h 0 (by omega)
    rw [Nat.mul_zero, List.drop_zero, Nat.add_zero] at h0
    by_cases hlk : k ≤ l.length
    · rw [bytesMatch_split l k M i hlk, h0, Bool.true_and]
      apply ih (l.drop k) (i + k) (by rw [List.length_drop, Nat.mul_succ] at *; omega)
      intro j hj
      have hj1 := h (j + 1) (by omega)
      rw [Nat.mul_succ, Nat.add_comm (k * j) k, ← Nat.add_assoc] at hj1
      rw [List.drop_drop]
      exact hj1
    · rw [List.take_of_length_le (by omega)] at h0
      exact h0
theorem unpack_run {im : Image} {base : Word} (hcode : CodeAt im base lzLoopCode)
    {B n k c pad N f Mf : Nat} {target : List Byte}
    (hB : B % 8 = 0) (hn : n % 8 = 0) (hk : k % 8 = 0)
    (hBn : B + n ≤ MEMORY_BYTES) (hkn : k + pad ≤ n) (hN : N < 2 ^ (8 * c))
    (hrun : lzRun n f (N <<< (8 * k)) (k + pad) 0 = some Mf)
    (hlen : target.length = n) (hm : bytesMatch target Mf 0 = true)
    (s : MachineState) (hpc : s.pc = base)
    (h10 : s.getReg .x10 = W (B + k + pad)) (h11 : s.getReg .x11 = W B)
    (h12 : s.getReg .x12 = W (B + n))
    (hdata : DataAt (natBytes c N) (B + k) s)
    (hzero : ∀ a : Word, B ≤ a.toNat → a.toNat < B + n → (a.toNat < B + k ∨ B + k + c ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t j, j ≤ 6 * n + 8 * (n - (k + pad)) ∧ Steps im s j j t ∧ t.pc = base + W (4 * 26) ∧
      t.getReg .x2 = s.getReg .x2 ∧ DataAt target B t ∧ MemEqOutside [(B, B + n)] s t := by
  have hm24 : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t, j, hj, st, htpc, ht2, htb, htout⟩ :=
    loop_run hcode hB hBn f (N <<< (8 * k)) (k + pad) 0 Mf s (Nat.zero_le _) hkn hrun hpc
      (by rw [h10, Nat.add_assoc]) (by rw [h11, Nat.add_zero]) h12
      (BytesAt.init hB hk (by omega) hN hdata hzero)
  exact ⟨t, j, by omega, st, htpc, ht2, htb.dataAt hB hn (by omega) hlen hm, htout⟩

namespace SgC

def lzHead (n M r w : Nat) :
    Option (Nat × Nat × Nat) :=
  if r < n then
    let x := byteOf M r
    if x < 158 then
      if x % 64 ≤ w then
        some (x / 64 + 2, w - x % 64, r + 1)
      else none
    else if x < 192 then
      if r + 1 < n ∧ byteOf M (r + 1) ≤ w then
        some (x - 156, w - byteOf M (r + 1), r + 2)
      else none
    else
      some (x - 191, r + 1, r + 1 + (x - 191))
  else none

def lzLoopCode : List (BitVec 32) :=
  [0x00054283#32, 0x00150513#32, 0xf6228313#32,
   0x02035063#32, 0x03f2f393#32, 0x0062d313#32,
   0x0240006f#32, 0x001e0313#32, 0x00050393#32,
   0x00650533#32, 0x01c0006f#32, 0xfde30e13#32,
   0xfe0e56e3#32, 0x00054383#32, 0x00150513#32,
   0x00230313#32, 0x407583b3#32, 0x0003ce03#32,
   0x01c58023#32, 0x00138393#32, 0x00158593#32,
   0xfff30313#32, 0xfe0316e3#32, 0xfac592e3#32]

theorem lzLoopCode_length :
    lzLoopCode.length = 24 := rfl
abbrev lzD1Code := (lzLoopCode.drop 1).take 3
abbrev lzCmpCode := (lzLoopCode.drop 4).take 3
abbrev lzLitCode := (lzLoopCode.drop 7).take 4
abbrev lzM1Code := (lzLoopCode.drop 11).take 2
abbrev lzOrdBCode := (lzLoopCode.drop 14).take 1
abbrev lzEndCode := (lzLoopCode.drop 23).take 1

shrincs_block lzD1Block :=
  symRun {} lzD1Code 0x1000#64 3
shrincs_block lzCmpBlock :=
  symRun {} lzCmpCode 0x1000#64 3
shrincs_block lzLitBlock :=
  symRun {} lzLitCode 0x1000#64 4
shrincs_block lzM1Block :=
  symRun {} lzM1Code 0x1000#64 2
shrincs_block lzOrdBBlock :=
  symRun {} lzOrdBCode 0x1000#64 1
shrincs_block lzEndBlock :=
  symRun {} lzEndCode 0x1000#64 1
theorem end_run {im : Image} {base : Word} (hc : CodeAt im (base + W (4 * 23)) lzEndCode)
    (s : MachineState) (hp : s.pc = base + W (4 * 23)) {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h11 : s.getReg .x11 = W a) (h12 : s.getReg .x12 = W b) :
    ∃ u, Steps im s 1 1 u ∧ u.pc = (if a = b then base + W (4 * 24) else base) ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = W a ∧ u.getReg .x12 = W b ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lzEndBlock (by decide) hc s hp
    (by simp [Result.obligs, lzEndBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzEndBlock.res.pc.eval s =
        if (W a != W b) = true then 4004#64 else 4100#64 := by
      simp only [lzEndBlock.res, E.eval, CmpOp.eval, h11, h12]
    rw [hev]
    by_cases h : a = b
    · subst h
      rw [if_pos rfl, if_neg (by simp)]
      exact bv_reloc_off base (W (4 * 23)) 4100#64 (W (4 * 24)) (by decide)
    · have hne : (W a != W b) = true := by
        rw [bne_iff_ne]; exact fun e => h (W_inj ha hb e)
      rw [if_neg h, if_pos hne]
      exact (bv_reloc_off base (W (4 * 23)) 4004#64 0#64 (by decide)).trans (BitVec.add_zero _)
  · simp only [SymState.toState_getReg, lzEndBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzEndBlock.res, RegFile.get, E.eval, h11]
  · simp only [SymState.toState_getReg, lzEndBlock.res, RegFile.get, E.eval, h12]
  · simp only [SymState.toState_getReg, lzEndBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _
theorem W_and63 {c : Nat} (hc : c < 256) : W c &&& 63#64 = W (c % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (63#64 : Word).toNat = 2 ^ 6 - 1 from rfl,
    bv_ofNat_toNat_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]

theorem W_shr6 {c : Nat} (hc : c < 256) : W c >>> ((6#64 : Word).toNat % 64) = W (c / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), show (6#64 : Word).toNat % 64 = 6 from rfl,
    bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]

theorem d1_run {im : Image} {pc : Word} (hc : CodeAt im pc lzD1Code) (s : MachineState)
    (hp : s.pc = pc) {c : Nat} (hc256 : c < 256) (h5 : s.getReg .x5 = W c) :
    ∃ u, Steps im s 3 3 u ∧
      u.pc = (if 158 ≤ c then pc + W (4 * 10) else pc + W (4 * 3)) ∧
      u.getReg .x10 = s.getReg .x10 + 1#64 ∧
      u.getReg .x6 = W c + W (2 ^ 64 - 158) ∧
      u.getReg .x5 = W c ∧ u.getReg .x11 = s.getReg .x11 ∧
      u.getReg .x12 = s.getReg .x12 ∧ u.getReg .x2 = s.getReg .x2 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lzD1Block (by decide) hc s hp
    (by simp [Result.obligs, lzD1Block.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzD1Block.res.pc.eval s =
        if (!BitVec.slt (W c + W (2 ^ 64 - 158)) 0#64) = true then 4136#64 else 4108#64 := by
      simp only [lzD1Block.res, E.eval, CmpOp.eval, BinOp.eval, h5]; rfl
    rw [hev, slt_add_neg (by omega) (by decide) (by decide)]
    by_cases h : 158 ≤ c
    · rw [if_pos h, if_pos (by simpa using h)]; exact bv_reloc_eq pc _ _ rfl
    · rw [if_neg h, if_neg (by simpa using h)]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, lzD1Block.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getReg, lzD1Block.res, RegFile.get, E.eval, BinOp.eval, h5]; rfl
  · simp only [SymState.toState_getReg, lzD1Block.res, RegFile.get, E.eval, h5]
  · simp only [SymState.toState_getReg, lzD1Block.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzD1Block.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzD1Block.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

theorem cmp_run {im : Image} {pc : Word} (hc : CodeAt im pc lzCmpCode) (s : MachineState)
    (hp : s.pc = pc) {c : Nat} (hc256 : c < 256) (h5 : s.getReg .x5 = W c) :
    ∃ u, Steps im s 3 3 u ∧ u.pc = pc + W (4 * 11) ∧
      u.getReg .x7 = W (c % 64) ∧ u.getReg .x6 = W (c / 64) ∧
      u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = s.getReg .x11 ∧
      u.getReg .x12 = s.getReg .x12 ∧ u.getReg .x2 = s.getReg .x2 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lzCmpBlock (by decide) hc s hp
    (by simp [Result.obligs, lzCmpBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzCmpBlock.res.pc.eval s = 4140#64 := by simp only [lzCmpBlock.res, E.eval]
    rw [hev]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, lzCmpBlock.res, RegFile.get, E.eval, BinOp.eval, h5]
    exact W_and63 hc256
  · simp only [SymState.toState_getReg, lzCmpBlock.res, RegFile.get, E.eval, BinOp.eval, h5]
    exact W_shr6 hc256
  · simp only [SymState.toState_getReg, lzCmpBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzCmpBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzCmpBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzCmpBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

theorem lit_run {im : Image} {pc : Word} (hc : CodeAt im pc lzLitCode) (s : MachineState)
    (hp : s.pc = pc) {c a : Nat} (h28 : s.getReg .x28 = W c) (h10 : s.getReg .x10 = W a) :
    ∃ u, Steps im s 4 4 u ∧ u.pc = pc + W (4 * 10) ∧
      u.getReg .x6 = W (c + 1) ∧ u.getReg .x7 = W a ∧ u.getReg .x10 = W (a + (c + 1)) ∧
      u.getReg .x11 = s.getReg .x11 ∧ u.getReg .x12 = s.getReg .x12 ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lzLitBlock (by decide) hc s hp
    (by simp [Result.obligs, lzLitBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzLitBlock.res.pc.eval s = 4136#64 := by simp only [lzLitBlock.res, E.eval]
    rw [hev]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, lzLitBlock.res, RegFile.get, E.eval, BinOp.eval, h28]
    rw [bv_ofNat_add]
  · simp only [SymState.toState_getReg, lzLitBlock.res, RegFile.get, E.eval, h10]
  · simp only [SymState.toState_getReg, lzLitBlock.res, RegFile.get, E.eval, BinOp.eval, h28, h10]
    rw [bv_ofNat_add, bv_ofNat_add, Nat.add_assoc]
  · simp only [SymState.toState_getReg, lzLitBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzLitBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzLitBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

theorem m1_run {im : Image} {base : Word} (hc : CodeAt im (base + W (4 * 11)) lzM1Code)
    (s : MachineState) (hp : s.pc = base + W (4 * 11)) {x : Nat} (hx : x < 98)
    (h6 : s.getReg .x6 = W x) :
    ∃ u, Steps im s 2 2 u ∧
      u.pc = (if 34 ≤ x then base + W (4 * 7) else base + W (4 * 13)) ∧
      u.getReg .x28 = W x + W (2 ^ 64 - 34) ∧
      u.getReg .x6 = W x ∧ u.getReg .x10 = s.getReg .x10 ∧ u.getReg .x11 = s.getReg .x11 ∧
      u.getReg .x12 = s.getReg .x12 ∧ u.getReg .x2 = s.getReg .x2 ∧
      (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lzM1Block (by decide) hc s hp
    (by simp [Result.obligs, lzM1Block.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzM1Block.res.pc.eval s =
        if (!BitVec.slt (W x + W (2 ^ 64 - 34)) 0#64) = true then 4080#64 else 4104#64 := by
      simp only [lzM1Block.res, E.eval, CmpOp.eval, BinOp.eval, h6]; rfl
    rw [hev, slt_add_neg (by omega) (by decide) (by decide)]
    by_cases h : 34 ≤ x
    · rw [if_pos h, if_pos (by simpa using h)]
      exact bv_reloc_off base (W (4 * 11)) 4080#64 (W (4 * 7)) (by decide)
    · rw [if_neg h, if_neg (by simpa using h)]
      exact bv_reloc_off base (W (4 * 11)) 4104#64 (W (4 * 13)) (by decide)
  · simp only [SymState.toState_getReg, lzM1Block.res, RegFile.get, E.eval, BinOp.eval, h6]; rfl
  · simp only [SymState.toState_getReg, lzM1Block.res, RegFile.get, E.eval, h6]
  · simp only [SymState.toState_getReg, lzM1Block.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzM1Block.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzM1Block.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzM1Block.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

theorem ordB_run {im : Image} {pc : Word} (hc : CodeAt im pc lzOrdBCode) (s : MachineState)
    (hp : s.pc = pc) :
    ∃ u, Steps im s 1 1 u ∧ u.pc = pc + W (4 * 1) ∧
      u.getReg .x10 = s.getReg .x10 + 1#64 ∧
      u.getReg .x6 = s.getReg .x6 ∧ u.getReg .x7 = s.getReg .x7 ∧
      u.getReg .x11 = s.getReg .x11 ∧ u.getReg .x12 = s.getReg .x12 ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  refine ⟨_, symRun_reloc lzOrdBBlock (by decide) hc s hp
    (by simp [Result.obligs, lzOrdBBlock.res, Oblig.all]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]
    have hev : lzOrdBBlock.res.pc.eval s = 4100#64 := by simp only [lzOrdBBlock.res, E.eval]
    rw [hev]; exact bv_reloc_eq pc _ _ rfl
  · simp only [SymState.toState_getReg, lzOrdBBlock.res, RegFile.get, E.eval, BinOp.eval]
  · simp only [SymState.toState_getReg, lzOrdBBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzOrdBBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzOrdBBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzOrdBBlock.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, lzOrdBBlock.res, RegFile.get, E.eval]
  · exact SymState.memEq_of_nil rfl s _

theorem step {im : Image} {base : Word} (hc : CodeAt im base lzLoopCode)
    {B n : Nat} (hBn : B + n ≤ MEMORY_BYTES)
    {M r w L src r' : Nat} {s : MachineState} (hhead : lzHead n M r w = some (L, src, r'))
    (hw : w ≤ n) (hp : s.pc = base) (h10 : s.getReg .x10 = W (B + r))
    (h11 : s.getReg .x11 = W (B + w)) (hb : BytesAt s B n M) :
    ∃ u k, k + 1 ≤ 6 * (r' - r) + 2 * L ∧ r < r' ∧ (r' ≤ n ∨ r' = src + L) ∧ 1 ≤ L ∧ L ≤ 256 ∧
      Steps im s k k u ∧ u.pc = base + W (4 * 17) ∧
      u.getReg .x7 = W (B + src) ∧ u.getReg .x6 = W L ∧ u.getReg .x10 = W (B + r') ∧
      u.getReg .x11 = W (B + w) ∧ u.getReg .x12 = s.getReg .x12 ∧
      u.getReg .x2 = s.getReg .x2 ∧ (∀ a, u.getMem a = s.getMem a) := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  have hc256 := byteOf_lt M r
  unfold lzHead at hhead
  split at hhead
  swap
  · cases hhead
  rename_i hr
  dsimp only at hhead
  have st1 := lbu_step hc 0 (w := 0x00054283#32) (rd := .x5) (rs := .x10) rfl rfl
    (hp.trans (BitVec.add_zero _).symm) hBn hb hr h10
  obtain ⟨h1pc, h1_5, h1r, h1mem⟩ := step_frame s (rd := .x5) (W (byteOf M r)) (by decide)
  generalize (s.setReg .x5 (W (byteOf M r))).setPC (s.pc + 4#64) = s1 at st1 h1pc h1_5 h1r h1mem
  have h1pc' : s1.pc = base + W (4 * 1) := by rw [h1pc, hp]
  obtain ⟨u1, st2, hu1pc, hu1_10, hu1_6, hu1_5, hu1_11, hu1_12, hu1_2, hu1mem⟩ :=
    d1_run (CodeAt.sub hc 1 3 (by decide)) s1 h1pc' hc256 h1_5
  have hu1_10' : u1.getReg .x10 = W (B + (r + 1)) := by
    rw [hu1_10, h1r _ (by decide), h10, bv_ofNat_add, Nat.add_assoc]
  have hu1_11' : u1.getReg .x11 = W (B + w) := by rw [hu1_11, h1r _ (by decide), h11]
  have hu1_12' : u1.getReg .x12 = s.getReg .x12 := by rw [hu1_12, h1r _ (by decide)]
  have hu1_2' : u1.getReg .x2 = s.getReg .x2 := by rw [hu1_2, h1r _ (by decide)]
  have hu1mem' : ∀ a, u1.getMem a = s.getMem a := fun a => (hu1mem a).trans (h1mem a)
  have hu1b : BytesAt u1 B n M := hb.congr hu1mem'
  split at hhead
  · -- compact match (0..157)
    rename_i hlt158
    split at hhead
    swap
    · cases hhead
    rename_i hdw
    cases hhead
    rw [if_neg (by omega), pc_add] at hu1pc
    obtain ⟨u2, st3, hu2pc, hu2_7, hu2_6, hu2_10, hu2_11, hu2_12, hu2_2, hu2mem⟩ :=
      cmp_run (CodeAt.sub hc 4 3 (by decide)) u1 hu1pc hc256 hu1_5
    rw [pc_add] at hu2pc
    obtain ⟨u3, st4, hu3pc, hu3_6, hu3_7, hu3_10, hu3_11, hu3_12, hu3_2, hu3mem⟩ :=
      m2_run (CodeAt.sub hc 15 2 (by decide)) u2 hu2pc (x := byteOf M r / 64) (a := B + w)
        (d := byteOf M r % 64) (by omega) (by omega) hu2_6 (hu2_11.trans hu1_11') hu2_7
    refine ⟨u3, 9, by omega, by omega, Or.inl (by omega), by omega, by omega,
      Steps.of_eq (((st1.trans st2).trans st3).trans st4) rfl rfl,
      by rw [hu3pc, pc_add], ?_, hu3_6, hu3_10.trans (hu2_10.trans hu1_10'), hu3_11,
      hu3_12.trans (hu2_12.trans hu1_12'), hu3_2.trans (hu2_2.trans hu1_2'),
      fun a => (hu3mem a).trans ((hu2mem a).trans (hu1mem' a))⟩
    rw [hu3_7]; congr 1; omega
  · rename_i hge158
    rw [if_pos (by omega), pc_add] at hu1pc
    have hu1_6' : u1.getReg .x6 = W (byteOf M r - 158) := by
      rw [hu1_6]; exact W_add_neg (by omega) (by omega) (by decide)
    obtain ⟨u2, st3, hu2pc, hu2_28, hu2_6, hu2_10, hu2_11, hu2_12, hu2_2, hu2mem⟩ :=
      m1_run (CodeAt.sub hc 11 2 (by decide)) u1 hu1pc (x := byteOf M r - 158) (by omega) hu1_6'
    have hu2_10' : u2.getReg .x10 = W (B + (r + 1)) := hu2_10.trans hu1_10'
    have hu2_11' : u2.getReg .x11 = W (B + w) := hu2_11.trans hu1_11'
    have hu2_12' : u2.getReg .x12 = s.getReg .x12 := hu2_12.trans hu1_12'
    have hu2_2' : u2.getReg .x2 = s.getReg .x2 := hu2_2.trans hu1_2'
    have hu2mem' : ∀ a, u2.getMem a = s.getMem a := fun a => (hu2mem a).trans (hu1mem' a)
    have hu2b : BytesAt u2 B n M := hb.congr hu2mem'
    split at hhead
    · -- ordinary 2-byte match (158..191)
      rename_i hlt192
      split at hhead
      swap
      · cases hhead
      rename_i hcond
      cases hhead
      rw [if_neg (by omega)] at hu2pc
      have st4 := lbu_step hc 13 (w := 0x00054383#32) (rd := .x7) (rs := .x10) rfl rfl
        hu2pc hBn hu2b hcond.1 hu2_10'
      obtain ⟨h4pc, h4_7, h4r, h4mem⟩ :=
        step_frame u2 (rd := .x7) (W (byteOf M (r + 1))) (by decide)
      generalize (u2.setReg .x7 (W (byteOf M (r + 1)))).setPC (u2.pc + 4#64) = s4
        at st4 h4pc h4_7 h4r h4mem
      have h4pc' : s4.pc = base + W (4 * 14) := by rw [h4pc, hu2pc]; exact pc_add base 13 1
      obtain ⟨u4, st5, hu4pc, hu4_10, hu4_6, hu4_7, hu4_11, hu4_12, hu4_2, hu4mem⟩ :=
        ordB_run (CodeAt.sub hc 14 1 (by decide)) s4 h4pc'
      rw [pc_add] at hu4pc
      obtain ⟨u5, st6, hu5pc, hu5_6, hu5_7, hu5_10, hu5_11, hu5_12, hu5_2, hu5mem⟩ :=
        m2_run (CodeAt.sub hc 15 2 (by decide)) u4 hu4pc (x := byteOf M r - 158) (a := B + w)
          (d := byteOf M (r + 1)) (by omega) (by omega)
          (hu4_6.trans ((h4r _ (by decide)).trans hu2_6))
          (hu4_11.trans ((h4r _ (by decide)).trans hu2_11')) (hu4_7.trans h4_7)
      refine ⟨u5, 10, by omega, by omega, Or.inl (by omega), by omega, by omega,
        Steps.of_eq (((((st1.trans st2).trans st3).trans st4).trans st5).trans st6) rfl rfl,
        by rw [hu5pc, pc_add], ?_, ?_, ?_, hu5_11,
        hu5_12.trans (hu4_12.trans ((h4r _ (by decide)).trans hu2_12')),
        hu5_2.trans (hu4_2.trans ((h4r _ (by decide)).trans hu2_2')),
        fun a => (hu5mem a).trans ((hu4mem a).trans ((h4mem a).trans (hu2mem' a)))⟩
      · rw [hu5_7]; congr 1; omega
      · rw [hu5_6]; congr 1; omega
      · rw [hu5_10, hu4_10, h4r _ (by decide), hu2_10', bv_ofNat_add]
        exact congrArg W (by omega)
    · -- literal run (192..255)
      rename_i hge192
      cases hhead
      rw [if_pos (by omega)] at hu2pc
      have hu2_28' : u2.getReg .x28 = W (byteOf M r - 192) := by
        rw [hu2_28, W_add_neg (by omega) (by omega) (by decide)]
        exact congrArg W (by omega)
      obtain ⟨u3, st4, hu3pc, hu3_6, hu3_7, hu3_10, hu3_11, hu3_12, hu3_2, hu3mem⟩ :=
        lit_run (CodeAt.sub hc 7 4 (by decide)) u2 hu2pc hu2_28' hu2_10'
      refine ⟨u3, 10, by omega, by omega, Or.inr rfl, by omega, by omega,
        Steps.of_eq (((st1.trans st2).trans st3).trans st4) rfl rfl,
        by rw [hu3pc, pc_add], hu3_7, ?_, ?_, hu3_11.trans hu2_11',
        hu3_12.trans hu2_12', hu3_2.trans hu2_2',
        fun a => (hu3mem a).trans (hu2mem' a)⟩
      · rw [hu3_6]; congr 1; omega
      · rw [hu3_10]; congr 1; omega
end SgC

end ShrincsGolfCandidate.S2769.Machine.Lz
