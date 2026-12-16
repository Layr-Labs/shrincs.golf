import ShrincsGolfCandidate.Match.Machine.Iface
-- Modified 2026-12-16 (Yukon, shared scan): the 43 unpack groups call one shared long-division scan; base hashsmasher420 PR 979, itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, wire loop): one 27-instruction loop stores the 133 chain slots of the verifier's unpacker; the code behind it moved down by 9,228 bytes.
set_option debug.skipKernelTC true

/-! The 133 chain slots (one loop) and five carry fields after the suffix decoder. -/

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 (Node)
open ShrincsGolfCandidate.S2795.FracCodec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8192

/-- Aligned input load from the signature base with a fixed bias. -/
def src (bias : Word) (off j : Nat) : Addr :=
  ⟨some (.reg .x8), BitVec.ofNat 64 (8 * (off / 64 + j)) - bias⟩

def digit (idx : Nat) : Addr := ⟨some (.reg .x9), BitVec.ofNat 64 (8 * idx)⟩

private def dest (chain : Bool) (i j : Nat) : Addr :=
  if chain then
    if i = 64 then ⟨none, BitVec.ofNat 64 (0x2800 + 8*j)⟩
    else ⟨some (.reg .x20), BitVec.ofNat 64 (32*i + 8*j) - (if i < 64 then 0#64 else 4096#64)⟩
  else ⟨some (.reg .x18), BitVec.ofNat 64 (144 + 16*i + 8*j)⟩

def wireLo (bias : Word) (off : Nat) : E :=
  let k := off % 64
  let low := (src bias off 0).toE.ld
  if k = 0 then low else
    .bin .or (.bin .srl low (.c (BitVec.ofNat 64 k)))
      (.bin .sll (src bias off 1).toE.ld (.c (BitVec.ofNat 64 (64-k))))

def wireHi (bias : Word) (off w : Nat) : E :=
  let k := off % 64
  let high := (src bias off 1).toE.ld
  let high := if k = 0 then high else E.bin .srl high (.c (BitVec.ofNat 64 k))
  let high := if 128 < k+w then E.bin .or high
    (.bin .sll (src bias off 2).toE.ld (.c (BitVec.ofNat 64 (64-k)))) else high
  let trim := E.c (BitVec.ofNat 64 (128-w))
  .bin .srl (.bin .sll high trim) trim

private def wireResult (chain : Bool) (i off w idx n : Nat) : Result :=
  let lo := wireLo 1024#64 off
  let d := (digit idx).toE.ld
  let shifted := E.bin .sll d (.c (BitVec.ofNat 64 (w-64)))
  let hi := E.bin .or (wireHi 1024#64 off w) shifted
  let top := E.bin .srl d (.c 7#64)
  let r := ((RegFile.init.set .x6 lo).set .x7 hi).set .x5 (if chain then top else shifted)
  let r := if chain then r.set .x28 shifted else
    if 128 < off%64+w then r.set .x28 (.bin .sll (src 1024#64 off 2).toE.ld (.c (BitVec.ofNat 64 (64-off%64))))
    else r.set .x28 (.bin .sll (src 1024#64 off 1).toE.ld (.c (BitVec.ofNat 64 (64-off%64))))
  let out := [(dest chain i 1, hi), (dest chain i 0, lo)]
  let stores := if chain then (dest chain i 2, top) :: out else out
  let rd := [Oblig.valid (src 1024#64 off 1) 8, .valid (src 1024#64 off 0) 8]
  let rd := if 128 < off%64+w then Oblig.valid (src 1024#64 off 2) 8 :: rd else rd
  let rd := Oblig.valid (digit idx) 8 :: rd
  let wr := Oblig.valid (dest chain i 1) 8 :: Oblig.valid (dest chain i 0) 8 :: rd
  let obs := if chain then (if i = 64 then rd else Oblig.valid (dest chain i 2) 8 :: wr) else wr
  ⟨⟨if chain && i == 64 then r.set .x20 (.c 0x3000#64) else r, stores, obs⟩,
    .c (0x1000#64 + BitVec.ofNat 64 (4*n)), .fuel, n, n⟩

private def wireChecked (chain : Bool) (i off w idx : Nat) (code : List (BitVec 32)) : Prop :=
  symRun {} code 0x1000#64 code.length = some (wireResult chain i off w idx code.length) ∧
  allPcIndep code = true

private def carryChecked (i : Nat) :=
  wireChecked false i (wireCarryOffset i) (wireCarryWidth i) (5+i) (wireCarryCode i)

private def part (lo hi : Word) (k : Nat) (useHigh : Prop) [Decidable useHigh] :=
  if useHigh then (lo >>> k) ||| (hi <<< (64-k)) else lo >>> k

private theorem part_bit (lo hi : Word) {k j : Nat} (hk : k < 64) (hj : j < 64)
    (useHigh : Prop) [Decidable useHigh] (h : 64 ≤ k+j → useHigh) :
    (part lo hi k useHigh).getLsbD j =
      if k+j < 64 then lo.getLsbD (k+j) else hi.getLsbD (k+j-64) := by
  unfold part
  by_cases ht : k+j < 64
  · split_ifs <;> simp [show j < 64-k by omega, hj]
  · rw [if_neg ht, if_pos (h (by omega))]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_of_ge lo _ (by omega : 64 ≤ k+j), decide_eq_true hj,
      decide_eq_false (by omega : ¬ j < 64-k), Bool.not_false, Bool.true_and, Bool.false_or,
      show j - (64-k) = k+j-64 by omega]

private theorem pair_math (a b c : Word) {k w : Nat} (hk : k < 64) (hw : 64 < w) (hu : w < 128) :
    let x := ((c ++ b) ++ a).extractLsb' k w
    let y := part b c k (128 < k+w)
    part a b k (k ≠ 0) = BitVec.ofNat 64 x.toNat ∧
    ((y <<< (128-w)) >>> (128-w)) = BitVec.ofNat 64 (x.toNat / 2^64) := by
  intro x y
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · rw [part_bit a b hk hj _ (by omega), BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and,
      ← BitVec.getLsbD, BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and,
      BitVec.getLsbD_append, BitVec.getLsbD_append, if_pos (by omega : k+j-64 < 64)]
  · rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow,
      ← BitVec.getLsbD, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases h : 64+j < w
    · simp only [show 128-w+j < 64 by omega, show ¬128-w+j < 128-w by omega,
        show 128-w+j-(128-w) = j by omega, h, show j+64 = 64+j by omega, Bool.true_and,
        decide_true, decide_false, Bool.not_false]
      rw [part_bit b c hk hj _ (by omega), BitVec.getLsbD_append, if_neg (by omega : ¬k+(64+j) < 64),
        BitVec.getLsbD_append, show k+(64+j)-64 = k+j by omega]
    · simp only [show ¬128-w+j < 64 by omega, show ¬j+64 < w by omega,
        decide_false, Bool.false_and]

theorem src_eq {s : MachineState} (bias : Word) (hs : s.getReg .x8 = 80#64 + bias) (off j : Nat) :
    (src bias off j).eval s = BitVec.ofNat 64 (80 + 8*(off/64+j)) := by
  simp only [src, Addr.eval, E.eval, hs]
  rw [BitVec.add_assoc, BitVec.add_comm bias, BitVec.sub_add_cancel]
  exact bv_ofNat_add 80 _

theorem shift_val {n : Nat} (hn : n < 64) : (BitVec.ofNat 64 n).toNat % 64 = n := by
  rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt hn]

theorem wire_pair {s : MachineState} {raw : Sig} (bias : Word) (hs : s.getReg .x8 = 80#64 + bias)
    (hr : readBuffer s 80 2754 = raw) {off w : Nat}
    (hw : 64 < w) (hu : w < 128) (hb : off+w ≤ 22032) :
    let v := (raw.extractLsb' off w).toNat
    (wireLo bias off).eval s = BitVec.ofNat 64 v ∧ (wireHi bias off w).eval s = BitVec.ofNat 64 (v / 2^64) := by
  let word := fun j => s.getMem (BitVec.ofNat 64 (80 + 8*(off/64+j)))
  have he := pair_math (word 0) (word 1) (word 2) (k := off % 64) (by omega) hw hu
  dsimp only [word] at he
  rw [sig_window hr off w (by omega) hb] at he
  have hk : off % 64 < 64 := by omega
  by_cases h : off%64 = 0
  · have hn : ¬128 < w := by omega
    simpa only [wireLo, wireHi, h, if_true, Nat.zero_add, if_neg hn, ne_eq, not_true_eq_false, if_false,
      E.eval, BinOp.eval, Addr.toE_eval, src_eq bias hs, part, BitVec.ushiftRight_zero,
      shift_val (by omega : 128-w < 64)] using he
  · by_cases h2 : 128 < off%64+w <;>
      simpa only [wireLo, wireHi, if_neg h, h2, if_true, if_false, part, if_pos h,
        E.eval, BinOp.eval, Addr.toE_eval, src_eq bias hs, shift_val hk,
        shift_val (by omega : 64-off%64 < 64), shift_val (by omega : 128-w < 64)] using he

private def base20 (i : Nat) : Word := if i ≤ 64 then 0x2000#64 else 0x3000#64
private def dst (chain : Bool) (i : Nat) : Nat := if chain then slotA i else 0x1090 + 16*i

private theorem dest_eq {s : MachineState} {chain : Bool} {i : Nat}
    (h18 : s.getReg .x18 = 0x1000#64) (h20 : chain → s.getReg .x20 = base20 i)
    (j : Nat) : (dest chain i j).eval s = BitVec.ofNat 64 (dst chain i + 8*j) := by
  cases chain
  · simp only [dest, dst, Bool.false_eq_true, if_false, Addr.eval, E.eval, h18]
    rw [show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add]
    congr 1; omega
  · by_cases hi : i = 64
    · subst i; rfl
    simp only [dest, dst, if_true, if_neg hi, Addr.eval, E.eval, h20 rfl, base20, slotA]
    by_cases h : i < 64
    · rw [if_pos h, if_pos h.le, BitVec.sub_zero]
      rw [show (0x2000#64 : Word) = BitVec.ofNat 64 0x2000 from rfl, bv_ofNat_add]
      congr 1; omega
    · rw [if_neg h, if_neg (by omega : ¬ i ≤ 64), BitVec.sub_eq_add_neg,
        BitVec.add_comm (0x3000#64 : Word), BitVec.add_assoc,
        BitVec.add_comm _ (-4096#64 + 0x3000#64), show -4096#64 + 0x3000#64 = BitVec.ofNat 64 0x2000 from rfl,
        bv_ofNat_add]
      congr 1; omega

theorem digit_eq {s : MachineState} (h9 : s.getReg .x9 = 0x4000#64) (idx : Nat) :
    (digit idx).eval s = BitVec.ofNat 64 (suffixDigitAddr idx) := by
  simp only [digit, Addr.eval, E.eval, h9]
  exact bv_ofNat_add 0x4000 _

private def fieldClob : List Reg := [.x5,.x6,.x7,.x20,.x28]

private theorem wire_run {s : MachineState} {chain : Bool} {i off w idx : Nat} {raw : Sig}
    {code : List (BitVec 32)} {pc : Word} (hcode : CodeAt verifyImage pc code)
    (hchk : wireChecked chain i off w idx code) (hp : s.pc = pc)
    (hi : i < 133) (hw : 64 < w) (hu : w < 128) (hb : off+w ≤ 22032) (hd : idx < 179)
    (hraw : readBuffer s 80 2754 = raw)
    (h8 : s.getReg .x8 = 0x450#64) (h9 : s.getReg .x9 = 0x4000#64)
    (h18 : s.getReg .x18 = 0x1000#64) (h20 : chain → s.getReg .x20 = base20 i)
    {d : Nat} (hdig : s.getMem (BitVec.ofNat 64 (suffixDigitAddr idx)) = BitVec.ofNat 64 d) :
    let v := (raw.extractLsb' off w).toNat
    let a := dst chain i
    ∃ t, Steps verifyImage s code.length code.length t ∧ t.pc = pc + BitVec.ofNat 64 (4*code.length) ∧
      RegsPreserved fieldClob s t ∧ (chain → t.getReg .x20 = base20 (i+1)) ∧
      ∀ p, t.getMem p =
        if chain ∧ p = BitVec.ofNat 64 (a+16) then BitVec.ofNat 64 d >>> 7
        else if p = BitVec.ofNat 64 (a+8) then BitVec.ofNat 64 (v / 2^64) ||| (BitVec.ofNat 64 d <<< (w-64))
        else if p = BitVec.ofNat 64 a then BitVec.ofNat 64 v else s.getMem p := by
  intro v a
  let r := wireResult chain i off w idx code.length
  have va (j : Nat) (hj : j ≤ 2) : accessValid ((src 1024#64 off j).eval s) 8 = true := by
    rw [src_eq 1024#64 h8]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  have vb (j : Nat) (hj : j ≤ 2) : accessValid ((dest chain i j).eval s) 8 = true := by
    rw [dest_eq h18 h20]
    unfold dst slotA
    split <;> exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  have vd : accessValid ((digit idx).eval s) 8 = true := by
    rw [digit_eq h9]; unfold suffixDigitAddr
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  have ho : r.obligs s := by
    simp only [r, Result.obligs, wireResult]
    split_ifs <;> simp only [Oblig.all, Oblig.holds, va 0 (by decide), va 1 (by decide), va 2 (by decide),
      vd, vb 0 (by decide), vb 1 (by decide), vb 2 (by decide), and_self]
  have st := symRun_reloc hchk.1 hchk.2 hcode s hp ho
  change Steps verifyImage s code.length code.length (r.st.toState s
    ((0x1000#64 + BitVec.ofNat 64 (4*code.length)) + (pc - 0x1000#64))) at st
  rw [bv_reloc_pc0] at st
  refine ⟨_, st, rfl, SymState.regsPreserved ?_ s _, ?_, ?_⟩
  · simp only [r, wireResult]
    split_ifs <;> rfl
  · intro hc
    subst chain
    by_cases e : i = 64
    · subst i; rfl
    simp only [SymState.toState_getReg, r, wireResult, RegFile.get, beq_iff_eq,
      e, Bool.true_and, if_false, if_true]
    change s.getReg .x20 = _
    rw [h20 rfl]
    unfold base20; split_ifs <;> first | rfl | omega
  · intro p
    have pair := wire_pair 1024#64 h8 hraw hw hu hb
    have ev : (digit idx).toE.ld.eval s = BitVec.ofNat 64 d := by
      rw [E.eval, Addr.toE_eval, digit_eq h9, hdig]
    have e0 := dest_eq h18 h20 0
    have e1 := dest_eq h18 h20 1
    have e2 := dest_eq h18 h20 2
    change (dest chain i 0).eval s = BitVec.ofNat 64 a at e0
    change (dest chain i 1).eval s = BitVec.ofNat 64 (a+8) at e1
    change (dest chain i 2).eval s = BitVec.ofNat 64 (a+16) at e2
    have ed : s.getMem ((digit idx).toE.eval s) = BitVec.ofNat 64 d := ev
    cases chain <;>
      simp only [SymState.toState_getMem, r, wireResult, Bool.false_eq_true, if_false, if_true,
        memEval, e0, e1, e2, true_and, false_and, E.eval, BinOp.eval, ed, pair.1, pair.2,
        shift_val (by omega : w-64 < 64), show (7#64 : Word).toNat % 64 = 7 from rfl, v]
private theorem or_glue {a b k : Nat} (ha : a < 2 ^ k) (hk : k < 64) : BitVec.ofNat 64 a ||| BitVec.ofNat 64 b <<< k = BitVec.ofNat 64 (a + b * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have ha' : a < 2 ^ 64 := lt_trans ha (Nat.pow_lt_pow_right (by decide) hk)
  have h1 := nat_lor_eq_add_of_shift (b := b) ha
  have h2 : (BitVec.ofNat 64 b <<< k) = BitVec.ofNat 64 (b * 2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rw [h2, ← BitVec.ofNat_or, ← h1, Nat.shiftLeft_eq]

private def countFields (c : Bool) := if c then 133 else 5
private def offset (c : Bool) (i : Nat) := if c then 91+121*i else wireCarryOffset i
private def width (c : Bool) (i : Nat) := if c then 121 else wireCarryWidth i
private def index (c : Bool) (i : Nat) := if c then 10+i else 5+i
private def fieldRange (c : Bool) : Nat × Nat :=
  if c then (0x2000,0x30a0) else (0x1090,0x10e0)

private def fieldValue (raw : Sig) (ds : List Nat) (c : Bool) (i : Nat) :=
  (raw.extractLsb' (offset c i) (width c i)).toNat + ds.getD (index c i) 0 * 2 ^ width c i

private def Stored (s : MachineState) (c : Bool) (i v : Nat) : Prop :=
  ∀ j < (if c then 3 else 2),
    s.getMem (BitVec.ofNat 64 (dst c i + 8*j)) = BitVec.ofNat 64 (v / 2^(64*j))

private def DigitsAt (s : MachineState) (ds : List Nat) :=
  ∀ i < 179, s.getMem (BitVec.ofNat 64 (suffixDigitAddr i)) = BitVec.ofNat 64 (ds.getD i 0)

private theorem store_words {s t : MachineState} {c : Bool} {i d v w : Nat}
    (hi : i < countFields c) (hw : w = 80 ∨ w = 105 ∨ w = 121)
    (hc : c → w = 121) (hv : v < 2 ^ w) (hd : d < 512)
    (hm : ∀ p, t.getMem p =
        if c ∧ p = BitVec.ofNat 64 (dst c i + 16) then BitVec.ofNat 64 d >>> 7
        else if p = BitVec.ofNat 64 (dst c i + 8) then BitVec.ofNat 64 (v / 2^64) ||| (BitVec.ofNat 64 d <<< (w-64))
        else if p = BitVec.ofNat 64 (dst c i) then BitVec.ofNat 64 v else s.getMem p) :
    Stored t c i (v + d * 2^w) ∧
    ∀ a : Word, a.toNat < dst c i ∨ dst c i + (if c then 24 else 16) ≤ a.toNat →
      t.getMem a = s.getMem a := by
  have ha : dst c i < 0x4000 := by
    cases c <;> simp only [dst, slotA, countFields, Bool.false_eq_true, if_true, if_false] at * <;> omega
  have ne {j k : Nat} (hj : j ≤ 16) (hk : k ≤ 16) (hn : j ≠ k) :
      BitVec.ofNat 64 (dst c i+j) ≠ BitVec.ofNat 64 (dst c i+k) := by
    intro he
    have := congrArg BitVec.toNat he
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
    omega
  constructor
  · intro j hj
    have h3 : j < 3 := by split at hj <;> omega
    interval_cases j
    · have h1 := ne (j := 0) (k := 16) (by decide) (by decide) (by decide)
      have h2 := ne (j := 0) (k := 8) (by decide) (by decide) (by decide)
      rw [Nat.add_zero] at h1 h2
      simp only [Nat.mul_zero, hm, h1, h2, and_false, if_false, Nat.add_zero, if_true, pow_zero, Nat.div_one]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rcases hw with rfl|rfl|rfl <;> omega
    · rw [hm, if_neg (fun h => ne (by decide) (by decide) (by decide) h.2), if_pos rfl]
      rw [or_glue (by rcases hw with rfl|rfl|rfl <;> omega) (by omega)]
      congr 1
      rcases hw with rfl|rfl|rfl <;> omega
    · have ce : c = true := by cases c <;> simp at *
      rw [hm, if_pos ⟨ce,rfl⟩, hc ce]
      rw [hc ce] at hv
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow,
        BitVec.toNat_ofNat]
      omega
  · intro a hout
    rw [hm, if_neg, if_neg, if_neg]
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hout; split at hout <;> omega
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hout; split at hout <;> omega
    · rintro ⟨rfl,rfl⟩; rw [bv_ofNat_toNat_of_lt (by omega)] at hout; simp only [if_true] at hout; omega

private theorem field_hit {c : Bool} {i : Nat} (hi : i < countFields c) :
    (fieldRange c).1 ≤ dst c i ∧ dst c i + (if c then 24 else 16) ≤ (fieldRange c).2 := by
  cases c <;> simp only [dst, slotA, fieldRange, countFields, Bool.false_eq_true, if_true, if_false] at * <;> omega

private theorem earlier {c : Bool} {i j k : Nat} (hi : i < countFields c) (hj : j < i)
    (hk : k < if c then 3 else 2) :
    (BitVec.ofNat 64 (dst c j + 8*k)).toNat < dst c i := by
  cases c <;> simp only [dst, slotA, countFields, Bool.false_eq_true, if_true, if_false] at * <;>
    rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega

theorem keep_sig {s t : MachineState} {ranges : List (Nat × Nat)}
    (hm : MemEqOutside ranges s t) (hal : ∀ r ∈ ranges, r.1 % 8 = 0 ∧ r.2 % 8 = 0)
    (hlo : ∀ r ∈ ranges, 2834 ≤ r.1) :
    readBuffer t 80 2754 = readBuffer s 80 2754 := by
  unfold readBuffer
  apply congrArg (BitVec.ofNat (8 * 2754))
  apply Finset.sum_congr rfl
  intro j hj
  rw [hm.getByte hal]
  intro rng hrng
  have hj' := Finset.mem_range.mp hj
  rw [bv_ofNat_toNat_of_lt (by omega)]
  exact .inl (by have := hlo rng hrng; omega)

private def CarriesChecked := ∀ i < 5,
  wireChecked false i (offset false i) (width false i) (index false i) (wireCarryCode i)

private theorem carries_run (checked : CarriesChecked)
    (s : MachineState) (raw : Sig) (ds : List Nat)
    (hp : s.pc = suffixPC (wireCarryStart 0)) (hr : readBuffer s 80 2754 = raw)
    (hd : DigitsAt s ds) (hd' : ∀ j < 179, ds.getD j 0 < 512)
    (h8 : s.getReg .x8 = 0x450#64) (h9 : s.getReg .x9 = 0x4000#64)
    (h18 : s.getReg .x18 = 0x1000#64) :
    ∀ i ≤ 5,
    let n := wireCarryStart i - wireCarryStart 0
    ∃ t, Steps verifyImage s n n t ∧ t.pc = suffixPC (wireCarryStart i) ∧
      RegsPreserved fieldClob s t ∧
      MemEqOutside [fieldRange false] s t ∧
      ∀ j < i, Stored t false j (fieldValue raw ds false j) := by
  intro i
  induction i with
  | zero =>
    intro _ n
    exact ⟨s, (Steps.refl s).of_eq (Nat.sub_self _).symm (Nat.sub_self _).symm, hp,
      fun _ _ => rfl, fun _ _ => rfl, by intros; omega⟩
  | succ i ih =>
    intro hi n
    obtain ⟨u, st, pu, ru, mu, old⟩ := ih (by omega)
    have hraw := (keep_sig mu (by decide) (by decide)).trans hr
    have hi5 : i < countFields false := hi
    have H : i < 133 ∧ (width false i = 80 ∨ width false i = 105 ∨ width false i = 121) ∧
        offset false i + width false i ≤ 22032 ∧ index false i < 179 := by
      change i < 5 at hi
      change i < 133 ∧ (wireCarryWidth i = 80 ∨ wireCarryWidth i = 105 ∨ wireCarryWidth i = 121) ∧
        wireCarryOffset i + wireCarryWidth i ≤ 22032 ∧ 5+i < 179
      unfold wireCarryOffset wireCarryWidth
      split_ifs <;> omega
    obtain ⟨hi', hw, hb, hj⟩ := H
    have hcode : CodeAt verifyImage (suffixPC (wireCarryStart i)) (wireCarryCode i) :=
      codeAt_wireCarry ⟨i,hi⟩
    have dg : u.getMem (BitVec.ofNat 64 (suffixDigitAddr (index false i))) =
        BitVec.ofNat 64 (ds.getD (index false i) 0) := by
      rw [mu _ (by
        intro a ha
        rw [List.mem_singleton.1 ha, bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)]
        right; unfold suffixDigitAddr
        simp only [fieldRange, Bool.false_eq_true, if_false]; omega)]
      exact hd _ hj
    obtain ⟨t, st', pt, rt, _, mt⟩ := wire_run hcode (checked i hi) pu hi' (by omega)
      (by omega) hb hj hraw ((ru _ (by decide)).trans h8) ((ru _ (by decide)).trans h9)
      ((ru _ (by decide)).trans h18) (by simp) dg
    obtain ⟨new, keep⟩ := store_words hi5 hw (by simp)
      (BitVec.isLt _) (hd' _ hj) mt
    have he : wireCarryStart (i+1) = wireCarryStart i + (wireCarryCode i).length :=
      wireCarryStart_next _
    have hl : wireCarryStart 0 ≤ wireCarryStart i := by
      suffices h : Monotone wireCarryStart from h (Nat.zero_le i)
      apply monotone_nat_of_le_succ
      intro j
      rw [wireCarryStart_next]; exact Nat.le_add_right ..
    have hn : wireCarryStart i - wireCarryStart 0 + (wireCarryCode i).length = n := by unfold n; omega
    refine ⟨t, (st.trans st').of_eq hn hn, ?_, ru.trans rt (fun _ h => h) (fun _ h => h), mu.trans ?_, ?_⟩
    · rw [pt, he, suffixPC, suffixPC, BitVec.add_assoc, bv_ofNat_add, Nat.mul_add]
    · intro a ha
      apply keep
      have := ha _ List.mem_cons_self
      have := field_hit hi5
      omega
    · intro j hj
      by_cases h : j = i
      · subst j; exact new
      intro k hk
      rw [keep _ (.inl (earlier hi5 (by omega) hk))]
      exact old j (by omega) _ hk

/-! ### The chain loop

`a0` holds the bit offset of slot `i` plus 640, `a1` the digit cursor and `s4` the slot address.
One symbolic run of the 27-instruction body is instantiated at each of the 133 iterations. -/

/-- Double-word right shift whose left shifts go through `63 - k` after a shift by one, so that
a zero shift needs no special case. -/
def wireFunnel (lo hi : Word) (k : Nat) : Word := (lo >>> k) ||| ((hi <<< 1) <<< (63 - k))

theorem wireFunnel_bit (lo hi : Word) {k j : Nat} (hk : k < 64) (hj : j < 64) :
    (wireFunnel lo hi k).getLsbD j =
      if k + j < 64 then lo.getLsbD (k + j) else hi.getLsbD (k + j - 64) := by
  unfold wireFunnel
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases ht : k + j < 64
  · rw [if_pos ht]
    by_cases h1 : j < 63 - k
    · simp only [h1, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
    · simp only [show j - (63 - k) < 1 by omega, decide_true, Bool.not_true, Bool.and_false,
        Bool.false_and, Bool.or_false]
  · rw [if_neg ht]
    simp only [BitVec.getLsbD_of_ge lo _ (by omega : 64 ≤ k + j), decide_eq_true hj,
      decide_eq_false (by omega : ¬ j < 63 - k), decide_eq_true (by omega : j - (63 - k) < 64),
      decide_eq_false (by omega : ¬ j - (63 - k) < 1), Bool.not_false, Bool.true_and,
      Bool.false_or, show j - (63 - k) - 1 = k + j - 64 by omega]

/-- The uniform formula yields the two words of a field of any width from 65 to 127 bits at
every shift, with no case split on the shift: the low word is one funnel shift, the high word a
second funnel shift cut by the shift pair `128 - w`. Three aligned words are always read. -/
theorem wireFunnel_field (a b c : Word) {k w : Nat} (hk : k < 64) (hw : 64 < w) (hu : w < 128) :
    let x := ((c ++ b) ++ a).extractLsb' k w
    wireFunnel a b k = BitVec.ofNat 64 x.toNat ∧
    ((wireFunnel b c k <<< (128-w)) >>> (128-w)) = BitVec.ofNat 64 (x.toNat / 2^64) := by
  intro x
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · rw [wireFunnel_bit a b hk hj, BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and,
      ← BitVec.getLsbD, BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and,
      BitVec.getLsbD_append, BitVec.getLsbD_append, if_pos (by omega : k+j-64 < 64)]
  · rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow,
      ← BitVec.getLsbD, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases h : 64+j < w
    · simp only [show 128-w+j < 64 by omega, show ¬128-w+j < 128-w by omega,
        show 128-w+j-(128-w) = j by omega, h, show j+64 = 64+j by omega, Bool.true_and,
        decide_true, decide_false, Bool.not_false]
      rw [wireFunnel_bit b c hk hj, BitVec.getLsbD_append, if_neg (by omega : ¬k+(64+j) < 64),
        BitVec.getLsbD_append, show k+(64+j)-64 = k+j by omega]
    · simp only [show ¬128-w+j < 64 by omega, show ¬j+64 < w by omega,
        decide_false, Bool.false_and]

/-- The word address computed from a bit offset: `srli 6` then `slli 3`. -/
theorem wirePtr_eq {n : Nat} (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n >>> 6) <<< 3) = BitVec.ofNat 64 (8 * (n / 64)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hn, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  congr 1
  omega

/-- The left-shift amount `63 - k` comes from `xori 63` on the bit offset. -/
theorem xor63_mod {n : Nat} (hn : n < 2 ^ 64) :
    ((BitVec.ofNat 64 n) ^^^ 63#64).toNat % 64 = 63 - n % 64 := by
  rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt hn]
  change (n ^^^ 63) % 2 ^ 6 = 63 - n % 2 ^ 6
  rw [Nat.xor_mod_two_pow]
  have h : n % 2 ^ 6 < 64 := Nat.mod_lt _ (by decide)
  generalize n % 2 ^ 6 = m at h ⊢
  interval_cases m <;> rfl

/-- A counted loop: `n` rounds of a body that takes `c` steps and `c` cycles, with an invariant
indexed by the round. -/
theorem steps_iterate {image : Image} (Inv : Nat → MachineState → Prop) (c n : Nat)
    (step : ∀ i < n, ∀ s, Inv i s → ∃ t, Steps image s c c t ∧ Inv (i+1) t)
    (s : MachineState) (h0 : Inv 0 s) :
    ∃ t, Steps image s (c*n) (c*n) t ∧ Inv n t := by
  have key : ∀ i ≤ n, ∃ t, Steps image s (c*i) (c*i) t ∧ Inv i t := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨s, (Steps.refl s).of_eq (Nat.mul_zero c).symm (Nat.mul_zero c).symm, h0⟩
    | succ i ih =>
      intro hi
      obtain ⟨t, st, ht⟩ := ih (by omega)
      obtain ⟨u, su, hu⟩ := step i (by omega) t ht
      exact ⟨u, (st.trans su).of_eq (Nat.mul_succ c i).symm (Nat.mul_succ c i).symm, hu⟩
  exact key n le_rfl

shrincs_block loopSetup := symRun {} wireLoopSetup (suffixPC 1141) 2
shrincs_block loopBody := symRun {} wireLoopBody (suffixPC 1143) 27

private def loopClob : List Reg := [.x5,.x6,.x7,.x10,.x11,.x20,.x28,.x29,.x30]

private def loopPtr : E := .bin .sll (.bin .srl (.reg .x10) (.c 6#64)) (.c 3#64)
private def loopFunnel (lo hi : E) : E :=
  .bin .or (.bin .srl lo (.reg .x10))
    (.bin .sll (.bin .sll hi (.c 1#64)) (.bin .xor (.reg .x10) (.c 63#64)))
private def loopW0 : E := .ld loopPtr
private def loopW1 : E := .ld (.bin .add loopPtr (.c 8#64))
private def loopW2 : E := .ld (.bin .add loopPtr (.c 16#64))
private def loopDigit : E := .ld (.bin .add (.reg .x11) (.c 1144#64))
private def loopLo : E := loopFunnel loopW0 loopW1
private def loopHi : E :=
  .bin .or (.bin .srl (.bin .sll (loopFunnel loopW1 loopW2) (.c 7#64)) (.c 7#64))
    (.bin .sll loopDigit (.c 57#64))
private def loopTop : E := .bin .srl loopDigit (.c 7#64)

private theorem loop_setup (s : MachineState) (hp : s.pc = suffixPC 1141)
    (h9 : s.getReg .x9 = 0x4000#64) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = suffixPC 1143 ∧ RegsPreserved [.x10,.x11] s t ∧
      t.getReg .x10 = BitVec.ofNat 64 731 ∧ t.getReg .x11 = BitVec.ofNat 64 0x3bd8 ∧
      ∀ a, t.getMem a = s.getMem a := by
  have st := symRun_sound loopSetup codeAt_wireLoopSetup s hp
    (by simp [Result.obligs, loopSetup.res, Oblig.all])
  have e11 : (loopSetup.res.toState s).getReg .x11 = s.getReg .x9 + (-1064#64) := rfl
  refine ⟨_, st, rfl, SymState.regsPreserved rfl s _, rfl, ?_, fun _ => rfl⟩
  rw [e11, h9]
  rfl

/-- One iteration of the chain loop at slot `i`. -/
private theorem loop_iter {s : MachineState} {raw : Sig} {i d : Nat} (hi : i < 133)
    (hp : s.pc = suffixPC 1143) (hraw : readBuffer s 80 2754 = raw)
    (h9 : s.getReg .x9 = 0x4000#64)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (731 + 121*i))
    (h11 : s.getReg .x11 = BitVec.ofNat 64 (0x3bd8 + 8*i))
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (slotA i))
    (hdig : s.getMem (BitVec.ofNat 64 (suffixDigitAddr (10+i))) = BitVec.ofNat 64 d) :
    let v := (raw.extractLsb' (91+121*i) 121).toNat
    let a := dst true i
    ∃ t, Steps verifyImage s 27 27 t ∧
      t.pc = (if i + 1 = 133 then suffixPC 1170 else suffixPC 1143) ∧
      RegsPreserved loopClob s t ∧
      t.getReg .x10 = BitVec.ofNat 64 (731 + 121*(i+1)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0x3bd8 + 8*(i+1)) ∧
      t.getReg .x20 = BitVec.ofNat 64 (slotA (i+1)) ∧
      ∀ p, t.getMem p =
        if (true : Bool) ∧ p = BitVec.ofNat 64 (a+16) then BitVec.ofNat 64 d >>> 7
        else if p = BitVec.ofNat 64 (a+8) then
          BitVec.ofNat 64 (v / 2^64) ||| (BitVec.ofNat 64 d <<< (121-64))
        else if p = BitVec.ofNat 64 a then BitVec.ofNat 64 v else s.getMem p := by
  intro v a
  have ha : a = slotA i := rfl
  have hn : 731 + 121*i < 2 ^ 64 := by omega
  -- the word pointer and the two shift amounts
  have hP : loopPtr.eval s = BitVec.ofNat 64 (80 + 8*((91+121*i)/64)) := by
    show (s.getReg .x10 >>> 6) <<< 3 = _
    rw [h10, wirePtr_eq hn]
    congr 1
    omega
  have hk : (s.getReg .x10).toNat % 64 = (91+121*i) % 64 := by
    rw [h10, bv_ofNat_toNat_of_lt hn]; omega
  have hk' : (s.getReg .x10 ^^^ 63#64).toNat % 64 = 63 - (91+121*i) % 64 := by
    rw [h10, xor63_mod hn]; omega
  have hW (j : Nat) : BitVec.ofNat 64 (80 + 8*((91+121*i)/64)) + BitVec.ofNat 64 (8*j) =
      BitVec.ofNat 64 (80 + 8*((91+121*i)/64+j)) := by
    rw [bv_ofNat_add]; congr 1; omega
  have w0 : loopW0.eval s = s.getMem (BitVec.ofNat 64 (80 + 8*((91+121*i)/64+0))) := by
    show s.getMem (loopPtr.eval s) = _
    rw [hP]; rfl
  have w1 : loopW1.eval s = s.getMem (BitVec.ofNat 64 (80 + 8*((91+121*i)/64+1))) := by
    show s.getMem (loopPtr.eval s + 8#64) = _
    rw [hP, ← hW 1]
  have w2 : loopW2.eval s = s.getMem (BitVec.ofNat 64 (80 + 8*((91+121*i)/64+2))) := by
    show s.getMem (loopPtr.eval s + 16#64) = _
    rw [hP, ← hW 2]
  have hF (lo hi : E) :
      (loopFunnel lo hi).eval s = wireFunnel (lo.eval s) (hi.eval s) ((91+121*i) % 64) := by
    show (lo.eval s >>> ((s.getReg .x10).toNat % 64)) |||
      ((hi.eval s <<< 1) <<< ((s.getReg .x10 ^^^ 63#64).toNat % 64)) = _
    rw [hk, hk']; rfl
  have hD : loopDigit.eval s = BitVec.ofNat 64 d := by
    show s.getMem (s.getReg .x11 + 1144#64) = _
    rw [h11, show (1144#64 : Word) = BitVec.ofNat 64 1144 from rfl, bv_ofNat_add,
      show 0x3bd8 + 8*i + 1144 = suffixDigitAddr (10+i) by unfold suffixDigitAddr; omega, hdig]
  -- the bit-level identity against the signature window
  let word := fun j => s.getMem (BitVec.ofNat 64 (80 + 8*((91+121*i)/64+j)))
  have math := wireFunnel_field (word 0) (word 1) (word 2) (k := (91+121*i) % 64) (w := 121)
    (by omega) (by decide) (by decide)
  dsimp only [word] at math
  rw [sig_window hraw (91+121*i) 121 (by omega) (by omega)] at math
  have eLo : loopLo.eval s = BitVec.ofNat 64 v := by
    show (loopFunnel loopW0 loopW1).eval s = _
    rw [hF, w0, w1]; exact math.1
  have eHi : loopHi.eval s =
      BitVec.ofNat 64 (v / 2^64) ||| (BitVec.ofNat 64 d <<< (121-64)) := by
    show (((loopFunnel loopW1 loopW2).eval s <<< 7) >>> 7) ||| (loopDigit.eval s <<< 57) = _
    rw [hF, w1, w2, hD]
    exact congrArg (fun x => x ||| (BitVec.ofNat 64 d <<< 57)) math.2
  have eTop : loopTop.eval s = BitVec.ofNat 64 d >>> 7 := by
    show loopDigit.eval s >>> 7 = _
    rw [hD]
  -- addresses
  have e16 : s.getReg .x20 + 16#64 = BitVec.ofNat 64 (a+16) := by
    rw [h20, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; rfl
  have e8 : s.getReg .x20 + 8#64 = BitVec.ofNat 64 (a+8) := by
    rw [h20, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; rfl
  have e0 : s.getReg .x20 + 0#64 = BitVec.ofNat 64 a := by
    rw [h20, BitVec.add_zero]; rfl
  have va (j : Nat) (hj : j ≤ 2) :
      accessValid (BitVec.ofNat 64 (80 + 8*((91+121*i)/64+j))) 8 = true :=
    accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  have vb (j : Nat) (hj : j ≤ 2) : accessValid (BitVec.ofNat 64 (a+8*j)) 8 = true := by
    rw [ha]; unfold slotA
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  have ho : loopBody.res.obligs s := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show accessValid (s.getReg .x20 + 16#64) 8 = true
      rw [e16]; exact vb 2 (by decide)
    · show accessValid (s.getReg .x20 + 8#64) 8 = true
      rw [e8]; exact vb 1 (by decide)
    · show accessValid (s.getReg .x20 + 0#64) 8 = true
      rw [e0]; exact vb 0 (by decide)
    · show accessValid (s.getReg .x11 + 1144#64) 8 = true
      rw [h11, show (1144#64 : Word) = BitVec.ofNat 64 1144 from rfl, bv_ofNat_add]
      exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
    · show accessValid (loopPtr.eval s + 16#64) 8 = true
      rw [hP, show (16#64 : Word) = BitVec.ofNat 64 (8*2) from rfl, hW 2]; exact va 2 (by decide)
    · show accessValid (loopPtr.eval s + 8#64) 8 = true
      rw [hP, show (8#64 : Word) = BitVec.ofNat 64 (8*1) from rfl, hW 1]; exact va 1 (by decide)
    · show accessValid (loopPtr.eval s + 0#64) 8 = true
      rw [hP, show (0#64 : Word) = BitVec.ofNat 64 (8*0) from rfl, hW 0]; exact va 0 (by decide)
  have st := symRun_sound loopBody codeAt_wireLoopBody s hp ho
  have hpc : (loopBody.res.toState s).pc =
      if (s.getReg .x11 + 8#64 != s.getReg .x9) = true then suffixPC 1143 else suffixPC 1170 := rfl
  have hmem : ∀ p, (loopBody.res.toState s).getMem p =
      if p = s.getReg .x20 + 16#64 then loopTop.eval s
      else if p = s.getReg .x20 + 8#64 then loopHi.eval s
      else if p = s.getReg .x20 + 0#64 then loopLo.eval s else s.getMem p := fun _ => rfl
  have r10 : (loopBody.res.toState s).getReg .x10 = s.getReg .x10 + 121#64 := rfl
  have r11 : (loopBody.res.toState s).getReg .x11 = s.getReg .x11 + 8#64 := rfl
  have r20 : (loopBody.res.toState s).getReg .x20 = s.getReg .x20 + 32#64 := rfl
  have next11 : s.getReg .x11 + 8#64 = BitVec.ofNat 64 (0x3bd8 + 8*(i+1)) := by
    rw [h11, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; congr 1
  refine ⟨_, st, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_⟩
  · rw [hpc, next11, h9]
    by_cases hl : i + 1 = 133
    · rw [if_pos hl, hl]; rfl
    · rw [if_neg hl, if_pos]
      rw [bne_iff_ne]
      intro he
      have := congrArg BitVec.toNat he
      rw [bv_ofNat_toNat_of_lt (by omega)] at this
      change 0x3bd8 + 8*(i+1) = 0x4000 at this
      omega
  · rw [r10, h10, show (121#64 : Word) = BitVec.ofNat 64 121 from rfl, bv_ofNat_add]; congr 1
  · rw [r11, next11]
  · rw [r20, h20, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, bv_ofNat_add]
    congr 1
  · intro p
    rw [hmem p, e16, e8, e0, eTop, eHi, eLo]
    by_cases h16 : p = BitVec.ofNat 64 (a+16)
    · rw [if_pos h16, if_pos ⟨rfl, h16⟩]
    · have h16' : ¬ ((true : Bool) = true ∧ p = BitVec.ofNat 64 (a+16)) := fun h => h16 h.2
      rw [if_neg h16, if_neg h16']

/-- The loop stores all 133 chain slots. -/
private theorem chains_run (s : MachineState) (raw : Sig) (ds : List Nat)
    (hp : s.pc = suffixPC 1141) (hr : readBuffer s 80 2754 = raw)
    (hd : DigitsAt s ds) (hd' : ∀ j < 179, ds.getD j 0 < 512)
    (h9 : s.getReg .x9 = 0x4000#64) (h20 : s.getReg .x20 = 0x2000#64) :
    ∃ t, Steps verifyImage s 3593 3593 t ∧ t.pc = suffixPC 1170 ∧
      RegsPreserved loopClob s t ∧ MemEqOutside [fieldRange true] s t ∧
      ∀ j < 133, Stored t true j (fieldValue raw ds true j) := by
  obtain ⟨u, su, pu, ru, u10, u11, mu⟩ := loop_setup s hp h9
  have hru : readBuffer u 80 2754 = raw :=
    (keep_sig (ranges := []) (fun a _ => mu a) (by simp) (by simp)).trans hr
  obtain ⟨t, st, pt, rt, _, _, _, mt, chains⟩ := steps_iterate
    (fun i t => t.pc = (if i = 133 then suffixPC 1170 else suffixPC 1143) ∧
      RegsPreserved loopClob u t ∧
      t.getReg .x10 = BitVec.ofNat 64 (731 + 121*i) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0x3bd8 + 8*i) ∧
      t.getReg .x20 = BitVec.ofNat 64 (slotA i) ∧
      MemEqOutside [fieldRange true] u t ∧
      ∀ j < i, Stored t true j (fieldValue raw ds true j)) 27 133
    (by
      rintro i hi' t ⟨pt, rt, t10, t11, t20, mt, old⟩
      rw [if_neg (by omega)] at pt
      have hraw := (keep_sig mt (by decide) (by decide)).trans hru
      have dg : t.getMem (BitVec.ofNat 64 (suffixDigitAddr (10+i))) =
          BitVec.ofNat 64 (ds.getD (10+i) 0) := by
        rw [mt _ (by
          intro a ha
          rw [List.mem_singleton.1 ha, bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)]
          right; unfold suffixDigitAddr
          simp only [fieldRange, if_true]; omega), mu]
        exact hd _ (by omega)
      obtain ⟨w, sw, pw, rw', w10, w11, w20, mw⟩ := loop_iter hi' pt hraw
        ((rt _ (by decide)).trans ((ru _ (by decide)).trans h9)) t10 t11 t20 dg
      obtain ⟨new, keep⟩ := store_words (c := true) (i := i) (w := 121) hi' (.inr (.inr rfl))
        (fun _ => rfl) (BitVec.isLt _) (hd' _ (by omega)) mw
      refine ⟨w, sw, pw, rt.trans rw' (fun _ h => h) (fun _ h => h), w10, w11, w20,
        mt.trans ?_, ?_⟩
      · intro a ha
        apply keep
        have := ha _ List.mem_cons_self
        have := field_hit (c := true) hi'
        omega
      · intro j hj
        by_cases h : j = i
        · subst j; exact new
        intro k hk
        rw [keep _ (.inl (earlier (c := true) hi' (by omega) hk))]
        exact old j (by omega) _ hk)
    u ⟨pu, fun _ _ => rfl, u10, u11, (ru _ (by decide)).trans h20, fun _ _ => rfl,
      by intros; omega⟩
  rw [if_pos rfl] at pt
  refine ⟨t, su.trans st, pt, ru.trans rt (by decide) (fun _ h => h), ?_, chains⟩
  intro a ha
  rw [mt a ha, mu]

open ShrincsGolfCandidate.S2795 (nodeLo0 nodeLo1 nodeHiBit)

private theorem node_words {x : Nat} (hx : x < 2 ^ 129) : nodeLo0 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x % 2 ^ 64) ∧
    nodeLo1 (BitVec.ofNat 129 x) = BitVec.ofNat 64 (x / 2 ^ 64) ∧ nodeHiBit (BitVec.ofNat 129 x) = x / 2 ^ 128 := by
  have e : (BitVec.ofNat 129 x).toNat = x := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0, BitVec.extractLsb'_toNat, e, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1, BitVec.extractLsb'_toNat, e, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  · rw [nodeHiBit, ← BitVec.testBit_toNat, e, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega

private theorem stored_node {s : MachineState} {raw : Sig} {ds : List Nat} {i : Nat}
    (h : Stored s true i (fieldValue raw ds true i)) (hd : ds.getD (10+i) 0 < 256) :
    NodeAt s (BitVec.ofNat 64 (slotA i)) ((rawFields raw ds).chains i) := by
  let v := fieldValue raw ds true i
  have hv : v < 2 ^ 129 := by
    have := (raw.extractLsb' (91+121*i) 121).isLt
    change (raw.extractLsb' (91+121*i) 121).toNat + ds.getD (10+i) 0 * 2^121 < 2^129
    omega
  obtain ⟨a,b,c⟩ := node_words hv
  change NodeAt _ _ (BitVec.ofNat 129 v)
  rw [NodeAt, a,b,c, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
    show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_add]
  refine ⟨(h 0 (by decide)).trans ?_, h 1 (by decide), h 2 (by decide)⟩
  rw [Nat.mul_zero, pow_zero, Nat.div_one]
  change BitVec.ofNat 64 v = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

private theorem stored_pair {s : MachineState} {i v : Nat} (h : Stored s false i v) :
    W2At s (BitVec.ofNat 64 (0x1090 + 16*i)) v := by
  rw [W2At, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
  refine ⟨?_, h 1 (by decide)⟩
  simpa only [dst, Bool.false_eq_true, if_false, Nat.mul_zero, Nat.add_zero, pow_zero, Nat.div_one] using h 0 (by decide)

private theorem rad_bounds (i : Nat) (hi : i < 179) :
    smallRad.getD i 0 < 512 ∧ (10 ≤ i → smallRad.getD i 0 < 256) := by
  by_cases h : i < 10
  · interval_cases i <;> decide
  have hm : smallRad.getD i 0 ∈ smallRad.drop 10 := by
    have hb : i-10 < (smallRad.drop 10).length := by rw [List.length_drop, smallRad_length]; omega
    rw [List.getD_eq_getElem?_getD, show i = 10 + (i-10) by omega, ← List.getElem?_drop,
      List.getElem?_eq_getElem hb, Option.getD_some]
    exact List.getElem_mem _
  have H : ∀ x ∈ smallRad.drop 10, x < 256 := by decide +kernel
  have := H _ hm
  omega

private def returnCode := [0x00100513#32, 0x00008067#32]
shrincs_block returnBlock := symRun {} returnCode (suffixPC 1244) 2

private theorem do_return (s : MachineState) (hp : s.pc = suffixPC (wireCarryStart 5)) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 1#64 ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have he : wireCarryStart 5 = 1244 := by decide +kernel
  have hc := codeAt_wireReturn
  rw [he] at hc
  rw [he] at hp
  have st := symRun_sound returnBlock hc s hp (by simp [Result.obligs, returnBlock.res, Oblig.all])
  exact ⟨_, st, rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

private def unpackRanges : List (Nat × Nat) :=
  [(0x1060, 0x1070), (0x1090, 0x10e0), (0x1a20, 0x1a48),
    (0x2000, 0x30a0), (0x4000, 0x4598), (0x5000, 0x5098)]

private theorem unpack_frame {s t : MachineState} {rs : List (Nat × Nat)}
    (hm : MemEqOutside rs s t) (h : ∀ r ∈ rs, r ∈ unpackRanges) :
    MemEqOutside unpackRanges s t := hm.mono fun _ ha r hr => ha r (h r hr)

private theorem unpack_good (hd : CarriesChecked)
    (s : MachineState) (raw : Sig) (p : ParsedSig)
    (hpc : s.pc = VF_PC_unpack_sig) (hro : RodataAt s) (hraw : readBuffer s 80 2754 = raw)
    (hp : decodeSig raw = some p) :
    ∃ t, Steps verifyImage s 9915 15795 t ∧ RegsPreserved allClob s t ∧
      MemEqOutside unpackRanges s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 1#64 ∧
      ∃ ds, decodeChecked smallRad (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat = some ds ∧
        RawSigAt t (rawFields raw ds) := by
  obtain ⟨u, ds, st, pu, ru, ra, h8, h9, h18, h20, mu, hr, dec, salt, digs, nonce⟩ :=
    unpack_before_chains s raw p hpc hraw hro hp
  obtain ⟨len, valid⟩ := (valid_iff_getD _ _).mp (encode_of_decodeChecked dec).2
  rw [smallRad_length] at len
  have du : DigitsAt u ds := by
    intro i hi
    simpa only [Nat.zero_add] using digs i (by omega)
  have bd : ∀ i < 179, ds.getD i 0 < 512 :=
    fun i hi => (valid i (by omega)).trans (rad_bounds i hi).1
  obtain ⟨v, stv, pv, rv, mv, chains⟩ := chains_run u raw ds pu hr du bd h9 h20
  have dv : DigitsAt v ds := by
    intro i hi
    rw [mv _ (by
      intro r hr
      rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)]
      right; change 0x30a0 ≤ _; unfold suffixDigitAddr; omega)]
    exact du i hi
  have n₁ : wireCarryStart 0 = 1170 := by decide +kernel
  have n₂ : wireCarryStart 5 = 1244 := by decide +kernel
  rw [← n₁] at pv
  obtain ⟨w, stw, pw, rw', mw, pairs⟩ :=
    carries_run hd v raw ds pv ((keep_sig mv (by decide) (by decide)).trans hr) dv bd
      ((rv _ (by decide)).trans h8) ((rv _ (by decide)).trans h9) ((rv _ (by decide)).trans h18)
      5 le_rfl
  obtain ⟨t, stt, pt, ok, rt, mt⟩ := do_return w pw
  rw [n₁, n₂] at stw
  have r : RegsPreserved allClob s w :=
    (ru.trans (c := allClob) rv (fun _ h => h) (by decide)).trans rw' (fun _ h => h) (by decide)
  have frame : MemEqOutside unpackRanges u t :=
    (unpack_frame mv (by decide)).trans ((unpack_frame mw (by decide)).trans (fun a _ => mt a))
  have keep (a : Word) (ha : a.toNat < 0x1090 ∨ 0x10e0 ≤ a.toNat)
      (hb : a.toNat < 0x2000 ∨ 0x30a0 ≤ a.toNat) : t.getMem a = u.getMem a := by
    rw [mt, mw _ (by intro r hr; rw [List.mem_singleton.1 hr]; exact ha),
      mv _ (by intro r hr; rw [List.mem_singleton.1 hr]; exact hb)]
  refine ⟨t, ((st.trans stv).trans stw).trans stt, r.trans rt (fun _ h => h) (by decide),
    (unpack_frame mu (by decide)).trans frame, ?_, ok, ds, dec, ?_⟩
  · rw [pt, rw' .x1 (by decide), rv .x1 (by decide), ra]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [W2At, keep _ (by decide) (by decide), keep _ (by decide) (by decide)]
    exact salt
  · intro i hi
    rw [keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact du i hi
  · intro i hi
    rw [keep _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact nonce i hi
  · intro i hi
    apply stored_node
    · intro k hk
      change k < 3 at hk
      rw [mt, mw _ (by
        intro r hr
        rw [List.mem_singleton.1 hr]
        change  _ < 0x1090 ∨ 0x10e0 ≤ _
        right
        simp only [dst, if_true, slotA]
        rw [bv_ofNat_toNat_of_lt (by omega)]
        omega)]
      exact chains i hi k hk
    · exact (valid _ (by omega)).trans ((rad_bounds _ (by omega)).2 (by omega))
  · exact stored_pair (i := 0) (v := fieldValue raw ds false 0)
      (fun j hj => (mt _).trans (pairs 0 (by decide) j hj))
  · intro l
    have pair := stored_pair (s := t) (i := l.val+1) (v := fieldValue raw ds false (l.val+1))
      (fun j hj => (mt _).trans (pairs _ (by omega) j hj))
    rw [show 0x1090 + 16*(l.val+1) = 0x10a0 + 16*l.val by omega] at pair
    simp only [fieldValue, offset, width, index, Bool.false_eq_true, if_false, wireCarryOffset,
      wireCarryWidth, Nat.succ_ne_zero, Nat.add_sub_cancel, show 5+(l.val+1) = 6+l.val by omega] at pair
    exact pair
private theorem carries_checked (i : Fin 5) : carryChecked i.val := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

/-- The relocated unpacker rejects malformed salts or suffixes and otherwise installs
the salt, all 179 digits, nonces, chain nodes and authentication quotients. -/
theorem unpack_spec : UnpackSpec := by
  intro s raw hpc hro hraw
  cases e : decodeSig raw with
  | none =>
    by_cases hs : (raw.extractLsb' OFF_SALT SALT_BITS).toNat < SALT_P
    · have bad : ¬ (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat < smallRad.prod := by
        intro h
        unfold decodeSig at e
        dsimp only at e
        rw [if_pos hs, decodeChecked, if_pos h] at e
        cases e
      obtain ⟨u, st, pu, ru, _, _, _, _, hb, mu, _, hl, _⟩ :=
        unpack_suffix_prefix s raw hpc hraw hro hs
      obtain ⟨t, st', pt, rt, mt⟩ :=
        suffix_check_wire u (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat (BitVec.isLt _) pu hb hl
      rw [if_neg bad] at st' pt
      exact ⟨t, 6236, 12116, by decide, by decide, st.trans st',
        ru.trans rt (fun _ h => h) (by decide),
        (unpack_frame mu (by decide)).trans (fun a _ => mt a), pt⟩
    · obtain ⟨_, t, st, pt, rt, mt⟩ := unpack_salt_reject s raw hpc hraw (Nat.le_of_not_gt hs)
      exact ⟨t, 16, 16, by decide, by decide, st, rt, unpack_frame mt (by decide), pt⟩
  | some p =>
    obtain ⟨t, st, rt, mt, pt, ok, post⟩ :=
      unpack_good (fun i hi => carries_checked ⟨i,hi⟩) s raw p hpc hro hraw e
    exact ⟨t, 9915, 15795, by decide, le_rfl, st, rt, mt, pt, ok, post⟩

end ShrincsGolfCandidate.S2769.Machine.Survive
