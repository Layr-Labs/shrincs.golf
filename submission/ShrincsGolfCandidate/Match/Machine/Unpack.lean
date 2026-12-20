-- Modified 2026-12-19 (Yukon, verify VS): the field code sits 103 words lower (unpack words 70..132); the unpacker takes 11,617 steps / 17,563 cycles on a well-formed signature.
-- Modified 2026-12-19 (Yukon, verify VT): the five unrolled tail fields run through the field loop, which takes its mask shift, info shift and slot stride from x10, x31, x22 and returns through x30; one induction over all 138 fields (three calls); the unpacker takes 217 more cycles (11,267 steps, 17,213 cycles) and writes 0x1090..0x10e8 (the last quotient pass stores a zero word at 0x10e0).
-- Modified 2026-12-16 (Yukon, digit calls): follow the digit calls; the field code sits 122 words lower and the unpacker takes 223 more cycles.
-- Modified 2026-12-16 (Yukon, scan loop): follow the scan loop; the field code sits two words lower and the unpacker takes 1,091 more cycles.
-- Modified 2026-12-16 (Yukon, limb loop): follow the limb-copy loop; the field code sits 250 words lower and the unpacker saves 88 cycles.
-- Modified 2026-12-16 (Yukon, group loop): follow the shorter suffix decoder; the field code sits 580 words lower and the unpacker saves 26 cycles.
-- Modified 2026-12-16 by PiHiker. Place the shared scan after the unpack return to remove one jump, as in PR 981.
-- Modified 2026-12-16 by PiHiker. Read all 133 chain fields with one counted loop.
-- Modified 2026-12-16 by PiHiker for the common path reader.
-- Modified 2026-12-16 by PiHiker. Account for the shared scan on both paths.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.Iface

/-! The 133 chain slots and five carry fields after the suffix decoder. -/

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

private theorem pair_math (a b c : Word) {k w : Nat} (hk : k < 64) (hw : 64 < w) (hu : w < 128)
    (useLo useHi : Prop) [Decidable useLo] [Decidable useHi]
    (l : k ≠ 0 → useLo) (r : 128 < k+w → useHi) :
    let x := ((c ++ b) ++ a).extractLsb' k w
    let y := part b c k useHi
    part a b k useLo = BitVec.ofNat 64 x.toNat ∧
    ((y <<< (128-w)) >>> (128-w)) = BitVec.ofNat 64 (x.toNat / 2^64) := by
  intro x y
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · rw [part_bit a b hk hj _ (fun x => l (by omega)), BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and,
      ← BitVec.getLsbD, BitVec.getLsbD_extractLsb', decide_eq_true (by omega), Bool.true_and,
      BitVec.getLsbD_append, BitVec.getLsbD_append, if_pos (by omega : k+j-64 < 64)]
  · rw [BitVec.getLsbD_ofNat, decide_eq_true hj, Bool.true_and, Nat.testBit_div_two_pow,
      ← BitVec.getLsbD, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    by_cases h : 64+j < w
    · simp only [show 128-w+j < 64 by omega, show ¬128-w+j < 128-w by omega,
        show 128-w+j-(128-w) = j by omega, h, show j+64 = 64+j by omega, Bool.true_and,
        decide_true, decide_false, Bool.not_false]
      rw [part_bit b c hk hj _ (fun x => r (by omega)), BitVec.getLsbD_append, if_neg (by omega : ¬k+(64+j) < 64),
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


/-- A three-word window used by the shared path decoder. Splitting the
left shift avoids a masked shift by 64 on an aligned field. -/
def pathPart (off j : Nat) : E :=
  let a := (src 2048#64 off j).toE.ld
  let b := (src 2048#64 off (j+1)).toE.ld
  .bin .or (.bin .srl a (.c (BitVec.ofNat 64 (off%64))))
    (.bin .sll (.bin .sll b (.c 1#64)) (.c (BitVec.ofNat 64 (63-off%64))))

def pathHigh (off w : Nat) : E :=
  let trim := E.c (BitVec.ofNat 64 (128-w))
  .bin .srl (.bin .sll (pathPart off 1) trim) trim

theorem path_pair {s : MachineState} {raw : Sig} (hs : s.getReg .x8 = 0x850#64)
    (hr : readBuffer s 80 2754 = raw) {off w : Nat}
    (hw : 64 < w) (hu : w < 128) (hb : off+w ≤ 22032) :
    let v := (raw.extractLsb' off w).toNat
    (pathPart off 0).eval s = BitVec.ofNat 64 v ∧
    (pathHigh off w).eval s = BitVec.ofNat 64 (v / 2^64) := by
  let word := fun j => s.getMem (BitVec.ofNat 64 (80 + 8*(off/64+j)))
  have he := pair_math (word 0) (word 1) (word 2) (k := off%64) (by omega) hw hu
    True True (fun _ => trivial) (fun _ => trivial)
  dsimp only [word] at he
  rw [sig_window hr off w (by omega) hb] at he
  have hshift (x : Word) : (x <<< (1 : Nat)) <<< (63-off%64) = x <<< (64-off%64) := by
    rw [← BitVec.shiftLeft_add, show 1 + (63-off%64) = 64-off%64 by omega]
  simpa only [pathPart, pathHigh, E.eval, BinOp.eval, Addr.toE_eval, src_eq 2048#64 hs,
    shift_val (by omega : off%64 < 64), shift_val (by omega : 63-off%64 < 64),
    shift_val (by omega : 128-w < 64), show (1#64).toNat % 64 = 1 from rfl,
    hshift, part, if_true, Nat.add_zero, show (1:Nat)+1 = 2 from rfl] using he

theorem digit_eq {s : MachineState} (h9 : s.getReg .x9 = 0x4000#64) (idx : Nat) :
    (digit idx).eval s = BitVec.ofNat 64 (suffixDigitAddr idx) := by
  simp only [digit, Addr.eval, E.eval, h9]
  exact bv_ofNat_add 0x4000 _


private theorem or_glue {a b k : Nat} (ha : a < 2 ^ k) (hk : k < 64) : BitVec.ofNat 64 a ||| BitVec.ofNat 64 b <<< k = BitVec.ofNat 64 (a + b * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have ha' : a < 2 ^ 64 := lt_trans ha (Nat.pow_lt_pow_right (by decide) hk)
  have h1 := nat_lor_eq_add_of_shift (b := b) ha
  have h2 : (BitVec.ofNat 64 b <<< k) = BitVec.ofNat 64 (b * 2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rw [h2, ← BitVec.ofNat_or, ← h1, Nat.shiftLeft_eq]


/-! ### Yukon VT: one field loop for all 138 fields

Field `j`: the 133 chain fields (`j < 133`, 121 bits), the 80-bit top quotient (`j = 133`) and the four 105-bit
carried quotients (`j = 134 .. 137`).  The loop at `suffixPC 104` reads the field at bit x12 from the 128-bit
window, keeps 128 - x10 bits, puts the digit at x13 above them at bit x31, stores three words at x20 and
advances x12 by 128 - x10, x13 by 8 and x20 by x22; it returns through x30 when x13 reaches x15.  The third
store of a quotient field writes zero into the next slot (the next field or 0x10e0). -/

private def fOff (j : Nat) : Nat := if j ≤ 133 then 91 + 121*j else 16264 + 105*(j-134)
private def fWidth (j : Nat) : Nat := if j < 133 then 121 else if j = 133 then 80 else 105
private def fDigit (j : Nat) : Nat := if j < 133 then 10+j else j-128
private def fDst (j : Nat) : Nat := if j < 133 then slotA j else 0x1090 + 16*(j-133)
private def fStride (j : Nat) : Nat := if j < 133 then 32 else 16
private def fEnd (j : Nat) : Nat := if j < 133 then 0x4478 else if j = 133 then 0x4030 else 0x4050
private def fRet (j : Nat) : Nat := if j < 133 then 91 else if j = 133 then 98 else 102
private def fLast (j : Nat) : Bool := j == 132 || j == 133 || j == 137
private def fNext (j : Nat) : Word := if fLast j then suffixPC 132 else suffixPC 104

private def fieldValue (raw : Sig) (ds : List Nat) (j : Nat) :=
  (raw.extractLsb' (fOff j) (fWidth j)).toNat + ds.getD (fDigit j) 0 * 2 ^ fWidth j

private def StoredF (s : MachineState) (j v : Nat) : Prop :=
  ∀ k < (if fWidth j = 121 then 3 else 2),
    s.getMem (BitVec.ofNat 64 (fDst j + 8*k)) = BitVec.ofNat 64 (v / 2^(64*k))

private def DigitsAt (s : MachineState) (ds : List Nat) :=
  ∀ i < 179, s.getMem (BitVec.ofNat 64 (suffixDigitAddr i)) = BitVec.ofNat 64 (ds.getD i 0)

private theorem fWidth_cases (j : Nat) : fWidth j = 80 ∨ fWidth j = 105 ∨ fWidth j = 121 := by
  unfold fWidth; split_ifs <;> simp

private theorem fDst_le {j : Nat} (hj : j < 138) : fDst j + 24 ≤ 0x30a0 := by
  unfold fDst slotA; split_ifs <;> omega

private theorem store_words {s t : MachineState} {a d v w : Nat} (ha : a + 24 ≤ 0x30a0)
    (hw : w = 80 ∨ w = 105 ∨ w = 121) (hv : v < 2 ^ w) (hd : d < 512)
    (hm : ∀ p, t.getMem p =
        if p = BitVec.ofNat 64 (a + 16) then BitVec.ofNat 64 d >>> (128 - w)
        else if p = BitVec.ofNat 64 (a + 8) then BitVec.ofNat 64 (v / 2^64) ||| (BitVec.ofNat 64 d <<< (w-64))
        else if p = BitVec.ofNat 64 a then BitVec.ofNat 64 v else s.getMem p) :
    (∀ k < (if w = 121 then 3 else 2),
      t.getMem (BitVec.ofNat 64 (a + 8*k)) = BitVec.ofNat 64 ((v + d * 2^w) / 2^(64*k))) ∧
    ∀ q : Word, q.toNat < a ∨ a + 24 ≤ q.toNat → t.getMem q = s.getMem q := by
  have ne {x y : Nat} (hx : x ≤ 16) (hy : y ≤ 16) (hn : x ≠ y) :
      BitVec.ofNat 64 (a+x) ≠ BitVec.ofNat 64 (a+y) := by
    intro he
    have := congrArg BitVec.toNat he
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
    omega
  constructor
  · intro k hk
    have h3 : k < 3 := by split at hk <;> omega
    interval_cases k
    · have h1 := ne (x := 0) (y := 16) (by decide) (by decide) (by decide)
      have h2 := ne (x := 0) (y := 8) (by decide) (by decide) (by decide)
      rw [Nat.add_zero] at h1 h2
      simp only [Nat.mul_zero, Nat.add_zero, hm, h1, h2, if_false, if_true, pow_zero, Nat.div_one]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rcases hw with rfl|rfl|rfl <;> omega
    · rw [show a + 8*1 = a + 8 by omega, hm, if_neg (ne (by decide) (by decide) (by decide)), if_pos rfl,
        or_glue (by rcases hw with rfl|rfl|rfl <;> omega) (by omega)]
      congr 1
      rcases hw with rfl|rfl|rfl <;> omega
    · have h121 : w = 121 := by
        by_contra h
        rw [if_neg h] at hk
        omega
      subst h121
      rw [show a + 8*2 = a + 16 by omega, hm, if_pos rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow,
        BitVec.toNat_ofNat]
      omega
  · intro q hout
    rw [hm, if_neg, if_neg, if_neg]
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hout; omega
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hout; omega
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hout; omega

/-- The words of an earlier field lie below the next field's 24-byte write window, or (chain fields
against quotient fields) above it. -/
private theorem earlier {j j' k : Nat} (hj : j < 138) (hj' : j' < j)
    (hk : k < if fWidth j' = 121 then 3 else 2) :
    (BitVec.ofNat 64 (fDst j' + 8*k)).toNat < fDst j ∨
      fDst j + 24 ≤ (BitVec.ofNat 64 (fDst j' + 8*k)).toNat := by
  have hk3 : k < 3 := by split at hk <;> omega
  rw [bv_ofNat_toNat_of_lt (by unfold fDst slotA; split_ifs <;> omega)]
  unfold fWidth at hk
  unfold fDst slotA
  split_ifs at hk ⊢ <;> omega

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

private def chainPiece (off j : Nat) : E :=
  let srcAt (k : Nat) := E.ld (.c (BitVec.ofNat 64 (80 + 8*(off/64+k))))
  let cur := BitVec.ofNat 64 off
  .bin .or (.bin .srl (srcAt j) (.c cur))
    (.bin .sll (.bin .sll (srcAt (j+1)) (.c 1#64)) (.c (cur ^^^ 63#64)))

private def fieldHigh (off m : Nat) : E :=
  .bin .srl (.bin .sll (chainPiece off 1) (.c (BitVec.ofNat 64 m))) (.c (BitVec.ofNat 64 m))

/-- The loop's registers for field `j`: cursors x12, x13, x20 and the call parameters x15, x10, x31, x22, x30. -/
private def FieldAt (s : MachineState) (j : Nat) : Prop :=
  s.getReg .x12 = BitVec.ofNat 64 (fOff j) ∧ s.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr (fDigit j)) ∧
    s.getReg .x15 = BitVec.ofNat 64 (fEnd j) ∧ s.getReg .x20 = BitVec.ofNat 64 (fDst j) ∧
    s.getReg .x10 = BitVec.ofNat 64 (128 - fWidth j) ∧ s.getReg .x31 = BitVec.ofNat 64 (fWidth j - 64) ∧
    s.getReg .x22 = BitVec.ofNat 64 (fStride j) ∧ s.getReg .x30 = suffixPC (fRet j)

private def fieldSeed (j : Nat) : SymState :=
  let r := RegFile.init.set .x12 (.c (BitVec.ofNat 64 (fOff j)))
  let r := r.set .x13 (.c (BitVec.ofNat 64 (suffixDigitAddr (fDigit j))))
  let r := (r.set .x15 (.c (BitVec.ofNat 64 (fEnd j)))).set .x20 (.c (BitVec.ofNat 64 (fDst j)))
  let r := (r.set .x10 (.c (BitVec.ofNat 64 (128 - fWidth j)))).set .x31 (.c (BitVec.ofNat 64 (fWidth j - 64)))
  ⟨(r.set .x22 (.c (BitVec.ofNat 64 (fStride j)))).set .x30 (.c (suffixPC (fRet j))), [], []⟩

private theorem fieldSeed_eq {j : Nat} {s : MachineState} (hp : s.pc = suffixPC 104) (h : FieldAt s j) :
    (fieldSeed j).toState s (suffixPC 104) = s := by
  obtain ⟨a,b,c,d,e,f,g,k⟩ := h
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext x
  cases x <;> first | rfl | exact a.symm | exact b.symm | exact c.symm | exact d.symm | exact e.symm | exact f.symm | exact g.symm | exact k.symm

private def loopClob : List Reg :=
  [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x15,.x16,.x17,.x20,.x22,.x28,.x30,.x31]

private def fieldResult (j : Nat) (rf : RegFile) : Result :=
  let a := fDst j
  let m := 128 - fWidth j
  let d := E.ld (.c (BitVec.ofNat 64 (suffixDigitAddr (fDigit j))))
  let h := E.bin .or (fieldHigh (fOff j) m) (.bin .sll d (.c (BitVec.ofNat 64 (fWidth j - 64))))
  let out : SymMem := [
    (⟨none, BitVec.ofNat 64 (a+16)⟩, .bin .srl d (.c (BitVec.ofNat 64 m))),
    (⟨none, BitVec.ofNat 64 (a+8)⟩, h),
    (⟨none, BitVec.ofNat 64 a⟩, chainPiece (fOff j) 0)]
  ⟨⟨rf, out, []⟩, .c (fNext j), .branch, 28, 28⟩

/-- Each pass is checked with arbitrary initial RAM. The two window shift amounts are masked by the
RV64 instructions themselves, even at k = 0. -/
private def FieldOK (j : Nat) : Prop :=
  ∃ rf, symRunAux {} wireFieldLoop (suffixPC 104) 28 (fieldSeed j) = some (fieldResult j rf) ∧
    regFilePreserved loopClob rf = true ∧
    rf.get .x12 = .c (BitVec.ofNat 64 (fOff (j+1))) ∧
    rf.get .x13 = .c (BitVec.ofNat 64 (suffixDigitAddr (fDigit j) + 8)) ∧
    rf.get .x20 = .c (BitVec.ofNat 64 (fDst j + fStride j)) ∧
    rf.get .x15 = .c (BitVec.ofNat 64 (fEnd j)) ∧
    rf.get .x10 = .c (BitVec.ofNat 64 (128 - fWidth j)) ∧
    rf.get .x31 = .c (BitVec.ofNat 64 (fWidth j - 64)) ∧
    rf.get .x22 = .c (BitVec.ofNat 64 (fStride j)) ∧
    rf.get .x30 = .c (suffixPC (fRet j)) ∧
    (BitVec.ofNat 64 (fOff j)).toNat % 64 = fOff j % 64 ∧
    (BitVec.ofNat 64 (fOff j) ^^^ 63#64).toNat % 64 = 63 - fOff j % 64

set_option maxHeartbeats 12000000 in
private theorem field_checked (j : Fin 138) : FieldOK j.val := by
  fin_cases j <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem field_pair {s : MachineState} {raw : Sig} (hr : readBuffer s 80 2754 = raw)
    {off w : Nat} (hw : 64 < w) (hu : w < 128) (hb : off+w ≤ 22032)
    (k : (BitVec.ofNat 64 off).toNat % 64 = off % 64)
    (l : (BitVec.ofNat 64 off ^^^ 63#64).toNat % 64 = 63 - off % 64) :
    let v := (raw.extractLsb' off w).toNat
    (chainPiece off 0).eval s = BitVec.ofNat 64 v ∧
    (fieldHigh off (128-w)).eval s = BitVec.ofNat 64 (v / 2^64) := by
  let word := fun j => s.getMem (BitVec.ofNat 64 (80 + 8*(off/64+j)))
  have he := pair_math (word 0) (word 1) (word 2) (k := off%64) (w := w)
    (by omega) hw hu True True (fun _ => trivial) (fun _ => trivial)
  dsimp only [word] at he
  rw [sig_window hr off w (by omega) hb] at he
  have hshift (x : Word) : (x <<< (1 : Nat)) <<< (63-off%64) = x <<< (64-off%64) := by
    rw [← BitVec.shiftLeft_add, show 1 + (63-off%64) = 64-off%64 by omega]
  simpa only [chainPiece, fieldHigh, E.eval, BinOp.eval, k, l,
    show (1#64).toNat % 64 = 1 from rfl, shift_val (by omega : 128-w < 64),
    hshift, part, if_true, Nat.add_zero, show (1:Nat)+1 = 2 from rfl] using he

private theorem field_bounds {j : Nat} (hj : j < 138) :
    fOff j + fWidth j ≤ 22032 ∧ fDigit j < 179 ∧ (j < 133 → fDigit j = 10 + j) := by
  unfold fOff fWidth fDigit; split_ifs <;> omega

private theorem field_step {s : MachineState} {j : Nat} {raw : Sig} {d : Nat}
    (hj : j < 138) (hp : s.pc = suffixPC 104) (hs : FieldAt s j) (hraw : readBuffer s 80 2754 = raw)
    (hd : s.getMem (BitVec.ofNat 64 (suffixDigitAddr (fDigit j))) = BitVec.ofNat 64 d) (hd' : d < 512) :
    let v := (raw.extractLsb' (fOff j) (fWidth j)).toNat
    ∃ t, Steps verifyImage s 28 28 t ∧ t.pc = fNext j ∧
      t.getReg .x12 = BitVec.ofNat 64 (fOff (j+1)) ∧
      t.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr (fDigit j) + 8) ∧
      t.getReg .x20 = BitVec.ofNat 64 (fDst j + fStride j) ∧
      t.getReg .x15 = s.getReg .x15 ∧ t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x31 = s.getReg .x31 ∧
      t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x30 = s.getReg .x30 ∧
      RegsPreserved loopClob s t ∧ StoredF t j (v + d * 2^fWidth j) ∧
      ∀ a : Word, a.toNat < fDst j ∨ fDst j + 24 ≤ a.toNat → t.getMem a = s.getMem a := by
  intro v
  obtain ⟨rf, hc, hregs, r12, r13, r20, r15, r10, r31, r22, r30, k, l⟩ := field_checked ⟨j, hj⟩
  let r := fieldResult j rf
  have run := (symRunAux_sound {} verifyImage s _ _ _ _ _ hc codeAt_wireLoop
    (by simp [fieldResult])).1
  change Steps verifyImage ((fieldSeed j).toState s (suffixPC 104)) 28 28
    (r.st.toState s (fNext j)) at run
  rw [fieldSeed_eq hp hs] at run
  obtain ⟨_, _, h15, _, h10, h31, h22, h30⟩ := hs
  have hw := fWidth_cases j
  obtain ⟨hb, _, _⟩ := field_bounds hj
  refine ⟨_, run, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved hregs s _, ?_⟩
  · rw [SymState.toState_getReg]; exact congrArg (fun e : E => e.eval s) r12
  · rw [SymState.toState_getReg]; exact congrArg (fun e : E => e.eval s) r13
  · rw [SymState.toState_getReg]; exact congrArg (fun e : E => e.eval s) r20
  · rw [SymState.toState_getReg]; exact (congrArg (fun e : E => e.eval s) r15).trans h15.symm
  · rw [SymState.toState_getReg]; exact (congrArg (fun e : E => e.eval s) r10).trans h10.symm
  · rw [SymState.toState_getReg]; exact (congrArg (fun e : E => e.eval s) r31).trans h31.symm
  · rw [SymState.toState_getReg]; exact (congrArg (fun e : E => e.eval s) r22).trans h22.symm
  · rw [SymState.toState_getReg]; exact (congrArg (fun e : E => e.eval s) r30).trans h30.symm
  · have hm := store_words (s := s) (t := r.st.toState s (fNext j)) (a := fDst j) (d := d) (v := v)
      (w := fWidth j) (fDst_le hj) hw (BitVec.isLt _) hd' (by
        intro p
        have pair := field_pair hraw (off := fOff j) (w := fWidth j) (by rcases hw with h|h|h <;> omega)
          (by rcases hw with h|h|h <;> omega) hb k l
        simp only [SymState.toState_getMem, r, fieldResult, memEval, Addr.eval, E.eval, BinOp.eval,
          hd, pair.1, pair.2, shift_val (by rcases hw with h|h|h <;> omega : 128 - fWidth j < 64),
          shift_val (by rcases hw with h|h|h <;> omega : fWidth j - 64 < 64), v])
    exact ⟨hm.1, hm.2⟩

/-- Steps before field `j` (counted from the loop head with field 0's registers): 28 per field, the
returns and the second and third call set-ups (8 after field 132, 5 after field 133, 1 after field 137). -/
private def fieldSteps (j : Nat) : Nat :=
  28*j + (if 132 < j then 8 else 0) + (if 133 < j then 5 else 0) + (if 137 < j then 1 else 0)

private def fieldRanges : List (Nat × Nat) := [(0x1090, 0x10e8), (0x2000, 0x30a0)]

private theorem field_frame {s t : MachineState} {j : Nat} (hj : j < 138)
    (h : ∀ a : Word, a.toNat < fDst j ∨ fDst j + 24 ≤ a.toNat → t.getMem a = s.getMem a) :
    MemEqOutside fieldRanges s t := by
  intro a ha
  apply h
  have h1 : a.toNat < 0x1090 ∨ 0x10e8 ≤ a.toNat := ha _ List.mem_cons_self
  have h2 : a.toNat < 0x2000 ∨ 0x30a0 ≤ a.toNat := ha (0x2000, 0x30a0) (by simp [fieldRanges])
  unfold fDst slotA
  split_ifs <;> omega

private theorem fsucc {j : Nat} (hj : j < 138) (hl : fLast j = false) :
    fOff (j+1) = fOff (j+1) ∧ suffixDigitAddr (fDigit (j+1)) = suffixDigitAddr (fDigit j) + 8 ∧
    fDst (j+1) = fDst j + fStride j ∧ fEnd (j+1) = fEnd j ∧ fWidth (j+1) = fWidth j ∧
    fStride (j+1) = fStride j ∧ fRet (j+1) = fRet j := by
  simp only [fLast, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hl
  unfold fDigit fDst fEnd fWidth fStride fRet suffixDigitAddr slotA
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

private def jalrCode : List (BitVec 32) := (wireFieldLoop.drop 28).take 1
shrincs_block jalrBlock := symRun {} jalrCode (suffixPC 132) 1
private def call2Code : List (BitVec 32) := (wireCallCode.drop 7).take 7
shrincs_block call2Block := symRun {} call2Code (suffixPC 91) 7
private def call3Code : List (BitVec 32) := (wireCallCode.drop 14).take 4
shrincs_block call3Block := symRun {} call3Code (suffixPC 98) 4

private theorem codeAt_sub' {pc : Word} {code : List (BitVec 32)} (h : CodeAt verifyImage pc code)
    (i n m : Nat) (hl : i + n ≤ code.length) (hq : pc + BitVec.ofNat 64 (4 * i) = suffixPC m) :
    CodeAt verifyImage (suffixPC m) ((code.drop i).take n) := by
  rw [← hq]; exact CodeAt.sub h i n hl

private theorem spcAdd (a b : Nat) : suffixPC a + BitVec.ofNat 64 (4 * b) = suffixPC (a + b) := by
  simp only [suffixPC, BitVec.add_assoc, bv_ofNat_add, Nat.mul_add, Nat.add_assoc]

private theorem jalr_run (s : MachineState) (hp : s.pc = suffixPC 132) :
    ∃ t, Steps verifyImage s 1 1 t ∧ t.pc = s.getReg .x30 &&& ~~~1#64 ∧ RegsPreserved [] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have hc := codeAt_sub' codeAt_wireLoop 28 1 132 (by decide) (spcAdd 104 28)
  have st := symRun_sound jalrBlock hc s hp (by simp [Result.obligs, jalrBlock.res, Oblig.all])
  exact ⟨_, st, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

private theorem fields_run (s : MachineState) (raw : Sig) (ds : List Nat)
    (hp : s.pc = suffixPC 104) (h0 : FieldAt s 0) (hr : readBuffer s 80 2754 = raw)
    (hd : DigitsAt s ds) (bd : ∀ j < 179, ds.getD j 0 < 512)
    (h9 : s.getReg .x9 = 0x4000#64) (h18 : s.getReg .x18 = 0x1000#64) :
    ∀ j ≤ 138, ∃ t, Steps verifyImage s (fieldSteps j) (fieldSteps j) t ∧
      (j < 138 → t.pc = suffixPC 104 ∧ FieldAt t j) ∧ (j = 138 → t.pc = suffixPC 102) ∧
      RegsPreserved loopClob s t ∧ MemEqOutside fieldRanges s t ∧
      ∀ j' < j, StoredF t j' (fieldValue raw ds j') := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨s, (Steps.refl s).of_eq (by decide) (by decide), fun _ => ⟨hp, h0⟩,
      fun h => absurd h (by decide), fun _ _ => rfl, fun _ _ => rfl, by intros; omega⟩
  | succ j ih =>
    intro hj
    obtain ⟨u, st, hu, _, ru, mu, old⟩ := ih (by omega)
    obtain ⟨pu, fu⟩ := hu (by omega)
    have hraw := (keep_sig mu (by decide) (by decide)).trans hr
    obtain ⟨_, hdg, _⟩ := field_bounds (j := j) (by omega)
    have dg : u.getMem (BitVec.ofNat 64 (suffixDigitAddr (fDigit j))) =
        BitVec.ofNat 64 (ds.getD (fDigit j) 0) := by
      rw [mu _ (by
        intro r hr
        simp only [fieldRanges, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
        rw [bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)]
        unfold suffixDigitAddr
        rcases hr with rfl | rfl <;> dsimp only <;> omega)]
      exact hd _ hdg
    obtain ⟨t1, s1, p1, x12, x13, x20, x15, x10, x31, x22, x30, r1, new, keep⟩ :=
      field_step (by omega) pu fu hraw dg (bd _ hdg)
    obtain ⟨_, _, f15, _, f10, f31, f22, f30⟩ := fu
    have m1 : MemEqOutside fieldRanges s t1 := mu.trans (field_frame (by omega) keep)
    have r1' : RegsPreserved loopClob s t1 := ru.trans r1 (fun _ h => h) (fun _ h => h)
    have sto : ∀ j' < j+1, StoredF t1 j' (fieldValue raw ds j') := by
      intro j' hj'
      by_cases h : j' = j
      · subst j'; exact new
      intro k hk
      rw [keep _ (earlier (by omega) (by omega) hk)]
      exact old j' (by omega) _ hk
    have h9' : t1.getReg .x9 = 0x4000#64 := (r1' .x9 (by decide)).trans h9
    have h18' : t1.getReg .x18 = 0x1000#64 := (r1' .x18 (by decide)).trans h18
    cases hl : fLast j
    · -- the next field runs in the same call
      have pc1 : t1.pc = suffixPC 104 := by rw [p1, fNext, hl] <;> rfl
      have hn : fieldSteps j + 28 = fieldSteps (j+1) := by
        simp only [fLast, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hl
        unfold fieldSteps; split_ifs <;> omega
      obtain ⟨_, e13, e20, e15, ew, es, er⟩ := fsucc (by omega) hl
      refine ⟨t1, (st.trans s1).of_eq hn hn, fun _ => ⟨pc1, x12, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, r1', m1, sto⟩
      · rw [x13, e13]
      · rw [x15, e15]; exact f15
      · rw [x20, e20]
      · rw [x10, ew]; exact f10
      · rw [x31, ew]; exact f31
      · rw [x22, es]; exact f22
      · rw [x30, er]; exact f30
      · intro h
        obtain rfl : j = 137 := by omega
        simp [fLast] at hl
    · -- the call returns through x30
      have pc1 : t1.pc = suffixPC 132 := by rw [p1, fNext, hl] <;> rfl
      obtain ⟨t2, s2, p2, r2, m2⟩ := jalr_run t1 pc1
      have g (r : Reg) : t2.getReg r = t1.getReg r := r2 r (by simp)
      have hj3 : j = 132 ∨ j = 133 ∨ j = 137 := by
        simp only [fLast, Bool.or_eq_true, beq_iff_eq] at hl; omega
      rcases hj3 with rfl | rfl | rfl
      · -- after the chain fields: the top quotient's call
        have q2 : t2.pc = suffixPC 91 := by rw [p2, x30, f30] <;> decide
        have hc := codeAt_sub' codeAt_wireCalls 7 7 91 (by decide) (spcAdd 84 7)
        have s3 := symRun_sound call2Block hc t2 q2 (by simp [Result.obligs, call2Block.res, Oblig.all])
        refine ⟨call2Block.res.toState t2, ((st.trans s1).trans (s2.trans s3)).of_eq (by decide) (by decide),
          fun _ => ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩, fun h => absurd h (by decide), ?_,
          m1.trans (fun a _ => m2 a), fun j' hj' k hk => (m2 _).trans (sto j' hj' k hk)⟩
        · show t2.getReg .x12 = _; exact (g _).trans x12
        · show t2.getReg .x9 + 40#64 = _; rw [g, h9'] <;> decide
        · show t2.getReg .x9 + 48#64 = _; rw [g, h9'] <;> decide
        · show t2.getReg .x18 + 144#64 = _; rw [g, h18'] <;> decide
        · exact (r1'.trans r2 (fun _ h => h) (by simp)).trans
            (SymState.regsPreserved (clob := loopClob) rfl t2 _) (fun _ h => h) (fun _ h => h)
      · -- after the top quotient: the carried quotients' call
        have q2 : t2.pc = suffixPC 98 := by rw [p2, x30, f30] <;> decide
        have hc := codeAt_sub' codeAt_wireCalls 14 4 98 (by decide) (spcAdd 84 14)
        have s3 := symRun_sound call3Block hc t2 q2 (by simp [Result.obligs, call3Block.res, Oblig.all])
        refine ⟨call3Block.res.toState t2, ((st.trans s1).trans (s2.trans s3)).of_eq (by decide) (by decide),
          fun _ => ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl, ?_, rfl⟩, fun h => absurd h (by decide), ?_,
          m1.trans (fun a _ => m2 a), fun j' hj' k hk => (m2 _).trans (sto j' hj' k hk)⟩
        · show t2.getReg .x12 = _; exact (g _).trans x12
        · show t2.getReg .x13 = _; rw [g, x13] <;> decide
        · show t2.getReg .x15 + 32#64 = _; rw [g, x15, f15] <;> decide
        · show t2.getReg .x20 = _; rw [g, x20] <;> decide
        · show t2.getReg .x22 = _; rw [g, x22, f22] <;> decide
        · exact (r1'.trans r2 (fun _ h => h) (by simp)).trans
            (SymState.regsPreserved (clob := loopClob) rfl t2 _) (fun _ h => h) (fun _ h => h)
      · -- after the last carried quotient: back to the return
        refine ⟨t2, (st.trans (s1.trans s2)).of_eq (by decide) (by decide), fun h => absurd h (by decide),
          fun _ => by rw [p2, x30, f30] <;> decide, r1'.trans r2 (fun _ h => h) (by simp),
          m1.trans (fun a _ => m2 a), fun j' hj' k hk => (m2 _).trans (sto j' hj' k hk)⟩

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

private theorem stored_node {s : MachineState} {raw : Sig} {ds : List Nat} {i : Nat}
    (h : ∀ k < 3, s.getMem (BitVec.ofNat 64 (slotA i + 8*k)) =
      BitVec.ofNat 64 (((raw.extractLsb' (91+121*i) 121).toNat + ds.getD (10+i) 0 * 2^121) / 2^(64*k)))
    (hd : ds.getD (10+i) 0 < 256) :
    NodeAt s (BitVec.ofNat 64 (slotA i)) ((rawFields raw ds).chains i) := by
  let v := (raw.extractLsb' (91+121*i) 121).toNat + ds.getD (10+i) 0 * 2^121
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
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

private theorem stored_chain {s : MachineState} {raw : Sig} {ds : List Nat} {i : Nat} (hi : i < 133)
    (h : StoredF s i (fieldValue raw ds i)) :
    ∀ k < 3, s.getMem (BitVec.ofNat 64 (slotA i + 8*k)) =
      BitVec.ofNat 64 (((raw.extractLsb' (91+121*i) 121).toNat + ds.getD (10+i) 0 * 2^121) / 2^(64*k)) := by
  have e2 : fWidth i = 121 := by unfold fWidth; rw [if_pos hi]
  have e4 : fDst i = slotA i := by unfold fDst; rw [if_pos hi]
  have ev : fieldValue raw ds i = (raw.extractLsb' (91+121*i) 121).toNat + ds.getD (10+i) 0 * 2^121 := by
    unfold fieldValue fOff fDigit; rw [e2, if_pos (by omega : i ≤ 133), if_pos hi]
  intro k hk
  have := h k (by rw [e2, if_pos rfl]; exact hk)
  rwa [e4, ev] at this

private theorem stored_quot {s : MachineState} {l v : Nat} (hl : l < 5) (h : StoredF s (133+l) v) :
    W2At s (BitVec.ofNat 64 (0x1090 + 16*l)) v := by
  have e2 : fWidth (133+l) ≠ 121 := by unfold fWidth; split_ifs <;> omega
  have e4 : fDst (133+l) = 0x1090 + 16*l := by unfold fDst; rw [if_neg (by omega)]; omega
  have h0 := h 0 (by rw [if_neg e2]; decide)
  have h1 := h 1 (by rw [if_neg e2]; decide)
  rw [e4] at h0 h1
  rw [W2At, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
  exact ⟨by simpa only [Nat.mul_zero, Nat.add_zero, pow_zero, Nat.div_one] using h0,
    by simpa only [Nat.mul_one] using h1⟩

private theorem top_value (raw : Sig) (ds : List Nat) :
    fieldValue raw ds (133+0) = (rawFields raw ds).topQuot := rfl

private theorem carried_value (raw : Sig) (ds : List Nat) (l : Fin 4) :
    fieldValue raw ds (133+(l.val+1)) = (rawFields raw ds).carriedQuot l := by
  have hl := l.isLt
  simp only [fieldValue, fOff, fWidth, fDigit, show ¬ (133 + (l.val+1) ≤ 133) by omega,
    show ¬ (133 + (l.val+1) < 133) by omega, show ¬ (133 + (l.val+1) = 133) by omega, if_false,
    show 133 + (l.val+1) - 134 = l.val by omega, show 133 + (l.val+1) - 128 = 6 + l.val by omega]
  rw [if_neg (by omega), if_neg (by omega)]
  rfl

private def returnCode := [0x00100513#32, 0x00008067#32]
shrincs_block returnBlock := symRun {} returnCode (suffixPC 102) 2

private theorem do_return (s : MachineState) (hp : s.pc = suffixPC 102) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 1#64 ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := symRun_sound returnBlock codeAt_wireReturn s hp
    (by simp [Result.obligs, returnBlock.res, Oblig.all])
  exact ⟨_, st, rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

private def unpackRanges : List (Nat × Nat) :=
  [(0x1060, 0x1070), (0x1090, 0x10e8), (0x1a20, 0x1a48),
    (0x2000, 0x30a0), (0x4000, 0x4598), (0x5000, 0x5098)]

private theorem unpack_frame {s t : MachineState} {rs : List (Nat × Nat)}
    (hm : MemEqOutside rs s t) (h : ∀ r ∈ rs, r ∈ unpackRanges) :
    MemEqOutside unpackRanges s t := hm.mono fun _ ha r hr => ha r (h r hr)

private def call1Code : List (BitVec 32) := (wireCallCode.drop 0).take 7
shrincs_block call1Block := symRun {} call1Code (suffixPC 84) 7

private theorem unpack_good (s : MachineState) (raw : Sig) (p : ParsedSig)
    (hpc : s.pc = VF_PC_unpack_sig) (hro : RodataAt s) (htb : TableAt s) (hraw : readBuffer s 80 2754 = raw)
    (hp : decodeSig raw = some p) :
    ∃ t, Steps verifyImage s 11617 17563 t ∧ RegsPreserved allClob s t ∧
      MemEqOutside unpackRanges s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 1#64 ∧
      ∃ ds, decodeChecked smallRad (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat = some ds ∧
        RawSigAt t (rawFields raw ds) := by
  obtain ⟨u, ds, st, pu, ru, ra, h8, h9, h18, h20, mu, hr, dec, salt, digs, nonce⟩ :=
    unpack_before_chains s raw p hpc hraw hro htb hp
  obtain ⟨len, valid⟩ := (valid_iff_getD _ _).mp (encode_of_decodeChecked dec).2
  rw [smallRad_length] at len
  have du : DigitsAt u ds := by
    intro i hi
    simpa only [Nat.zero_add] using digs i (by omega)
  have bd : ∀ i < 179, ds.getD i 0 < 512 :=
    fun i hi => (valid i (by omega)).trans (rad_bounds i hi).1
  -- the chain fields' call
  have hc := codeAt_sub' codeAt_wireCalls 0 7 84 (by decide) (spcAdd 84 0)
  have sv := symRun_sound call1Block hc u pu (by simp [Result.obligs, call1Block.res, Oblig.all])
  let v := call1Block.res.toState u
  have rv : RegsPreserved loopClob u v := SymState.regsPreserved (clob := loopClob) rfl u _
  have f0 : FieldAt v 0 := by
    refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
    · show u.getReg .x9 + 80#64 = _; rw [h9] <;> decide
    · show u.getReg .x9 + 1144#64 = _; rw [h9] <;> decide
    · show u.getReg .x20 = _; rw [h20] <;> decide
  have mv : ∀ a, v.getMem a = u.getMem a := fun _ => rfl
  obtain ⟨w, sw, _, pw, rw', mw, fields⟩ :=
    fields_run v raw ds rfl f0 ((keep_sig (ranges := []) (fun a _ => mv a) (by decide) (by decide)).trans hr)
      (fun i hi => (mv _).trans (du i hi)) bd ((rv _ (by decide)).trans h9) ((rv _ (by decide)).trans h18)
      138 le_rfl
  obtain ⟨t, stt, pt, ok, rt, mt⟩ := do_return w (pw rfl)
  have r : RegsPreserved allClob s w :=
    (ru.trans (c := allClob) rv (fun _ h => h) (by decide)).trans rw' (fun _ h => h) (by decide)
  have keep (a : Word) (ha : a.toNat < 0x1090 ∨ 0x10e8 ≤ a.toNat)
      (hb : a.toNat < 0x2000 ∨ 0x30a0 ≤ a.toNat) : t.getMem a = u.getMem a :=
    (mt a).trans ((mw a (by
      intro q hq
      simp only [fieldRanges, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [ha, hb])).trans (mv a))
  refine ⟨t, (((st.trans sv).trans sw).trans stt).of_eq (by decide) (by decide),
    r.trans rt (fun _ h => h) (by decide),
    (unpack_frame mu (by decide)).trans (MemEqOutside.trans (s := u) (t := v) (fun a _ => mv a)
      ((unpack_frame mw (by decide)).trans (fun a _ => mt a))), ?_, ok, ds, dec, ?_⟩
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
      rw [mt]
      exact stored_chain hi (fields i (by omega)) k hk
    · exact (valid _ (by omega)).trans ((rad_bounds _ (by omega)).2 (by omega))
  · have q := stored_quot (s := t) (l := 0) (by decide) (fun k hk => (mt _).trans (fields (133+0) (by decide) k hk))
    rw [top_value] at q
    exact q
  · intro l
    have q := stored_quot (s := t) (l := l.val+1) (by omega)
      (fun k hk => (mt _).trans (fields (133+(l.val+1)) (by omega) k hk))
    rw [carried_value, show 0x1090 + 16*(l.val+1) = 0x10a0 + 16*l.val by omega] at q
    exact q

/-- The relocated unpacker rejects malformed salts or suffixes and otherwise installs
the salt, all 179 digits, nonces, chain nodes and authentication quotients. -/
theorem unpack_spec : UnpackSpec := by
  intro s raw hpc hro htb hraw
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
        unpack_suffix_prefix s raw hpc hraw hro htb hs
      obtain ⟨t, st', pt, rt, mt⟩ :=
        suffix_check_wire u (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat (BitVec.isLt _) pu hb hl
      rw [if_neg bad] at st' pt
      exact ⟨t, 7720, 13666, by decide, by decide, st.trans st',
        ru.trans rt (fun _ h => h) (by decide),
        (unpack_frame mu (by decide)).trans (fun a _ => mt a), pt⟩
    · obtain ⟨_, t, st, pt, rt, mt⟩ := unpack_salt_reject s raw hpc hraw (Nat.le_of_not_gt hs)
      exact ⟨t, 16, 16, by decide, by decide, st, rt, unpack_frame mt (by decide), pt⟩
  | some p =>
    obtain ⟨t, st, rt, mt, pt, ok, post⟩ := unpack_good s raw p hpc hro htb hraw e
    exact ⟨t, 11617, 17563, by decide, by decide, st, rt, mt, pt, ok, post⟩

end ShrincsGolfCandidate.S2769.Machine.Survive
