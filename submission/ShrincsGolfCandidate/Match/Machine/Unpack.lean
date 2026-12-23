-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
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

namespace ShrincsGolfCandidate.S2769.Machine.Survive
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 (Node)
open ShrincsGolfCandidate.S2795.FracCodec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8192

def src (bias : Word) (off j : Nat) : Addr :=
  ⟨some (.reg .x8), BitVec.ofNat 64 (8 * (off / 64 + j)) - bias⟩

def digit (idx : Nat) : Addr := ⟨some (.reg .x9), BitVec.ofNat 64 (8 * idx)⟩

private def dest (chain : Bool) (i j : Nat) : Addr :=
  if chain then
    if i = 64 then ⟨none, BitVec.ofNat 64 (0x2800 + 8*j)⟩
    else ⟨some (.reg .x20), BitVec.ofNat 64 (32*i + 8*j) - (if i < 64 then 0#64 else 4096#64)⟩
  else ⟨some (.reg .x18), BitVec.ofNat 64 (144 + 16*i + 8*j)⟩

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

private theorem or_glue {a b k : Nat} (ha : a < 2 ^ k) (hk : k < 64) : BitVec.ofNat 64 a ||| BitVec.ofNat 64 b <<< k = BitVec.ofNat 64 (a + b * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have ha' : a < 2 ^ 64 := lt_trans ha (Nat.pow_lt_pow_right (by decide) hk)
  have h1 := nat_lor_eq_add_of_shift (b := b) ha
  have h2 : (BitVec.ofNat 64 b <<< k) = BitVec.ofNat 64 (b * 2 ^ k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  rw [h2, ← BitVec.ofNat_or, ← h1, Nat.shiftLeft_eq]

private def countFields (c : Bool) := if c then 133 else 5
private def start (c : Bool) := if c then wireChainStart else wireCarryStart
private def code (c : Bool) := if c then wireChainCode else wireCarryCode
private def offset (c : Bool) (i : Nat) := if c then 91+121*i else wireCarryOffset i
private def width (c : Bool) (i : Nat) := if c then 121 else wireCarryWidth i
private def index (c : Bool) (i : Nat) := if c then 10+i else 5+i

private def fieldValue (raw : Sig) (ds : List Nat) (c : Bool) (i : Nat) :=
  (raw.extractLsb' (offset c i) (width c i)).toNat + ds.getD (index c i) 0 * 2 ^ width c i

private def Stored (s : MachineState) (c : Bool) (i v : Nat) : Prop :=
  ∀ j < (if c then 3 else 2),
    s.getMem (BitVec.ofNat 64 (dst c i + 8*j)) = BitVec.ofNat 64 (v / 2^(64*j))

private def DigitsAt (s : MachineState) (ds : List Nat) :=
  ∀ i < 179, s.getMem (BitVec.ofNat 64 (suffixDigitAddr i)) = BitVec.ofNat 64 (ds.getD i 0)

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

private def unpackRanges : List (Nat × Nat) :=
  [(0x1060, 0x1070), (0x1090, 0x10e8), (0x1a20, 0x1a48),
    (0x2000, 0x30a0), (0x4000, 0x4598), (0x5000, 0x5098)]

private theorem unpack_frame {s t : MachineState} {rs : List (Nat × Nat)}
    (hm : MemEqOutside rs s t) (h : ∀ r ∈ rs, r ∈ unpackRanges) :
    MemEqOutside unpackRanges s t := hm.mono fun _ ha r hr => ha r (h r hr)

private def fldOff (f : Nat) : Nat := if f ≤ 133 then 91 + 121*f else 16264 + 105*(f-134)
private def fldW (f : Nat) : Nat := if f < 133 then 121 else if f = 133 then 80 else 105
private def fldIdx (f : Nat) : Nat := if f < 133 then 10+f else f-128
private def fldSlot (f : Nat) : Nat := if f < 133 then slotA f else 0x1090 + 16*(f-133)
private def fldStride (f : Nat) : Nat := if f < 133 then 32 else 16
private def fldEnd (f : Nat) : Nat := if f < 133 then 0x4478 else if f = 133 then 0x4030 else 0x4050
private def fldLast (f : Nat) : Bool := f == 132 || f == 133 || f == 137
private def fldMask (f : Nat) : Word := BitVec.ofNat 64 (2^64 - fldW f)
private def fldClob : List Reg :=
  [.x3,.x4,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x20,.x28,.x29,.x31]

private def FieldRegs (s : MachineState) (f : Nat) : Prop :=
  s.getReg .x12 = BitVec.ofNat 64 (fldOff f) ∧
  s.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr (fldIdx f)) ∧
  s.getReg .x15 = BitVec.ofNat 64 (fldEnd f) ∧
  s.getReg .x20 = BitVec.ofNat 64 (fldSlot f) ∧
  s.getReg .x14 = BitVec.ofNat 64 (fldW f) ∧
  s.getReg .x29 = fldMask f ∧
  s.getReg .x31 = BitVec.ofNat 64 (fldStride f)

private def chainPiece (off j : Nat) : E :=
  let srcAt (k : Nat) := E.ld (.c (BitVec.ofNat 64 (80 + 8*(off/64+k))))
  let cur := BitVec.ofNat 64 off
  .bin .or (.bin .srl (srcAt j) (.c cur))
    (.bin .sll (.bin .sll (srcAt (j+1)) (.c 1#64)) (.c (cur ^^^ 63#64)))

private def fldHigh (off : Nat) (m : Word) : E :=
  .bin .srl (.bin .sll (chainPiece off 1) (.c m)) (.c m)

private theorem fld_facts {f : Nat} (hf : f < 138) :
    64 < fldW f ∧ fldW f < 128 ∧ fldOff f + fldW f ≤ 22032 ∧
    (fldMask f).toNat % 64 = 128 - fldW f ∧ (BitVec.ofNat 64 (fldW f)).toNat % 64 = fldW f - 64 ∧
    fldSlot f % 8 = 0 ∧ 0x1090 ≤ fldSlot f ∧ fldSlot f + 24 ≤ 0x30a0 ∧ fldIdx f < 143 ∧
    (f < 133 → fldIdx f = 10 + f) := by
  unfold fldMask fldW fldOff fldSlot fldIdx slotA
  by_cases h1 : f < 133
  · simp only [if_pos h1, if_pos (by omega : f ≤ 133)]
    refine ⟨by decide, by decide, by omega, by decide, by decide, by omega, by omega, by omega, by omega,
      fun _ => by first | rfl | trivial⟩
  · by_cases h2 : f = 133
    · subst h2; decide
    · simp only [if_neg h1, if_neg h2, if_neg (by omega : ¬ f ≤ 133)]
      refine ⟨by decide, by decide, by omega, by decide, by decide, by omega, by omega, by omega, by omega,
        fun h => absurd h h1⟩

private theorem fld_pair {s : MachineState} {raw : Sig} (hr : readBuffer s 80 2754 = raw)
    {off w : Nat} (hw : 64 < w) (hu : w < 128) (hb : off+w ≤ 22032)
    (k : (BitVec.ofNat 64 off).toNat % 64 = off % 64)
    (l : (BitVec.ofNat 64 off ^^^ 63#64).toNat % 64 = 63 - off % 64)
    {m : Word} (hm : m.toNat % 64 = 128 - w) :
    let v := (raw.extractLsb' off w).toNat
    (chainPiece off 0).eval s = BitVec.ofNat 64 v ∧
    (fldHigh off m).eval s = BitVec.ofNat 64 (v / 2^64) := by
  let word := fun j => s.getMem (BitVec.ofNat 64 (80 + 8*(off/64+j)))
  have he := pair_math (word 0) (word 1) (word 2) (k := off%64) (w := w)
    (by omega) hw hu True True (fun _ => trivial) (fun _ => trivial)
  dsimp only [word] at he
  rw [sig_window hr off w (by omega) hb] at he
  have hshift (x : Word) : (x <<< (1 : Nat)) <<< (63-off%64) = x <<< (64-off%64) := by
    rw [← BitVec.shiftLeft_add, show 1 + (63-off%64) = 64-off%64 by omega]
  simpa only [chainPiece, fldHigh, E.eval, BinOp.eval, k, l, hm,
    show (1#64).toNat % 64 = 1 from rfl, hshift, part, if_true, Nat.add_zero,
    show (1:Nat)+1 = 2 from rfl] using he

private def bitextCode : List (BitVec 32) := (wireFieldBody.drop 6).take 15
shrincs_block fldHeadBlk := symRun {} (wireFieldBody.take 5) (suffixPC 111) 5
shrincs_block fldJmpBlk := symRun {} ((wireFieldBody.drop 5).take 1) (suffixPC 116) 1
shrincs_block bitextBodyBlk := symRun {} (bitextCode.take 14) (suffixPC 117) 14
shrincs_block bitextRetBlk := symRun {} (bitextCode.drop 14) (suffixPC 131) 1
shrincs_block fldTailAluBlk := symRun {} ((wireFieldBody.drop 21).take 4) (suffixPC 132) 4
shrincs_block fldTailStBlk := symRun {} (wireFieldBody.drop 25) (suffixPC 136) 7

private theorem fld_step {s : MachineState} {f : Nat} {raw : Sig} {d : Nat}
    (hf : f < 138) (hp : s.pc = suffixPC 111) (hs : FieldRegs s f) (hraw : readBuffer s 80 2754 = raw)
    (hd : s.getMem (BitVec.ofNat 64 (suffixDigitAddr (fldIdx f))) = BitVec.ofNat 64 d) :
    let v := (raw.extractLsb' (fldOff f) (fldW f)).toNat
    let a := fldSlot f
    ∃ t, Steps verifyImage s 32 32 t ∧
      t.pc = (if fldLast f then suffixPC 143 else suffixPC 111) ∧
      t.getReg .x10 = BitVec.ofNat 64 (fldOff f) ∧
      t.getReg .x12 = BitVec.ofNat 64 (fldOff f + fldW f) ∧
      t.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr (fldIdx f) + 8) ∧
      t.getReg .x20 = BitVec.ofNat 64 (fldSlot f + fldStride f) ∧
      t.getReg .x15 = s.getReg .x15 ∧ t.getReg .x14 = s.getReg .x14 ∧
      t.getReg .x29 = s.getReg .x29 ∧ t.getReg .x31 = s.getReg .x31 ∧
      RegsPreserved fldClob s t ∧
      ∀ p, t.getMem p =
        if p = BitVec.ofNat 64 (a+16) then BitVec.ofNat 64 d >>> (128 - fldW f)
        else if p = BitVec.ofNat 64 (a+8) then
          BitVec.ofNat 64 (v / 2^64) ||| (BitVec.ofNat 64 d <<< (fldW f - 64))
        else if p = BitVec.ofNat 64 a then BitVec.ofNat 64 v else s.getMem p := by
  intro v a
  obtain ⟨h12, h13, h15, h20, h14, h29, h31⟩ := hs
  have F := fld_facts hf
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have off_lt : fldOff f < 2 ^ 64 := by omega
  have w_lt : fldW f < 64 ∨ 64 < fldW f := .inr F.1
  have av (addr : Nat) (ha : addr % 8 = 0) (hb : addr + 8 ≤ MEMORY_BYTES) :
      accessValid (BitVec.ofNat 64 addr) 8 = true :=
    accessValid_of_align8 ha hb
  -- 1. Head: srli x11,x12,6; slli x11,x11,3; addi x11,x11,80; addi x10,x12,0; jal x3, bitext
  have sh := symRun_sound fldHeadBlk (CodeAt.sub codeAt_fieldBody 0 5 (by decide)) s hp trivial
  let u1 := fldHeadBlk.res.toState s
  have ur1 : RegsPreserved [.x3, .x10, .x11] s u1 := SymState.regsPreserved rfl s _
  have u1_11 : u1.getReg .x11 = BitVec.ofNat 64 (80 + 8 * (fldOff f / 64)) := by
    change ((s.getReg .x12 >>> 6) <<< 3) + 80#64 = _
    rw [h12]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt off_lt,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (80#64 : Word).toNat = 80 from rfl,
      bv_ofNat_toNat_of_lt (by omega)]
    omega
  have u1_10 : u1.getReg .x10 = BitVec.ofNat 64 (fldOff f) := h12
  have u1_3 : u1.getReg .x3 = suffixPC 116 := rfl
  have u1_29 : u1.getReg .x29 = fldMask f := (ur1 .x29 (by decide)).trans h29
  -- 2. bitext body (14w) + ret (1w)
  have ob_b : bitextBodyBlk.res.obligs u1 := by
    simp only [Result.obligs, bitextBodyBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u1_11, BitVec.add_zero,
      show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
    exact ⟨av _ (by omega) (by omega), av _ (by omega) (by omega), av _ (by omega) (by omega)⟩
  have sb := symRun_sound bitextBodyBlk (CodeAt.sub codeAt_fieldBody 6 14 (by decide)) u1 rfl ob_b
  let u2 := bitextBodyBlk.res.toState u1
  have ur2 : RegsPreserved [.x4, .x6, .x7, .x11, .x16] u1 u2 := SymState.regsPreserved rfl u1 _
  have sr := symRun_sound bitextRetBlk (CodeAt.sub codeAt_fieldBody 20 1 (by decide)) u2 rfl trivial
  let u3 := bitextRetBlk.res.toState u2
  have u3_p : u3.pc = suffixPC 116 := by
    change u2.getReg .x3 &&& ~~~1#64 = _
    rw [(ur2 .x3 (by decide)).trans u1_3]; decide
  have sj := symRun_sound fldJmpBlk (CodeAt.sub codeAt_fieldBody 5 1 (by decide)) u3 u3_p trivial
  let u4 := fldJmpBlk.res.toState u3
  have u4_m : ∀ q, u4.getMem q = s.getMem q := fun _ => rfl
  have r04 : RegsPreserved [.x3, .x4, .x6, .x7, .x10, .x11, .x16] s u4 :=
    ((ur1.mono (by decide)).trans (ur2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      ((SymState.regsPreserved rfl u2 _ : RegsPreserved [] u2 u3).mono (by decide) |>.trans
        ((SymState.regsPreserved rfl u3 _ : RegsPreserved [] u3 u4).mono (by decide)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)
  -- Check exact x6, x7 values from pair_math!
  have k_mod : (BitVec.ofNat 64 (fldOff f)).toNat % 64 = fldOff f % 64 := by
    rw [bv_ofNat_toNat_of_lt off_lt]
  have l_mod : (BitVec.ofNat 64 (fldOff f) ^^^ 63#64).toNat % 64 = 63 - fldOff f % 64 := by
    have hchk : ∀ x : Fin 138, (BitVec.ofNat 64 (fldOff x.val) ^^^ 63#64).toNat % 64 = 63 - fldOff x.val % 64 := by
      decide +kernel
    exact hchk ⟨f, hf⟩
  have pair := fld_pair hraw F.1 F.2.1 F.2.2.1 k_mod l_mod F.2.2.2.1
  have u4_6 : u4.getReg .x6 = BitVec.ofNat 64 v := by
    change u2.getReg .x6 = _
    simp only [u2, Result.toState_getReg, bitextBodyBlk.res, RegFile.get, E.eval, BinOp.eval,
      u1_10, u1_11, BitVec.add_zero, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact pair.1
  have u4_7 : u4.getReg .x7 = BitVec.ofNat 64 (v / 2 ^ 64) := by
    change u2.getReg .x7 = _
    simp only [u2, Result.toState_getReg, bitextBodyBlk.res, RegFile.get, E.eval, BinOp.eval,
      u1_10, u1_11, u1_29, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
      show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
    exact pair.2
  -- 3. Tail ALU: ld x5,0(x13); sll x28,x5,x14; or x7,x7,x28; srl x5,x5,x29
  have u4_13 : u4.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr (fldIdx f)) := (r04 .x13 (by decide)).trans h13
  have u4_14 : u4.getReg .x14 = BitVec.ofNat 64 (fldW f) := (r04 .x14 (by decide)).trans h14
  have u4_29 : u4.getReg .x29 = fldMask f := (r04 .x29 (by decide)).trans h29
  have ob_ta : fldTailAluBlk.res.obligs u4 := by
    simp only [Result.obligs, fldTailAluBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u4_13, BitVec.add_zero]
    exact av _ (by unfold suffixDigitAddr; omega) (by unfold suffixDigitAddr; omega)
  have sta := symRun_sound fldTailAluBlk (CodeAt.sub codeAt_fieldBody 21 4 (by decide)) u4 rfl ob_ta
  let u5 := fldTailAluBlk.res.toState u4
  have ur5 : RegsPreserved [.x5, .x7, .x28] u4 u5 := SymState.regsPreserved rfl u4 _
  have u5_5 : u5.getReg .x5 = BitVec.ofNat 64 d >>> (128 - fldW f) := by
    simp only [u5, Result.toState_getReg, fldTailAluBlk.res, RegFile.get, E.eval, BinOp.eval,
      u4_13, BitVec.add_zero, u4_m, hd, u4_29, F.2.2.2.1]
  have u5_7 : u5.getReg .x7 = BitVec.ofNat 64 (v / 2 ^ 64) ||| (BitVec.ofNat 64 d <<< (fldW f - 64)) := by
    simp only [u5, Result.toState_getReg, fldTailAluBlk.res, RegFile.get, E.eval, BinOp.eval,
      u4_7, u4_13, BitVec.add_zero, u4_m, hd, u4_14, F.2.2.2.2.1]
  have u5_6 : u5.getReg .x6 = BitVec.ofNat 64 v := (ur5 .x6 (by decide)).trans u4_6
  have u5_20 : u5.getReg .x20 = BitVec.ofNat 64 a := (ur5 .x20 (by decide)).trans ((r04 .x20 (by decide)).trans h20)
  have u5_13 : u5.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr (fldIdx f)) := (ur5 .x13 (by decide)).trans u4_13
  have u5_15 : u5.getReg .x15 = BitVec.ofNat 64 (fldEnd f) := (ur5 .x15 (by decide)).trans ((r04 .x15 (by decide)).trans h15)
  have u5_12 : u5.getReg .x12 = BitVec.ofNat 64 (fldOff f) := (ur5 .x12 (by decide)).trans ((r04 .x12 (by decide)).trans h12)
  have u5_14 : u5.getReg .x14 = BitVec.ofNat 64 (fldW f) := (ur5 .x14 (by decide)).trans u4_14
  have u5_31 : u5.getReg .x31 = BitVec.ofNat 64 (fldStride f) := (ur5 .x31 (by decide)).trans ((r04 .x31 (by decide)).trans h31)
  -- 4. Tail stores + loop step
  have ob_ts : fldTailStBlk.res.obligs u5 := by
    simp only [Result.obligs, fldTailStBlk.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u5_20, BitVec.add_zero,
      show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
    exact ⟨av _ (by omega) (by omega), av _ (by omega) (by omega), av _ (by omega) (by omega)⟩
  have sts := symRun_sound fldTailStBlk (CodeAt.sub codeAt_fieldBody 25 7 (by decide)) u5 rfl ob_ts
  let t := fldTailStBlk.res.toState u5
  have urt : RegsPreserved [.x12, .x13, .x20] u5 t := SymState.regsPreserved rfl u5 _
  have t12 : t.getReg .x12 = BitVec.ofNat 64 (fldOff f + fldW f) := by
    change u5.getReg .x12 + u5.getReg .x14 = _; rw [u5_12, u5_14]; exact (BitVec.ofNat_add ..).symm
  have t13 : t.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr (fldIdx f) + 8) := by
    change u5.getReg .x13 + 8#64 = _; rw [u5_13, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
  have t20 : t.getReg .x20 = BitVec.ofNat 64 (fldSlot f + fldStride f) := by
    change u5.getReg .x20 + u5.getReg .x31 = _; rw [u5_20, u5_31]; exact (BitVec.ofNat_add ..).symm
  have tp : t.pc = if fldLast f then suffixPC 143 else suffixPC 111 := by
    change (if (u5.getReg .x13 + 8#64 != u5.getReg .x15) = true then suffixPC 111 else suffixPC 143) = _
    rw [show u5.getReg .x13 + 8#64 = t.getReg .x13 from rfl, t13, u5_15]
    have hchk : ∀ x : Fin 138, (BitVec.ofNat 64 (suffixDigitAddr (fldIdx x.val) + 8) != BitVec.ofNat 64 (fldEnd x.val)) = !fldLast x.val := by
      decide +kernel
    rw [hchk ⟨f, hf⟩]
    cases fldLast f <;> rfl
  refine ⟨t, Steps.of_eq (((((sh.trans sb).trans sr).trans sj).trans sta).trans sts) rfl rfl,
    tp, (urt .x10 (by decide)).trans ((ur5 .x10 (by decide)).trans (((SymState.regsPreserved rfl u3 _ : RegsPreserved [] u3 u4) .x10 (by decide)).trans
      (((SymState.regsPreserved rfl u2 _ : RegsPreserved [] u2 u3) .x10 (by decide)).trans ((ur2 .x10 (by decide)).trans u1_10)))), t12, t13, t20,
    (urt .x15 (by decide)).trans ((ur5 .x15 (by decide)).trans (r04 .x15 (by decide))),
    (urt .x14 (by decide)).trans ((ur5 .x14 (by decide)).trans (r04 .x14 (by decide))),
    (urt .x29 (by decide)).trans ((ur5 .x29 (by decide)).trans (r04 .x29 (by decide))),
    (urt .x31 (by decide)).trans ((ur5 .x31 (by decide)).trans (r04 .x31 (by decide))),
    ((r04.mono (by decide)).trans (ur5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (urt.mono (by decide)) (fun _ h => h) (fun _ h => h), ?_⟩
  intro p
  simp only [t, Result.toState_getMem, fldTailStBlk.res, memEval, Addr.eval, E.eval, u5_20, BitVec.add_zero,
    show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
    bv_ofNat_add, u5_5, u5_7, u5_6]
  rfl

private def fldValue (raw : Sig) (ds : List Nat) (f : Nat) : Nat :=
  (raw.extractLsb' (fldOff f) (fldW f)).toNat + ds.getD (fldIdx f) 0 * 2 ^ fldW f

private def fldWords (f : Nat) : Nat := if f < 133 then 3 else 2

private def FStored (s : MachineState) (f v : Nat) : Prop :=
  ∀ j < fldWords f, s.getMem (BitVec.ofNat 64 (fldSlot f + 8*j)) = BitVec.ofNat 64 (v / 2^(64*j))

private theorem fld_store {s t : MachineState} {f d v : Nat} (hf : f < 138)
    (hv : v < 2 ^ fldW f) (hd : d < 512) (hc : f < 133 → d < 256)
    (hm : ∀ p, t.getMem p =
        if p = BitVec.ofNat 64 (fldSlot f+16) then BitVec.ofNat 64 d >>> (128 - fldW f)
        else if p = BitVec.ofNat 64 (fldSlot f+8) then
          BitVec.ofNat 64 (v / 2^64) ||| (BitVec.ofNat 64 d <<< (fldW f - 64))
        else if p = BitVec.ofNat 64 (fldSlot f) then BitVec.ofNat 64 v else s.getMem p) :
    FStored t f (v + d * 2 ^ fldW f) ∧
    ∀ x : Word, x.toNat < fldSlot f ∨ fldSlot f + 24 ≤ x.toNat → t.getMem x = s.getMem x := by
  have F := fld_facts hf
  have ha : fldSlot f + 24 < 2^64 := by omega
  have ne {j k : Nat} (hj : j ≤ 16) (hk : k ≤ 16) (hn : j ≠ k) :
      BitVec.ofNat 64 (fldSlot f+j) ≠ BitVec.ofNat 64 (fldSlot f+k) := by
    intro he
    have := congrArg BitVec.toNat he
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
    omega
  have hw : fldW f = 80 ∨ fldW f = 105 ∨ fldW f = 121 := by
    unfold fldW; split_ifs <;> simp
  constructor
  · intro j hj
    have h3 : j < 3 := by unfold fldWords at hj; split at hj <;> omega
    interval_cases j
    · have h1 := ne (j := 0) (k := 16) (by decide) (by decide) (by decide)
      have h2 := ne (j := 0) (k := 8) (by decide) (by decide) (by decide)
      rw [Nat.add_zero] at h1 h2
      simp only [Nat.mul_zero, Nat.add_zero, hm, h1, h2, if_false, if_true, pow_zero, Nat.div_one]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      rcases hw with h|h|h <;> rw [h] at hv ⊢ <;> omega
    · rw [hm, if_neg (ne (by decide) (by decide) (by decide)), if_pos rfl]
      rw [or_glue (by rcases hw with h|h|h <;> rw [h] at hv ⊢ <;> omega) (by omega)]
      congr 1
      rcases hw with h|h|h <;> rw [h] at hv ⊢ <;> omega
    · have hc3 : f < 133 := by unfold fldWords at hj; split at hj <;> omega
      have h121 : fldW f = 121 := by unfold fldW; simp [hc3]
      rw [hm, if_pos rfl, h121]
      rw [h121] at hv
      have := hc hc3
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow,
        BitVec.toNat_ofNat]
      omega
  · intro x hout
    rw [hm, if_neg, if_neg, if_neg]
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hout; omega
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hout; omega
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hout; omega

private theorem fld_run (a b : Nat) (hb : b ≤ 138) (lo hi : Nat)
    (hmid : ∀ f, a ≤ f → f + 1 < b → fldLast f = false)
    (hnext : ∀ f, a ≤ f → f + 1 < b → fldEnd (f+1) = fldEnd f ∧ fldW (f+1) = fldW f ∧
      fldStride (f+1) = fldStride f ∧ fldOff (f+1) = fldOff f + fldW f ∧
      fldIdx (f+1) = fldIdx f + 1 ∧ fldSlot (f+1) = fldSlot f + fldStride f)
    (hin : ∀ f, a ≤ f → f < b → lo ≤ fldSlot f ∧ fldSlot f + 24 ≤ hi)
    (hsep : ∀ g f, a ≤ g → g < f → f < b → ∀ j < fldWords g, fldSlot g + 8*j + 8 ≤ fldSlot f)
    (hlo : 2834 ≤ lo) (hal : lo % 8 = 0 ∧ hi % 8 = 0) (hhi : hi ≤ 0x4000)
    (s : MachineState) (raw : Sig) (ds : List Nat)
    (hp : s.pc = suffixPC 111) (hs : FieldRegs s a) (hr : readBuffer s 80 2754 = raw)
    (hd : DigitsAt s ds) (bd : ∀ j < 179, ds.getD j 0 < 512)
    (bc : ∀ j, 10 ≤ j → j < 179 → ds.getD j 0 < 256) :
    ∀ k, a + k ≤ b → 0 < k → ∃ t, Steps verifyImage s (32*k) (32*k) t ∧
      t.pc = (if fldLast (a+k-1) then suffixPC 143 else suffixPC 111) ∧
      t.getReg .x10 = BitVec.ofNat 64 (fldOff (a+k-1)) ∧
      t.getReg .x12 = BitVec.ofNat 64 (fldOff (a+k-1) + fldW (a+k-1)) ∧
      t.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr (fldIdx (a+k-1)) + 8) ∧
      t.getReg .x20 = BitVec.ofNat 64 (fldSlot (a+k-1) + fldStride (a+k-1)) ∧
      t.getReg .x31 = BitVec.ofNat 64 (fldStride (a+k-1)) ∧
      (a + k < b → FieldRegs t (a+k)) ∧
      RegsPreserved fldClob s t ∧ MemEqOutside [(lo, hi)] s t ∧
      ∀ f, a ≤ f → f < a+k → FStored t f (fldValue raw ds f) := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro hk _
    obtain ⟨u, su, pu, ru, mu, old, hsu⟩ : ∃ u, Steps verifyImage s (32*k) (32*k) u ∧ u.pc = suffixPC 111 ∧
        RegsPreserved fldClob s u ∧ MemEqOutside [(lo, hi)] s u ∧
        (∀ f, a ≤ f → f < a+k → FStored u f (fldValue raw ds f)) ∧ FieldRegs u (a+k) := by
      by_cases hk0 : k = 0
      · subst hk0
        exact ⟨s, Steps.refl s, hp, RegsPreserved.refl _ _, MemEqOutside.refl _ _,
          fun f h1 h2 => by omega, by simpa using hs⟩
      obtain ⟨u, su, pu, _, _, _, _, _, fu, ru, mu, old⟩ := ih (by omega) (by omega)
      refine ⟨u, su, ?_, ru, mu, old, fu (by omega)⟩
      rw [pu, hmid (a+k-1) (by omega) (by omega)]; rfl
    have hf : a + k < 138 := by omega
    have F := fld_facts hf
    have hraw := (keep_sig mu (by simp; omega) (by simp; omega)).trans hr
    have dg : u.getMem (BitVec.ofNat 64 (suffixDigitAddr (fldIdx (a+k)))) =
        BitVec.ofNat 64 (ds.getD (fldIdx (a+k)) 0) := by
      rw [mu _ (by
        intro r hr'
        rw [List.mem_singleton.1 hr', bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)]
        right; unfold suffixDigitAddr; omega)]
      exact hd _ (by omega)
    obtain ⟨t, st, pt, t10, t12, t13, t20, t15, t14, t29, t31, rt, mt⟩ := fld_step hf pu hsu hraw dg
    have hv := (raw.extractLsb' (fldOff (a+k)) (fldW (a+k))).isLt
    obtain ⟨new, keep⟩ := fld_store hf hv (bd _ (by omega))
      (fun h => bc _ (by rw [F.2.2.2.2.2.2.2.2.2 h]; omega) (by omega)) mt
    have hin' := hin (a+k) (by omega) (by omega)
    have h31u := hsu.2.2.2.2.2.2
    refine ⟨t, (su.trans st).of_eq (by ring) (by ring), by simpa using pt, by simpa using t10, by simpa using t12,
      by simpa using t13, by simpa using t20, by rw [show a + (k+1) - 1 = a+k by omega, t31, h31u], ?_,
      ru.trans rt (fun _ h => h) (fun _ h => h), mu.trans ?_, ?_⟩
    · intro hlt
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hnext (a+k) (by omega) (by omega)
      obtain ⟨_, _, h15, _, h14, h29, h31⟩ := hsu
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show a + (k+1) = a+k+1 by omega, t12, e4]
      · rw [show a + (k+1) = a+k+1 by omega, t13, e5]; unfold suffixDigitAddr; congr 1
      · rw [show a + (k+1) = a+k+1 by omega, t15, h15, e1]
      · rw [show a + (k+1) = a+k+1 by omega, t20, e6]
      · rw [show a + (k+1) = a+k+1 by omega, t14, h14, e2]
      · rw [show a + (k+1) = a+k+1 by omega, t29, h29, fldMask, fldMask, e2]
      · rw [show a + (k+1) = a+k+1 by omega, t31, h31, e3]
    · intro x hx
      apply keep
      have := hx _ List.mem_cons_self
      omega
    · intro f h1 h2
      by_cases h : f = a + k
      · subst h; exact new
      intro j hj
      have hf' := hin f h1 (by omega)
      have hj3 : j < 3 := by unfold fldWords at hj; split at hj <;> omega
      rw [keep _ (.inl (by
        rw [bv_ofNat_toNat_of_lt (by omega)]
        have := hsep f (a+k) h1 (by omega) (by omega) j hj; omega))]
      exact old f h1 (by omega) j hj

private def fldEntryCode : List (BitVec 32) := [0x40e00eb3#32]
private def fldRetCode : List (BitVec 32) := [0x000f0067#32]
shrincs_block call1Block := symRun {} wireCall1 (suffixPC 94) 6
shrincs_block call2Block := symRun {} wireCall2 (suffixPC 100) 6
shrincs_block call3Block := symRun {} wireCall3 (suffixPC 106) 4
shrincs_block fldEntryBlock := symRun {} fldEntryCode (suffixPC 110) 1
shrincs_block fldRetBlock := symRun {} fldRetCode (suffixPC 143) 1

private theorem fld_enter (s : MachineState) (hp : s.pc = suffixPC 110) :
    ∃ t, Steps verifyImage s 1 1 t ∧ t.pc = suffixPC 111 ∧
      t.getReg .x29 = 0#64 - s.getReg .x14 ∧ RegsPreserved [.x29] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have st := symRun_sound fldEntryBlock codeAt_fieldEntry s hp
    (by simp [Result.obligs, fldEntryBlock.res, Oblig.all])
  exact ⟨_, st, rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

private theorem fld_ret (s : MachineState) (hp : s.pc = suffixPC 143) (dst : Word)
    (h : s.getReg .x30 &&& ~~~1#64 = dst) : Steps verifyImage s 1 1 (s.setPC dst) := by
  have hf := (CodeAt.fetch_at codeAt_fieldRet 0 _ rfl s (by simpa using hp)).trans
    (rfl : decodeInstruction 0x000f0067#32 = some (.base (.JALR .x0 .x30 0)))
  have hs : ordinaryStep s (.base (.JALR .x0 .x30 0)) = some (s.setPC dst) := by
    have z : signExtend12 (0#12) = 0#64 := rfl
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, z]
    exact congrArg s.setPC (by simpa using h)
  exact Steps.step hf hs (Steps.refl _)

private theorem mask_of (w : Nat) (hw : w = 80 ∨ w = 105 ∨ w = 121) :
    0#64 - BitVec.ofNat 64 w = BitVec.ofNat 64 (2^64 - w) := by
  rcases hw with rfl|rfl|rfl <;> decide

private theorem fld_entry_regs {s t : MachineState} {f : Nat} (_hf : f < 138)
    (h : t.getReg .x29 = 0#64 - s.getReg .x14) (r : RegsPreserved [.x29] s t)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (fldOff f))
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (suffixDigitAddr (fldIdx f)))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (fldEnd f))
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (fldSlot f))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (fldW f))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (fldStride f)) : FieldRegs t f := by
  have hw : fldW f = 80 ∨ fldW f = 105 ∨ fldW f = 121 := by unfold fldW; split_ifs <;> simp
  refine ⟨(r _ (by decide)).trans h12, (r _ (by decide)).trans h13, (r _ (by decide)).trans h15,
    (r _ (by decide)).trans h20, (r _ (by decide)).trans h14, ?_, (r _ (by decide)).trans h31⟩
  rw [h, h14, mask_of _ hw]; rfl

private theorem fld_slot_chain (i : Nat) (hi : i < 133) : fldSlot i = slotA i := by
  simp [fldSlot, hi]

private theorem fstored_chain {s : MachineState} {raw : Sig} {ds : List Nat} {i : Nat} (hi : i < 133)
    (h : FStored s i (fldValue raw ds i)) : Stored s true i (fieldValue raw ds true i) := by
  have w : fldWords i = 3 := by unfold fldWords; rw [if_pos hi]
  have sl : fldSlot i = dst true i := by rw [fld_slot_chain i hi]; rfl
  have o : fldOff i = offset true i := by unfold fldOff; rw [if_pos (by omega)]; rfl
  have wd : fldW i = width true i := by unfold fldW; rw [if_pos hi]; rfl
  have ix : fldIdx i = index true i := by unfold fldIdx; rw [if_pos hi]; rfl
  have ev : fldValue raw ds i = fieldValue raw ds true i := by
    unfold fldValue fieldValue; rw [o, wd, ix]
  intro j hj
  have e := h j (by rw [w]; exact hj)
  rw [sl, ev] at e
  exact e

private theorem fstored_w2 {s : MachineState} {f v : Nat} (hf : 133 ≤ f) (h : FStored s f v) :
    W2At s (BitVec.ofNat 64 (fldSlot f)) v := by
  have hw : fldWords f = 2 := by unfold fldWords; rw [if_neg (by omega)]
  rw [W2At, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
  refine ⟨?_, ?_⟩
  · simpa using h 0 (by rw [hw]; omega)
  · simpa using h 1 (by rw [hw]; omega)

private theorem unpack_good (s : MachineState) (raw : Sig) (p : ParsedSig)
    (hpc : s.pc = VF_PC_unpack_sig) (hro : RodataAt s) (htab : TableAt s) (hraw : readBuffer s 80 2754 = raw)
    (hp : decodeSig raw = some p) :
    ∃ t, Steps verifyImage s 13069 19015 t ∧ RegsPreserved (.x3 :: .x4 :: allClob) s t ∧
      MemEqOutside unpackRanges s t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 ≠ 0#64 ∧
      ∃ ds, decodeChecked smallRad (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat = some ds ∧
        RawSigAt t (rawFields raw ds) := by
  obtain ⟨u, ds, st, pu, ru, ra, _, h9, h18, h20, mu, hr, dec, salt, digs, nonce⟩ :=
    unpack_before_chains s raw p hpc hraw hro htab hp
  obtain ⟨len, valid⟩ := (valid_iff_getD _ _).mp (encode_of_decodeChecked dec).2
  rw [smallRad_length] at len
  have du : DigitsAt u ds := by
    intro i hi
    simpa only [Nat.zero_add] using digs i (by omega)
  have bd : ∀ i < 179, ds.getD i 0 < 512 :=
    fun i hi => (valid i (by omega)).trans (rad_bounds i hi).1
  have bc : ∀ i, 10 ≤ i → i < 179 → ds.getD i 0 < 256 :=
    fun i h1 h2 => (valid i (by omega)).trans ((rad_bounds i h2).2 h1)
  let C : List Reg := [.x3,.x4,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x20,.x28,.x29,.x30,.x31]
  have sub1 : ∀ r ∈ fldClob, r ∈ C := by decide
  have sub2 : ∀ r ∈ ([.x29] : List Reg), r ∈ C := by decide
  have sub3 : ∀ r ∈ ([] : List Reg), r ∈ C := by decide
  have hin : ∀ r ∈ C, r ∈ C := fun _ h => h
  have c1 := symRun_sound call1Block codeAt_call1 u pu (by simp [Result.obligs, call1Block.res, Oblig.all])
  have r1 : RegsPreserved C u (call1Block.res.toState u) := SymState.regsPreserved (by decide) u _
  obtain ⟨u2, e1, p2, x29a, r2, m2⟩ := fld_enter (call1Block.res.toState u) rfl
  have g1 : FieldRegs u2 0 := fld_entry_regs (by decide) x29a r2 rfl
    (by change u.getReg .x9 + 80#64 = _; rw [h9]; rfl) (by change u.getReg .x9 + 1144#64 = _; rw [h9]; rfl)
    (((SymState.regsPreserved (clob := [.x12,.x13,.x15,.x14,.x31,.x30]) (by decide) u (call1Block.res.pc.eval u)) .x20 (by decide)).trans h20) rfl rfl
  have m12 : ∀ x, u2.getMem x = u.getMem x := fun x => (m2 x).trans rfl
  obtain ⟨v, sv, pv, _, v12, _, _, _, _, rv, mv, chains⟩ := fld_run 0 133 (by decide) 0x2000 0x30a0
    (fun f _ h => by show (f == 132 || f == 133 || f == 137) = false; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)
    (fun f _ h => by
      have h1 : f < 133 := by omega
      have h3 : f ≤ 133 := by omega
      have h4 : f + 1 ≤ 133 := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [fldEnd, fldW, fldStride, fldOff, fldIdx, fldSlot, slotA, h, h1, h3, h4] <;> omega)
    (fun f _ h => by simp only [fldSlot, slotA, if_pos h]; exact ⟨by omega, by omega⟩)
    (fun g f _ h1 h2 j hj => by
      simp only [fldWords, fldSlot, slotA, if_pos (by omega : g < 133), if_pos h2] at hj ⊢; omega)
    (by decide) (by decide) (by decide) u2 raw ds p2 g1
    ((keep_sig (ranges := []) (fun x _ => m12 x) (by simp) (by simp)).trans hr) (fun i hi => (m12 _).trans (du i hi)) bd bc
    133 le_rfl (by decide)
  have R1 : RegsPreserved C u v := (r1.trans r2 hin sub2).trans rv hin sub1
  have e2 := fld_ret v (by rw [pv]; rfl) (suffixPC 100) (by
    rw [rv .x30 (by decide), r2 .x30 (by decide)]
    have : (call1Block.res.toState u).getReg .x30 = suffixPC 100 := rfl
    rw [this]; decide)
  have sp : ∀ (x : MachineState) (q : Word), RegsPreserved [] x (x.setPC q) := fun _ _ _ _ => rfl
  have hrv : readBuffer v 80 2754 = raw :=
    (keep_sig mv (by decide) (by decide)).trans ((keep_sig (ranges := []) (fun x _ => m12 x) (by simp) (by simp)).trans hr)
  have dv : DigitsAt v ds := fun i hi => by
    rw [mv _ (by
      intro r hr
      rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)]
      right; show 0x30a0 ≤ _; unfold suffixDigitAddr; omega)]
    exact (m12 _).trans (du i hi)
  have c2 := symRun_sound call2Block codeAt_call2 (v.setPC (suffixPC 100)) rfl
    (by simp [Result.obligs, call2Block.res, Oblig.all])
  have r3 : RegsPreserved C (v.setPC (suffixPC 100)) (call2Block.res.toState (v.setPC (suffixPC 100))) :=
    SymState.regsPreserved (by decide) _ _
  obtain ⟨w2, e3, p3, x29b, r4, m4⟩ := fld_enter (call2Block.res.toState (v.setPC (suffixPC 100))) rfl
  have mv1 : ∀ x, w2.getMem x = v.getMem x := fun x => (m4 x).trans rfl
  have h9v : v.getReg .x9 = 0x4000#64 := (R1 .x9 (by decide)).trans h9
  have h18v : v.getReg .x18 = 0x1000#64 := (R1 .x18 (by decide)).trans h18
  have g2 : FieldRegs w2 133 := fld_entry_regs (by decide) x29b r4
    (by change v.getReg .x12 = _; rw [v12]; rfl)
    (by change v.getReg .x9 + 40#64 = _; rw [h9v]; rfl)
    (by change v.getReg .x9 + 48#64 = _; rw [h9v]; rfl)
    (by change v.getReg .x18 + 144#64 = _; rw [h18v]; rfl) rfl rfl
  obtain ⟨w3, s3, p3', _, x12c, x13c, x20c, x31c, _, rw3, mw3, top⟩ := fld_run 133 134 (by decide) 0x1090 0x10e8
    (fun f h0 h => absurd h (by omega)) (fun f h0 h => absurd h (by omega))
    (fun f h0 h => by obtain rfl : f = 133 := by omega
                      exact ⟨by decide, by decide⟩)
    (fun g f h0 h1 h2 => absurd h2 (by omega))
    (by decide) (by decide) (by decide) w2 raw ds p3 g2
    ((keep_sig (ranges := []) (fun x _ => mv1 x) (by simp) (by simp)).trans hrv)
    (fun i hi => (mv1 _).trans (dv i hi)) bd bc 1 le_rfl (by decide)
  have e4 := fld_ret w3 (by rw [p3']; rfl) (suffixPC 106) (by
    rw [rw3 .x30 (by decide), r4 .x30 (by decide)]
    have : (call2Block.res.toState (v.setPC (suffixPC 100))).getReg .x30 = suffixPC 106 := rfl
    rw [this]; decide)
  have R3 : RegsPreserved C u w3 :=
    (((R1.trans (sp v _) hin sub3).trans r3 hin hin).trans r4 hin sub2).trans rw3 hin sub1
  have dw3 : DigitsAt w3 ds := fun i hi => by
    rw [mw3 _ (by
      intro r hr
      rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)]
      right; show 0x10e8 ≤ _; unfold suffixDigitAddr; omega)]
    exact (mv1 _).trans (dv i hi)
  have hrw3 : readBuffer w3 80 2754 = raw :=
    (keep_sig mw3 (by decide) (by decide)).trans
      ((keep_sig (ranges := []) (fun x _ => mv1 x) (by simp) (by simp)).trans hrv)
  have c3 := symRun_sound call3Block codeAt_call3 (w3.setPC (suffixPC 106)) rfl
    (by simp [Result.obligs, call3Block.res, Oblig.all])
  have r5 : RegsPreserved C (w3.setPC (suffixPC 106)) (call3Block.res.toState (w3.setPC (suffixPC 106))) :=
    SymState.regsPreserved (by decide) _ _
  obtain ⟨w4, e5, p4, x29c, r6, m6⟩ := fld_enter (call3Block.res.toState (w3.setPC (suffixPC 106))) rfl
  have mw4 : ∀ x, w4.getMem x = w3.getMem x := fun x => (m6 x).trans rfl
  have h9w : w3.getReg .x9 = 0x4000#64 := (R3 .x9 (by decide)).trans h9
  have g4 : FieldRegs w4 134 := fld_entry_regs (by decide) x29c r6
    (by change w3.getReg .x12 = _; rw [x12c]; rfl)
    (by change w3.getReg .x13 = _; rw [x13c]; rfl)
    (by change w3.getReg .x9 + 80#64 = _; rw [h9w]; rfl)
    (by change w3.getReg .x20 = _; rw [x20c]; rfl) rfl
    (by change w3.getReg .x31 = _; rw [x31c]; rfl)
  obtain ⟨w5, s5, p5, x10f, _, _, _, _, _, rw5, mw5, carried⟩ := fld_run 134 138 (by decide) 0x10a0 0x10e8
    (fun f h0 h => by
      show (f == 132 || f == 133 || f == 137) = false
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)
    (fun f h0 h => by
      have a1 : ¬ f < 133 := by omega
      have a2 : ¬ f + 1 < 133 := by omega
      have a3 : ¬ f ≤ 133 := by omega
      have a4 : ¬ f + 1 ≤ 133 := by omega
      have a5 : f ≠ 133 := by omega
      have a6 : f + 1 ≠ 133 := by omega
      unfold fldEnd fldW fldStride fldOff fldIdx fldSlot
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg a5, if_neg a6] <;> omega)
    (fun f h0 h => by unfold fldSlot; rw [if_neg (by omega)]; omega)
    (fun g f h0 h1 h2 j hj => by
      unfold fldWords at hj; unfold fldSlot
      rw [if_neg (show ¬ g < 133 by omega)] at hj
      rw [if_neg (show ¬ g < 133 by omega), if_neg (show ¬ f < 133 by omega)]; omega)
    (by decide) (by decide) (by decide) w4 raw ds p4 g4
    ((keep_sig (ranges := []) (fun x _ => mw4 x) (by simp) (by simp)).trans hrw3)
    (fun i hi => (mw4 _).trans (dw3 i hi)) bd bc 4 (by decide) (by decide)
  have R5 : RegsPreserved C u w5 :=
    (((R3.trans (sp w3 _) hin sub3).trans r5 hin hin).trans r6 hin sub2).trans rw5 hin sub1
  have x30 : w5.getReg .x30 = u.getReg .x1 := by
    rw [rw5 .x30 (by decide), r6 .x30 (by decide)]
    have : (call3Block.res.toState (w3.setPC (suffixPC 106))).getReg .x30 = w3.getReg .x1 := by
      rfl
    rw [this]; exact R3 .x1 (by decide)
  have e6 := fld_ret w5 (by rw [p5]; rfl) (u.getReg .x1 &&& ~~~1#64) (by rw [x30])
  have ST : Steps verifyImage s 13069 19015 (w5.setPC (u.getReg .x1 &&& ~~~1#64)) :=
    ((((((((((((st.trans c1).trans e1).trans sv).trans e2).trans c2).trans e3).trans s3).trans e4).trans
      c3).trans e5).trans s5).trans e6).of_eq rfl rfl
  have mT5 : ∀ a : Word, (a.toNat < 0x10a0 ∨ 0x10e8 ≤ a.toNat) →
      (w5.setPC (u.getReg .x1 &&& ~~~1#64)).getMem a = w3.getMem a :=
    fun a ha => (mw5 a (by intro r hr; rw [List.mem_singleton.1 hr]; exact ha)).trans (mw4 a)
  have mTV : ∀ a : Word, (a.toNat < 0x1090 ∨ 0x10e8 ≤ a.toNat) →
      (w5.setPC (u.getReg .x1 &&& ~~~1#64)).getMem a = v.getMem a :=
    fun a ha => (mT5 a (by omega)).trans
      ((mw3 a (by intro r hr; rw [List.mem_singleton.1 hr]; exact ha)).trans (mv1 a))
  have mTU : ∀ a : Word, (a.toNat < 0x1090 ∨ 0x10e8 ≤ a.toNat) → (a.toNat < 0x2000 ∨ 0x30a0 ≤ a.toNat) →
      (w5.setPC (u.getReg .x1 &&& ~~~1#64)).getMem a = u.getMem a :=
    fun a ha hb => (mTV a ha).trans
      ((mv a (by intro r hr; rw [List.mem_singleton.1 hr]; exact hb)).trans (m12 a))
  have FR : MemEqOutside unpackRanges u (w5.setPC (u.getReg .x1 &&& ~~~1#64)) := fun a ha =>
    mTU a (ha (0x1090, 0x10e8) (by decide)) (ha (0x2000, 0x30a0) (by decide))
  refine ⟨w5.setPC (u.getReg .x1 &&& ~~~1#64), ST,
    ru.trans (R5.trans (sp w5 _) hin sub3) (by decide) (by decide),
    (unpack_frame mu (by decide)).trans FR, by show u.getReg .x1 &&& ~~~1#64 = _; rw [ra],
    (by change w5.getReg .x10 ≠ 0#64; rw [x10f]; decide), ds, dec, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [W2At, mTU _ (by decide) (by decide), mTU _ (by decide) (by decide)]
    exact salt
  · intro i hi
    rw [mTU _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact du i hi
  · intro i hi
    rw [mTU _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact nonce i hi
  · intro i hi
    apply stored_node
    · apply fstored_chain hi
      intro j hj
      have hj3 : j < 3 := by unfold fldWords at hj; split at hj <;> omega
      rw [mTV _ (by
        rw [bv_ofNat_toNat_of_lt (by rw [fld_slot_chain i hi]; unfold slotA; omega), fld_slot_chain i hi]
        unfold slotA; omega)]
      exact chains i (Nat.zero_le _) (by omega) j hj
    · exact bc _ (by omega) (by omega)
  · have T := fstored_w2 (s := w3) (f := 133) le_rfl (top 133 le_rfl (by omega))
    have e1 : fldValue raw ds 133 = (rawFields raw ds).topQuot := rfl
    rw [e1] at T
    rw [W2At, mT5 _ (by decide), mT5 _ (by decide)]
    exact T
  · intro l
    have hl := l.isLt
    have CQ := fstored_w2 (s := w5) (f := 134 + l.val) (by omega) (carried (134 + l.val) (by omega) (by omega))
    have k1 : fldSlot (134 + l.val) = 0x10a0 + 16 * l.val := by
      unfold fldSlot; rw [if_neg (by omega)]; omega
    have k2 : fldValue raw ds (134 + l.val) = (rawFields raw ds).carriedQuot l := by
      have w : fldW (134 + l.val) = 105 := by unfold fldW; rw [if_neg (by omega), if_neg (by omega)]
      have o : fldOff (134 + l.val) = OFF_CARRY + AUTH0_LO * l.val := by
        unfold fldOff; rw [if_neg (by omega)]
        show 16264 + 105 * (134 + l.val - 134) = 16264 + 105 * l.val
        omega
      have ix : fldIdx (134 + l.val) = 6 + l.val := by unfold fldIdx; rw [if_neg (by omega)]; omega
      unfold fldValue; rw [w, o, ix]; try rfl
    rw [k1, k2] at CQ
    exact CQ

theorem unpack_spec : UnpackSpec := by
  intro s raw hpc hro htab hraw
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
        unpack_suffix_prefix s raw hpc hraw hro htab hs
      obtain ⟨t, st', pt, rt, mt⟩ :=
        suffix_check_wire u (raw.extractLsb' OFF_SMALL SMALL_BITS).toNat (BitVec.isLt _) pu hb hl
      rw [if_neg bad] at st' pt
      exact ⟨t, 8599, 14545, by decide, by decide, st.trans st',
        (ru.trans rt (fun _ h => h) (by decide)).mono (by decide),
        (unpack_frame mu (by decide)).trans (fun a _ => mt a), pt⟩
    · obtain ⟨_, t, st, pt, rt, mt⟩ := unpack_salt_reject s raw hpc hraw (Nat.le_of_not_gt hs)
      exact ⟨t, 16, 16, by decide, by decide, st, fun r hr => rt r (fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))), unpack_frame mt (by decide), pt⟩
  | some p =>
    obtain ⟨t, st, rt, mt, pt, ok, post⟩ :=
      unpack_good s raw p hpc hro htab hraw e
    exact ⟨t, 13069, 19015, by decide, by decide, st, rt, mt, pt, ok, post⟩

end ShrincsGolfCandidate.S2769.Machine.Survive
