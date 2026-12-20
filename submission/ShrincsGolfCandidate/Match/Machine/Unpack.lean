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

theorem wire_pair {s : MachineState} {raw : Sig} (bias : Word) (hs : s.getReg .x8 = 80#64 + bias)
    (hr : readBuffer s 80 2754 = raw) {off w : Nat}
    (hw : 64 < w) (hu : w < 128) (hb : off+w ≤ 22032) :
    let v := (raw.extractLsb' off w).toNat
    (wireLo bias off).eval s = BitVec.ofNat 64 v ∧ (wireHi bias off w).eval s = BitVec.ofNat 64 (v / 2^64) := by
  let word := fun j => s.getMem (BitVec.ofNat 64 (80 + 8*(off/64+j)))
  have he := pair_math (word 0) (word 1) (word 2) (k := off % 64) (by omega) hw hu
    (off%64 ≠ 0) (128 < off%64+w) id id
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
private def start (c : Bool) := if c then wireChainStart else wireCarryStart
private def code (c : Bool) := if c then wireChainCode else wireCarryCode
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

private def FamilyChecked (c : Bool) := ∀ i < countFields c,
  wireChecked c i (offset c i) (width c i) (index c i) (code c i)

private theorem fields_run (c : Bool) (checked : FamilyChecked c)
    (loaded : ∀ i < countFields c, CodeAt verifyImage (suffixPC (start c i)) (code c i))
    (s : MachineState) (raw : Sig) (ds : List Nat)
    (hp : s.pc = suffixPC (start c 0)) (hr : readBuffer s 80 2754 = raw)
    (hd : DigitsAt s ds) (hd' : ∀ j < 179, ds.getD j 0 < 512)
    (h8 : s.getReg .x8 = 0x450#64) (h9 : s.getReg .x9 = 0x4000#64)
    (h18 : s.getReg .x18 = 0x1000#64) (h20 : c → s.getReg .x20 = base20 0) :
    ∀ i ≤ countFields c,
    let n := start c i - start c 0
    ∃ t, Steps verifyImage s n n t ∧ t.pc = suffixPC (start c i) ∧
      RegsPreserved fieldClob s t ∧ (c → t.getReg .x20 = base20 i) ∧
      MemEqOutside [fieldRange c] s t ∧
      ∀ j < i, Stored t c j (fieldValue raw ds c j) := by
  intro i
  induction i with
  | zero =>
    intro _ n
    exact ⟨s, (Steps.refl s).of_eq (Nat.sub_self _).symm (Nat.sub_self _).symm, hp,
      fun _ _ => rfl, h20, fun _ _ => rfl, by intros; omega⟩
  | succ i ih =>
    intro hi n
    obtain ⟨u, st, pu, ru, u20, mu, old⟩ := ih (by omega)
    have hraw := (keep_sig mu (by cases c <;> decide) (by cases c <;> decide)).trans hr
    have H : i < 133 ∧ (width c i = 80 ∨ width c i = 105 ∨ width c i = 121) ∧
        offset c i + width c i ≤ 22032 ∧ index c i < 179 := by
      cases c
      · change i < 5 at hi
        change i < 133 ∧ (wireCarryWidth i = 80 ∨ wireCarryWidth i = 105 ∨ wireCarryWidth i = 121) ∧
          wireCarryOffset i + wireCarryWidth i ≤ 22032 ∧ 5+i < 179
        unfold wireCarryOffset wireCarryWidth
        split_ifs <;> omega
      · change i < 133 at hi
        exact ⟨hi, .inr (.inr rfl), by change 91+121*i+121 ≤ 22032; omega, by change 10+i < 179; omega⟩
    obtain ⟨hi', hw, hb, hj⟩ := H
    have hcode := loaded i hi
    have dg : u.getMem (BitVec.ofNat 64 (suffixDigitAddr (index c i))) =
        BitVec.ofNat 64 (ds.getD (index c i) 0) := by
      rw [mu _ (by
        intro a ha
        rw [List.mem_singleton.1 ha, bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)]
        right; unfold suffixDigitAddr
        cases c <;> simp only [fieldRange, Bool.false_eq_true, if_true, if_false] <;> omega)]
      exact hd _ hj
    obtain ⟨t, st', pt, rt, t20, mt⟩ := wire_run hcode (checked i hi) pu hi' (by omega)
      (by omega) hb hj hraw ((ru _ (by decide)).trans h8) ((ru _ (by decide)).trans h9)
      ((ru _ (by decide)).trans h18) u20 dg
    obtain ⟨new, keep⟩ := store_words hi hw (by intro h; subst c; rfl)
      (BitVec.isLt _) (hd' _ hj) mt
    have he : start c (i+1) = start c i + (code c i).length := by
      cases c
      · exact wireCarryStart_next _
      · exact wireChainStart_next _
    have hl : start c 0 ≤ start c i := by
      suffices h : Monotone (start c) from h (Nat.zero_le i)
      apply monotone_nat_of_le_succ
      intro j
      cases c
      · change wireCarryStart j ≤ wireCarryStart (j+1)
        rw [wireCarryStart_next]; exact Nat.le_add_right ..
      · change wireChainStart j ≤ wireChainStart (j+1)
        rw [wireChainStart_next]; exact Nat.le_add_right ..
    have hn : start c i - start c 0 + (code c i).length = n := by unfold n; omega
    refine ⟨t, (st.trans st').of_eq hn hn, ?_, ru.trans rt (fun _ h => h) (fun _ h => h), t20, mu.trans ?_, ?_⟩
    · rw [pt, he, suffixPC, suffixPC, BitVec.add_assoc, bv_ofNat_add, Nat.mul_add]
    · intro a ha
      apply keep
      have := ha _ List.mem_cons_self
      have := field_hit hi
      omega
    · intro j hj
      by_cases h : j = i
      · subst j; exact new
      intro k hk
      rw [keep _ (.inl (earlier hi (by omega) hk))]
      exact old j (by omega) _ hk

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
shrincs_block returnBlock := symRun {} returnCode (suffixPC 252) 2

private theorem do_return (s : MachineState) (hp : s.pc = suffixPC 252) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = 1#64 ∧
      RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st := symRun_sound returnBlock codeAt_wireReturn s hp (by simp [Result.obligs, returnBlock.res, Oblig.all])
  exact ⟨_, st, rfl, rfl, SymState.regsPreserved rfl s _, fun _ => rfl⟩

private def unpackRanges : List (Nat × Nat) :=
  [(0x1060, 0x1070), (0x1090, 0x10e0), (0x1a20, 0x1a48),
    (0x2000, 0x30a0), (0x4000, 0x4598), (0x5000, 0x5098)]

private theorem unpack_frame {s t : MachineState} {rs : List (Nat × Nat)}
    (hm : MemEqOutside rs s t) (h : ∀ r ∈ rs, r ∈ unpackRanges) :
    MemEqOutside unpackRanges s t := hm.mono fun _ ha r hr => ha r (h r hr)


/-- One cursor for the input bits and one each for the digit and result. -/
private def chainOff (i : Nat) := 91 + 121*i
private def chainDigit (i : Nat) := BitVec.ofNat 64 (suffixDigitAddr (10+i))
private def chainClob : List Reg :=
  [.x5,.x6,.x7,.x11,.x12,.x13,.x15,.x16,.x17,.x20,.x28]

private def chainPC (i : Nat) : Word :=
  if i < 133 then suffixPC 190 else suffixPC 217

private def ChainState (s : MachineState) (i : Nat) : Prop :=
  s.pc = chainPC i ∧ s.getReg .x12 = BitVec.ofNat 64 (chainOff i) ∧
    s.getReg .x13 = chainDigit i ∧ s.getReg .x15 = 0x4478#64 ∧
    s.getReg .x20 = BitVec.ofNat 64 (slotA i)

private def chainSeed (i : Nat) : SymState :=
  let r := RegFile.init.set .x12 (.c (BitVec.ofNat 64 (chainOff i)))
  let r := (r.set .x13 (.c (chainDigit i))).set .x15 (.c 0x4478#64)
  ⟨r.set .x20 (.c (BitVec.ofNat 64 (slotA i))), [], []⟩

private theorem chainSeed_eq {i : Nat} {s : MachineState} (hi : i < 133)
    (h : ChainState s i) : (chainSeed i).toState s (suffixPC 190) = s := by
  obtain ⟨hp,a,b,c,d⟩ := h
  rw [chainPC, if_pos hi] at hp
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext x
  cases x <;> first | rfl | exact a.symm | exact b.symm | exact c.symm | exact d.symm

private def chainPiece (off j : Nat) : E :=
  let srcAt (k : Nat) := E.ld (.c (BitVec.ofNat 64 (80 + 8*(off/64+k))))
  let cur := BitVec.ofNat 64 off
  .bin .or (.bin .srl (srcAt j) (.c cur))
    (.bin .sll (.bin .sll (srcAt (j+1)) (.c 1#64)) (.c (cur ^^^ 63#64)))

private def chainHigh (off : Nat) : E :=
  .bin .srl (.bin .sll (chainPiece off 1) (.c 7#64)) (.c 7#64)

private def chainResult (i : Nat) (rf : RegFile) : Result :=
  let a := slotA i
  let d := E.ld (.c (chainDigit i))
  let h := E.bin .or (chainHigh (chainOff i)) (.bin .sll d (.c 57#64))
  let out : SymMem := [
    (⟨none, BitVec.ofNat 64 (a+16)⟩, .bin .srl d (.c 7#64)),
    (⟨none, BitVec.ofNat 64 (a+8)⟩, h),
    (⟨none, BitVec.ofNat 64 a⟩, chainPiece (chainOff i) 0)]
  ⟨⟨rf, out, []⟩, .c (chainPC (i+1)), .branch, 27, 27⟩

/-- Each iteration is checked with arbitrary initial RAM. The two shift
amounts are masked by the RV64 instructions themselves, even at k = 0. -/
private def ChainOK (i : Nat) : Prop :=
  ∃ rf, symRunAux {} wireChainLoop (suffixPC 190) 27 (chainSeed i) =
      some (chainResult i rf) ∧
    regFilePreserved chainClob rf = true ∧
    rf.get .x12 = .c (BitVec.ofNat 64 (chainOff (i+1))) ∧
    rf.get .x13 = .c (chainDigit (i+1)) ∧
    rf.get .x15 = .c 0x4478#64 ∧
    rf.get .x20 = .c (BitVec.ofNat 64 (slotA (i+1))) ∧
    (BitVec.ofNat 64 (chainOff i)).toNat % 64 = chainOff i % 64 ∧
    (BitVec.ofNat 64 (chainOff i) ^^^ 63#64).toNat % 64 = 63 - chainOff i % 64

set_option maxHeartbeats 12000000 in
private theorem chain_checked (i : Fin 133) : ChainOK i.val := by
  fin_cases i <;> exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem chain_pair {s : MachineState} {raw : Sig} (hr : readBuffer s 80 2754 = raw)
    {off : Nat} (hb : off+121 ≤ 22032)
    (k : (BitVec.ofNat 64 off).toNat % 64 = off % 64)
    (l : (BitVec.ofNat 64 off ^^^ 63#64).toNat % 64 = 63 - off % 64) :
    let v := (raw.extractLsb' off 121).toNat
    (chainPiece off 0).eval s = BitVec.ofNat 64 v ∧
    (chainHigh off).eval s = BitVec.ofNat 64 (v / 2^64) := by
  let word := fun j => s.getMem (BitVec.ofNat 64 (80 + 8*(off/64+j)))
  have he := pair_math (word 0) (word 1) (word 2) (k := off%64) (w := 121)
    (by omega) (by decide) (by decide) True True (fun _ => trivial) (fun _ => trivial)
  dsimp only [word] at he
  rw [sig_window hr off 121 (by omega) hb] at he
  have hshift (x : Word) : (x <<< (1 : Nat)) <<< (63-off%64) = x <<< (64-off%64) := by
    rw [← BitVec.shiftLeft_add, show 1 + (63-off%64) = 64-off%64 by omega]
  simpa only [chainPiece, chainHigh, E.eval, BinOp.eval, k, l,
    show (1#64).toNat % 64 = 1 from rfl, show (7#64).toNat % 64 = 7 from rfl,
    show (128:Nat)-121 = 7 from rfl, hshift, part, if_true, Nat.add_zero,
    show (1:Nat)+1 = 2 from rfl] using he


private theorem chain_step {s : MachineState} {i : Nat} {raw : Sig} {d : Nat}
    (hi : i < 133) (hs : ChainState s i) (hraw : readBuffer s 80 2754 = raw)
    (hd : s.getMem (chainDigit i) = BitVec.ofNat 64 d) (hd' : d < 512) :
    let v := (raw.extractLsb' (chainOff i) 121).toNat
    ∃ t, Steps verifyImage s 27 27 t ∧ ChainState t (i+1) ∧
      RegsPreserved chainClob s t ∧ Stored t true i (v+d*2^121) ∧
      ∀ a : Word, a.toNat < dst true i ∨ dst true i + 24 ≤ a.toNat →
        t.getMem a = s.getMem a := by
  intro v
  obtain ⟨rf, hc, hregs, r12, r13, r15, r20, k, l⟩ := chain_checked ⟨i,hi⟩
  let r := chainResult i rf
  have run := (symRunAux_sound {} verifyImage s _ _ _ _ _ hc codeAt_wireLoop
    (by simp [chainResult])).1
  change Steps verifyImage ((chainSeed i).toState s (suffixPC 190)) 27 27
    (r.st.toState s (chainPC (i+1))) at run
  rw [chainSeed_eq hi hs] at run
  refine ⟨_, run, ?_, SymState.regsPreserved hregs s _, ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> rw [SymState.toState_getReg]
    · exact congrArg (fun e : E => e.eval s) r12
    · exact congrArg (fun e : E => e.eval s) r13
    · exact congrArg (fun e : E => e.eval s) r15
    · exact congrArg (fun e : E => e.eval s) r20
  · apply store_words (s := s) (c := true) (i := i) (v := v) (w := 121)
      hi (.inr (.inr rfl)) (fun _ => rfl) (BitVec.isLt _) hd'
    intro p
    have pair := chain_pair hraw (off := chainOff i) (by unfold chainOff; omega) k l
    simp only [SymState.toState_getMem, r, chainResult, memEval, Addr.eval, dst,
      true_and, if_true, E.eval, BinOp.eval, hd, pair.1, pair.2,
      show (7#64 : Word).toNat % 64 = 7 from rfl,
      show (57#64 : Word).toNat % 64 = 57 from rfl,
      show (121:Nat)-64 = 57 from rfl, v]

shrincs_block chainInitBlock := symRun {} wireChainInit (suffixPC 187) 3

private theorem chain_prefix (s : MachineState) (raw : Sig) (ds : List Nat)
    (hp : s.pc = VF_PC_unpack_chains) (hr : readBuffer s 80 2754 = raw)
    (hd : DigitsAt s ds) (bd : ∀ j < 179, ds.getD j 0 < 512)
    (h9 : s.getReg .x9 = 0x4000#64) (h20 : s.getReg .x20 = 0x2000#64) :
    ∀ i ≤ 133, ∃ t, Steps verifyImage s (3+27*i) (3+27*i) t ∧
      ChainState t i ∧ RegsPreserved chainClob s t ∧ MemEqOutside [fieldRange true] s t ∧
      ∀ j < i, Stored t true j (fieldValue raw ds true j) := by
  intro i
  induction i with
  | zero =>
    intro _
    have run := symRun_sound chainInitBlock codeAt_wireInit s hp
      (by simp [Result.obligs, chainInitBlock.res, Oblig.all])
    refine ⟨_, run, ⟨rfl, rfl, ?_, ?_, h20⟩, SymState.regsPreserved rfl s _,
      fun _ _ => rfl, by intros; omega⟩
    · change s.getReg .x9 + 80#64 = chainDigit 0
      rw [h9]; rfl
    · change s.getReg .x9 + 1144#64 = 0x4478#64
      rw [h9]; rfl
  | succ i ih =>
    intro hi
    obtain ⟨u, run, hu, ru, mu, old⟩ := ih (by omega)
    have hraw := (keep_sig mu (by decide) (by decide)).trans hr
    have dg : u.getMem (chainDigit i) = BitVec.ofNat 64 (ds.getD (10+i) 0) := by
      rw [mu _ (by
        intro a ha
        rw [List.mem_singleton.1 ha]
        right
        change 0x30a0 ≤ (BitVec.ofNat 64 (suffixDigitAddr (10+i))).toNat
        rw [bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)]
        unfold suffixDigitAddr; omega)]
      exact hd (10+i) (by omega)
    obtain ⟨t, step, ht, rt, new, keep⟩ := chain_step hi hu hraw dg (bd (10+i) (by omega))
    have len : 3 + 27*i + 27 = 3 + 27*(i+1) := by omega
    refine ⟨t, (run.trans step).of_eq len len, ht,
      ru.trans rt (fun _ h => h) (fun _ h => h), mu.trans ?_, ?_⟩
    · intro a ha
      apply keep
      have hb := ha _ List.mem_cons_self
      have he := field_hit (c := true) (i := i) hi
      change (fieldRange true).1 ≤ dst true i ∧ dst true i + 24 ≤ (fieldRange true).2 at he
      omega
    · intro j hj
      by_cases h : j = i
      · subst j; exact new
      intro k hk
      rw [keep _ (.inl (earlier (c := true) (i := i) (j := j) (k := k) hi (by omega) hk))]
      exact old j (by omega) _ hk

/-- Five-iteration carry loop (`wireCarryInit ++ wireCarryLoop`, 35 words, 141 steps exact). -/
private def carryClob : List Reg :=
  [.x5,.x6,.x7,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28]

private def carryPC (i : Nat) : Word :=
  if i < 5 then suffixPC 224 else suffixPC 252

private def carrySrc (i : Nat) : Word :=
  BitVec.ofNat 64 (80 + 8 * (wireCarryOffset i / 64))

private def carryDigit (i : Nat) : Word :=
  BitVec.ofNat 64 (suffixDigitAddr (5 + i))

private def carryDst (i : Nat) : Word :=
  BitVec.ofNat 64 (0x1090 + 16 * i)

private def carrySh (i : Nat) : Word :=
  BitVec.ofNat 64 (wireCarryOffset i % 64)

private def carryW (i : Nat) : Word :=
  BitVec.ofNat 64 (wireCarryWidth i)

private def carrySteps (i : Nat) : Nat :=
  if wireCarryOffset i % 64 + wireCarryWidth i < 128 then 25 else 28

private def CarryState (s : MachineState) (i : Nat) : Prop :=
  s.pc = carryPC i ∧ s.getReg .x11 = carrySrc i ∧ s.getReg .x12 = carryDigit i ∧
    s.getReg .x13 = carryDst i ∧ s.getReg .x14 = BitVec.ofNat 64 (suffixDigitAddr 10) ∧
    s.getReg .x15 = carrySh i ∧ s.getReg .x16 = carryW i ∧ s.getReg .x17 = 128#64

private def carrySeed (i : Nat) : SymState :=
  let r := RegFile.init.set .x11 (.c (carrySrc i))
  let r := r.set .x12 (.c (carryDigit i))
  let r := r.set .x13 (.c (carryDst i))
  let r := r.set .x14 (.c (BitVec.ofNat 64 (suffixDigitAddr 10)))
  let r := r.set .x15 (.c (carrySh i))
  let r := r.set .x16 (.c (carryW i))
  ⟨r.set .x17 (.c 128#64), [], []⟩

private theorem carrySeed_eq {i : Nat} {s : MachineState} (hi : i < 5)
    (h : CarryState s i) : (carrySeed i).toState s (suffixPC 224) = s := by
  obtain ⟨hp, h11, h12, h13, h14, h15, h16, h17⟩ := h
  rw [carryPC, if_pos hi] at hp
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext x
  cases x <;> simp only [carrySeed, SymState.toState_getReg, RegFile.get, RegFile.set, RegFile.init, E.eval]
  all_goals first | rfl | exact h11.symm | exact h12.symm | exact h13.symm | exact h14.symm | exact h15.symm | exact h16.symm | exact h17.symm

private def carryLo (off : Nat) : E :=
  let s0 := E.ld (.c (BitVec.ofNat 64 (80 + 8 * (off / 64))))
  let s1 := E.ld (.c (BitVec.ofNat 64 (80 + 8 * (off / 64 + 1))))
  let sh := BitVec.ofNat 64 (off % 64)
  .bin .or (.bin .srl s0 (.c sh)) (.bin .sll s1 (.c (0#64 - sh)))

private def carryHi (off w : Nat) (dig : Word) : E :=
  let s1 := E.ld (.c (BitVec.ofNat 64 (80 + 8 * (off / 64 + 1))))
  let s2 := E.ld (.c (BitVec.ofNat 64 (80 + 8 * (off / 64 + 2))))
  let sh := BitVec.ofNat 64 (off % 64)
  let rawHi :=
    if off % 64 + w < 128 then .bin .srl s1 (.c sh)
    else .bin .or (.bin .srl s1 (.c sh)) (.bin .sll s2 (.c (0#64 - sh)))
  let masked := .bin .srl (.bin .sll rawHi (.c (0#64 - BitVec.ofNat 64 w))) (.c (0#64 - BitVec.ofNat 64 w))
  .bin .or masked (.bin .sll (.ld (.c dig)) (.c (BitVec.ofNat 64 w)))

private def carryTaken (i : Nat) : Bool :=
  decide (wireCarryOffset i % 64 + wireCarryWidth i < 128)

private def carryTailSteps (i : Nat) : Nat :=
  if carryTaken i then 16 else 19

private def carryTailCode (i : Nat) : List (BitVec 32) :=
  if carryTaken i then wireCarryLoop.drop 12 else wireCarryLoop.drop 9

private def carryTailPC (i : Nat) : Word :=
  if carryTaken i then suffixPC 236 else suffixPC 233

private def carryResult (i : Nat) (rf : RegFile) : Result :=
  let a := 0x1090 + 16 * i
  let out : SymMem := [
    (⟨none, BitVec.ofNat 64 (a + 8)⟩, carryHi (wireCarryOffset i) (wireCarryWidth i) (carryDigit i)),
    (⟨none, BitVec.ofNat 64 a⟩, carryLo (wireCarryOffset i))]
  ⟨⟨rf, out, []⟩, .c (carryPC (i + 1)), .branch, carryTailSteps i, carryTailSteps i⟩

private def CarryOK (i : Nat) : Prop :=
  ∃ pre rf,
    symRunAux {} wireCarryLoop (suffixPC 224) 9 (carrySeed i) = some pre ∧
    pre.pc = .c (carryTailPC i) ∧
    pre.steps = 9 ∧ pre.cycles = 9 ∧ pre.st.mem = [] ∧ pre.st.obl = [] ∧
    symRunAux {} (carryTailCode i) (carryTailPC i) (carryTailSteps i) pre.st =
      some (carryResult i rf) ∧
    regFilePreserved carryClob rf = true ∧
    rf.get .x11 = .c (carrySrc (i + 1)) ∧
    rf.get .x12 = .c (carryDigit (i + 1)) ∧
    rf.get .x13 = .c (carryDst (i + 1)) ∧
    rf.get .x14 = .c (BitVec.ofNat 64 (suffixDigitAddr 10)) ∧
    rf.get .x15 = .c (carrySh (i + 1)) ∧
    rf.get .x16 = .c (carryW (i + 1)) ∧
    rf.get .x17 = .c 128#64

private theorem carry_checked (i : Fin 5) : CarryOK i.val := by
  fin_cases i <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

shrincs_block carryInitBlock := symRun {} wireCarryInit (suffixPC 217) 7

private theorem carry_pair {s : MachineState} {raw : Sig} (hr : readBuffer s 80 2754 = raw)
    {i : Nat} (hi : i < 5) :
    let off := wireCarryOffset i
    let w := wireCarryWidth i
    let v := (raw.extractLsb' off w).toNat
    (carryLo off).eval s = BitVec.ofNat 64 v ∧
    ∀ {d : Nat}, s.getMem (carryDigit i) = BitVec.ofNat 64 d → d < 512 →
      (carryHi off w (carryDigit i)).eval s = BitVec.ofNat 64 ((v + d * 2 ^ w) / 2 ^ 64) := by
  intro off w v
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  have hbnd : off + w ≤ 22032 := by rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
  have hw : w = 80 ∨ w = 105 := by rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
  let word := fun j => s.getMem (BitVec.ofNat 64 (80 + 8 * (off / 64 + j)))
  have he := pair_math (word 0) (word 1) (word 2) (k := off % 64) (w := w)
    (by omega) (by omega) (by omega) True (¬ (off % 64 + w < 128))
    (fun _ => trivial) (fun h => by omega)
  dsimp only [word] at he
  rw [sig_window hr off w (by omega) hbnd] at he
  have hm1 : (BitVec.ofNat 64 (off % 64)).toNat % 64 = off % 64 := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hm2 : (0#64 - BitVec.ofNat 64 (off % 64)).toNat % 64 = 64 - off % 64 := by
    have : off % 64 = 56 ∨ off % 64 = 8 ∨ off % 64 = 49 ∨ off % 64 = 26 ∨ off % 64 = 3 := by
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide
    rcases this with h | h | h | h | h <;> simp [h]
  have hm3 : (0#64 - BitVec.ofNat 64 w).toNat % 64 = 128 - w := by
    rcases hw with h | h <;> simp [h]
  have hm4 : (BitVec.ofNat 64 w).toNat % 64 = w - 64 := by
    rcases hw with h | h <;> simp [h]
  refine ⟨?_, ?_⟩
  · simpa only [carryLo, E.eval, BinOp.eval, hm1, hm2, part, if_true, Nat.add_zero] using he.1
  · intro d hd hd'
    have hhi : (carryHi off w (carryDigit i)).eval s =
        BitVec.ofNat 64 (v / 2 ^ 64) ||| (BitVec.ofNat 64 d <<< (w - 64)) := by
      simp only [carryHi, E.eval, BinOp.eval, hd, hm2, hm3, hm4]
      by_cases hlt : off % 64 + w < 128
      · rw [if_pos hlt]; simp only [E.eval, BinOp.eval, hm1]
        have h2 := he.2; rw [part, if_neg (by omega)] at h2
        rw [h2]
      · rw [if_neg hlt]; simp only [E.eval, BinOp.eval, hm1, hm2]
        have h2 := he.2; rw [part, if_pos (by omega)] at h2
        rw [h2]
    rw [hhi]
    have hvlt : v < 2 ^ w := BitVec.isLt _
    have hpow : v / 2 ^ 64 < 2 ^ (w - 64) := by
      have : 2 ^ w = 2 ^ 64 * 2 ^ (w - 64) := by rw [← Nat.pow_add]; congr 1; omega
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rw [mul_comm, ← this]; exact hvlt)
    have hdb : d * 2 ^ (w - 64) < 2 ^ 64 := by
      rcases hw with hw' | hw' <;> rw [hw'] <;> omega
    rw [bv_or_shift_eq_add hpow (by omega) hdb]
    congr 1
    have : 2 ^ w = 2 ^ 64 * 2 ^ (w - 64) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this, Nat.mul_left_comm d (2 ^ 64), Nat.add_mul_div_left _ _ (by decide)]

private theorem carry_step {s : MachineState} {i : Nat} {raw : Sig} {d : Nat}
    (hi : i < 5) (hs : CarryState s i) (hraw : readBuffer s 80 2754 = raw)
    (hd : s.getMem (carryDigit i) = BitVec.ofNat 64 d) (hd' : d < 512) :
    let v := (raw.extractLsb' (wireCarryOffset i) (wireCarryWidth i)).toNat
    ∃ t, Steps verifyImage s (carrySteps i) (carrySteps i) t ∧ CarryState t (i + 1) ∧
      RegsPreserved carryClob s t ∧ Stored t false i (v + d * 2 ^ wireCarryWidth i) ∧
      ∀ a : Word, a.toNat < dst false i ∨ dst false i + 16 ≤ a.toNat →
        t.getMem a = s.getMem a := by
  intro v
  obtain ⟨pre, rf, hpre, hprepc, hpres, hprec, hprem, hpreo, hc, hregs, r11, r12, r13, r14, r15, r16, r17⟩ :=
    carry_checked ⟨i, hi⟩
  have runPre := (symRunAux_sound {} verifyImage s _ _ _ _ _ hpre codeAt_wireCarryLoop
    (by simp [hpreo])).1
  have hcodeTail : CodeAt verifyImage (carryTailPC i) (carryTailCode i) := by
    unfold carryTailPC carryTailCode carryTaken
    by_cases hlt : wireCarryOffset i % 64 + wireCarryWidth i < 128
    · rw [if_pos (decide_eq_true hlt), if_pos (decide_eq_true hlt)]
      exact CodeAt.sub codeAt_wireCarryLoop 12 16 (by decide)
    · rw [if_neg (by simp [hlt]), if_neg (by simp [hlt])]
      exact CodeAt.sub codeAt_wireCarryLoop 9 19 (by decide)
  let sMid := pre.st.toState s (carryTailPC i)
  have hrun1 : Steps verifyImage s 9 9 sMid := by
    rw [carrySeed_eq hi hs, hpres, hprec] at runPre
    simpa only [sMid, Result.toState, hprepc, E.eval] using runPre
  let r := carryResult i rf
  have runTail := (symRunAux_sound {} verifyImage s _ _ _ _ _ hc hcodeTail
    (by simp [carryResult])).1
  have hrun2 : Steps verifyImage sMid (carryTailSteps i) (carryTailSteps i)
      (r.st.toState s (carryPC (i + 1))) := runTail
  have hsteps : 9 + carryTailSteps i = carrySteps i := by
    unfold carryTailSteps carryTaken carrySteps
    by_cases hlt : wireCarryOffset i % 64 + wireCarryWidth i < 128
    · simp [hlt]
    · simp [hlt]
  have run : Steps verifyImage s (carrySteps i) (carrySteps i) (r.st.toState s (carryPC (i + 1))) :=
    (hrun1.trans hrun2).of_eq hsteps hsteps
  refine ⟨_, run, ?_, SymState.regsPreserved hregs s _, ?_, ?_⟩
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [SymState.toState_getReg]
    · exact congrArg (fun e : E => e.eval s) r11
    · exact congrArg (fun e : E => e.eval s) r12
    · exact congrArg (fun e : E => e.eval s) r13
    · exact congrArg (fun e : E => e.eval s) r14
    · exact congrArg (fun e : E => e.eval s) r15
    · exact congrArg (fun e : E => e.eval s) r16
    · exact congrArg (fun e : E => e.eval s) r17
  · intro j hj
    change j < 2 at hj
    have pair := carry_pair hraw hi
    have hlo := pair.1
    have hhi := pair.2 hd hd'
    have hne : BitVec.ofNat 64 (0x1090 + 16 * i) ≠ BitVec.ofNat 64 (0x1090 + 16 * i + 8) :=
      fun e => by have := congrArg BitVec.toNat e; rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
    change (r.st.toState s _).getMem (BitVec.ofNat 64 (dst false i + 8 * j)) = _
    simp only [dst, Bool.false_eq_true, if_false, SymState.toState_getMem, r, carryResult, memEval, Addr.eval]
    interval_cases j
    · simp only [Nat.mul_zero, Nat.add_zero, hne, if_true, if_false, hlo]
      have hdiv : (v + d * 2 ^ wireCarryWidth i) / 2 ^ (64 * 0) = v + d * 2 ^ wireCarryWidth i := by simp
      have hge64 : 64 ≤ wireCarryWidth i := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
      have hmul : 2 ^ wireCarryWidth i = 2 ^ 64 * 2 ^ (wireCarryWidth i - 64) := by
        rw [← Nat.pow_add]; congr 1; omega
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, hmul]
      rw [Nat.mul_left_comm d (2 ^ 64), Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
    · simp only [Nat.mul_one, hne.symm, if_true, if_false, hhi]; rfl
  · intro a ha
    change (r.st.toState s _).getMem a = s.getMem a
    simp only [SymState.toState_getMem, r, carryResult, memEval, Addr.eval]
    have hne0 : a ≠ BitVec.ofNat 64 (0x1090 + 16 * i) := fun he => by
      have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this
      simp only [dst, Bool.false_eq_true, if_false] at ha; omega
    have hne8 : a ≠ BitVec.ofNat 64 (0x1090 + 16 * i + 8) := fun he => by
      have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt (by omega)] at this
      simp only [dst, Bool.false_eq_true, if_false] at ha; omega
    simp [hne0, hne8]

private theorem carry_prefix (s : MachineState) (raw : Sig) (ds : List Nat)
    (hp : s.pc = suffixPC 217) (hr : readBuffer s 80 2754 = raw)
    (hd : DigitsAt s ds) (bd : ∀ j < 179, ds.getD j 0 < 512)
    (h8 : s.getReg .x8 = 0x450#64) (h9 : s.getReg .x9 = 0x4000#64) (h18 : s.getReg .x18 = 0x1000#64) :
    ∃ t, Steps verifyImage s 141 141 t ∧ t.pc = suffixPC 252 ∧
      RegsPreserved carryClob s t ∧ MemEqOutside [fieldRange false] s t ∧
      ∀ j < 5, Stored t false j (fieldValue raw ds false j) := by
  have init := symRun_sound carryInitBlock codeAt_wireCarryInit s hp
    (by simp [Result.obligs, carryInitBlock.res, Oblig.all])
  let s0 := carryInitBlock.res.toState s
  have hst0 : CarryState s0 0 := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · change s.getReg .x8 + 992#64 = _; rw [h8]; rfl
    · change s.getReg .x9 + 40#64 = _; rw [h9]; rfl
    · change s.getReg .x18 + 144#64 = _; rw [h18]; rfl
    · change s.getReg .x9 + 80#64 = _; rw [h9]; rfl
  have hr0 : RegsPreserved carryClob s s0 := SymState.regsPreserved rfl s _
  have hm0 : ∀ a, s0.getMem a = s.getMem a := fun _ => rfl
  have step_all : ∀ i ≤ 5, ∃ t, Steps verifyImage s0 ((List.range i).map carrySteps).sum
      ((List.range i).map carrySteps).sum t ∧
      CarryState t i ∧ RegsPreserved carryClob s0 t ∧ MemEqOutside [fieldRange false] s0 t ∧
      ∀ j < i, Stored t false j (fieldValue raw ds false j) := by
    intro i; induction i with
    | zero =>
      intro _; exact ⟨s0, Steps.refl _, hst0, fun _ _ => rfl, fun _ _ => rfl, by intros; omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨u, ru, hu, rgu, mu, old⟩ := ih (by omega)
      have hrawu := (keep_sig mu (by decide) (by decide)).trans hr
      have dgu : u.getMem (carryDigit i) = BitVec.ofNat 64 (ds.getD (5 + i) 0) := by
        rw [mu _ (by
          intro r hrm; rw [List.mem_singleton.1 hrm]
          change _ < 0x1090 ∨ 0x10e0 ≤ _; right
          unfold carryDigit
          rw [bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)]
          unfold suffixDigitAddr; omega)]
        exact (hm0 _).trans (hd (5 + i) (by omega))
      obtain ⟨t, st, ht, rgt, new, keep⟩ := carry_step hi hu hrawu dgu (bd (5 + i) (by omega))
      have hsum : ((List.range (i + 1)).map carrySteps).sum =
          ((List.range i).map carrySteps).sum + carrySteps i := by
        rw [List.range_succ, List.map_append, List.sum_append]; simp
      refine ⟨t, (ru.trans st).of_eq hsum.symm hsum.symm, ht,
        rgu.trans rgt (fun _ h => h) (fun _ h => h), mu.trans ?_, ?_⟩
      · intro a ha; apply keep
        have hb := ha _ List.mem_cons_self
        simp only [fieldRange, Bool.false_eq_true, if_false, dst] at hb ⊢; omega
      · intro j hj
        by_cases hji : j = i
        · subst j; exact new
        · intro k hk
          have hk' : k < 2 := hk
          rw [keep _ (by
            simp only [dst, Bool.false_eq_true, if_false]
            rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          exact old j (by omega) k hk
  obtain ⟨t, rt, ht, rgt, mt, stored⟩ := step_all 5 le_rfl
  have h134 : ((List.range 5).map carrySteps).sum = 134 := by decide +kernel
  rw [h134] at rt
  refine ⟨t, init.trans rt, ht.1, hr0.trans rgt (fun _ h => h) (fun _ h => h),
    fun a ha => (mt a ha).trans (hm0 a), stored⟩

private theorem unpack_good (_hd : FamilyChecked false)
    (s : MachineState) (raw : Sig) (p : ParsedSig)
    (hpc : s.pc = VF_PC_unpack_sig) (hro : RodataAt s) (hraw : readBuffer s 80 2754 = raw)
    (hp : decodeSig raw = some p) :
    ∃ t, Steps verifyImage s 11117 17063 t ∧ RegsPreserved allClob s t ∧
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
  obtain ⟨v, stv, fields, rv, mv, chains⟩ :=
    chain_prefix u raw ds pu hr du bd h9 h20 133 le_rfl
  have pv : v.pc = suffixPC 217 := fields.1
  have dv : DigitsAt v ds := by
    intro i hi
    rw [mv _ (by
      intro r hr
      rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by unfold suffixDigitAddr; omega)]
      right; change 0x30a0 ≤ _; unfold suffixDigitAddr; omega)]
    exact du i hi
  obtain ⟨w, stw, pw, rw', mw, pairs⟩ :=
    carry_prefix v raw ds pv ((keep_sig mv (by decide) (by decide)).trans hr) dv bd
      ((rv _ (by decide)).trans h8) ((rv _ (by decide)).trans h9) ((rv _ (by decide)).trans h18)
  obtain ⟨t, stt, pt, ok, rt, mt⟩ := do_return w pw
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
      exact ⟨t, 7370, 13316, by decide, by decide, st.trans st',
        ru.trans rt (fun _ h => h) (by decide),
        (unpack_frame mu (by decide)).trans (fun a _ => mt a), pt⟩
    · obtain ⟨_, t, st, pt, rt, mt⟩ := unpack_salt_reject s raw hpc hraw (Nat.le_of_not_gt hs)
      exact ⟨t, 16, 16, by decide, by decide, st, rt, unpack_frame mt (by decide), pt⟩
  | some p =>
    obtain ⟨t, st, rt, mt, pt, ok, post⟩ :=
      unpack_good (fun i hi => carries_checked ⟨i,hi⟩)
        s raw p hpc hro hraw e
    exact ⟨t, 11117, 17063, by decide, by decide, st, rt, mt, pt, ok, post⟩

end ShrincsGolfCandidate.S2769.Machine.Survive
