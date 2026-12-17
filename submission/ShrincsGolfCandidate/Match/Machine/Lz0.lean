-- Byte-level Zero-Run + LZ77 decompressor (34 words, relocatable, supports disjoint & in-place dst < src).
import ShrincsGolfCandidate.Match.Machine.DpCalls

namespace ShrincsGolfCandidate.S2769.Machine.Lz0

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

/-! ### 1. The 34-word RV64IM decoder (`x10 = src`, `x11 = dst`, `x12 = dst_end`) -/

def code : List (BitVec 32) := [
  0x00054283#32, 0x00150513#32, 0xfc028313#32, 0x00035e63#32, 0x00128313#32, 0x00058023#32,
  0x00158593#32, 0xfff30313#32, 0xfe031ae3#32, 0x0600006f#32, 0xfc030393#32, 0x0003da63#32,
  0x00130313#32, 0x00050393#32, 0x00650533#32, 0x0300006f#32, 0x00054e03#32, 0x00150513#32,
  0xfc038313#32, 0x00034c63#32, 0x00054283#32, 0x00150513#32, 0x00829293#32, 0x005e6e33#32,
  0x00030393#32, 0x00238313#32, 0x41c583b3#32, 0x0003c283#32, 0x00558023#32, 0x00138393#32,
  0x00158593#32, 0xfff30313#32, 0xfe0316e3#32, 0xf6c59ee3#32]

theorem code_len : code.length = 34 := rfl

/-! ### 2. Byte-level memory view & frame -/

private theorem mem24 : MEMORY_BYTES = 2 ^ 24 := rfl
private theorem W_congr {a b : Nat} (h : a = b) : W a = W b := congrArg W h

theorem extractByte_replaceByte (w : Word) (pos j : Nat) (b : Byte) (hp : pos < 8) (hj : j < 8) :
    extractByte (replaceByte w pos b) j = if j = pos then b else extractByte w j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases he : j = pos
  · subst he
    rw [if_pos rfl, extractByte_getLsbD, decide_eq_true hi, Bool.true_and]
    simp only [replaceByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    have hlt : j * 8 + i < 64 := by omega
    have hge : ¬(j * 8 + i < j * 8) := by omega
    have hsub : j * 8 + i - j * 8 = i := by omega
    have hi64 : i < 64 := by omega
    have hff : (0xFF#64 : Word).getLsbD i = true := by
      have : i < 8 := hi; interval_cases i <;> decide
    simp [hlt, hge, hsub, hi, hi64, hff]
  · rw [if_neg he, extractByte_getLsbD, extractByte_getLsbD, decide_eq_true hi, Bool.true_and]
    simp only [replaceByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
      BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
    have hlt : j * 8 + i < 64 := by omega
    by_cases hltp : j * 8 + i < pos * 8
    · simp [hlt, hltp]
    · have hge8 : 8 ≤ j * 8 + i - pos * 8 := by omega
      have hlt64 : j * 8 + i - pos * 8 < 64 := by omega
      have hff : (0xFF#64 : Word).getLsbD (j * 8 + i - pos * 8) = false := by
        rw [BitVec.getLsbD_ofNat, decide_eq_true hlt64, Bool.true_and]
        have : (0xFF : Nat) < 2 ^ (j * 8 + i - pos * 8) := by
          calc 0xFF < 2 ^ 8 := by decide
            _ ≤ 2 ^ (j * 8 + i - pos * 8) := Nat.pow_le_pow_right (by decide) hge8
        exact Nat.testBit_eq_false_of_lt this
      have hb : b.getLsbD (j * 8 + i - pos * 8) = false := BitVec.getLsbD_of_ge b _ hge8
      simp [hlt, hltp, hlt64, hff, hb, ← BitVec.getLsbD_eq_getElem]

structure ByteFrame (a b : Nat) (s t : MachineState) : Prop where
  byte : ∀ p < MEMORY_BYTES, (p < a ∨ b ≤ p) → t.getByte (W p) = s.getByte (W p)
  mem : ∀ q : Word, (q.toNat < a - a % 8 ∨ b ≤ q.toNat) → t.getMem q = s.getMem q

theorem ByteFrame.congr {s s' t t' : MachineState} {a b : Nat}
    (f : ByteFrame a b s t) (hs : ∀ q, s'.getMem q = s.getMem q) (ht : ∀ q, t'.getMem q = t.getMem q) :
    ByteFrame a b s' t' :=
  ⟨fun p hp ho => by simpa [MachineState.getByte, hs, ht] using f.byte p hp ho,
   fun q hq => by rw [ht, hs]; exact f.mem q hq⟩

private theorem mem_toState_nil {st : SymState} (h : st.mem = []) (s : MachineState) (p : Word) :
    ∀ q, (st.toState s p).getMem q = s.getMem q := fun _ => by
  simp [SymState.toState_getMem, h, memEval]

theorem ByteFrame.unchanged {s t : MachineState} {a : Nat} (h : ∀ q, t.getMem q = s.getMem q) :
    ByteFrame a a s t :=
  ⟨fun p _ _ => by simp [MachineState.getByte, h], fun q _ => h q⟩

theorem ByteFrame.link {s t u : MachineState} {a b c : Nat}
    (f : ByteFrame a b s t) (g : ByteFrame b c t u) (hab : a ≤ b) (hbc : b ≤ c) :
    ByteFrame a c s u :=
  ⟨fun p hp ho => (g.byte p hp (by omega)).trans (f.byte p hp (by omega)),
   fun q hq => (g.mem q (by omega)).trans (f.mem q (by omega))⟩

theorem ByteFrame.outside {s t : MachineState} {a b : Nat} (f : ByteFrame a b s t) (ha : a % 8 = 0) :
    MemEqOutside [(a, b)] s t := by
  intro q hq
  exact f.mem q (by simpa [ha] using hq)

theorem byte_put (s : MachineState) {p : Nat} (b : Byte) (hz : p + 1 ≤ MEMORY_BYTES) :
    let t := s.setByte (W p) b
    t.getByte (W p) = b ∧ ByteFrame p (p + 1) s t := by
  have hm := mem24
  have pt : (W p).toNat = p := bv_ofNat_toNat_of_lt (by omega)
  intro t
  refine ⟨?_, ?_, ?_⟩
  · simp only [t, MachineState.getByte, MachineState.setByte, MachineState.getMem_setMem_eq,
      byteOffset_eq, pt]
    rw [extractByte_replaceByte _ _ _ _ (by omega) (by omega), if_pos rfl]
  · intro q hq ho
    have qt : (W q).toNat = q := bv_ofNat_toNat_of_lt (by omega)
    simp only [t, MachineState.getByte, MachineState.setByte, byteOffset_eq, pt, qt]
    by_cases he : alignToDword (W q) = alignToDword (W p)
    · have back := congrArg BitVec.toNat he
      rw [alignToDword_toNat, alignToDword_toNat, pt, qt] at back
      rw [he, MachineState.getMem_setMem_eq, extractByte_replaceByte _ _ _ _ (by omega) (by omega),
          if_neg (by omega)]
    · rw [MachineState.getMem_setMem_ne he]
  · intro q hq
    apply MachineState.getMem_setMem_ne
    rw [ne_eq, ← BitVec.toNat_inj, alignToDword_toNat, pt]
    omega

def BytesAt (s : MachineState) (a : Nat) (bs : List Byte) : Prop :=
  ∀ (i : Nat) (hi : i < bs.length), s.getByte (W (a + i)) = bs[i]

theorem BytesAt.congr {s t : MachineState} {a : Nat} {bs : List Byte}
    (h : BytesAt s a bs) (hm : ∀ q, t.getMem q = s.getMem q) : BytesAt t a bs :=
  fun i hi => by simpa [MachineState.getByte, hm] using h i hi

theorem BytesAt.append {s : MachineState} {a : Nat} {xs ys : List Byte}
    (hx : BytesAt s a xs) (hy : BytesAt s (a + xs.length) ys) : BytesAt s a (xs ++ ys) := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]; exact hx i h
  · rw [List.length_append] at hi
    rw [List.getElem_append_right (by omega), show a + i = a + xs.length + (i - xs.length) by omega]
    exact hy _ (by omega)

theorem BytesAt.keep {s t : MachineState} {a b c : Nat} {bs : List Byte}
    (h : BytesAt s c bs) (f : ByteFrame a b s t)
    (hz : c + bs.length ≤ MEMORY_BYTES) (ho : c + bs.length ≤ a ∨ b ≤ c) : BytesAt t c bs := by
  intro i hi
  rw [f.byte (c + i) (by omega) (by omega)]
  exact h i hi

theorem BytesAt.drop {s : MachineState} {a : Nat} {bs : List Byte} (h : BytesAt s a bs) (k : Nat) :
    BytesAt s (a + k) (bs.drop k) := by
  intro i hi
  rw [List.length_drop] at hi
  rw [List.getElem_drop, show a + k + i = a + (k + i) by omega]
  exact h (k + i) (by omega)

theorem dataAt_to_bytesAt {s : MachineState} {a : Nat} {bs : List Byte}
    (h : DataAt bs a s) (ha : a % 8 = 0) (hl : bs.length % 8 = 0) (hz : a + bs.length ≤ MEMORY_BYTES) :
    BytesAt s a bs := by
  have hm := mem24
  intro i hi
  have hwa : (W a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
  have hga := getByte_aligned_eq s (W a) (by rw [hwa]; omega) (i / 8) (i % 8) (by omega) (by rw [hwa]; omega)
  rw [hwa, show BitVec.ofNat 64 (a + (8 * (i / 8) + i % 8)) = W (a + i) by simp only [W]; exact W_congr (by omega),
      show W a + BitVec.ofNat 64 (8 * (i / 8)) = W (a + 8 * (i / 8)) by simp only [W, BitVec.ofNat_add]] at hga
  rw [hga, h (i / 8) (by omega), extractByte_bytesToWordLE _ _ (by omega)]
  have hlen : (bs.drop (8 * (i / 8))).length ≥ 8 := by rw [List.length_drop]; omega
  rw [List.getElem?_eq_getElem (by rw [List.length_take]; omega), Option.getD_some,
      List.getElem_take, List.getElem_drop]
  congr 1; omega

theorem bytesAt_to_dataAt {s : MachineState} {a : Nat} {bs : List Byte}
    (h : BytesAt s a bs) (ha : a % 8 = 0) (hl : bs.length % 8 = 0) (hz : a + bs.length ≤ MEMORY_BYTES) :
    DataAt bs a s := by
  have hm := mem24
  intro i hi
  have hwa : (W a).toNat = a := bv_ofNat_toNat_of_lt (by omega)
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  have hga := getByte_aligned_eq s (W a) (by rw [hwa]; omega) i (bit / 8) (by omega) (by rw [hwa]; omega)
  rw [hwa, show W a + BitVec.ofNat 64 (8 * i) = W (a + 8 * i) by simp only [W, BitVec.ofNat_add],
      show BitVec.ofNat 64 (a + (8 * i + bit / 8)) = W (a + (8 * i + bit / 8)) from rfl] at hga
  have hbyte := congrArg (fun b : Byte => b.getLsbD (bit % 8)) (hga.symm.trans (h (8 * i + bit / 8) (by omega)))
  rw [extractByte_getLsbD, decide_eq_true (by omega), Bool.true_and, show bit / 8 * 8 + bit % 8 = bit by omega] at hbyte
  rw [hbyte]
  have hr := congrArg (fun b : Byte => b.getLsbD (bit % 8)) (extractByte_bytesToWordLE ((bs.drop (8 * i)).take 8) (bit / 8) (by omega))
  rw [extractByte_getLsbD, decide_eq_true (by omega), Bool.true_and, show bit / 8 * 8 + bit % 8 = bit by omega] at hr
  rw [hr, List.getElem?_eq_getElem (by rw [List.length_take, List.length_drop]; omega), Option.getD_some,
      List.getElem_take, List.getElem_drop]

/-! ### 3. Pure LZ0 opcodes, encoder, decoder, and cost model -/

inductive LzOp where
  | zero (len : Nat)
  | lit (bs : List Byte)
  | m1 (len dist : Nat)
  | m2 (len dist : Nat)
  deriving DecidableEq

def encOp : LzOp → List Byte
  | .zero len => [BitVec.ofNat 8 (len - 1)]
  | .lit bs => BitVec.ofNat 8 (63 + bs.length) :: bs
  | .m1 len dist => [BitVec.ofNat 8 (126 + len), BitVec.ofNat 8 dist]
  | .m2 len dist => [BitVec.ofNat 8 (190 + len), BitVec.ofNat 8 (dist % 256), BitVec.ofNat 8 (dist / 256)]

def encOps (ops : List LzOp) : List Byte := ops.flatMap encOp

def copyBytes (out : List Byte) (dist : Nat) : Nat → List Byte
  | 0 => out
  | n + 1 =>
    let b := out.getD (out.length - dist) 0#8
    copyBytes (out ++ [b]) dist n

theorem copyBytes_length (out : List Byte) (dist : Nat) :
    ∀ n, (copyBytes out dist n).length = out.length + n
  | 0 => by simp [copyBytes]
  | n + 1 => by simp [copyBytes, copyBytes_length, Nat.add_assoc, Nat.add_comm]

def applyOp (out : List Byte) : LzOp → List Byte
  | .zero len => out ++ List.replicate len 0#8
  | .lit bs => out ++ bs
  | .m1 len dist => copyBytes out dist len
  | .m2 len dist => copyBytes out dist len

def evalOps (out : List Byte) : List LzOp → List Byte
  | [] => out
  | op :: ops => evalOps (applyOp out op) ops

def opOutLen : LzOp → Nat
  | .zero len => len
  | .lit bs => bs.length
  | .m1 len _ => len
  | .m2 len _ => len

def opCost : LzOp → Nat
  | .zero len => 5 + 4 * len + 2
  | .lit bs => 10 + 6 * bs.length + 1
  | .m1 len _ => 12 + 6 * len + 1
  | .m2 len _ => 17 + 6 * len + 1

def opsCost : List LzOp → Nat
  | [] => 0
  | op :: ops => opCost op + opsCost ops

theorem applyOp_length (out : List Byte) (op : LzOp) :
    (applyOp out op).length = out.length + opOutLen op := by
  cases op with
  | zero len => simp [applyOp, opOutLen]
  | lit bs => simp [applyOp, opOutLen]
  | m1 len dist => simp [applyOp, opOutLen, copyBytes_length]
  | m2 len dist => simp [applyOp, opOutLen, copyBytes_length]

def opValid (outLen : Nat) : LzOp → Bool
  | .zero len => decide (1 ≤ len ∧ len ≤ 64)
  | .lit bs => decide (1 ≤ bs.length ∧ bs.length ≤ 64)
  | .m1 len dist => decide (2 ≤ len ∧ len ≤ 65 ∧ 1 ≤ dist ∧ dist ≤ 255 ∧ dist ≤ outLen)
  | .m2 len dist => decide (2 ≤ len ∧ len ≤ 65 ∧ 1 ≤ dist ∧ dist ≤ 65535 ∧ dist ≤ outLen)

/-- Checks opcode validity AND non-clobbering of unread input for arbitrary `src`, `dst`
(works for both disjoint `dst + totalOut ≤ src` and in-place `dst < src`!). -/
def opsSafe (src dst outLen : Nat) : List LzOp → Bool
  | [] => true
  | op :: ops =>
    let inLen := (encOp op).length
    let oLen := opOutLen op
    opValid outLen op &&
    decide (dst + outLen + oLen ≤ src + inLen ∨ src + (encOps (op :: ops)).length ≤ dst + outLen) &&
    opsSafe (src + inLen) dst (outLen + oLen) ops

def opsOutLen : List LzOp → Nat
  | [] => 0
  | op :: ops => opOutLen op + opsOutLen ops

theorem evalOps_length (out : List Byte) : ∀ ops, (evalOps out ops).length = out.length + opsOutLen ops
  | [] => by simp [evalOps, opsOutLen]
  | op :: ops => by simp [evalOps, opsOutLen, evalOps_length, applyOp_length, Nat.add_assoc]

def copyBytesRev (rev : List Byte) (dist : Nat) : Nat → List Byte
  | 0 => rev
  | n + 1 => copyBytesRev (rev.getD (dist - 1) 0#8 :: rev) dist n

def applyOpRev (rev : List Byte) : LzOp → List Byte
  | .zero len => List.replicate len 0#8 ++ rev
  | .lit bs => bs.reverse ++ rev
  | .m1 len dist => copyBytesRev rev dist len
  | .m2 len dist => copyBytesRev rev dist len

def evalOpsRev (rev : List Byte) : List LzOp → List Byte
  | [] => rev
  | op :: ops => evalOpsRev (applyOpRev rev op) ops

private theorem getD_reverse {xs : List Byte} {d : Nat} (hd1 : 1 ≤ d) (hd2 : d ≤ xs.length) :
    xs.reverse.getD (d - 1) 0#8 = xs.getD (xs.length - d) 0#8 := by
  have h1 : d - 1 < xs.reverse.length := by simp; omega
  have h2 : xs.length - d < xs.length := by omega
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getElem_reverse]
  congr 1; omega

private theorem copyBytesRev_eq (dist : Nat) (hd1 : 1 ≤ dist) :
    ∀ n (out : List Byte), dist ≤ out.length →
      (copyBytesRev out.reverse dist n).reverse = copyBytes out dist n
  | 0, out, _ => by simp [copyBytesRev, copyBytes]
  | n + 1, out, hd2 => by
    simp only [copyBytesRev, copyBytes]
    rw [getD_reverse hd1 hd2]
    have hrev : out.getD (out.length - dist) 0#8 :: out.reverse = (out ++ [out.getD (out.length - dist) 0#8]).reverse := by
      simp
    rw [hrev]
    exact copyBytesRev_eq dist hd1 n (out ++ [out.getD (out.length - dist) 0#8]) (by simp; omega)

private theorem applyOpRev_eq (out : List Byte) (op : LzOp) (hv : opValid out.length op = true) :
    (applyOpRev out.reverse op).reverse = applyOp out op := by
  cases op with
  | zero len => simp [applyOpRev, applyOp]
  | lit bs => simp [applyOpRev, applyOp]
  | m1 len dist =>
    simp only [opValid, decide_eq_true_eq] at hv
    exact copyBytesRev_eq dist hv.2.2.1 len out hv.2.2.2.2
  | m2 len dist =>
    simp only [opValid, decide_eq_true_eq] at hv
    exact copyBytesRev_eq dist hv.2.2.1 len out hv.2.2.2.2

theorem evalOpsRev_eq :
    ∀ (ops : List LzOp) (src dst : Nat) (out : List Byte),
      opsSafe src dst out.length ops = true →
      (evalOpsRev out.reverse ops).reverse = evalOps out ops
  | [], _, _, out, _ => by simp [evalOpsRev, evalOps]
  | op :: ops, src, dst, out, hs => by
    simp only [opsSafe, Bool.and_eq_true] at hs
    have h1 := applyOpRev_eq out op hs.1.1
    have hlen : (applyOp out op).length = out.length + opOutLen op := applyOp_length out op
    simp only [evalOpsRev, evalOps]
    rw [← List.reverse_reverse (applyOpRev out.reverse op), h1]
    exact evalOpsRev_eq ops (src + (encOp op).length) dst (applyOp out op) (by rw [hlen]; exact hs.2)

/-! ### 4. Primitive `lbu`/`sb` steps & basic blocks of `code` -/

private theorem fetch_at {im : Image} {pc : Word} (hc : CodeAt im pc code) {s : MachineState}
    (i : Nat) (hi : i < 34) (hpc : s.pc = pc + W (4 * i)) :
    fetch im s = decodeInstruction (code[i]'(by rw [code_len]; exact hi)) := by
  exact CodeAt.fetch_at hc i (code[i]'(by rw [code_len]; exact hi))
    (by rw [List.getElem?_eq_getElem (by rw [code_len]; exact hi)]) s hpc

private theorem step_lbu {im : Image} {s : MachineState} {rd rs : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.LBU rd rs off))) {a : Nat}
    (addr : s.getReg rs + signExtend12 off = W a) (hz : a + 1 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setReg rd ((s.getByte (W a)).zeroExtend 64)).setPC (s.pc + 4)) := by
  have hm := mem24
  have acc : accessValid (W a) 1 = true := by
    apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.LBU rd rs off)) =
      some ((s.setReg rd ((s.getByte (W a)).zeroExtend 64)).setPC (s.pc + 4)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, addr, acc, ↓reduceIte, execInstrBr]
  exact Steps.step hf step (Steps.refl _)

private theorem step_sb {im : Image} {s : MachineState} {rs1 rs2 : Reg} {off : BitVec 12}
    (hf : fetch im s = some (.base (.SB rs1 rs2 off))) {a : Nat}
    (addr : s.getReg rs1 + signExtend12 off = W a) (hz : a + 1 ≤ MEMORY_BYTES) :
    Steps im s 1 1 ((s.setByte (W a) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4)) := by
  have hm := mem24
  have acc : accessValid (W a) 1 = true := by
    apply accessValid_of_nat <;> rw [W, bv_ofNat_toNat_of_lt (by omega)] <;> omega
  have step : ordinaryStep s (.base (.SB rs1 rs2 off)) =
      some ((s.setByte (W a) ((s.getReg rs2).truncate 8)).setPC (s.pc + 4)) := by
    simp only [ordinaryStep, memoryArgumentsValid, memAccess, addr, acc, ↓reduceIte, execInstrBr]
  exact Steps.step hf step (Steps.refl _)

def sl (i n : Nat) : List (BitVec 32) := (code.drop i).take n

shrincs_block bDec0    := symRun {} (sl 1 3)  0x1000#64 4
shrincs_block bZInit   := symRun {} (sl 4 1)  0x1000#64 2
shrincs_block bZAdv    := symRun {} (sl 6 3)  0x1000#64 4
shrincs_block bZJump   := symRun {} (sl 9 1)  0x1000#64 2
shrincs_block bDec1    := symRun {} (sl 10 2) 0x1000#64 3
shrincs_block bLitInit := symRun {} (sl 12 4) 0x1000#64 5
shrincs_block bMDec    := symRun {} (sl 17 3) 0x1000#64 4
shrincs_block bM2Tail  := symRun {} (sl 21 4) 0x1000#64 5
shrincs_block bMFin    := symRun {} (sl 25 2) 0x1000#64 3
shrincs_block bCpAdv   := symRun {} (sl 29 4) 0x1000#64 5
shrincs_block bCheck   := symRun {} (sl 33 1) 0x1000#64 2

private theorem code_sub {im : Image} {pc : Word} (hc : CodeAt im pc code) (i n : Nat) (h : i + n ≤ 34) :
    CodeAt im (pc + W (4 * i)) (sl i n) :=
  CodeAt.sub hc i n (by rw [code_len]; exact h)

private theorem rel_pc (pc : Word) (i j : Nat) :
    (0x1000#64 + W (4 * j)) + ((pc + W (4 * i)) - 0x1000#64) = pc + W (4 * (i + j)) := by
  simp only [W, BitVec.ofNat_add, Nat.mul_add]; bv_omega

private theorem rel_pc_sub (pc : Word) (i j k : Nat) (hk : k ≤ i + j) :
    (0x1000#64 + W (4 * j) - W (4 * k)) + ((pc + W (4 * i)) - 0x1000#64) = pc + W (4 * (i + j - k)) := by
  simp only [W]
  have h1 : 4 * (i + j - k) + 4 * k = 4 * i + 4 * j := by omega
  have h2 : BitVec.ofNat 64 (4 * (i + j - k)) + BitVec.ofNat 64 (4 * k) =
      BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * j) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, h1]
  bv_omega

private theorem slt_add_neg64 {x : Nat} (hx : x < 256) :
    (W x + 0xffffffffffffffc0#64).slt 0#64 = decide (x < 64) := by
  have hx' : (W x).toNat = x := bv_ofNat_toNat_of_lt (by omega)
  have hc : (0xffffffffffffffc0#64 : Word).toNat = 2 ^ 64 - 64 := by decide
  rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_cond, BitVec.toInt_zero, BitVec.toNat_add, hx', hc]
  by_cases h : x < 64
  · have hlt : (x + (2 ^ 64 - 64)) % 2 ^ 64 = 2 ^ 64 - 64 + x := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hlt, if_neg (by omega), decide_eq_true (by omega), decide_eq_true h]
  · have hge : (x + (2 ^ 64 - 64)) % 2 ^ 64 = x - 64 := by
      have : x + (2 ^ 64 - 64) = (x - 64) + 2 ^ 64 := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hge, if_pos (by omega), decide_eq_false (by omega), decide_eq_false h]

private theorem add_neg64_of_ge {x : Nat} (hx : 64 ≤ x) (hx2 : x < 256) :
    W x + 0xffffffffffffffc0#64 = W (x - 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
      show (0xffffffffffffffc0#64 : Word).toNat = 2 ^ 64 - 64 by decide,
      bv_ofNat_toNat_of_lt (by omega)]
  have : x + (2 ^ 64 - 64) = (x - 64) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem add_neg1_of_pos {x : Nat} (hx : 1 ≤ x) (hx2 : x < 2 ^ 32) :
    W x + 0xffffffffffffffff#64 = W (x - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega),
      show (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 by decide,
      bv_ofNat_toNat_of_lt (by omega)]
  have : x + (2 ^ 64 - 1) = (x - 1) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem zeroExtend_ofNat {n : Nat} (hn : n < 256) :
    (BitVec.ofNat 8 n).zeroExtend 64 = W n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
      bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem add_small (a b : Nat) (h : a + b < 2 ^ 64) : W a + W b = W (a + b) := by
  simp only [W, ← BitVec.ofNat_add]

private theorem sub_small {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) : W a - W b = W (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega)]
  have : 2 ^ 64 - b + a = (a - b) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem rp_trans {r1 r2 : List Reg} {s t u : MachineState}
    (h1 : RegsPreserved r1 s t) (h2 : RegsPreserved r2 t u) :
    RegsPreserved (r1 ++ r2) s u := by
  intro r hr
  exact (h2 r (fun m => hr (List.mem_append_right r1 m))).trans (h1 r (fun m => hr (List.mem_append_left r2 m)))

private theorem rp_sub {r1 r2 : List Reg} {s t : MachineState}
    (h : RegsPreserved r1 s t) (sub : r1.all (fun r => r ∈ r2) = true) : RegsPreserved r2 s t := by
  intro r hr; apply h r; intro hm
  exact hr (decide_eq_true_eq.mp ((List.all_eq_true.mp sub) r hm))

private theorem getReg_setPC_setReg_eq (s : MachineState) (rd : Reg) (v p : Word) (h : rd ≠ .x0) :
    ((s.setReg rd v).setPC p).getReg rd = v := by
  change (s.setReg rd v).getReg rd = v; exact MachineState.getReg_setReg_eq h

private theorem rp_setPC_setReg (s : MachineState) (rd : Reg) (v p : Word) :
    RegsPreserved [rd] s ((s.setReg rd v).setPC p) := by
  intro r hr; change (s.setReg rd v).getReg r = s.getReg r
  have hne : r ≠ rd := by simpa using hr
  exact MachineState.getReg_setReg_ne s rd r v hne.symm

private theorem bne_w {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (W a == W b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro eq; have := congrArg BitVec.toNat eq
    rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

/-! ### 5. Inner loops (`zloop` and `copy`) -/

private theorem zloop_run {im : Image} {pc : Word} (hc : CodeAt im pc code) :
    ∀ (len dst : Nat) (s : MachineState),
      1 ≤ len → len ≤ 64 → dst + len ≤ MEMORY_BYTES →
      s.pc = pc + W (4 * 5) → s.getReg .x6 = W len → s.getReg .x11 = W dst →
      ∃ t, Steps im s (4 * len) (4 * len) t ∧ t.pc = pc + W (4 * 9) ∧
        BytesAt t dst (List.replicate len 0#8) ∧ ByteFrame dst (dst + len) s t ∧
        t.getReg .x11 = W (dst + len) ∧ RegsPreserved [.x6, .x11] s t := by
  have hm := mem24
  intro len
  induction len with
  | zero => intro _ _ h; omega
  | succ len ih =>
    intro dst s _ hlen hz hpc hx6 hx11
    have hf5 : fetch im s = some (.base (.SB .x11 .x0 0#12)) := (fetch_at hc 5 (by decide) hpc).trans rfl
    have hs1 := step_sb hf5 (a := dst) (by rw [hx11]; simp [signExtend12, W]) (by omega)
    set u1 := (s.setByte (W dst) ((s.getReg .x0).truncate 8)).setPC (s.pc + 4)
    have htr : (s.getReg .x0).truncate 8 = 0#8 := by simp [MachineState.getReg]
    have ⟨hb1, hf1⟩ := byte_put s 0#8 (p := dst) (by omega)
    have hu1_b : u1.getByte (W dst) = 0#8 := by
      simp only [u1, MachineState.setPC, MachineState.getByte, htr]; exact hb1
    have hu1_f : ByteFrame dst (dst + 1) s u1 :=
      hf1.congr (fun _ => rfl) (fun q => by change (s.setByte (W dst) ((s.getReg .x0).truncate 8)).getMem q = (s.setByte (W dst) 0#8).getMem q; rw [htr])
    have hu1_pc : u1.pc = pc + W (4 * 6) := by simp only [u1, MachineState.setPC, hpc, W]; bv_omega
    have hcA := code_sub hc 6 3 (by decide)
    let p2 := bZAdv.res.pc.eval u1 + ((pc + W (4 * 6)) - 0x1000#64)
    let u2 := bZAdv.res.st.toState u1 p2
    have hs2 : Steps im u1 3 3 u2 := symRun_reloc bZAdv rfl hcA u1 hu1_pc trivial
    have hu2_rp : RegsPreserved [.x6, .x11] s u2 := SymState.regsPreserved rfl u1 _
    have hu2_x6 : u2.getReg .x6 = W len := by
      simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bZAdv.res, E.eval]
      rw [show u1.getReg .x6 = W (len + 1) from hx6]; exact add_neg1_of_pos (by omega) (by omega)
    have hu2_x11 : u2.getReg .x11 = W (dst + 1) := by
      simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bZAdv.res, E.eval]
      rw [show u1.getReg .x11 = W dst from hx11]; exact add_small dst 1 (by omega)
    have hcond : (u1.getReg .x6 + 0xffffffffffffffff#64 == 0#64) = decide (len = 0) := by
      have h : u1.getReg .x6 + 0xffffffffffffffff#64 = W len := by
        simpa [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bZAdv.res, E.eval] using hu2_x6
      rw [h]; exact bne_w (by omega) (by decide)
    have hu2_mem : ∀ q, u2.getMem q = u1.getMem q := mem_toState_nil rfl u1 p2
    have hu2_f : ByteFrame dst (dst + 1) s u2 := hu1_f.congr (fun _ => rfl) hu2_mem
    have hu2_b : u2.getByte (W dst) = 0#8 := by simpa [MachineState.getByte, hu2_mem] using hu1_b
    cases len with
    | zero =>
      have hu2_pc : u2.pc = pc + W (4 * 9) := by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bZAdv.res, E.eval, hcond, decide_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 6 3
      refine ⟨u2, hs1.trans hs2, hu2_pc, ?_, hu2_f, hu2_x11, hu2_rp⟩
      intro i hi; have : i = 0 := by simp at hi; omega
      subst this; simpa using hu2_b
    | succ len' =>
      have hu2_pc : u2.pc = pc + W (4 * 5) := by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bZAdv.res, E.eval, hcond,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.not_false, ↓reduceIte]
        simpa [W] using rel_pc_sub pc 6 2 3 (by decide)
      obtain ⟨t, ht, htp, htb, htf, htx11, htrp⟩ :=
        ih (dst + 1) u2 (by omega) (by omega) (by omega) hu2_pc hu2_x6 hu2_x11
      have htot : Steps im s (4 * (len' + 1 + 1)) (4 * (len' + 1 + 1)) t := by
        have h := (hs1.trans hs2).trans ht
        rw [show 1 + 3 + 4 * (len' + 1) = 4 * (len' + 1 + 1) by omega] at h; exact h
      have hba : BytesAt t dst (List.replicate (len' + 1 + 1) 0#8) := by
        rw [List.replicate_succ]
        have hfirst : BytesAt t dst [0#8] := by
          intro i hi; have : i = 0 := by simp at hi; omega
          subst this; rw [Nat.add_zero, htf.byte dst (by omega) (Or.inl (by omega))]; exact hu2_b
        exact hfirst.append htb
      refine ⟨t, htot, htp, hba, ?_, ?_, rp_sub (rp_trans hu2_rp htrp) (by decide)⟩
      · have hf := hu2_f.link htf (by omega) (by omega)
        rwa [show dst + 1 + (len' + 1) = dst + (len' + 1 + 1) by omega] at hf
      · rw [htx11]; exact W_congr (by omega)

/-- Literal copy loop (`copy`, PC 27 -> 33): copies `bs` from `src` to `dst` when `dst + bs.length ≤ src ∨ src + bs.length ≤ dst`. -/
private theorem copy_lit_run {im : Image} {pc : Word} (hc : CodeAt im pc code) :
    ∀ (bs : List Byte) (src dst : Nat) (s : MachineState),
      1 ≤ bs.length → bs.length ≤ 65 →
      src + bs.length ≤ MEMORY_BYTES → dst + bs.length ≤ MEMORY_BYTES →
      (dst + bs.length ≤ src + bs.length ∧ dst ≤ src ∨ src + bs.length ≤ dst) →
      BytesAt s src bs →
      s.pc = pc + W (4 * 27) → s.getReg .x6 = W bs.length →
      s.getReg .x7 = W src → s.getReg .x11 = W dst →
      ∃ t, Steps im s (6 * bs.length) (6 * bs.length) t ∧ t.pc = pc + W (4 * 33) ∧
        BytesAt t dst bs ∧ ByteFrame dst (dst + bs.length) s t ∧
        t.getReg .x11 = W (dst + bs.length) ∧ RegsPreserved [.x5, .x6, .x7, .x11] s t := by
  have hm := mem24
  intro bs
  induction bs with
  | nil => intro _ _ _ h; simp at h
  | cons b bs ih =>
    intro src dst s _ hlen hsz hdz hsep hbs hpc hx6 hx7 hx11
    have hf27 : fetch im s = some (.base (.LBU .x5 .x7 0#12)) := (fetch_at hc 27 (by decide) hpc).trans rfl
    have hs1 := step_lbu hf27 (a := src) (by rw [hx7]; simp [signExtend12, W]) (by omega)
    set u1 := (s.setReg .x5 ((s.getByte (W src)).zeroExtend 64)).setPC (s.pc + 4)
    have hu1_x5 : u1.getReg .x5 = b.zeroExtend 64 := by
      simp only [u1, MachineState.setPC, MachineState.getReg_setReg_eq]
      have h0 := hbs 0 (by simp); rw [Nat.add_zero] at h0; rw [h0]; rfl
    have hu1_pc : u1.pc = pc + W (4 * 28) := by simp only [u1, MachineState.setPC, hpc, W]; bv_omega
    have hf28 : fetch im u1 = some (.base (.SB .x11 .x5 0#12)) := (fetch_at hc 28 (by decide) hu1_pc).trans rfl
    have hs2 := step_sb hf28 (a := dst) (by rw [show u1.getReg .x11 = W dst from hx11]; simp [signExtend12, W]) (by omega)
    set u2 := (u1.setByte (W dst) ((u1.getReg .x5).truncate 8)).setPC (u1.pc + 4)
    have htr : (u1.getReg .x5).truncate 8 = b := by
      rw [hu1_x5]; apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate]
    have ⟨hb2, hf2⟩ := byte_put u1 b (p := dst) (by omega)
    have hu2_b : u2.getByte (W dst) = b := by
      simp only [u2, MachineState.setPC, MachineState.getByte, htr]; exact hb2
    have hu2_f : ByteFrame dst (dst + 1) s u2 :=
      hf2.congr (fun _ => rfl) (fun q => by change (u1.setByte (W dst) ((u1.getReg .x5).truncate 8)).getMem q = (u1.setByte (W dst) b).getMem q; rw [htr])
    have hu2_pc : u2.pc = pc + W (4 * 29) := by simp only [u2, MachineState.setPC, hu1_pc, W]; bv_omega
    have hcA := code_sub hc 29 4 (by decide)
    let p3 := bCpAdv.res.pc.eval u2 + ((pc + W (4 * 29)) - 0x1000#64)
    let u3 := bCpAdv.res.st.toState u2 p3
    have hs3 : Steps im u2 4 4 u3 := symRun_reloc bCpAdv rfl hcA u2 hu2_pc trivial
    have hu3_rp2 : RegsPreserved [.x6, .x7, .x11] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_rp : RegsPreserved [.x5, .x6, .x7, .x11] s u3 := by
      intro r hr
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x11 := by simp at hr; exact hr
      exact (hu3_rp2 r (by simp [hne.2])).trans (MachineState.getReg_setReg_ne s .x5 r _ hne.1.symm)
    have hu3_x6 : u3.getReg .x6 = W bs.length := by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bCpAdv.res, E.eval]
      have h : u2.getReg .x6 = W (bs.length + 1) := hx6
      rw [h]; exact add_neg1_of_pos (by omega) (by simp only [List.length_cons] at hlen; omega)
    have hu3_x7 : u3.getReg .x7 = W (src + 1) := by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bCpAdv.res, E.eval]
      rw [show u2.getReg .x7 = W src from hx7]; exact add_small src 1 (by omega)
    have hu3_x11 : u3.getReg .x11 = W (dst + 1) := by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bCpAdv.res, E.eval]
      rw [show u2.getReg .x11 = W dst from hx11]; exact add_small dst 1 (by omega)
    have hcond : (u2.getReg .x6 + 0xffffffffffffffff#64 == 0#64) = decide (bs.length = 0) := by
      have h : u2.getReg .x6 + 0xffffffffffffffff#64 = W bs.length := by
        simpa [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bCpAdv.res, E.eval] using hu3_x6
      rw [h]; exact bne_w (by simp only [List.length_cons] at hlen; omega) (by decide)
    have hu3_mem : ∀ q, u3.getMem q = u2.getMem q := mem_toState_nil rfl u2 p3
    have hu3_f : ByteFrame dst (dst + 1) s u3 := hu2_f.congr (fun _ => rfl) hu3_mem
    have hu3_b : u3.getByte (W dst) = b := by simpa [MachineState.getByte, hu3_mem] using hu2_b
    cases bs with
    | nil =>
      have hu3_pc : u3.pc = pc + W (4 * 33) := by
        simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bCpAdv.res, E.eval, hcond, List.length_nil,
          decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 29 4
      refine ⟨u3, (hs1.trans hs2).trans hs3, hu3_pc, ?_, hu3_f, hu3_x11, hu3_rp⟩
      intro i hi; have : i = 0 := by simp at hi; omega
      subst this; simpa using hu3_b
    | cons b' bs' =>
      have hu3_pc : u3.pc = pc + W (4 * 27) := by
        simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bCpAdv.res, E.eval, hcond, List.length_cons,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.not_false, ↓reduceIte]
        simpa [W] using rel_pc_sub pc 29 3 5 (by decide)
      have hbs' : BytesAt u3 (src + 1) (b' :: bs') := by
        have hd : BytesAt s (src + 1) (b' :: bs') := hbs.drop 1
        exact hd.keep hu3_f (by simp only [List.length_cons] at hsz ⊢; omega) (by simp only [List.length_cons] at hsep ⊢; rcases hsep with h | h <;> omega)
      obtain ⟨t, ht, htp, htb, htf, htx11, htrp⟩ :=
        ih (src + 1) (dst + 1) u3 (by simp) (by simp only [List.length_cons] at hlen ⊢; omega) (by simp only [List.length_cons] at hsz ⊢; omega)
          (by simp only [List.length_cons] at hdz ⊢; omega) (by simp only [List.length_cons] at hsep ⊢; rcases hsep with h | h <;> [left; right] <;> omega) hbs' hu3_pc hu3_x6 hu3_x7 hu3_x11
      have htot : Steps im s (6 * (b :: b' :: bs').length) (6 * (b :: b' :: bs').length) t := by
        have h := ((hs1.trans hs2).trans hs3).trans ht
        simp only [List.length_cons] at h ⊢
        rw [show 1 + 1 + 4 + 6 * (bs'.length + 1) = 6 * (bs'.length + 1 + 1) by omega] at h; exact h
      have hba : BytesAt t dst (b :: b' :: bs') := by
        have hfirst : BytesAt t dst [b] := by
          intro i hi; have : i = 0 := by simp at hi; omega
          subst this; rw [Nat.add_zero, htf.byte dst (by omega) (Or.inl (by omega))]; exact hu3_b
        exact hfirst.append htb
      refine ⟨t, htot, htp, hba, ?_, ?_, rp_sub (rp_trans hu3_rp htrp) (by decide)⟩
      · have hf := hu3_f.link htf (by omega) (by simp only [List.length_cons]; omega)
        rwa [show dst + 1 + (b' :: bs').length = dst + (b :: b' :: bs').length by simp only [List.length_cons]; omega] at hf
      · rw [htx11]; exact W_congr (by simp only [List.length_cons]; omega)

/-- Overlapping LZ match copy loop (`copy`, PC 27 -> 33): appends `len` bytes from `dist` back! -/
private theorem copy_match_run {im : Image} {pc : Word} (hc : CodeAt im pc code) :
    ∀ (len dist base : Nat) (out : List Byte) (s : MachineState),
      1 ≤ len → len ≤ 65 → 1 ≤ dist → dist ≤ out.length →
      base + out.length + len ≤ MEMORY_BYTES →
      BytesAt s base out →
      s.pc = pc + W (4 * 27) → s.getReg .x6 = W len →
      s.getReg .x7 = W (base + out.length - dist) → s.getReg .x11 = W (base + out.length) →
      ∃ t, Steps im s (6 * len) (6 * len) t ∧ t.pc = pc + W (4 * 33) ∧
        BytesAt t base (copyBytes out dist len) ∧
        ByteFrame (base + out.length) (base + out.length + len) s t ∧
        t.getReg .x11 = W (base + out.length + len) ∧ RegsPreserved [.x5, .x6, .x7, .x11] s t := by
  have hm := mem24
  intro len
  induction len with
  | zero => intro _ _ _ _ h; omega
  | succ len ih =>
    intro dist base out s _ hlen hdist1 hdistle hz hout hpc hx6 hx7 hx11
    set dst := base + out.length
    set src := base + out.length - dist
    set b := out.getD (out.length - dist) 0#8
    have hb_eq : s.getByte (W src) = b := by
      have hlt : out.length - dist < out.length := by omega
      have h0 := hout (out.length - dist) hlt
      rw [show base + (out.length - dist) = src by omega] at h0
      rw [h0]; exact (List.getD_eq_getElem _ _ hlt).symm
    have hf27 : fetch im s = some (.base (.LBU .x5 .x7 0#12)) := (fetch_at hc 27 (by decide) hpc).trans rfl
    have hs1 := step_lbu hf27 (a := src) (by rw [hx7]; simp [signExtend12, W]) (by omega)
    set u1 := (s.setReg .x5 ((s.getByte (W src)).zeroExtend 64)).setPC (s.pc + 4)
    have hu1_x5 : u1.getReg .x5 = b.zeroExtend 64 := by
      rw [getReg_setPC_setReg_eq s .x5 _ _ (by decide), hb_eq]
    have hu1_pc : u1.pc = pc + W (4 * 28) := by simp only [u1, MachineState.setPC, hpc, W]; bv_omega
    have hf28 : fetch im u1 = some (.base (.SB .x11 .x5 0#12)) := (fetch_at hc 28 (by decide) hu1_pc).trans rfl
    have hs2 := step_sb hf28 (a := dst) (by rw [show u1.getReg .x11 = W dst from hx11]; simp [signExtend12, W]) (by omega)
    set u2 := (u1.setByte (W dst) ((u1.getReg .x5).truncate 8)).setPC (u1.pc + 4)
    have htr : (u1.getReg .x5).truncate 8 = b := by
      rw [hu1_x5]; apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, BitVec.truncate]
    have ⟨hb2, hf2⟩ := byte_put u1 b (p := dst) (by omega)
    have hu2_b : u2.getByte (W dst) = b := by
      simp only [u2, MachineState.setPC, MachineState.getByte, htr]; exact hb2
    have hu2_f : ByteFrame dst (dst + 1) s u2 :=
      hf2.congr (fun _ => rfl) (fun q => by change (u1.setByte (W dst) ((u1.getReg .x5).truncate 8)).getMem q = (u1.setByte (W dst) b).getMem q; rw [htr])
    have hu2_out : BytesAt u2 base (out ++ [b]) := by
      have h1 : BytesAt u2 base out := hout.keep hu2_f (by omega) (Or.inl (le_refl _))
      have h2 : BytesAt u2 dst [b] := by
        intro i hi; have : i = 0 := by simp at hi; omega
        subst this; simpa using hu2_b
      exact h1.append h2
    have hu2_pc : u2.pc = pc + W (4 * 29) := by simp only [u2, MachineState.setPC, hu1_pc, W]; bv_omega
    have hcA := code_sub hc 29 4 (by decide)
    let p3 := bCpAdv.res.pc.eval u2 + ((pc + W (4 * 29)) - 0x1000#64)
    let u3 := bCpAdv.res.st.toState u2 p3
    have hs3 : Steps im u2 4 4 u3 := symRun_reloc bCpAdv rfl hcA u2 hu2_pc trivial
    have hu3_rp2 : RegsPreserved [.x6, .x7, .x11] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_rp : RegsPreserved [.x5, .x6, .x7, .x11] s u3 := by
      intro r hr
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x11 := by simp at hr; exact hr
      exact (hu3_rp2 r (by simp [hne.2])).trans (MachineState.getReg_setReg_ne s .x5 r _ hne.1.symm)
    have hu3_x6 : u3.getReg .x6 = W len := by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bCpAdv.res, E.eval]
      rw [show u2.getReg .x6 = W (len + 1) from hx6]; exact add_neg1_of_pos (by omega) (by omega)
    have hu3_x7 : u3.getReg .x7 = W (base + (out ++ [b]).length - dist) := by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bCpAdv.res, E.eval]
      have h : u2.getReg .x7 + 1#64 = W (src + 1) := by rw [show u2.getReg .x7 = W src from hx7]; exact add_small src 1 (by omega)
      rw [h]; exact W_congr (by simp [src, dst]; omega)
    have hu3_x11 : u3.getReg .x11 = W (base + (out ++ [b]).length) := by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bCpAdv.res, E.eval]
      have h : u2.getReg .x11 + 1#64 = W (dst + 1) := by rw [show u2.getReg .x11 = W dst from hx11]; exact add_small dst 1 (by omega)
      rw [h]; exact W_congr (by simp [src, dst]; omega)
    have hcond : (u2.getReg .x6 + 0xffffffffffffffff#64 == 0#64) = decide (len = 0) := by
      have h : u2.getReg .x6 + 0xffffffffffffffff#64 = W len := by
        simpa [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bCpAdv.res, E.eval] using hu3_x6
      rw [h]; exact bne_w (by omega) (by decide)
    have hu3_mem : ∀ q, u3.getMem q = u2.getMem q := mem_toState_nil rfl u2 p3
    have hu3_f : ByteFrame dst (dst + 1) s u3 := hu2_f.congr (fun _ => rfl) hu3_mem
    have hu3_out : BytesAt u3 base (out ++ [b]) := hu2_out.congr hu3_mem
    cases len with
    | zero =>
      have hu3_pc : u3.pc = pc + W (4 * 33) := by
        simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bCpAdv.res, E.eval, hcond, decide_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact rel_pc pc 29 4
      refine ⟨u3, (hs1.trans hs2).trans hs3, hu3_pc, by simpa [copyBytes, b] using hu3_out,
        hu3_f, by rw [hu3_x11, List.length_append, List.length_singleton]; exact W_congr (by omega), hu3_rp⟩
    | succ len' =>
      have hu3_pc : u3.pc = pc + W (4 * 27) := by
        simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bCpAdv.res, E.eval, hcond,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.not_false, ↓reduceIte]
        simpa [W] using rel_pc_sub pc 29 3 5 (by decide)
      obtain ⟨t, ht, htp, htb, htf, htx11, htrp⟩ :=
        ih dist base (out ++ [b]) u3 (by omega) (by omega) hdist1 (by simp; omega)
          (by simp; omega) hu3_out hu3_pc hu3_x6 hu3_x7 hu3_x11
      have htot : Steps im s (6 * (len' + 1 + 1)) (6 * (len' + 1 + 1)) t := by
        have h := ((hs1.trans hs2).trans hs3).trans ht
        rw [show 1 + 1 + 4 + 6 * (len' + 1) = 6 * (len' + 1 + 1) by omega] at h; exact h
      refine ⟨t, htot, htp, by simpa [copyBytes, b] using htb, ?_, ?_,
        rp_sub (rp_trans hu3_rp htrp) (by decide)⟩
      · have hf := hu3_f.link (by simpa [List.length_append, dst, Nat.add_assoc] using htf) (by omega) (by omega)
        rwa [show base + (out.length + (1 + (len' + 1))) = base + out.length + (len' + 1 + 1) by omega] at hf
      · rw [htx11]; exact W_congr (by simp; omega)

/-! ### 6. One opcode step (`PC 0 -> PC 33`) & full `lz0_run` theorem -/

private theorem one_op_run {im : Image} {pc : Word} (hc : CodeAt im pc code)
    {op : LzOp} {src base : Nat} {out : List Byte} {s : MachineState}
    (hv : opValid out.length op = true)
    (hsz : src + (encOp op).length ≤ MEMORY_BYTES)
    (hdz : base + out.length + opOutLen op ≤ MEMORY_BYTES)
    (hsep : base + out.length + opOutLen op ≤ src + (encOp op).length ∨ src + (encOp op).length ≤ base + out.length)
    (hsrc : BytesAt s src (encOp op))
    (hout : BytesAt s base out)
    (hpc : s.pc = pc)
    (hx10 : s.getReg .x10 = W src) (hx11 : s.getReg .x11 = W (base + out.length)) :
    ∃ t, Steps im s (opCost op - 1) (opCost op - 1) t ∧ t.pc = pc + W (4 * 33) ∧
      BytesAt t base (applyOp out op) ∧
      ByteFrame (base + out.length) (base + out.length + opOutLen op) s t ∧
      t.getReg .x10 = W (src + (encOp op).length) ∧
      t.getReg .x11 = W (base + out.length + opOutLen op) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] s t := by
  have hm := mem24
  set dst := base + out.length
  -- Step 0: lbu x5, 0(x10)
  have hf0 : fetch im s = some (.base (.LBU .x5 .x10 0#12)) := (fetch_at hc 0 (by decide) (by simpa [W] using hpc)).trans rfl
  have hlen_pos : 0 < (encOp op).length := by cases op <;> simp [encOp]
  have hs0 := step_lbu hf0 (a := src) (by rw [hx10]; simp [signExtend12, W]) (by omega)
  set u0 := (s.setReg .x5 ((s.getByte (W src)).zeroExtend 64)).setPC (s.pc + 4)
  have hu0_pc : u0.pc = pc + W (4 * 1) := by simp only [u0, MachineState.setPC, hpc, W]; bv_omega
  have hcD0 := code_sub hc 1 3 (by decide)
  let p1 := bDec0.res.pc.eval u0 + ((pc + W (4 * 1)) - 0x1000#64)
  let u1 := bDec0.res.st.toState u0 p1
  have hs1 : Steps im u0 3 3 u1 := symRun_reloc bDec0 rfl hcD0 u0 hu0_pc trivial
  have hu1_rp : RegsPreserved [.x5, .x6, .x10] s u1 := by
    have h1 : RegsPreserved [.x6, .x10] u0 u1 := SymState.regsPreserved rfl u0 _
    intro r hr
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 := by simp at hr; exact hr
    exact (h1 r (by simp [hne.2])).trans (MachineState.getReg_setReg_ne s .x5 r _ hne.1.symm)
  have hu1_x10 : u1.getReg .x10 = W (src + 1) := by
    simp only [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bDec0.res, E.eval]
    rw [show u0.getReg .x10 = W src from hx10]; exact add_small src 1 (by omega)
  have hu1_mem : ∀ q, u1.getMem q = s.getMem q := mem_toState_nil rfl u0 p1
  have hu0_b0 : s.getByte (W src) = (encOp op)[0]'hlen_pos := by
    have h := hsrc 0 hlen_pos; simpa using h
  cases op with
  | zero len =>
    simp only [opValid, decide_eq_true_eq] at hv
    have hu0_x5 : u0.getReg .x5 = W (len - 1) := by
      rw [getReg_setPC_setReg_eq s .x5 _ _ (by decide), hu0_b0]; simp only [encOp, List.getElem_cons_zero]; exact zeroExtend_ofNat (by omega)
    have hslt : (u0.getReg .x5 + 0xffffffffffffffc0#64).slt 0#64 = true := by
      rw [hu0_x5, slt_add_neg64 (by omega)]; exact decide_eq_true (by omega)
    have hu1_pc : u1.pc = pc + W (4 * 4) := by
      simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bDec0.res, E.eval, hslt, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]; exact rel_pc pc 1 3
    -- bZInit (idx 4, 1 step)
    have hcZI := code_sub hc 4 1 (by decide)
    let p2 := bZInit.res.pc.eval u1 + ((pc + W (4 * 4)) - 0x1000#64)
    let u2 := bZInit.res.st.toState u1 p2
    have hs2 : Steps im u1 1 1 u2 := symRun_reloc bZInit rfl hcZI u1 hu1_pc trivial
    have hu2_pc : u2.pc = pc + W (4 * 5) := by
      simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bZInit.res, E.eval]; exact rel_pc pc 4 1
    have hu2_rp : RegsPreserved [.x6] u1 u2 := SymState.regsPreserved rfl u1 _
    have hu2_x6 : u2.getReg .x6 = W len := by
      simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bZInit.res, E.eval]
      have h : u1.getReg .x5 = W (len - 1) := by
        have r : RegsPreserved [.x6, .x10] u0 u1 := SymState.regsPreserved rfl u0 _
        exact (r .x5 (by decide)).trans hu0_x5
      rw [h, show (1#64 : Word) = W 1 from rfl, add_small (len - 1) 1 (by omega)]; exact W_congr (by omega)
    have hu2_mem : ∀ q, u2.getMem q = s.getMem q := fun q => (mem_toState_nil rfl u1 p2 q).trans (hu1_mem q)
    obtain ⟨u3, hsu3, hu3_pc, hb3, hf3, hu3_x11, hu3_rp⟩ :=
      zloop_run hc len dst u2 hv.1 hv.2 (by simpa [opOutLen] using hdz) hu2_pc hu2_x6
        ((hu2_rp .x11 (by decide)).trans ((hu1_rp .x11 (by decide)).trans hx11))
    -- bZJump (idx 9, 1 step -> PC 33)
    have hcZJ := code_sub hc 9 1 (by decide)
    let p4 := bZJump.res.pc.eval u3 + ((pc + W (4 * 9)) - 0x1000#64)
    let u4 := bZJump.res.st.toState u3 p4
    have hs4 : Steps im u3 1 1 u4 := symRun_reloc bZJump rfl hcZJ u3 hu3_pc trivial
    have hu4_pc : u4.pc = pc + W (4 * 33) := by
      simp only [u4, p4, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bZJump.res, E.eval]; exact rel_pc pc 9 24
    have hu4_rp : RegsPreserved [] u3 u4 := SymState.regsPreserved rfl u3 _
    have hu4_mem : ∀ q, u4.getMem q = u3.getMem q := mem_toState_nil rfl u3 p4
    have hf4 : ByteFrame dst (dst + len) s u4 := hf3.congr (fun q => (hu2_mem q).symm) hu4_mem
    have htot : Steps im s (opCost (.zero len) - 1) (opCost (.zero len) - 1) u4 := by
      have h := (((hs0.trans hs1).trans hs2).trans hsu3).trans hs4
      simpa [opCost, Nat.add_assoc] using h
    refine ⟨u4, htot, hu4_pc, ?_, hf4, ?_, (hu4_rp .x11 (by decide)).trans hu3_x11, ?_⟩
    · exact (hout.keep hf4 (by omega) (Or.inl (le_refl _))).append (hb3.congr hu4_mem)
    · exact (hu4_rp .x10 (by decide)).trans ((hu3_rp .x10 (by decide)).trans ((hu2_rp .x10 (by decide)).trans hu1_x10))
    · exact rp_sub (rp_trans (rp_trans (rp_trans hu1_rp hu2_rp) hu3_rp) hu4_rp) (by decide)
  | lit bs =>
    simp only [opValid, decide_eq_true_eq] at hv
    have hu0_x5 : u0.getReg .x5 = W (63 + bs.length) := by
      rw [getReg_setPC_setReg_eq s .x5 _ _ (by decide), hu0_b0]; simp only [encOp, List.getElem_cons_zero]; exact zeroExtend_ofNat (by omega)
    have hslt0 : (u0.getReg .x5 + 0xffffffffffffffc0#64).slt 0#64 = false := by
      rw [hu0_x5, slt_add_neg64 (by omega)]; exact decide_eq_false (by omega)
    have hu1_pc : u1.pc = pc + W (4 * 10) := by
      simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bDec0.res, E.eval, hslt0, Bool.not_false, ↓reduceIte]
      exact rel_pc pc 1 9
    have hu1_x6 : u1.getReg .x6 = W (bs.length - 1) := by
      simp only [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bDec0.res, E.eval, hu0_x5]
      rw [add_neg64_of_ge (by omega) (by omega)]; exact W_congr (by omega)
    -- bDec1 (idx 10..11, 2 steps -> PC 12)
    have hcD1 := code_sub hc 10 2 (by decide)
    let p2 := bDec1.res.pc.eval u1 + ((pc + W (4 * 10)) - 0x1000#64)
    let u2 := bDec1.res.st.toState u1 p2
    have hs2 : Steps im u1 2 2 u2 := symRun_reloc bDec1 rfl hcD1 u1 hu1_pc trivial
    have hslt1 : (u1.getReg .x6 + 0xffffffffffffffc0#64).slt 0#64 = true := by
      rw [hu1_x6, slt_add_neg64 (by omega)]; exact decide_eq_true (by omega)
    have hu2_pc : u2.pc = pc + W (4 * 12) := by
      simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bDec1.res, E.eval, hslt1, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]; exact rel_pc pc 10 2
    have hu2_rp : RegsPreserved [.x7] u1 u2 := SymState.regsPreserved rfl u1 _
    -- bLitInit (idx 12..15, 4 steps -> PC 27)
    have hcLI := code_sub hc 12 4 (by decide)
    let p3 := bLitInit.res.pc.eval u2 + ((pc + W (4 * 12)) - 0x1000#64)
    let u3 := bLitInit.res.st.toState u2 p3
    have hs3 : Steps im u2 4 4 u3 := symRun_reloc bLitInit rfl hcLI u2 hu2_pc trivial
    have hu3_pc : u3.pc = pc + W (4 * 27) := by
      simp only [u3, p3, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bLitInit.res, E.eval]; exact rel_pc pc 12 15
    have hu3_rp : RegsPreserved [.x6, .x7, .x10] u2 u3 := SymState.regsPreserved rfl u2 _
    have hu3_x6 : u3.getReg .x6 = W bs.length := by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bLitInit.res, E.eval, (hu2_rp .x6 (by decide)).trans hu1_x6]
      rw [show (1#64 : Word) = W 1 from rfl, add_small (bs.length - 1) 1 (by omega)]; exact W_congr (by omega)
    have hu3_x7 : u3.getReg .x7 = W (src + 1) := by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bLitInit.res, E.eval, (hu2_rp .x10 (by decide)).trans hu1_x10, BitVec.add_zero]
    have hu3_x10 : u3.getReg .x10 = W (src + 1 + bs.length) := by
      simp only [u3, SymState.toState_getReg, RegFile.get, BinOp.eval, bLitInit.res, E.eval,
        (hu2_rp .x10 (by decide)).trans hu1_x10, (hu2_rp .x6 (by decide)).trans hu1_x6]
      rw [show (1#64 : Word) = W 1 from rfl, add_small (src + 1) (bs.length - 1) (by simp [encOp] at hsz; omega), add_small (src + 1 + (bs.length - 1)) 1 (by simp [encOp] at hsz; omega)]; exact W_congr (by omega)
    have hu3_mem : ∀ q, u3.getMem q = s.getMem q :=
      fun q => (mem_toState_nil rfl u2 p3 q).trans ((mem_toState_nil rfl u1 p2 q).trans (hu1_mem q))
    have hbs_src : BytesAt u3 (src + 1) bs := by
      have h := (hsrc.drop 1).congr hu3_mem; simpa [encOp] using h
    have hsep' : dst + bs.length ≤ src + 1 + bs.length ∧ dst ≤ src + 1 ∨ src + 1 + bs.length ≤ dst := by
      simp only [encOp, opOutLen, List.length_cons] at hsep; rcases hsep with h | h <;> [left; right] <;> omega
    obtain ⟨t, ht, htp, htb, htf, htx11, htrp⟩ :=
      copy_lit_run hc bs (src + 1) dst u3 hv.1 (by omega) (by simp [encOp] at hsz; omega)
        (by simpa [opOutLen] using hdz) hsep' hbs_src hu3_pc hu3_x6 hu3_x7
        ((hu3_rp .x11 (by decide)).trans ((hu2_rp .x11 (by decide)).trans ((hu1_rp .x11 (by decide)).trans hx11)))
    have htf_s : ByteFrame dst (dst + bs.length) s t := htf.congr (fun q => (hu3_mem q).symm) (fun _ => rfl)
    have htot : Steps im s (opCost (.lit bs) - 1) (opCost (.lit bs) - 1) t := by
      have h := (((hs0.trans hs1).trans hs2).trans hs3).trans ht
      exact h
    refine ⟨t, htot, htp, (hout.keep htf_s (by omega) (Or.inl (le_refl _))).append htb, htf_s, ?_, htx11,
      rp_sub (rp_trans (rp_trans (rp_trans hu1_rp hu2_rp) hu3_rp) htrp) (by decide)⟩
    · rw [(htrp .x10 (by decide)).trans hu3_x10]; simp only [encOp, List.length_cons]; exact W_congr (by omega)
  | m1 len dist =>
    simp only [opValid, decide_eq_true_eq] at hv
    have hu0_x5 : u0.getReg .x5 = W (126 + len) := by
      rw [getReg_setPC_setReg_eq s .x5 _ _ (by decide), hu0_b0]; simp only [encOp, List.getElem_cons_zero]; exact zeroExtend_ofNat (by omega)
    have hslt0 : (u0.getReg .x5 + 0xffffffffffffffc0#64).slt 0#64 = false := by
      rw [hu0_x5, slt_add_neg64 (by omega)]; exact decide_eq_false (by omega)
    have hu1_pc : u1.pc = pc + W (4 * 10) := by
      simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bDec0.res, E.eval, hslt0, Bool.not_false, ↓reduceIte]
      exact rel_pc pc 1 9
    have hu1_x6 : u1.getReg .x6 = W (62 + len) := by
      simp only [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bDec0.res, E.eval, hu0_x5]
      rw [add_neg64_of_ge (by omega) (by omega)]; exact W_congr (by omega)
    have hcD1 := code_sub hc 10 2 (by decide)
    let p2 := bDec1.res.pc.eval u1 + ((pc + W (4 * 10)) - 0x1000#64)
    let u2 := bDec1.res.st.toState u1 p2
    have hs2 : Steps im u1 2 2 u2 := symRun_reloc bDec1 rfl hcD1 u1 hu1_pc trivial
    have hslt1 : (u1.getReg .x6 + 0xffffffffffffffc0#64).slt 0#64 = false := by
      rw [hu1_x6, slt_add_neg64 (by omega)]; exact decide_eq_false (by omega)
    have hu2_pc : u2.pc = pc + W (4 * 16) := by
      simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bDec1.res, E.eval, hslt1, Bool.not_false, ↓reduceIte]
      exact rel_pc pc 10 6
    have hu2_x7 : u2.getReg .x7 = W (len - 2) := by
      simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bDec1.res, E.eval, hu1_x6]
      rw [add_neg64_of_ge (by omega) (by omega)]; exact W_congr (by omega)
    have hu2_rp : RegsPreserved [.x7] u1 u2 := SymState.regsPreserved rfl u1 _
    have hu2_mem : ∀ q, u2.getMem q = s.getMem q := fun q => (mem_toState_nil rfl u1 p2 q).trans (hu1_mem q)
    have hf16 : fetch im u2 = some (.base (.LBU .x28 .x10 0#12)) := (fetch_at hc 16 (by decide) hu2_pc).trans rfl
    have hs16 := step_lbu hf16 (a := src + 1) (by rw [(hu2_rp .x10 (by decide)).trans hu1_x10]; simp [signExtend12, W]) (by simp [encOp] at hsz; omega)
    set u3 := (u2.setReg .x28 ((u2.getByte (W (src + 1))).zeroExtend 64)).setPC (u2.pc + 4)
    have hu3_x28 : u3.getReg .x28 = W dist := by
      rw [getReg_setPC_setReg_eq u2 .x28 _ _ (by decide)]; simp only [MachineState.getByte, hu2_mem]
      have h1 := hsrc 1 (by simp [encOp]); simp only [MachineState.getByte] at h1; rw [h1]; simp only [encOp, List.getElem_cons_succ, List.getElem_cons_zero]
      exact zeroExtend_ofNat (by omega)
    have hu3_pc : u3.pc = pc + W (4 * 17) := by simp only [u3, MachineState.setPC, hu2_pc, W]; bv_omega
    -- bMDec (idx 17..19, 3 steps -> PC 25)
    have hcMD := code_sub hc 17 3 (by decide)
    let p4 := bMDec.res.pc.eval u3 + ((pc + W (4 * 17)) - 0x1000#64)
    let u4 := bMDec.res.st.toState u3 p4
    have hs4 : Steps im u3 3 3 u4 := symRun_reloc bMDec rfl hcMD u3 hu3_pc trivial
    have hu3_x7 : u3.getReg .x7 = W (len - 2) := hu2_x7
    have hslt2 : (u3.getReg .x7 + 0xffffffffffffffc0#64).slt 0#64 = true := by
      rw [hu3_x7, slt_add_neg64 (by omega)]; exact decide_eq_true (by omega)
    have hu4_pc : u4.pc = pc + W (4 * 25) := by
      simp only [u4, p4, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bMDec.res, E.eval, hslt2, ↓reduceIte]
      exact rel_pc pc 17 8
    have hu4_rp : RegsPreserved [.x6, .x10] u3 u4 := SymState.regsPreserved rfl u3 _
    have hu4_x10 : u4.getReg .x10 = W (src + 2) := by
      simp only [u4, SymState.toState_getReg, RegFile.get, BinOp.eval, bMDec.res, E.eval]
      have h : u3.getReg .x10 = W (src + 1) := (hu2_rp .x10 (by decide)).trans hu1_x10
      rw [h, show (1#64 : Word) = W 1 from rfl, add_small (src + 1) 1 (by simp [encOp] at hsz; omega)]
    -- bMFin (idx 25..26, 2 steps -> PC 27)
    have hcMF := code_sub hc 25 2 (by decide)
    let p5 := bMFin.res.pc.eval u4 + ((pc + W (4 * 25)) - 0x1000#64)
    let u5 := bMFin.res.st.toState u4 p5
    have hs5 : Steps im u4 2 2 u5 := symRun_reloc bMFin rfl hcMF u4 hu4_pc trivial
    have hu5_pc : u5.pc = pc + W (4 * 27) := by
      simp only [u5, p5, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bMFin.res, E.eval]; exact rel_pc pc 25 2
    have hu5_rp : RegsPreserved [.x6, .x7] u4 u5 := SymState.regsPreserved rfl u4 _
    have hu5_x6 : u5.getReg .x6 = W len := by
      simp only [u5, SymState.toState_getReg, RegFile.get, BinOp.eval, bMFin.res, E.eval, (hu4_rp .x7 (by decide)).trans hu3_x7]
      rw [show (2#64 : Word) = W 2 from rfl, add_small (len - 2) 2 (by omega)]; exact W_congr (by omega)
    have hu5_x7 : u5.getReg .x7 = W (base + out.length - dist) := by
      simp only [u5, SymState.toState_getReg, RegFile.get, BinOp.eval, bMFin.res, E.eval,
        (hu4_rp .x11 (by decide)).trans ((hu2_rp .x11 (by decide)).trans ((hu1_rp .x11 (by decide)).trans hx11)),
        (hu4_rp .x28 (by decide)).trans hu3_x28]
      exact sub_small (by omega) (by omega)
    have hu5_x11 : u5.getReg .x11 = W (base + out.length) :=
      (hu5_rp .x11 (by decide)).trans ((hu4_rp .x11 (by decide)).trans ((hu2_rp .x11 (by decide)).trans ((hu1_rp .x11 (by decide)).trans hx11)))
    have hu5_mem : ∀ q, u5.getMem q = s.getMem q :=
      fun q => (mem_toState_nil rfl u4 p5 q).trans ((mem_toState_nil rfl u3 p4 q).trans (hu2_mem q))
    obtain ⟨t, ht, htp, htb, htf, htx11, htrp⟩ :=
      copy_match_run hc len dist base out u5 (by omega) (by omega) hv.2.2.1 hv.2.2.2.2
        (by simpa [opOutLen] using hdz) (hout.congr hu5_mem) hu5_pc hu5_x6 hu5_x7 hu5_x11
    have htot : Steps im s (opCost (.m1 len dist) - 1) (opCost (.m1 len dist) - 1) t := by
      have h := ((((hs0.trans hs1).trans hs2).trans hs16).trans hs4).trans (hs5.trans ht)
      rw [show 1 + 3 + 2 + 1 + 3 + (2 + 6 * len) = opCost (.m1 len dist) - 1 by simp [opCost]; omega] at h; exact h
    have hu3_rp2 : RegsPreserved [.x28] u2 u3 := rp_setPC_setReg u2 .x28 _ _
    have hu3_rp_s : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s u3 := rp_sub (rp_trans (rp_trans hu1_rp hu2_rp) hu3_rp2) (by decide)
    refine ⟨t, htot, htp, htb, htf.congr (fun q => (hu5_mem q).symm) (fun _ => rfl),
      (htrp .x10 (by decide)).trans ((hu5_rp .x10 (by decide)).trans hu4_x10), htx11,
      rp_sub (rp_trans (rp_trans (rp_trans hu3_rp_s hu4_rp) hu5_rp) htrp) (by decide)⟩
  | m2 len dist =>
    simp only [opValid, decide_eq_true_eq] at hv
    have hu0_x5 : u0.getReg .x5 = W (190 + len) := by
      rw [getReg_setPC_setReg_eq s .x5 _ _ (by decide), hu0_b0]; simp only [encOp, List.getElem_cons_zero]; exact zeroExtend_ofNat (by omega)
    have hslt0 : (u0.getReg .x5 + 0xffffffffffffffc0#64).slt 0#64 = false := by
      rw [hu0_x5, slt_add_neg64 (by omega)]; exact decide_eq_false (by omega)
    have hu1_pc : u1.pc = pc + W (4 * 10) := by
      simp only [u1, p1, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bDec0.res, E.eval, hslt0, Bool.not_false, ↓reduceIte]
      exact rel_pc pc 1 9
    have hu1_x6 : u1.getReg .x6 = W (126 + len) := by
      simp only [u1, SymState.toState_getReg, RegFile.get, BinOp.eval, bDec0.res, E.eval, hu0_x5]
      rw [add_neg64_of_ge (by omega) (by omega)]; exact W_congr (by omega)
    have hcD1 := code_sub hc 10 2 (by decide)
    let p2 := bDec1.res.pc.eval u1 + ((pc + W (4 * 10)) - 0x1000#64)
    let u2 := bDec1.res.st.toState u1 p2
    have hs2 : Steps im u1 2 2 u2 := symRun_reloc bDec1 rfl hcD1 u1 hu1_pc trivial
    have hslt1 : (u1.getReg .x6 + 0xffffffffffffffc0#64).slt 0#64 = false := by
      rw [hu1_x6, slt_add_neg64 (by omega)]; exact decide_eq_false (by omega)
    have hu2_pc : u2.pc = pc + W (4 * 16) := by
      simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bDec1.res, E.eval, hslt1, Bool.not_false, ↓reduceIte]
      exact rel_pc pc 10 6
    have hu2_x7 : u2.getReg .x7 = W (62 + len) := by
      simp only [u2, SymState.toState_getReg, RegFile.get, BinOp.eval, bDec1.res, E.eval, hu1_x6]
      rw [add_neg64_of_ge (by omega) (by omega)]; exact W_congr (by omega)
    have hu2_rp : RegsPreserved [.x7] u1 u2 := SymState.regsPreserved rfl u1 _
    have hu2_mem : ∀ q, u2.getMem q = s.getMem q := fun q => (mem_toState_nil rfl u1 p2 q).trans (hu1_mem q)
    have hf16 : fetch im u2 = some (.base (.LBU .x28 .x10 0#12)) := (fetch_at hc 16 (by decide) hu2_pc).trans rfl
    have hs16 := step_lbu hf16 (a := src + 1) (by rw [(hu2_rp .x10 (by decide)).trans hu1_x10]; simp [signExtend12, W]) (by simp [encOp] at hsz; omega)
    set u3 := (u2.setReg .x28 ((u2.getByte (W (src + 1))).zeroExtend 64)).setPC (u2.pc + 4)
    have hu3_x28 : u3.getReg .x28 = W (dist % 256) := by
      rw [getReg_setPC_setReg_eq u2 .x28 _ _ (by decide)]; simp only [MachineState.getByte, hu2_mem]
      have h1 := hsrc 1 (by simp [encOp]); simp only [MachineState.getByte] at h1; rw [h1]; simp only [encOp, List.getElem_cons_succ, List.getElem_cons_zero]
      exact zeroExtend_ofNat (by omega)
    have hu3_pc : u3.pc = pc + W (4 * 17) := by simp only [u3, MachineState.setPC, hu2_pc, W]; bv_omega
    have hcMD := code_sub hc 17 3 (by decide)
    let p4 := bMDec.res.pc.eval u3 + ((pc + W (4 * 17)) - 0x1000#64)
    let u4 := bMDec.res.st.toState u3 p4
    have hs4 : Steps im u3 3 3 u4 := symRun_reloc bMDec rfl hcMD u3 hu3_pc trivial
    have hu3_x7 : u3.getReg .x7 = W (62 + len) := hu2_x7
    have hslt2 : (u3.getReg .x7 + 0xffffffffffffffc0#64).slt 0#64 = false := by
      rw [hu3_x7, slt_add_neg64 (by omega)]; exact decide_eq_false (by omega)
    have hu4_pc : u4.pc = pc + W (4 * 20) := by
      simp only [u4, p4, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bMDec.res, E.eval, hslt2, Bool.false_eq_true, ↓reduceIte]
      exact rel_pc pc 17 3
    have hu4_rp : RegsPreserved [.x6, .x10] u3 u4 := SymState.regsPreserved rfl u3 _
    have hu4_x6 : u4.getReg .x6 = W (len - 2) := by
      simp only [u4, SymState.toState_getReg, RegFile.get, BinOp.eval, bMDec.res, E.eval, hu3_x7]
      rw [add_neg64_of_ge (by omega) (by omega)]; exact W_congr (by omega)
    have hu4_x10 : u4.getReg .x10 = W (src + 2) := by
      simp only [u4, SymState.toState_getReg, RegFile.get, BinOp.eval, bMDec.res, E.eval]
      have h : u3.getReg .x10 = W (src + 1) := (hu2_rp .x10 (by decide)).trans hu1_x10
      rw [h, show (1#64 : Word) = W 1 from rfl, add_small (src + 1) 1 (by simp [encOp] at hsz; omega)]
    have hu4_mem : ∀ q, u4.getMem q = s.getMem q := fun q => (mem_toState_nil rfl u3 p4 q).trans (hu2_mem q)
    have hf20 : fetch im u4 = some (.base (.LBU .x5 .x10 0#12)) := (fetch_at hc 20 (by decide) hu4_pc).trans rfl
    have hs20 := step_lbu hf20 (a := src + 2) (by rw [hu4_x10]; simp [signExtend12, W]) (by simp [encOp] at hsz; omega)
    set u4b := (u4.setReg .x5 ((u4.getByte (W (src + 2))).zeroExtend 64)).setPC (u4.pc + 4)
    have hu4b_x5 : u4b.getReg .x5 = W (dist / 256) := by
      rw [getReg_setPC_setReg_eq u4 .x5 _ _ (by decide)]; simp only [MachineState.getByte, hu4_mem]
      have h2 := hsrc 2 (by simp [encOp]); simp only [MachineState.getByte] at h2; rw [h2]; simp only [encOp, List.getElem_cons_succ, List.getElem_cons_zero]
      exact zeroExtend_ofNat (by omega)
    have hu4b_pc : u4b.pc = pc + W (4 * 21) := by simp only [u4b, MachineState.setPC, hu4_pc, W]; bv_omega
    -- bM2Tail (idx 21..24, 4 steps -> PC 25)
    have hcM2 := code_sub hc 21 4 (by decide)
    let p4c := bM2Tail.res.pc.eval u4b + ((pc + W (4 * 21)) - 0x1000#64)
    let u4c := bM2Tail.res.st.toState u4b p4c
    have hs4c : Steps im u4b 4 4 u4c := symRun_reloc bM2Tail rfl hcM2 u4b hu4b_pc trivial
    have hu4c_pc : u4c.pc = pc + W (4 * 25) := by
      simp only [u4c, p4c, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bM2Tail.res, E.eval]; exact rel_pc pc 21 4
    have hu4c_rp : RegsPreserved [.x5, .x7, .x10, .x28] u4b u4c := SymState.regsPreserved rfl u4b _
    have hu4c_x10 : u4c.getReg .x10 = W (src + 3) := by
      simp only [u4c, SymState.toState_getReg, RegFile.get, BinOp.eval, bM2Tail.res, E.eval]
      rw [show u4b.getReg .x10 = W (src + 2) from hu4_x10]; exact add_small (src + 2) 1 (by simp [encOp] at hsz; omega)
    have hu4c_x7 : u4c.getReg .x7 = W (len - 2) := by
      simp only [u4c, SymState.toState_getReg, RegFile.get, BinOp.eval, bM2Tail.res, E.eval, show u4b.getReg .x6 = W (len - 2) from hu4_x6, BitVec.add_zero]
    have hu4c_x28 : u4c.getReg .x28 = W dist := by
      simp only [u4c, SymState.toState_getReg, RegFile.get, BinOp.eval, bM2Tail.res, E.eval, hu4b_x5,
        show u4b.getReg .x28 = W (dist % 256) from (hu4_rp .x28 (by decide)).trans hu3_x28]
      have hsh : (W (dist / 256) <<< ((8#64 : Word).toNat % 64)) = W (dist / 256) <<< 8 := rfl
      rw [hsh, bv_or_shift_eq_add (k := 8) (by omega) (by omega) (by omega)]
      exact W_congr (by omega)
    -- bMFin (idx 25..26, 2 steps -> PC 27)
    have hcMF := code_sub hc 25 2 (by decide)
    let p5 := bMFin.res.pc.eval u4c + ((pc + W (4 * 25)) - 0x1000#64)
    let u5 := bMFin.res.st.toState u4c p5
    have hs5 : Steps im u4c 2 2 u5 := symRun_reloc bMFin rfl hcMF u4c hu4c_pc trivial
    have hu5_pc : u5.pc = pc + W (4 * 27) := by
      simp only [u5, p5, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bMFin.res, E.eval]; exact rel_pc pc 25 2
    have hu5_rp : RegsPreserved [.x6, .x7] u4c u5 := SymState.regsPreserved rfl u4c _
    have hu5_x6 : u5.getReg .x6 = W len := by
      simp only [u5, SymState.toState_getReg, RegFile.get, BinOp.eval, bMFin.res, E.eval, hu4c_x7]
      rw [show (2#64 : Word) = W 2 from rfl, add_small (len - 2) 2 (by omega)]; exact W_congr (by omega)
    have hu4c_x11 : u4c.getReg .x11 = W (base + out.length) :=
      (hu4c_rp .x11 (by decide)).trans ((hu4_rp .x11 (by decide)).trans ((hu2_rp .x11 (by decide)).trans ((hu1_rp .x11 (by decide)).trans hx11)))
    have hu5_x7 : u5.getReg .x7 = W (base + out.length - dist) := by
      simp only [u5, SymState.toState_getReg, RegFile.get, BinOp.eval, bMFin.res, E.eval, hu4c_x11, hu4c_x28]
      exact sub_small (by omega) (by omega)
    have hu5_x11 : u5.getReg .x11 = W (base + out.length) := (hu5_rp .x11 (by decide)).trans hu4c_x11
    have hu5_mem : ∀ q, u5.getMem q = s.getMem q :=
      fun q => (mem_toState_nil rfl u4c p5 q).trans ((mem_toState_nil rfl u4b p4c q).trans (hu4_mem q))
    obtain ⟨t, ht, htp, htb, htf, htx11, htrp⟩ :=
      copy_match_run hc len dist base out u5 (by omega) (by omega) hv.2.2.1 hv.2.2.2.2
        (by simpa [opOutLen] using hdz) (hout.congr hu5_mem) hu5_pc hu5_x6 hu5_x7 hu5_x11
    have htot : Steps im s (opCost (.m2 len dist) - 1) (opCost (.m2 len dist) - 1) t := by
      have h := (((((hs0.trans hs1).trans hs2).trans hs16).trans hs4).trans hs20).trans ((hs4c.trans hs5).trans ht)
      rw [show 1 + 3 + 2 + 1 + 3 + 1 + (4 + 2 + 6 * len) = opCost (.m2 len dist) - 1 by simp [opCost]; omega] at h; exact h
    have hu3_rp2 : RegsPreserved [.x28] u2 u3 := rp_setPC_setReg u2 .x28 _ _
    have hu4b_rp4 : RegsPreserved [.x5] u4 u4b := rp_setPC_setReg u4 .x5 _ _
    have hu4b_rp_s : RegsPreserved [.x5, .x6, .x7, .x10, .x28] s u4b := rp_sub (rp_trans (rp_trans (rp_trans (rp_trans hu1_rp hu2_rp) hu3_rp2) hu4_rp) hu4b_rp4) (by decide)
    refine ⟨t, htot, htp, htb, htf.congr (fun q => (hu5_mem q).symm) (fun _ => rfl),
      (htrp .x10 (by decide)).trans ((hu5_rp .x10 (by decide)).trans hu4c_x10), htx11,
      rp_sub (rp_trans (rp_trans (rp_trans hu4b_rp_s hu4c_rp) hu5_rp) htrp) (by decide)⟩

private theorem evalOps_len (out : List Byte) : ∀ ops,
    (evalOps out ops).length = out.length + (ops.map opOutLen).sum
  | [] => by simp [evalOps]
  | op :: ops => by rw [evalOps, evalOps_len, applyOp_length]; simp [Nat.add_assoc]

private theorem lz0_loop {im : Image} {pc : Word} (hc : CodeAt im pc code) :
    ∀ (ops : List LzOp) (src base : Nat) (out : List Byte) (s : MachineState),
      ops ≠ [] → opsSafe src base out.length ops = true →
      src + (encOps ops).length ≤ MEMORY_BYTES →
      base + (evalOps out ops).length ≤ MEMORY_BYTES →
      BytesAt s src (encOps ops) → BytesAt s base out →
      s.pc = pc → s.getReg .x10 = W src →
      s.getReg .x11 = W (base + out.length) →
      s.getReg .x12 = W (base + (evalOps out ops).length) →
      ∃ t, Steps im s (opsCost ops) (opsCost ops) t ∧ t.pc = pc + 136#64 ∧
        BytesAt t base (evalOps out ops) ∧
        ByteFrame (base + out.length) (base + (evalOps out ops).length) s t ∧
        t.getReg .x10 = W (src + (encOps ops).length) ∧
        t.getReg .x11 = W (base + (evalOps out ops).length) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] s t := by
  have hm := mem24
  intro ops
  induction ops with
  | nil => intro _ _ _ _ h; exact absurd rfl h
  | cons op ops ih =>
    intro src base out s _ hsafe hsz hdz hsrc hout hpc hx10 hx11 hx12
    simp only [opsSafe, Bool.and_eq_true, decide_eq_true_eq] at hsafe
    obtain ⟨⟨hv, hsep⟩, hsafe'⟩ := hsafe
    have henc : encOps (op :: ops) = encOp op ++ encOps ops := by simp [encOps]
    have hsrc1 : BytesAt s src (encOp op) := fun i hi => by
      have h := hsrc i (by rw [henc, List.length_append]; omega)
      simpa [henc, List.getElem_append_left hi] using h
    have hsep1 : base + out.length + opOutLen op ≤ src + (encOp op).length ∨
        src + (encOp op).length ≤ base + out.length := by
      rw [henc, List.length_append] at hsep; omega
    have hdz1 : base + out.length + opOutLen op ≤ MEMORY_BYTES := by
      rw [evalOps_len] at hdz; simp at hdz; omega
    obtain ⟨u1, hsu1, hu1_pc, hb1, hf1, hu1_x10, hu1_x11, hu1_rp⟩ :=
      one_op_run hc hv (by rw [henc, List.length_append] at hsz; omega) hdz1 hsep1 hsrc1 hout hpc hx10 hx11
    -- bCheck (idx 33, 1 step)
    have hcCh := code_sub hc 33 1 (by decide)
    let p2 := bCheck.res.pc.eval u1 + ((pc + W (4 * 33)) - 0x1000#64)
    let u2 := bCheck.res.st.toState u1 p2
    have hs2 : Steps im u1 1 1 u2 := symRun_reloc bCheck rfl hcCh u1 hu1_pc trivial
    have hu2_rp : RegsPreserved [] u1 u2 := SymState.regsPreserved rfl u1 _
    have hu1_x12 : u1.getReg .x12 = W (base + (evalOps out (op :: ops)).length) :=
      (hu1_rp .x12 (by decide)).trans hx12
    have hstep1 : Steps im s (opCost op) (opCost op) u2 := by
      have hge : 1 ≤ opCost op := by cases op <;> simp [opCost] <;> omega
      have h := hsu1.trans hs2
      rwa [Nat.sub_add_cancel hge] at h
    have hu2_mem : ∀ q, u2.getMem q = u1.getMem q := mem_toState_nil rfl u1 p2
    have hf2 : ByteFrame (base + out.length) (base + out.length + opOutLen op) s u2 :=
      hf1.congr (fun _ => rfl) hu2_mem
    have hb2 : BytesAt u2 base (applyOp out op) := hb1.congr hu2_mem
    cases ops with
    | nil =>
      have heq_len : base + out.length + opOutLen op = base + (evalOps out [op]).length := by
        rw [evalOps_len]; simp; omega
      have hcond : (u1.getReg .x11 == u1.getReg .x12) = true := by
        rw [hu1_x11, hu1_x12, heq_len]; simp
      have hu2_pc : u2.pc = pc + 136#64 := by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bCheck.res, E.eval, hcond, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]; exact rel_pc pc 33 1
      refine ⟨u2, by simpa [opsCost] using hstep1, hu2_pc, hb2, by rwa [heq_len] at hf2,
        by simpa [encOps] using (hu2_rp .x10 (by decide)).trans hu1_x10,
        by rw [hu2_rp .x11 (by decide), hu1_x11, heq_len],
        rp_sub (rp_trans hu1_rp hu2_rp) (by decide)⟩
    | cons op' ops' =>
      have hpos' : 0 < opOutLen op' := by
        simp only [opsSafe, Bool.and_eq_true] at hsafe'
        have hv' := hsafe'.1.1
        cases op' with
        | zero len => simp only [opValid, decide_eq_true_eq] at hv'; simp only [opOutLen]; omega
        | lit bs => simp only [opValid, decide_eq_true_eq] at hv'; simp only [opOutLen]; omega
        | m1 len dist => simp only [opValid, decide_eq_true_eq] at hv'; simp only [opOutLen]; omega
        | m2 len dist => simp only [opValid, decide_eq_true_eq] at hv'; simp only [opOutLen]; omega
      have hlt_len : base + out.length + opOutLen op < base + (evalOps out (op :: op' :: ops')).length := by
        rw [evalOps_len]; simp; omega
      have hcond : (u1.getReg .x11 == u1.getReg .x12) = false := by
        rw [hu1_x11, hu1_x12, bne_w (by omega) (by omega)]; exact decide_eq_false (by omega)
      have hu2_pc : u2.pc = pc := by
        simp only [u2, p2, SymState.toState_pc, CmpOp.eval, BinOp.eval, bne, bCheck.res, E.eval, hcond, Bool.not_false, ↓reduceIte]
        have h := rel_pc_sub pc 33 0 33 (by decide)
        simpa [W] using h
      have hsrc2 : BytesAt u2 (src + (encOp op).length) (encOps (op' :: ops')) := by
        have hd := hsrc.drop (encOp op).length
        rw [henc, List.drop_left] at hd
        exact hd.keep hf2 (by rw [henc, List.length_append] at hsz; omega)
          (by rw [henc, List.length_append] at hsep; omega)
      have hlen_ap : (applyOp out op).length = out.length + opOutLen op := applyOp_length out op
      obtain ⟨t, ht, htp, htb, htf, htx10, htx11, htrp⟩ :=
        ih (src + (encOp op).length) base (applyOp out op) u2 (List.cons_ne_nil _ _)
          (by rwa [hlen_ap]) (by rw [henc, List.length_append] at hsz; omega)
          (by simpa [evalOps] using hdz) hsrc2 hb2 hu2_pc
          ((hu2_rp .x10 (by decide)).trans hu1_x10)
          (by rw [hu2_rp .x11 (by decide), hu1_x11, hlen_ap, Nat.add_assoc])
          (by simpa [evalOps] using (hu2_rp .x12 (by decide)).trans hu1_x12)
      refine ⟨t, hstep1.trans ht, htp, htb, ?_, ?_, htx11,
        rp_sub (rp_trans (rp_trans hu1_rp hu2_rp) htrp) (by decide)⟩
      · have hlink := hf2.link (by simpa [hlen_ap, Nat.add_assoc] using htf) (by omega)
          (by rw [evalOps_len, hlen_ap]; omega)
        simpa [evalOps] using hlink
      · rw [htx10, henc, List.length_append, Nat.add_assoc]

theorem lz0_run {im : Image} {pc : Word} (hc : CodeAt im pc code)
    (ops : List LzOp) (src dst : Nat) {s : MachineState}
    (hne : ops ≠ []) (hsafe : opsSafe src dst 0 ops = true)
    (hsz : src + (encOps ops).length ≤ MEMORY_BYTES)
    (hdz : dst + (evalOps [] ops).length ≤ MEMORY_BYTES)
    (hsrc : BytesAt s src (encOps ops))
    (hpc : s.pc = pc) (hx10 : s.getReg .x10 = W src)
    (hx11 : s.getReg .x11 = W dst) (hx12 : s.getReg .x12 = W (dst + (evalOps [] ops).length)) :
    ∃ t, Steps im s (opsCost ops) (opsCost ops) t ∧ t.pc = pc + 136#64 ∧
      BytesAt t dst (evalOps [] ops) ∧
      ByteFrame dst (dst + (evalOps [] ops).length) s t ∧
      t.getReg .x10 = W (src + (encOps ops).length) ∧
      t.getReg .x11 = W (dst + (evalOps [] ops).length) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28] s t :=
  lz0_loop hc ops src dst [] s hne hsafe hsz hdz hsrc (fun _ h => by simp at h) hpc hx10 hx11 hx12

end ShrincsGolfCandidate.S2769.Machine.Lz0
