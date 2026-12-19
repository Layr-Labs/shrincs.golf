-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): the dictionary decoder is at 0x3444.
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): the dictionary decoder is at 0x3454.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): the dictionary decoder is at 0x346c and exits to the prepare words at 0x1c80.
-- Modified 2026-12-18 (Yukon, V13: boot handoff and tape set-up in bgs_verify's dead words; RKursatV, submission b9562a43): the dictionary decoder is at 0x3484.
-- Modified 2026-12-18 (Yukon, V12: start-up fold body in the packed-key routine's dead words; RKursatV, submission b9562a43): the dictionary decoder is at 0x349c.
-- Modified 2026-12-18 (Yukon, X6: fold dictionary stops at key 204): the pass decodes 204 keys (nibbles 102 bytes at 0xfffce2, escapes at 0xfffcd6, payload at 0xfffc70) and stops at the end pointer 0xfffb18; keys 204 and 205 are 0 and their dword is still zero (`Data.tail`, `dict_run`'s new `hz`); `dict_run` takes 4,579 steps.
-- Modified 2026-12-18 (Yukon, E1: fold dictionary escapes): 6 escapes (13 of C1's 19 were set-bit keys); nibbles at payload offset 128 (0xfffce0), escapes at 0xfffcd4; the payload is read at 0xfffc60; same steps.
-- Modified 2026-12-18 (Yukon, Q7: bruce-104's dictionary base fold on the C1 decoder): no base register x11 (bruce-104's fold: decode = ((((k>>6)<<13) + y + (y<<3)) + 1729) << 3, y = k & 63); decoder pcs from 0x34c8 on moved down 8 bytes (59 literals, 32 word indices); `dict_run` takes 4,611 steps; the fold is bruce-104's, PR 1014 (ee0d7198), ported from PiHiker's dictionary pass to the Yukon C1 nibble decoder.
-- Modified 2026-12-18 (Yukon, Q6 = P6 = Y6 on PR 1018: verifier info rows as a byte stream): verifier pcs behind the tail unpacker moved up 8 bytes; the payload is read at 0xfffc40 (escapes from 0xfffcb4, nibbles from 0xfffcda); the decoder is at 0x34c0; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, Q5 = P5 = Y5 on PR 1018: verifier fold dictionary nibble code): rewritten for the nibble-coded dictionary: keys `keyTab`, symbols `symW`, escapes `esc`; per entry `fetchNib` (nibble), `classify` (four symbol classes), `emit`, `store`; `dict_run` takes 4,613 steps; the fold dictionary is stored as 103 nibble bytes and 19 escapes (cut C1): disk 1,168 bytes at 0xfffb70, verifier 10,728 bytes.
-- Modified 2026-12-18 (Yukon, Q3 = P3 = Y3 on PR 1018: verifier rounds generator): verifier pcs behind the tail unpacker moved up 40 bytes; the payload is read at 0xfffa60 (dictionary from 0xfffad4, end pointer 0xfffc70); the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, Q2 = P2 = Y2 on PR 1018: verifier info rows copy): verifier pcs behind the tail unpacker moved up 64 bytes; the payload is read at 0xfffa10 (dictionary from 0xfffa84, end pointer 0xfffc20); the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, Q1 = P1 = Y1 on PR 1018: verifier divisor fill): verifier pcs behind the tail unpacker moved up 36 bytes (dictionary loop 40); the payload is read at 0xfff990; `addi x13,x28,412` (new) is the end pointer of the pass, `bne x28,x13` its exit (2,760 steps); the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-18 (Yukon, Q1: bruce-104's fold set aside): this file is PR 1016's text again; bruce-104's dictionary base fold (PR 1014, submission ee0d7198) is set aside because the Yukon C1 link (Q5) replaces that dictionary pass; Q7 re-applies the fold to C1's decoder.
-- Modified 2026-12-18 (Yukon, merge M: bruce-104's dictionary base fold from PR 1014 (submission ee0d7198) on ty-perbole's PR 1016 (1faf5c68)): this file is the PR 1014 version, unchanged.
-- Modified 2026-12-17 by bruce-104. Fold the verifier dictionary base into an eight-byte unit offset.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the disk starts at 0xfff910 (0x600 higher: the rank part is 1,536 bytes shorter) and the decoder moved up by 56 words to 0x33e4; its addresses follow.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Yukon, 2026-12-16. Expand the verifier fold dictionary in place.
-- Word framing adapted from PiHiker's RankMemory and RankBytes and
-- matejbester's SrRead (PR 974). All checks use the Lean kernel.
import ShrincsGolfCandidate.Match.Machine.Img
import ShrincsGolfCandidate.Match.Machine.Lz

namespace ShrincsGolfCandidate.S2769.Machine.VTape

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open Survive
open Lz (W)

set_option maxRecDepth 16000
set_option maxHeartbeats 3600000

namespace Dict

/-! Yukon Y5 (cut C1): the 206 dictionary keys (hi10 mask, lo6 cell) are stored as a nibble code.
Symbol `b < 10`: set hi bit `b`, lo = `b`; 10: key + 1; 11: key 0; 12: the next raw key of a side
stream of escapes (2 bytes each, at payload offset 102).  The 102 nibble bytes follow the 6
escapes (payload offset 114; Yukon X6: keys 204 and 205 are not stored; Yukon E1: a set-bit key never takes an escape).  The decoder (`dictionary`, 38 words at 0x3444) writes the same 206
words as PiHiker's in-place dictionary pass did. -/

/-- The keys of PiHiker's fold dictionary. -/
def keyTab : List Nat := [0, 64, 193, 450, 963, 1988, 4037, 8134, 8128, 8129, 8130, 8131, 8132, 8133, 8134, 8128, 8129, 8130, 8131, 8132, 8133, 8134, 8134, 0, 258, 771, 1796, 3845, 7942, 8000, 0, 1028, 3077, 7174, 7232, 7361, 7618, 8131, 8131, 0, 2053, 6150, 6208, 6337, 6594, 7107, 0, 8199, 24584, 24705, 24962, 25475, 26500, 28549, 32646, 32704, 32705, 32706, 32707, 32708, 32709, 32710, 32704, 32705, 32706, 32707, 32708, 32709, 32710, 32704, 32709, 0, 16392, 24583, 25091, 26116, 28165, 32262, 32320, 32449, 0, 32777, 40967, 57352, 57408, 57537, 57794, 58307, 59332, 61381, 65478, 65472, 65473, 65474, 65475, 65476, 65477, 65478, 65472, 65473, 65474, 65475, 65476, 65477, 65475, 0, 32777, 49160, 57351, 57859, 58884, 60933, 65030, 65088, 65217, 65474, 61446, 61504, 61633, 61890, 62403, 63428, 65474, 0, 4037, 4032, 4033, 4034, 4035, 4036, 0, 258, 771, 1796, 3845, 3904, 0, 515, 1540, 3589, 3648, 3777, 4034, 4035, 4036, 4037, 4032, 4033, 0, 2053, 2112, 2241, 2498, 3011, 0, 4102, 12295, 12417, 12674, 13187, 14212, 16261, 16320, 16321, 16322, 16323, 16324, 16325, 12294, 13316, 15365, 15424, 15553, 15810, 16323, 16324, 16325, 16320, 16321, 16322, 0, 16392, 20486, 28679, 28736, 28865, 29122, 29635, 30660, 32709, 24583, 28678, 28930, 29443, 30468, 32517, 32576, 32705, 29700, 31749, 31808, 31937, 32194, 32707, 0, 0]
def key (i : Nat) : Word := W (keyTab.getD i 0)

def dst (i : Nat) := 0xfff7e8 + 4*i
def escA (k : Nat) := 0xfffcd6 + 2*k
def nibA (k : Nat) := 0xfffce2 + k

def nibByte (k : Nat) : Word := (payload.getD (114+k) 0).zeroExtend 64
def symW (i : Nat) : Word :=
  if i % 2 = 0 then nibByte (i/2) &&& 15#64 else (nibByte (i/2) >>> 4) &&& 15#64
def isEsc (i : Nat) : Bool := symW i == 12#64
def eidx (i : Nat) : Nat := ((List.range i).filter isEsc).length

def esc (k : Nat) : Word :=
  let a := 102 + 2*k
  let m := bytesToWordLE ((payload.drop (8*(a/8))).take 8)
  (extractHalfword m (a%8/2)).zeroExtend 64

def decode (x : Word) : Word :=
  let y := x &&& 63#64
  ((((x >>> (6 : Nat)) <<< (13 : Nat)) + (y + (y <<< (3 : Nat)))) + 1729#64) <<< (3 : Nat)

def value (i : Nat) : Word := if key i = 0#64 then 0 else decode (key i)

theorem eidx_succ (i : Nat) : eidx (i+1) = eidx i + (if isEsc i then 1 else 0) := by
  unfold eidx
  rw [List.range_succ,List.filter_append]
  cases h : isEsc i <;> simp [h]

theorem f_class : ∀ i < 204,
    ((symW i).ult 10#64 = true ∧ 0 < i ∧
        key i = ((key (i-1) &&& 0xffffffffffffffc0#64) ||| symW i) ||| (64#64 <<< (symW i).toNat)) ∨
    ((symW i).ult 10#64 = false ∧ symW i = 10#64 ∧ 0 < i ∧ key i = key (i-1) + 1#64) ∨
    ((symW i).ult 10#64 = false ∧ symW i = 11#64 ∧ key i = 0#64) ∨
    ((symW i).ult 10#64 = false ∧ symW i = 12#64 ∧ key i = esc (eidx i) ∧ eidx i < 6) := by
  decide +kernel

theorem f_nz : ∀ i < 204, symW i ≠ 11#64 → key i ≠ 0#64 := by decide +kernel

theorem par : ∀ i < 207, ((W (dst i) &&& 4#64) = 0#64) = (i % 2 = 0) := by decide +kernel

def out := wordsLE (FoldStream.cells.drop 55)
def expected (j : Nat) := bytesToWordLE ((out.drop (8*j)).take 8)

theorem verified (j : Nat) (hj : j < 103) :
    (value (2*j)).truncate 32 = extractWord32 (expected j) 0 ∧
    (value (2*j+1)).truncate 32 = extractWord32 (expected j) 1 := by
  have checked : (List.range 103).all (fun k => decide (
      (value (2*k)).truncate 32 = extractWord32 (expected k) 0 ∧
      (value (2*k+1)).truncate 32 = extractWord32 (expected k) 1)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked j (List.mem_range.mpr hj))

def price (i : Nat) : Nat :=
  (if i % 2 = 0 then 7 else 5) +
  (if (symW i).ult 10#64 then 15 else if symW i = 10#64 then 11 else if symW i = 11#64 then 7 else 15) + 3
def bill : Nat → Nat
  | 0 => 0
  | n+1 => bill n + price n

theorem bill_eq : bill 204 = 4576 := by decide +kernel

def read (s : MachineState) (p : Nat) := s.getWord32 (W p)

structure Frame (a b : Nat) (s t : MachineState) : Prop where
  slot : ∀ i, i%4=0 → i+4 ≤ MEMORY_BYTES → (i < a ∨ b ≤ i) → read t i = read s i
  mem : ∀ q : Word, (q.toNat < a-a%8 ∨ b ≤ q.toNat) → t.getMem q = s.getMem q

private theorem halves (w : Word) (v : BitVec 32) :
    extractWord32 (replaceWord32 w 0 v) 0 = v ∧
    extractWord32 (replaceWord32 w 1 v) 1 = v ∧
    extractWord32 (replaceWord32 w 1 v) 0 = extractWord32 w 0 := by
  refine ⟨?_,?_,?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  all_goals
    simp [extractWord32, replaceWord32, hi,
      show 32+i < 64 by omega, show i < 64 by omega]
  · rw [show 4294967295#64 = (BitVec.allOnes 32).zeroExtend 64 by rfl]
    rw [BitVec.zeroExtend, BitVec.getElem_setWidth]
    simp
  · rw [show 4294967295#32 = BitVec.allOnes 32 by rfl]
    simp only [BitVec.getElem_allOnes, implies_true]

private theorem keepHigh (w : Word) (v : BitVec 32) :
    extractWord32 (replaceWord32 w 0 v) 1 = extractWord32 w 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [extractWord32, replaceWord32, hi, show 32+i < 64 by omega, show i < 64 by omega,
    BitVec.zeroExtend, BitVec.getElem_setWidth]
  rw [show 18446744069414584320#64 = ~~~((BitVec.allOnes 32).zeroExtend 64) from rfl]
  rw [BitVec.getElem_not, BitVec.zeroExtend, BitVec.getElem_setWidth]
  simp

theorem put (s : MachineState) (p : Nat) (v : BitVec 32)
    (ha : p%4 = 0) (hz : p+4 ≤ MEMORY_BYTES) :
    let t := s.setWord32 (W p) v
    read t p = v ∧ Frame p (p+4) s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have pt : (W p).toNat = p := bv_ofNat_toNat_of_lt (by omega)
  intro t
  have off : p%8/4=0 ∨ p%8/4=1 := by omega
  refine ⟨?_,?_,?_⟩
  · simp only [read,t,MachineState.getWord32,MachineState.setWord32,
      MachineState.getMem_setMem_eq,byteOffset_eq,pt]
    rcases off with e|e <;> rw [e]
    · exact (halves _ _).1
    · exact (halves _ _).2.1
  · intro i hi hn ho
    have it : (W i).toNat = i := bv_ofNat_toNat_of_lt (by omega)
    simp only [read,t,MachineState.getWord32,MachineState.setWord32,byteOffset_eq,pt,it]
    by_cases he : alignToDword (W i) = alignToDword (W p)
    · have back := congrArg BitVec.toNat he
      rw [alignToDword_toNat,alignToDword_toNat,pt,it] at back
      rw [he,MachineState.getMem_setMem_eq]
      rcases off with e|e
      · rw [e,show i%8/4=1 by omega,keepHigh]
      · rw [e,show i%8/4=0 by omega,(halves _ _).2.2]
    · rw [MachineState.getMem_setMem_ne he]
  · intro q hq
    apply MachineState.getMem_setMem_ne
    rw [ne_eq,← BitVec.toNat_inj,alignToDword_toNat,pt]
    omega

private theorem half32 (w : Word) (d : Nat) (hd : d < 8) :
    (extractHalfword w (d/2)).toNat =
    (extractWord32 w (d/4)).toNat / 2^(16*(d%4/2)) % 65536 := by
  interval_cases d <;>
    simp [extractHalfword, extractWord32, BitVec.toNat_ushiftRight] <;> omega

private theorem unique (w v : Word)
    (lo : extractWord32 w 0 = extractWord32 v 0)
    (hi : extractWord32 w 1 = extractWord32 v 1) : w = v := by
  have a := congrArg BitVec.toNat lo
  have b := congrArg BitVec.toNat hi
  simp [extractWord32,BitVec.toNat_ushiftRight] at a b
  apply BitVec.eq_of_toNat_eq
  omega


variable {s t : MachineState} {i : Nat} {im : Image}

theorem payload_len : payload.length = 216 := payload_length

theorem nib_read (ld : DataAt payload 0xfffc70 s) {k : Nat} (hk : k < 102) :
    (s.getByte (W (nibA k))).zeroExtend 64 = nibByte k := by
  have e : nibA k = 0xfffc70 + (114+k) := by unfold nibA; omega
  rw [e,Lz.getByte_of_dataAt (D := 0xfffc70) (by decide) ld (114+k) (by rw [payload_len]; omega)
    (by omega)]
  unfold nibByte
  rw [List.getD_eq_getElem?_getD]

theorem esc_read (ld : DataAt payload 0xfffc70 s) {k : Nat} (hk : k < 6) :
    (s.getHalfword (W (escA k))).zeroExtend 64 = esc k := by
  have sl : (W (escA k)).toNat = escA k := bv_ofNat_toNat_of_lt (by unfold escA; omega)
  have align : alignToDword (W (escA k)) = W (0xfffc70+8*((102+2*k)/8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,sl,bv_ofNat_toNat_of_lt (by omega)]
    unfold escA; omega
  rw [MachineState.getHalfword,align,byteOffset_eq,sl,ld _ (by rw [payload_len]; omega),
      show escA k % 8 = (102+2*k)%8 by unfold escA; omega]
  rfl

structure Data (s : MachineState) (i : Nat) : Prop where
  wrote : ∀ j < i, read s (dst j) = (value j).truncate 32
  ld : DataAt payload 0xfffc70 s

theorem Data.keep (d : Data s i) (h : ∀ q, t.getMem q = s.getMem q) : Data t i := by
  constructor
  · intro j hj
    simp only [read,MachineState.getWord32,h]
    exact d.wrote j hj
  · intro j hj
    rw [h]
    exact d.ld j hj

theorem Data.step (d : Data s i)
    (write : read t (dst i) = (value i).truncate 32)
    (fr : Frame (dst i) (dst i+4) s t) (hi : i < 206) : Data t (i+1) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  constructor
  · intro j hj
    by_cases eq : j = i
    · exact eq.symm ▸ write
    · exact (fr.slot (dst j) (by unfold dst; omega) (by unfold dst; omega)
        (.inl (by unfold dst; omega))).trans (d.wrote j (by omega))
  · intro j hj
    rw [payload_len] at hj
    rw [fr.mem _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold dst; omega))]
    exact d.ld j (by rw [payload_len]; omega)

theorem Data.result (d : Data s 206) : DataAt out 0xfff7e8 s := by
  intro j hj
  have len : out.length = 824 := by rw [out,wordsLE_length,List.length_drop,FoldStream.cells_len]
  rw [len] at hj
  have lo := d.wrote (2*j) (by omega)
  have hi := d.wrote (2*j+1) (by omega)
  have cv := verified j (by omega)
  have a (k : Nat) (hk : k < 206) : (W (dst k)).toNat = dst k :=
    bv_ofNat_toNat_of_lt (by unfold dst; omega)
  have eq (k : Nat) (hk : k < 206) (he : k/2=j) :
      alignToDword (W (dst k)) = W (0xfff7e8+8*j) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,a k hk,bv_ofNat_toNat_of_lt (by omega)]
    unfold dst; omega
  rw [read,MachineState.getWord32,eq _ (by omega) (by omega),byteOffset_eq,a _ (by omega),
    show dst (2*j)%8/4 = 0 by unfold dst; omega] at lo
  rw [read,MachineState.getWord32,eq _ (by omega) (by omega),byteOffset_eq,a _ (by omega),
    show dst (2*j+1)%8/4 = 1 by unfold dst; omega] at hi
  exact unique _ _ (lo.trans cv.1) (hi.trans cv.2)

/-- Yukon X6: keys 204 and 205 are 0 and their dword (0xfffb18) is still zero, so the pass stops at 204. -/
theorem Data.tail (d : Data s 204) (z : s.getMem (W 0xfffb18) = 0#64) : Data s 206 := by
  refine ⟨fun j hj => ?_, d.ld⟩
  by_cases h : j < 204
  · exact d.wrote j h
  · have e : j = 204 ∨ j = 205 := by omega
    rcases e with rfl | rfl
    · have a : alignToDword (W (dst 204)) = W 0xfffb18 := by first | rfl | decide
      simp only [read, MachineState.getWord32, a, z]
      first | rfl | decide
    · have a : alignToDword (W (dst 205)) = W 0xfffb18 := by first | rfl | decide
      simp only [read, MachineState.getWord32, a, z]
      first | rfl | decide

structure Regs (s : MachineState) (i : Nat) : Prop where
  sp : s.getReg .x2 = W 0xfff630
  stop : s.getReg .x13 = W 0xfffb18
  dest : s.getReg .x10 = W (dst i)
  eptr : s.getReg .x28 = W (escA (eidx i))
  nptr : s.getReg .x30 = W (nibA ((i+1)/2))
  buf : i % 2 = 1 → s.getReg .x15 = nibByte (i/2) >>> 4
  prev : 0 < i → s.getReg .x14 = key (i-1)

/-- At the dispatch (0x3468): the symbol is in x16, 10 in x6. -/
structure Disp (s : MachineState) (i : Nat) : Prop where
  sp : s.getReg .x2 = W 0xfff630
  stop : s.getReg .x13 = W 0xfffb18
  dest : s.getReg .x10 = W (dst i)
  eptr : s.getReg .x28 = W (escA (eidx i))
  nptr : s.getReg .x30 = W (nibA ((i+2)/2))
  buf : i % 2 = 0 → s.getReg .x15 = nibByte (i/2) >>> 4
  prev : 0 < i → s.getReg .x14 = key (i-1)
  sym : s.getReg .x16 = symW i
  ten : s.getReg .x6 = 10#64

shrincs_block setupBlock := symRun {} ((dictionary.drop 0).take 2) 0x3444#64 2
shrincs_block parBlock := symRun {} ((dictionary.drop 2).take 2) 0x344c#64 2
shrincs_block evenBlock := symRun {} ((dictionary.drop 5).take 4) 0x3458#64 4
shrincs_block oddBlock := symRun {} ((dictionary.drop 6).take 3) 0x345c#64 3
shrincs_block ltBlock := symRun {} ((dictionary.drop 9).take 1) 0x3468#64 1
shrincs_block eqBlock := symRun {} ((dictionary.drop 10).take 1) 0x346c#64 1
shrincs_block zeqBlock := symRun {} ((dictionary.drop 11).take 2) 0x3470#64 2
shrincs_block escBlock := symRun {} ((dictionary.drop 14).take 2) 0x347c#64 2
shrincs_block setBlock := symRun {} ((dictionary.drop 16).take 6) 0x3484#64 6
shrincs_block zeroBlock := symRun {} ((dictionary.drop 22).take 3) 0x349c#64 3
shrincs_block incBlock := symRun {} ((dictionary.drop 25).take 1) 0x34a8#64 1
shrincs_block mathBlock := symRun {} ((dictionary.drop 26).take 8) 0x34ac#64 8
shrincs_block advanceBlock := symRun {} ((dictionary.drop 35).take 2) 0x34d0#64 2
shrincs_block doneBlock := symRun {} ((dictionary.drop 37).take 1) 0x34d8#64 1

def pos (i : Nat) : Word := if i=204 then 0x34d8#64 else 0x344c#64

theorem fetchNib (hc : CodeAt im 0x3444 dictionary) (hp : s.pc = 0x344c)
    (hi : i < 204) (r : Regs s i) (d : Data s i) :
    ∃ u, Steps im s (if i % 2 = 0 then 7 else 5) (if i % 2 = 0 then 7 else 5) u ∧ u.pc = 0x3468 ∧
      Disp u i ∧ ∀ q, u.getMem q = s.getMem q := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have run := symRun_sound parBlock (CodeAt.sub hc 2 2 (by decide)) s hp trivial
  let v := parBlock.res.toState s
  have pv : v.pc = if (s.getReg .x10 &&& 4#64) != 0#64 then 0x345c#64 else 0x3454#64 := rfl
  rw [r.dest] at pv
  have pp := par i (by omega)
  by_cases ev : i % 2 = 0
  · rw [if_pos ev]
    have z : (W (dst i) &&& 4#64) = 0#64 := by rw [pp]; exact ev
    have pv' : v.pc = 0x3454 := by rw [pv,z]; rfl
    have a0 : v.getReg .x30 + signExtend12 0#12 = W (nibA (i/2)) := by
      change s.getReg .x30 + 0#64 = _
      rw [r.nptr,BitVec.add_zero,show (i+1)/2 = i/2 by omega]
    have v0 : accessValid (v.getReg .x30 + signExtend12 0#12) 1 = true := by
      rw [a0]
      refine accessValid_of_nat _ 1 ?_ (Nat.mod_one _)
      unfold nibA
      rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    have one := Steps.of_lbu (rd := .x15) (rs1 := .x30) (off := 0#12)
      ((CodeAt.fetch_at hc 4 0x000f4783#32 rfl v pv').trans rfl) v0
    have vm : ∀ q, v.getMem q = s.getMem q := fun _ => rfl
    have ldv : DataAt payload 0xfffc70 v := fun j hj => (vm _).trans (d.ld j hj)
    rw [a0,nib_read ldv (by omega)] at one
    let w := (v.setReg .x15 (nibByte (i/2))).setPC (v.pc+4#64)
    have pw : w.pc = 0x3458 := by change v.pc + 4#64 = _; rw [pv']; rfl
    have two := symRun_sound evenBlock (CodeAt.sub hc 5 4 (by decide)) w pw trivial
    refine ⟨_,(run.trans one).trans two,rfl,⟨r.sp,r.stop,r.dest,r.eptr,?_,?_,r.prev,?_,rfl⟩,
      fun _ => rfl⟩
    · change v.getReg .x30 + 1#64 = _
      change s.getReg .x30 + 1#64 = _
      rw [r.nptr,show (i+1)/2 = i/2 by omega,show (i+2)/2 = i/2+1 by omega,nibA,nibA]
      exact bv_ofNat_add _ 1
    · intro _
      change (nibByte (i/2)) >>> (4 : Nat) = _
      rfl
    · change nibByte (i/2) &&& 15#64 = _
      unfold symW
      rw [if_pos ev]
  · rw [if_neg ev]
    have z : (W (dst i) &&& 4#64) ≠ 0#64 := fun e => ev (by rw [← pp]; exact e)
    have pv' : v.pc = 0x345c := by
      rw [pv,if_pos (by simpa using z)]
      rfl
    have two := symRun_sound oddBlock (CodeAt.sub hc 6 3 (by decide)) v pv' trivial
    refine ⟨_,run.trans two,rfl,⟨r.sp,r.stop,r.dest,r.eptr,?_,(fun h => absurd h ev),r.prev,?_,rfl⟩,
      fun _ => rfl⟩
    · change s.getReg .x30 = _
      rw [r.nptr,show (i+1)/2 = (i+2)/2 by omega]
    · change s.getReg .x15 &&& 15#64 = _
      rw [r.buf (by omega)]
      unfold symW
      rw [if_neg ev]

/-- After the class path: at the math (0x34ac) with the key in x14, or at the store (0x34cc) with 0
in x6 (zero key). -/
structure Mid (s : MachineState) (i : Nat) : Prop where
  sp : s.getReg .x2 = W 0xfff630
  stop : s.getReg .x13 = W 0xfffb18
  dest : s.getReg .x10 = W (dst i)
  eptr : s.getReg .x28 = W (escA (eidx (i+1)))
  nptr : s.getReg .x30 = W (nibA ((i+2)/2))
  buf : i % 2 = 0 → s.getReg .x15 = nibByte (i/2) >>> 4
  cur : s.getReg .x14 = key i

def ccost (i : Nat) : Nat :=
  if (symW i).ult 10#64 then 7 else if symW i = 10#64 then 3 else 7

theorem classify (hc : CodeAt im 0x3444 dictionary) (hp : s.pc = 0x3468)
    (hi : i < 204) (r : Disp s i) (d : Data s i) :
    ∃ u, Steps im s (ccost i) (ccost i) u ∧ Mid u i ∧ (∀ q, u.getMem q = s.getMem q) ∧
      (symW i = 11#64 → u.pc = 0x34cc ∧ u.getReg .x6 = 0#64) ∧
      (symW i ≠ 11#64 → u.pc = 0x34ac) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have r1 := symRun_sound ltBlock (CodeAt.sub hc 9 1 (by decide)) s hp trivial
  let s1 := ltBlock.res.toState s
  have p1 : s1.pc = if (s.getReg .x16).ult (s.getReg .x6) then 0x3484#64 else 0x346c#64 := rfl
  rw [r.sym,r.ten] at p1
  have e1 : ∀ q, s1.getMem q = s.getMem q := fun _ => rfl
  rcases f_class i hi with h | h | h | h
  · -- set bit
    have ne : isEsc i = false := by
      unfold isEsc
      have : symW i ≠ 12#64 := by
        intro e; rw [e] at h; exact absurd h.1 (by decide)
      simpa using this
    have q1 : s1.pc = 0x3484 := by rw [p1,h.1]; rfl
    have r2 := symRun_sound setBlock (CodeAt.sub hc 16 6 (by decide)) s1 q1 trivial
    have cc : ccost i = 7 := by unfold ccost; rw [if_pos h.1]
    refine ⟨setBlock.res.toState s1,by rw [cc]; exact r1.trans r2,⟨r.sp,r.stop,r.dest,?_,r.nptr,r.buf,?_⟩,fun _ => rfl,?_,?_⟩
    · change s.getReg .x28 = _
      rw [r.eptr,eidx_succ,ne]
      rfl
    · change ((s.getReg .x14 &&& 0xffffffffffffffc0#64) ||| s.getReg .x16) |||
        (64#64 <<< ((s.getReg .x16).toNat % 64)) = _
      rw [r.prev h.2.1,r.sym,h.2.2]
      congr 2
      have : (symW i).toNat < 10 := by
        have := h.1
        simp only [BitVec.ult] at this
        simpa using this
      omega
    · intro e; rw [e] at h; exact absurd h.1 (by decide)
    · intro _; rfl
  · -- key + 1
    have ne : isEsc i = false := by unfold isEsc; rw [h.2.1]; decide
    have q1 : s1.pc = 0x346c := by rw [p1,h.1]; rfl
    have r2 := symRun_sound eqBlock (CodeAt.sub hc 10 1 (by decide)) s1 q1 trivial
    let s2 := eqBlock.res.toState s1
    have q2 : s2.pc = 0x34a8 := by
      change (if s.getReg .x16 == s.getReg .x6 then 0x34a8#64 else 0x3470#64) = _
      rw [r.sym,r.ten,h.2.1]; rfl
    have r3 := symRun_sound incBlock (CodeAt.sub hc 25 1 (by decide)) s2 q2 trivial
    have cc : ccost i = 3 := by unfold ccost; rw [if_neg (by simp [h.1]),if_pos h.2.1]
    refine ⟨incBlock.res.toState s2,by rw [cc]; exact (r1.trans r2).trans r3,⟨r.sp,r.stop,r.dest,?_,r.nptr,r.buf,?_⟩,fun _ => rfl,?_,?_⟩
    · change s.getReg .x28 = _
      rw [r.eptr,eidx_succ,ne]
      rfl
    · change s.getReg .x14 + 1#64 = _
      rw [r.prev h.2.2.1,h.2.2.2]
    · intro e; rw [e] at h; exact absurd h.2.1 (by decide)
    · intro _; rfl
  · -- zero key
    have ne : isEsc i = false := by unfold isEsc; rw [h.2.1]; decide
    have q1 : s1.pc = 0x346c := by rw [p1,h.1]; rfl
    have r2 := symRun_sound eqBlock (CodeAt.sub hc 10 1 (by decide)) s1 q1 trivial
    let s2 := eqBlock.res.toState s1
    have q2 : s2.pc = 0x3470 := by
      change (if s.getReg .x16 == s.getReg .x6 then 0x34a8#64 else 0x3470#64) = _
      rw [r.sym,r.ten,h.2.1]; rfl
    have r3 := symRun_sound zeqBlock (CodeAt.sub hc 11 2 (by decide)) s2 q2 trivial
    let s3 := zeqBlock.res.toState s2
    have q3 : s3.pc = 0x349c := by
      change (if s.getReg .x16 == s.getReg .x6 + 1#64 then 0x349c#64 else 0x3478#64) = _
      rw [r.sym,r.ten,h.2.1]; rfl
    have r4 := symRun_sound zeroBlock (CodeAt.sub hc 22 3 (by decide)) s3 q3 trivial
    have cc : ccost i = 7 := by unfold ccost; rw [if_neg (by simp [h.1]),if_neg (by rw [h.2.1]; decide)]
    refine ⟨zeroBlock.res.toState s3,by rw [cc]; exact ((r1.trans r2).trans r3).trans r4,⟨r.sp,r.stop,r.dest,?_,r.nptr,r.buf,?_⟩,
      fun _ => rfl,?_,?_⟩
    · change s.getReg .x28 = _
      rw [r.eptr,eidx_succ,ne]
      rfl
    · change 0#64 = _
      rw [h.2.2]
    · intro _; exact ⟨rfl,rfl⟩
    · intro e; exact absurd h.2.1 e
  · -- escape
    have es : isEsc i = true := by unfold isEsc; rw [h.2.1]; decide
    have q1 : s1.pc = 0x346c := by rw [p1,h.1]; rfl
    have r2 := symRun_sound eqBlock (CodeAt.sub hc 10 1 (by decide)) s1 q1 trivial
    let s2 := eqBlock.res.toState s1
    have q2 : s2.pc = 0x3470 := by
      change (if s.getReg .x16 == s.getReg .x6 then 0x34a8#64 else 0x3470#64) = _
      rw [r.sym,r.ten,h.2.1]; rfl
    have r3 := symRun_sound zeqBlock (CodeAt.sub hc 11 2 (by decide)) s2 q2 trivial
    let s3 := zeqBlock.res.toState s2
    have q3 : s3.pc = 0x3478 := by
      change (if s.getReg .x16 == s.getReg .x6 + 1#64 then 0x349c#64 else 0x3478#64) = _
      rw [r.sym,r.ten,h.2.1]; rfl
    have hf : fetch im s3 = some (.base (.LHU .x14 .x28 0)) :=
      (CodeAt.fetch_at hc 13 0x000e5703#32 rfl s3 q3).trans rfl
    have x28 : s3.getReg .x28 = W (escA (eidx i)) := r.eptr
    have addr : s3.getReg .x28 + signExtend12 0#12 = W (escA (eidx i)) := by
      rw [x28]; exact BitVec.add_zero _
    have acc : accessValid (W (escA (eidx i))) 2 = true := by
      have := h.2.2.2
      unfold escA
      apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
    let s4 := (s3.setReg .x14 ((s3.getHalfword (W (escA (eidx i)))).zeroExtend 64)).setPC (s3.pc+4)
    have st : ordinaryStep s3 (.base (.LHU .x14 .x28 0)) = some s4 := by
      simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,addr,acc,s4]
    have q4 : s4.pc = 0x347c := by change s3.pc + 4 = _; rw [q3]; rfl
    have r5 := symRun_sound escBlock (CodeAt.sub hc 14 2 (by decide)) s4 q4 trivial
    have ld3 : DataAt payload 0xfffc70 s3 := fun j hj => d.ld j hj
    have cc : ccost i = 7 := by unfold ccost; rw [if_neg (by simp [h.1]),if_neg (by rw [h.2.1]; decide)]
    refine ⟨escBlock.res.toState s4,by rw [cc]; exact (((r1.trans r2).trans r3).trans (Steps.step hf st (Steps.refl _))).trans r5,
      ⟨r.sp,r.stop,r.dest,?_,r.nptr,r.buf,?_⟩,fun _ => rfl,?_,?_⟩
    · change s4.getReg .x28 + 2#64 = _
      change s3.getReg .x28 + 2#64 = _
      rw [x28,eidx_succ,es,if_pos rfl,escA,escA,show 0xfffcd6 + 2*(eidx i + 1) = 0xfffcd6 + 2*eidx i + 2 by omega]
      exact bv_ofNat_add _ 2
    · change (s3.getHalfword (W (escA (eidx i)))).zeroExtend 64 = _
      rw [esc_read ld3 h.2.2.2,h.2.2.1]
    · intro e; rw [e] at h; exact absurd h.2.1 (by decide)
    · intro _; rfl

theorem emit (hc : CodeAt im 0x3444 dictionary) (hp : s.pc = 0x34ac) (r : Mid s i)
    (nz : key i ≠ 0#64) :
    ∃ u, Steps im s 8 8 u ∧ u.pc = 0x34cc ∧ Mid u i ∧ u.getReg .x6 = value i ∧
      ∀ q, u.getMem q = s.getMem q := by
  have run := symRun_sound mathBlock (CodeAt.sub hc 26 8 (by decide)) s hp trivial
  refine ⟨_,run,rfl,⟨r.sp,r.stop,r.dest,r.eptr,r.nptr,r.buf,r.cur⟩,?_,fun _ => rfl⟩
  rw [value,if_neg nz,← r.cur]
  simp only [Result.toState,SymState.toState_getReg,mathBlock.res,RegFile.get,RegFile.set,
    E.eval,BinOp.eval]
  rfl

theorem store (hc : CodeAt im 0x3444 dictionary) (hp : s.pc = 0x34cc)
    (hi : i < 204) (r : Mid s i) (x : s.getReg .x6 = value i) (d : Data s i) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pos (i+1) ∧ Regs t (i+1) ∧ Data t (i+1) ∧
      MemEqOutside [(0xfff7e8,0xfffb18)] s t := by
  have hf : fetch im s = some (.base (.SW .x10 .x6 0)) :=
    (CodeAt.fetch_at hc 34 0x00652023#32 rfl s hp).trans rfl
  have addr : s.getReg .x10 + signExtend12 0#12 = W (dst i) := by
    rw [r.dest]; exact BitVec.add_zero _
  have hm : MEMORY_BYTES = 2^24 := rfl
  have acc : accessValid (W (dst i)) 4 = true := by
    unfold dst
    apply accessValid_of_nat <;> rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  let u := (s.setWord32 (W (dst i)) ((value i).truncate 32)).setPC (s.pc+4)
  have st : ordinaryStep s (.base (.SW .x10 .x6 0)) = some u := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,addr,acc,u,x]
  obtain ⟨wr,fr⟩ := put s (dst i) ((value i).truncate 32)
    (by unfold dst; omega) (by unfold dst; omega)
  have pu : u.pc = 0x34d0 := by change s.pc+4 = _; rw [hp]; rfl
  have run := symRun_sound advanceBlock (CodeAt.sub hc 35 2 (by decide)) u pu trivial
  have b : u.getReg .x10 + 4#64 = W (dst (i+1)) := by
    change s.getReg .x10 + 4#64 = _
    rw [r.dest,show dst (i+1) = dst i+4 by unfold dst; omega]
    exact bv_ofNat_add _ 4
  have done : u.getReg .x10 + 4#64 = u.getReg .x13 ↔ i+1 = 204 := by
    rw [b]
    change W (dst (i+1)) = s.getReg .x13 ↔ _
    rw [r.stop,← BitVec.toNat_inj]
    unfold dst
    rw [bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  refine ⟨_,(Steps.step hf st (Steps.refl _)).trans run,?_,
    ⟨r.sp,r.stop,b,r.eptr,?_,?_,fun _ => r.cur⟩,?_,?_⟩
  · change (if u.getReg .x10 + 4#64 != u.getReg .x13 then 0x344c#64 else 0x34d8#64) = pos (i+1)
    simp only [bne_iff_ne,ne_eq,done,ite_not,pos]
  · change s.getReg .x30 = _
    rw [r.nptr,show (i+1+1)/2 = (i+2)/2 by omega]
  · intro h
    change s.getReg .x15 = _
    rw [r.buf (by omega),show (i+1)/2 = i/2 by omega]
  · exact (d.step wr ⟨fr.slot,fr.mem⟩ (by omega)).keep (fun _ => rfl)
  · intro q hq
    apply fr.mem
    have bound := hq (0xfff7e8,0xfffb18) (List.mem_singleton.mpr rfl)
    dsimp only at bound
    unfold dst; omega

theorem entry (hc : CodeAt im 0x3444 dictionary) (hp : s.pc = 0x344c)
    (hi : i < 204) (r : Regs s i) (d : Data s i) :
    ∃ t, Steps im s (price i) (price i) t ∧ t.pc = pos (i+1) ∧ Regs t (i+1) ∧ Data t (i+1) ∧
      MemEqOutside [(0xfff7e8,0xfffb18)] s t := by
  obtain ⟨u,su,pu,ru,mu⟩ := fetchNib hc hp hi r d
  have du := d.keep mu
  obtain ⟨v,sv,rv,mv,zv,nv⟩ := classify hc pu hi ru du
  have dv := du.keep mv
  by_cases z : symW i = 11#64
  · obtain ⟨pv,xv⟩ := zv z
    have kz : key i = 0#64 := by
      rcases f_class i hi with h | h | h | h
      · rw [z] at h; exact absurd h.1 (by decide)
      · rw [z] at h; exact absurd h.2.1 (by decide)
      · exact h.2.2
      · rw [z] at h; exact absurd h.2.1 (by decide)
    have xv' : v.getReg .x6 = value i := by rw [xv,value,if_pos kz]; rfl
    obtain ⟨t,st,pt,rt,dt,mt⟩ := store hc pv hi rv xv' dv
    refine ⟨t,?_,pt,rt,dt,fun q hq => (mt q hq).trans ((mv q).trans (mu q))⟩
    have pr : price i = (if i % 2 = 0 then 7 else 5) + ccost i + 3 := by
      unfold price ccost
      rw [z]
      simp
    rw [pr]
    exact (su.trans sv).trans st
  · have pv := nv z
    obtain ⟨w,sw,pw,rw',xw,mw⟩ := emit hc pv rv (f_nz i hi z)
    obtain ⟨t,st,pt,rt,dt,mt⟩ := store hc pw hi rw' xw (dv.keep mw)
    refine ⟨t,?_,pt,rt,dt,fun q hq => (mt q hq).trans ((mw q).trans ((mv q).trans (mu q)))⟩
    have pr : price i = (if i % 2 = 0 then 7 else 5) + ccost i + 8 + 3 := by
      unfold price ccost
      simp only [z,if_false]
      split_ifs <;> rfl
    rw [pr]
    exact ((su.trans sv).trans sw).trans st

theorem loop (hc : CodeAt im 0x3444 dictionary) (hp : s.pc = 0x344c)
    (r : Regs s 0) (d : Data s 0) (n : Nat) (hn : n ≤ 204) :
    ∃ t, Steps im s (bill n) (bill n) t ∧ t.pc = pos n ∧ Regs t n ∧ Data t n ∧
      MemEqOutside [(0xfff7e8,0xfffb18)] s t := by
  induction n with
  | zero => exact ⟨s,Steps.refl _,hp,r,d,MemEqOutside.refl _ _⟩
  | succ n ih =>
    obtain ⟨u,su,pu,ru,du,mu⟩ := ih (by omega)
    rw [pos,if_neg (by omega)] at pu
    obtain ⟨t,ut,pt,rt,dt,mt⟩ := entry hc pu hn ru du
    exact ⟨t,su.trans ut,pt,rt,dt,fun q hq => (mt q hq).trans (mu q hq)⟩

end Dict

theorem dict_run {im : Image} {s : MachineState}
    (hc : CodeAt im 0x3444 dictionary) (hp : s.pc = 0x3444)
    (hr : s.getReg .x2 = W 0xfff630) (h10 : s.getReg .x10 = W 0xfff7e8)
    (h28 : s.getReg .x28 = W 0xfffcd6) (ld : DataAt payload 0xfffc70 s) (hz : s.getMem (W 0xfffb18) = 0#64) :
    ∃ t, Steps im s 4579 4579 t ∧ t.pc = 0x1c80 ∧ t.getReg .x2 = W 0xfff630 ∧
      DataAt (wordsLE (FoldStream.cells.drop 55)) 0xfff7e8 t ∧
      MemEqOutside [(0xfff7e8,0xfffb20)] s t := by
  have pre := symRun_sound Dict.setupBlock (CodeAt.sub hc 0 2 (by decide)) s hp trivial
  let u := Dict.setupBlock.res.toState s
  have r : Dict.Regs u 0 := by
    refine ⟨hr,?_,h10,h28,?_,(fun h => absurd h (by decide)),(fun h => absurd h (by decide))⟩
    · change s.getReg .x10 + 816#64 = _
      rw [h10]
      rfl
    · change s.getReg .x28 + 12#64 = _
      rw [h28]
      rfl
  have d : Dict.Data u 0 := ⟨fun _ h => absurd h (by omega),fun j hj => ld j hj⟩
  obtain ⟨v,uv,pv,rv,dv,m⟩ := Dict.loop hc rfl r d 204 le_rfl
  rw [Dict.bill_eq] at uv
  have endPC : v.pc = 0x34d8 := pv
  have post := symRun_sound Dict.doneBlock (CodeAt.sub hc 37 1 (by decide)) v endPC trivial
  have zv : v.getMem (W 0xfffb18) = 0#64 :=
    (m (W 0xfffb18) (fun r hr => by rw [List.mem_singleton.mp hr]; exact .inr (by decide))).trans hz
  refine ⟨_,(pre.trans uv).trans post,rfl,rv.sp,?_,?_⟩
  · exact fun i hi => (dv.tail zv).result i hi
  · intro q hq
    apply m q
    intro r hr
    rw [List.mem_singleton.mp hr]
    have b := hq (0xfff7e8,0xfffb20) (List.mem_singleton.mpr rfl)
    simp only at b ⊢
    omega

end ShrincsGolfCandidate.S2769.Machine.VTape
