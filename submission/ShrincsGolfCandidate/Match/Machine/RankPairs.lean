-- Modified 2026-12-16 by PiHiker. In-memory halfwords for the rank decoder.
-- The LHU contract is adapted from FoldGen in hashsmasher420's #979.
import ShrincsGolfCandidate.Match.Machine.RankDigits
import ShrincsGolfCandidate.Match.Machine.RankMemory
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot.Pairs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (split_data)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

abbrev Token := BitVec 16

def slot (i : Nat) := extractHalfword (W (cells.getD (i/4) 0)) (i%4)

def tokens := (List.range 816).map slot

theorem num : tokens.length = 816 := by rw [tokens,List.length_map,List.length_range]

def upper (c : Token) := ((c.zeroExtend 64 &&& 63#64) <<< 1)
def lower (c : Token) := (c.zeroExtend 64 >>> 5) &&& 254#64
def count (c : Token) := (c.zeroExtend 64 >>> 13).toNat
def atOff (q : Word) := (slot (816 + q.toNat / 2)).zeroExtend 64
def value (c : Token) : BitVec 32 :=
  (atOff (lower c) ||| (atOff (upper c) <<< 16)).truncate 32
def copies (c : Token) := List.replicate (count c + 1) (value c)
def plain (xs : List Token) := xs.flatMap copies

theorem upper_bound (c : Token) : (upper c).toNat % 2 = 0 ∧ (upper c).toNat < 256 := by
  rw [upper,BitVec.toNat_shiftLeft,BitVec.toNat_and,
    show (63#64).toNat = 2^6-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftLeft_eq]
  omega

theorem lower_bound (c : Token) : (lower c).toNat % 2 = 0 ∧ (lower c).toNat < 256 := by
  rw [lower,BitVec.toNat_and, show (254#64).toNat = 254 from rfl]
  constructor
  · rw [← Nat.and_one_is_mod, Nat.and_assoc]
    exact Nat.and_zero _
  · exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

theorem count_bound (c : Token) : count c < 16 := by
  have h := c.isLt
  rw [count,BitVec.toNat_ushiftRight,BitVec.zeroExtend,BitVec.toNat_setWidth]
  omega

def packet := wordsLE cells
theorem size : packet.length = 1888 := by rw [packet,wordsLE_length,cells_len]

private theorem load_word {s : MachineState} {a : Nat} {r : List Nat}
    (h : DataAt (wordsLE r) a s) (i : Nat) (hi : i < r.length) :
    s.getMem (W (a+8*i)) = W (r.getD i 0) := by
  have hd : r.getD i 0 = r[i] := by simp [List.getD,hi]
  rw [hd]
  have eq : wordsLE r = wordsLE (r.take i) ++
      (bytesLE r[i] 8 ++ wordsLE (r.drop (i+1))) := by
    conv_lhs => rw [← List.take_append_drop i r, List.drop_eq_getElem_cons hi]
    rw [wordsLE, List.flatMap_append, List.flatMap_cons]
    rfl
  rw [eq] at h
  have l : (wordsLE (r.take i)).length = 8*i := by
    rw [wordsLE_length,List.length_take,min_eq_left hi.le,Nat.mul_comm]
  have r0 := (split_data (b:=a+8*i) h (by rw [l]) (by rw [l];omega)).2
  have b0 := (split_data (b:=a+8*i+8) r0 (by simp [bytesLE]) (by simp [bytesLE])).1
  have t := b0 0 (by simp [bytesLE])
  rw [List.drop_zero,List.take_of_length_le (by simp [bytesLE]),read_word] at t
  exact t


private theorem read_slot {s : MachineState} {a : Nat} (h : DataAt packet a s)
    (ha : a%8=0) (hz : a+1888 ≤ MEMORY_BYTES) {i : Nat} (hi : i < 944) :
    s.getHalfword (W (a+2*i)) = slot i := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  unfold MachineState.getHalfword
  have e : alignToDword (W (a+2*i)) = W (a+8*(i/4)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,W,W,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  rw [e,load_word (r:=cells) h _ (by rw [cells_len];omega),byteOffset_eq,
    W,bv_ofNat_toNat_of_lt (by omega)]
  unfold slot
  congr 1; omega

def Source (s : MachineState) (a : Nat) (xs : List Token) :=
  ∀ (i : Nat) (hi : i < xs.length), s.getHalfword (W (a+2*i)) = xs[i]

def Table (s : MachineState) (e : Nat) :=
  ∀ q : Word, q.toNat%2=0 → q.toNat<256 →
    (s.getHalfword (W (e+q.toNat))).zeroExtend 64 = atOff q

variable {s t : MachineState} {a b d e : Nat}

theorem init (h : DataAt packet a s) (ha : a%8=0) (hz : a+1888 ≤ MEMORY_BYTES) :
    Source s a tokens ∧ Table s (a+1632) := by
  constructor
  · intro i hi
    rw [num] at hi
    rw [read_slot h ha hz (by omega)]
    simp [tokens]
  · intro q he hi
    rw [show a+1632+q.toNat = a+2*(816+q.toNat/2) by omega,read_slot h ha hz (by omega)]
    rfl

theorem Source.cons {x : Token} {xs : List Token} (h : Source s a (x::xs)) :
    s.getHalfword (W a) = x ∧ Source s (a+2) xs := by
  constructor
  · have z := h 0 (by simp)
    rw [Nat.mul_zero,Nat.add_zero] at z
    exact z
  · intro i hi
    rw [show a+2+2*i=a+2*(i+1) by omega]
    exact h (i+1) (by simp [hi])

private theorem keep_half (f : Frame d b s t) {i : Nat} (hb : b+8 ≤ i)
    (hi : i+2 ≤ MEMORY_BYTES) : t.getHalfword (W i) = s.getHalfword (W i) := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  unfold MachineState.getHalfword
  rw [f.mem _ (Or.inr (by rw [alignToDword_toNat,W,bv_ofNat_toNat_of_lt (by omega)];omega))]

theorem Source.keep {xs : List Token} (h : Source s a xs) (f : Frame d b s t)
    (hb : b+8 ≤ a) (he : a+2*xs.length ≤ MEMORY_BYTES) : Source t a xs := by
  intro i hi
  exact (keep_half f (by omega) (by omega)).trans (h i hi)

theorem Table.keep (h : Table s e) (f : Frame d b s t)
    (hb : b+8 ≤ e) (he : e+256 ≤ MEMORY_BYTES) : Table t e := by
  intro q hq hn
  rw [keep_half f (by omega) (by omega)]
  exact h q hq hn

end ShrincsGolfCandidate.S2769.Machine.RankBoot.Pairs
