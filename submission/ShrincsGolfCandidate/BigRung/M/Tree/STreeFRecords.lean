import ShrincsGolfCandidate.BigRung.M.Tree.STreeFState
import ShrincsGolfCandidate.BigRung.M.Tree.SChildModel

namespace ShrincsGolfCandidate.BigRung.M.Tree.STREEF

open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (lo64 hi64)

theorem writes_eq (a : Word) (vs : List (BitVec 129)) (slot bit : ℕ) (old : Word) :
    SCHILD.writes a slot bit old vs = writeRecords a slot bit old vs := by
  induction vs generalizing slot bit old with
  | nil => rfl
  | cons v vs ih => exact ih _ _ _

theorem ne_word {a : Word} {n : ℕ} (h : n < 2^64) (ne : a.toNat ≠ n) : a ≠ word64 n := by
  intro eq; apply ne; rw [eq,toNat_ofNat_lt h]

theorem writes_free (a : Word) (vs : List (BitVec 129)) (slot bit : ℕ) (old : Word)
    (endSlot : slot + 16*vs.length ≤ 5328) (endBit : bit + vs.length ≤ 256)
    (free : ¬ (slot ≤ a.toNat ∧ a.toNat < slot + 16*vs.length))
    (tail : ¬ (5328 ≤ a.toNat ∧ a.toNat < 5360)) : writeRecords a slot bit old vs = old := by
  induction vs generalizing slot bit old with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons] at endSlot endBit free
    rw [writeRecords,ih _ _ _ (by omega) (by omega) (by omega),if_neg (ne_word (by omega) (by omega)),
      if_neg (ne_word (by omega) (by omega)),if_neg (ne_word (by omega) (by omega))]

def half (off : ℕ) (v : BitVec 129) : Word := if off = 0 then lo64 (lo v) else hi64 (lo v)

theorem writes_slot (vs : List (BitVec 129)) (slot bit j off : ℕ) (old : Word)
    (hj : j < vs.length) (ho : off = 0 ∨ off = 8) (bound : slot+16*vs.length ≤ 5328)
    (bits : bit+vs.length ≤ 256) : writeRecords (word64 (slot+16*j+off)) slot bit old vs = half off (vs.getD j 0) := by
  induction vs generalizing j slot bit old with
  | nil => simp at hj
  | cons v vs ih =>
    simp only [List.length_cons] at hj bound bits
    cases j with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,writeRecords,List.getD_cons_zero]
      have hn : (word64 (slot+off)).toNat = slot+off := toNat_ofNat_lt (by omega)
      rw [writes_free _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
      rcases ho with rfl | rfl
      · simp [half]
      · simp [half, ne_word (by omega) (by omega : (word64 (slot+8)).toNat ≠ slot)]
    | succ j =>
      rw [writeRecords,show slot+16*(j+1)+off = slot+16+16*j+off by omega]
      exact ih _ _ _ _ (by omega) (by omega) (by omega)

theorem saved_bit (slot bit b : ℕ) (v : BitVec 129) (old : Word) (hslot : slot+16 ≤ 5328)
    (hb : b < 256) (hbit : bit < 256) :
    (SCHILD.savedWord slot bit v (word64 (5328+8*(b/64))) old).getLsbD (b%64) =
      (old.getLsbD (b%64) || (decide (b=bit) && xbit v)) := by
  have adr : (word64 (5328+8*(b/64))).toNat = 5328+8*(b/64) := toNat_ofNat_lt (by omega)
  rw [SCHILD.savedWord,if_neg (ne_word (by omega) (by omega)),if_neg (ne_word (by omega) (by omega))]
  by_cases same : b/64 = bit/64
  · rw [if_pos (by rw [same]),BitVec.getLsbD_or]; congr 1
    simp only [BitVec.getLsbD_shiftLeft,M.Lib.W,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBool,
      Nat.mod_lt b (by decide : 0 < 64),decide_true,Bool.true_and]
    by_cases eq : b=bit
    · subst b; simp
    · have diff : b%64 ≠ bit%64 := by omega
      by_cases lt : b%64 < bit%64
      · simp [lt,eq]
      · simp [lt,eq]; omega
  · rw [if_neg (ne_word (by omega) (by omega))]; simp [show b ≠ bit by omega]

def tailExtra (vs : List (BitVec 129)) (bit b : ℕ) :=
  if bit ≤ b ∧ b < bit+vs.length then xbit (vs.getD (b-bit) 0) else false

theorem writes_bit (vs : List (BitVec 129)) (slot bit b : ℕ) (old : Word) (bound : slot+16*vs.length ≤ 5328)
    (bits : bit+vs.length ≤ 256) (hb : b < 256) :
    (writeRecords (word64 (5328+8*(b/64))) slot bit old vs).getLsbD (b%64) =
      (old.getLsbD (b%64) || tailExtra vs bit b) := by
  induction vs generalizing slot bit old with
  | nil => simp [writeRecords,tailExtra]
  | cons v vs ih =>
    simp only [List.length_cons] at bound bits
    change (writeRecords _ (slot+16) (bit+1) (SCHILD.savedWord slot bit v _ old) vs).getLsbD _ = _
    rw [ih _ _ _ (by omega) (by omega),saved_bit _ _ _ _ _ (by omega) hb (by omega)]
    by_cases eq : b=bit
    · subst b; simp [tailExtra]
    · have iff : (bit+1 ≤ b ∧ b < bit+1+vs.length) ↔ (bit ≤ b ∧ b < bit+(vs.length+1)) := by omega
      simp only [tailExtra,List.length_cons,iff,eq,decide_false,Bool.false_and,Bool.or_false]
      split <;> rename_i h
      · rw [show b-bit = (b-(bit+1))+1 by omega]; rfl
      · rfl

end ShrincsGolfCandidate.BigRung.M.Tree.STREEF

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.STREEF.writes_bit
