import ShrincsGolfCandidate.BigRung.M.Tree.SChildWalk
import ShrincsGolfCandidate.BigRung.M.Lib.REC

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved CB tailDw lo64 hi64)

abbrev word := BitVec.ofNat 64

structure SplitBlocks (image : Image) (last : ℕ) where
  entry : Word
  steps : STEPS.Blocks image
  recorder : REC.Blocks image
  first : ∀ s : MachineState, s.pc = entry → ∃ t, Steps image s 3 3 t ∧ t.pc = steps.entry ∧
    t.getReg .x13 = word last - s.getReg .x17 ∧ t.getReg .x30 = entry + 12 ∧
    RegsPreserved s t [.x13,.x30] ∧ ∀ a, t.getMem a = s.getMem a
  choose : ∀ s : MachineState, s.pc = entry + 12 →
    Steps image s 1 1 (s.setPC (if s.getReg .x16 = 0 then entry + 28 else entry + 16))
  callRec : ∀ s : MachineState, s.pc = entry + 16 → ∃ t, Steps image s 1 1 t ∧ t.pc = recorder.entry ∧
    t.getReg .x31 = entry + 20 ∧ RegsPreserved s t [.x31] ∧ ∀ a, t.getMem a = s.getMem a
  advance : ∀ s : MachineState, s.pc = entry + 20 → ∃ t, Steps image s 2 2 t ∧ t.pc = entry + 28 ∧
    t.getReg .x14 = s.getReg .x14 + 16 ∧ t.getReg .x15 = s.getReg .x15 + 1 ∧
    RegsPreserved s t [.x14,.x15] ∧ ∀ a, t.getMem a = s.getMem a
  second : ∀ s : MachineState, s.pc = entry + 28 → ∃ t, Steps image s 2 2 t ∧ t.pc = steps.entry ∧
    t.getReg .x13 = s.getReg .x17 ∧ t.getReg .x30 = entry + 36 ∧
    RegsPreserved s t [.x13,.x30] ∧ ∀ a, t.getMem a = s.getMem a
  evenFirst : (entry + 12).toNat % 2 = 0
  evenRec : (entry + 20).toNat % 2 = 0
  evenSecond : (entry + 36).toNat % 2 = 0

def savedWord (slot bit : ℕ) (v : BitVec 129) (a old : Word) : Word :=
  if a = word slot then lo64 (lo v) else if a = word (slot + 8) then hi64 (lo v)
  else if a = word (5328 + 8 * (bit / 64)) then old ||| (W (xbit v) <<< (bit % 64)) else old

theorem cb_congr {s t : MachineState} (hm : ∀ a, t.getMem a = s.getMem a) : cbWords t = cbWords s := by
  simp only [cbWords_eq, hm]

theorem cb_parts {s : MachineState} {w c p : ℕ} {v : BitVec 129} (h : cbWords s = buffer w c p v) :
    s.getMem 144 = lo64 (lo v) ∧ s.getMem 152 = hi64 (lo v) ∧ s.getMem 160 = W (xbit v) ∧
    s.getMem 176 = 0 ∧ s.getMem 184 = 0 := by
  simp only [cbWords_eq, buffer, stepWords, List.cons.injEq, and_true] at h
  exact ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩

theorem rec_words {s t : MachineState} {slot bit w c p : ℕ} {v : BitVec 129} (post : REC.Post s t)
    (hs : s.getReg .x14 = word slot) (hb : s.getReg .x15 = word bit) (hbit : bit < 256)
    (buf : cbWords s = buffer w c p v) : ∀ a, t.getMem a = savedWord slot bit v a (s.getMem a) := by
  have val := cb_parts buf
  have bitEq : REC.bit s = bit := by simp only [REC.bit, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bit < 2 ^ 64)]
  have next : s.getReg .x14 + 8 = word (slot + 8) := by rw [hs]; exact BitVec.ofNat_add_ofNat _ _
  intro a
  unfold savedWord
  split <;> rename_i h
  · rw [← hs] at h; rw [h, post.w0, val.1]
  split <;> rename_i h'
  · rw [← next] at h'; rw [h', post.w1, val.2.1]
  split <;> rename_i h''
  · subst a; simpa only [tailDw, Rv.TAIL, bitEq, val.2.2.1] using post.dw
  · apply post.frame a <;> first | rwa [hs] | rwa [next] | simpa only [bitEq, Rv.TAIL] using h''

theorem saved_below {slot bit : ℕ} (hs : SlotAddr (word slot)) (hb : bit < 256) {a : Word}
    (ha : a.toNat < 2048) (v : BitVec 129) (old : Word) : savedWord slot bit v a old = old := by
  have hn := hs.lo
  have nx := hs.toNat_add 8 (by decide)
  have eq : (word slot + word 8) = word (slot + 8) := BitVec.ofNat_add_ofNat _ _
  rw [eq] at nx
  have ht : (word (5328 + 8 * (bit / 64))).toNat = 5328 + 8 * (bit / 64) :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))
  simp only [savedWord, if_neg (ne_of_toNat_ne (by omega : a.toNat ≠ (word slot).toNat)),
    if_neg (ne_of_toNat_ne (by omega : a.toNat ≠ (word (slot+8)).toNat)),
    if_neg (ne_of_toNat_ne (by omega : a.toNat ≠ (word (5328+8*(bit/64))).toNat))]

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.rec_words
