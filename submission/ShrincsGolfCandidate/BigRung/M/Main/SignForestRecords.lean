import ShrincsGolfCandidate.BigRung.M.Tree.STreeFRecords
import ShrincsGolfCandidate.BigRung.M.Main.SignContracts

namespace ShrincsGolfCandidate.BigRung.M.Main.SignForestRecords

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open Tree.STREEF (word64 writeRecords)
open Rv (lo64 hi64)

theorem writes_outside (vs : List (BitVec 129)) (a : Word) (slot bit : ℕ) (old : Word)
    (hs : slot + 16 * vs.length ≤ 5328) (hb : bit + vs.length ≤ 256)
    (outside : a.toNat < slot ∨ slot + 16 * vs.length ≤ a.toNat) (ht : ¬ SignContracts.InTail a) :
    writeRecords a slot bit old vs = old :=
  Tree.STREEF.writes_free a vs slot bit old hs hb (by omega) ht

theorem writes_slot (vs : List (BitVec 129)) (slot bit i off : ℕ) (old : Word)
    (hs : slot + 16 * vs.length ≤ 5328) (hb : bit + vs.length ≤ 256) (hi : i < vs.length)
    (hoff : off = 0 ∨ off = 8) :
    writeRecords (word64 (slot+16*i+off)) slot bit old vs =
      (if off = 0 then lo64 else hi64) (lo (vs.getD i 0)) := by
  rw [Tree.STREEF.writes_slot vs slot bit i off old hi hoff hs hb]; rcases hoff with rfl | rfl <;> rfl

theorem writes_bit (vs : List (BitVec 129)) (slot bit b : ℕ) (old : Word)
    (hs : slot + 16 * vs.length ≤ 5328) (hb : bit + vs.length ≤ 256) (h : b < 256) :
    (writeRecords (word64 (5328+8*(b/64))) slot bit old vs).getLsbD (b%64) =
      (old.getLsbD (b%64) || (if bit ≤ b ∧ b < bit+vs.length then xbit (vs.getD (b-bit) 0) else false)) :=
  Tree.STREEF.writes_bit vs slot bit b old hs hb h

end ShrincsGolfCandidate.BigRung.M.Main.SignForestRecords

#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignForestRecords.writes_slot
#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignForestRecords.writes_bit
#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignForestRecords.writes_outside
