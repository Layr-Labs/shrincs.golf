import ShrincsGolfCandidate.M167_2832.Machine.Rodata

/-!
# `M167_2832` RODATA Halfword Tables (`W2826Rodata.lean`)

Row-generic accessors for `u16` tables inside RODATA: a halfword read at `DATA_BASE + off` is the
matching halfword of `rodataWord (off / 8)`, and a cumulative table with `N + 1` entries at RODATA
offset `toff` (`CumTableAt`, checked on the literal bytes) yields the table facts that the
weighted-rank search (`cwWSearch_spec`) consumes.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.W2826Rodata

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata

/-- Halfword read at RODATA offset `off`. -/
theorem RodataAt.getHalfword_eq {s : MachineState} (h : RodataAt s) (off : Nat) (hoff : off + 2 ≤ RODATA_SIZE) :
    s.getHalfword (DATA_BASE + BitVec.ofNat 64 off) = extractHalfword (rodataWord (off / 8)) ((off % 8) / 2) := by
  have hsz : RODATA_SIZE = 2270 := rfl
  have hlo : RODATA_LO % 8 = 0 := by decide
  have hal : alignToDword (DATA_BASE + BitVec.ofNat 64 off) = DATA_BASE + BitVec.ofNat 64 (8 * (off / 8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, rodata_addr_toNat_full off (by omega), rodata_addr_toNat_full _ (by omega)]
    omega
  have hbo : byteOffset (DATA_BASE + BitVec.ofNat 64 off) = off % 8 := by
    rw [byteOffset_eq, rodata_addr_toNat_full off (by omega)]; omega
  unfold MachineState.getHalfword
  rw [hal, hbo]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [extractHalfword, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and]
  apply h.getMem_word_bit <;> omega

/-- A `u16` table of `N + 1` entries at RODATA offset `toff` with entry `k = cum k`. -/
def CumTableAt (toff N : Nat) (cum : Nat → Nat) : Prop :=
  ∀ k ≤ N, (extractHalfword (rodataWord ((toff + 2 * k) / 8)) (((toff + 2 * k) % 8) / 2)).toNat = cum k

/-- Table facts in memory from `RodataAt` and the byte-level table check. -/
theorem RodataAt.cum {s : MachineState} (h : RodataAt s) {toff N : Nat} {cum : Nat → Nat}
    (ht : CumTableAt toff N cum) (hsz : toff + 2 * N + 2 ≤ RODATA_SIZE) :
    ∀ k ≤ N, (s.getHalfword (DATA_BASE + BitVec.ofNat 64 (toff + 2 * k))).toNat = cum k := by
  intro k hk
  rw [RodataAt.getHalfword_eq h (toff + 2 * k) (by omega)]
  exact ht k hk

end ShrincsGolfCandidate.M167_2832.Machine.W2826Rodata
