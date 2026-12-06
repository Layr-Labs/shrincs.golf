import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.PublicWire

/-!
# Signer: the transmitted signature buffer (`SignCompact.lean`)

For the `2,881`-byte gate-carry layout, `PUB_BYTES = S_BYTES = 2,881` directly (`PublicWire.compact` is the identity and
`pack_sig` writes all `2,881` bytes to `SIG = 80` with no post-pack compaction stub). `readBuffer_compact`
transfers `readBuffer t1 80 S_BYTES = sig` across memory-preserving exit instructions (`li`/`ecall`) to
`readBuffer t 80 PUB_BYTES = PublicWire.compact sig`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignCompact

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Base

/-- Bit `i` of a buffer read at `80`, in the dword view of memory. -/
theorem readBuffer_dword (s : MachineState) (n i : Nat) (hi : i < 8 * n) (hn : n ≤ 65536) :
    (readBuffer s 80 n).getLsbD i = (s.getMem (BitVec.ofNat 64 (80 + 8 * (i / 64)))).getLsbD (i % 64) := by
  rw [readBuffer_getLsbD s 80 n i hi]
  have h80 : (80#64 : Word).toNat = 80 := rfl
  have hsplit : 80 + i / 8 = (80#64 : Word).toNat + (8 * (i / 64) + (i / 8) % 8) := by rw [h80]; omega
  rw [hsplit, getByte_aligned_eq s 80#64 (by decide) (i / 64) ((i / 8) % 8) (Nat.mod_lt _ (by decide))
    (by rw [h80]; omega), extractByte_getLsbD]
  have h8 : i % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [show (i / 8) % 8 * 8 + i % 8 = i % 64 by omega]
  simp only [h8, decide_true, Bool.true_and]
  rw [show (80#64 : Word) = BitVec.ofNat 64 80 from rfl, bv_ofNat_add]

theorem getLsbD_255 (k : Nat) : (255#64 : Word).getLsbD k = decide (k < 8) := by
  rw [BitVec.getLsbD_ofNat, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases h : k < 8
  · simp [h]; omega
  · simp [h]

/-- Equal memory implies equal `readBuffer s 80 n` (`n ≤ 65536`). -/
theorem readBuffer_memEq (t1 t : MachineState) (n : Nat) (hn : n ≤ 65536)
    (hmem : ∀ a : Word, t.getMem a = t1.getMem a) :
    readBuffer t 80 n = readBuffer t1 80 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [readBuffer_dword t n i hi hn, hmem _, ← readBuffer_dword t1 n i hi hn]

/-- The transmitted `2,881`-byte buffer when memory is preserved after `pack_sig`. -/
theorem readBuffer_compact (t1 t : MachineState) (sig : Bytes S_BYTES) (_hn : PublicWire.Normalized sig)
    (hbuf : readBuffer t1 80 S_BYTES = sig)
    (hmem : ∀ a : Word, t.getMem a = t1.getMem a) :
    readBuffer t 80 PUB_BYTES = PublicWire.compact sig := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 8 * S_BYTES := by simpa [PUB_BYTES, S_BYTES] using hi
  rw [readBuffer_dword t PUB_BYTES i hi (by unfold PUB_BYTES; decide),
    hmem _, ← readBuffer_dword t1 S_BYTES i hi' (by unfold S_BYTES; decide),
    hbuf, PublicWire.compact_getLsbD]

end ShrincsGolfCandidate.Bgs4.Machine.SignCompact
