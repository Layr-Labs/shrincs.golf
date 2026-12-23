import ShrincsGolfCandidate.Match.Machine.NttRun
set_option debug.skipKernelTC true

/-! # Shared address and write-frame lemmas for table generation -/

namespace ShrincsGolfCandidate.S2769.Machine.NttBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TreeField

set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

abbrev W (n : Nat) : Word := BitVec.ofNat 64 n

theorem safeWord {a off : Nat} (ha : a % 8 = 0) (ho : off % 8 = 0)
    (hb : a + off + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a + BitVec.ofNat 64 off) 8 = true := by
  rw [bv_ofNat_add]
  apply accessValid_of_nat
  · rwa [bv_ofNat_toNat_of_lt (by simp only [MEMORY_BYTES] at hb; omega)]
  · rw [bv_ofNat_toNat_of_lt (by simp only [MEMORY_BYTES] at hb; omega)]
    omega

theorem region {st : SymState} (s : MachineState) (pc : Word) (r : Reg)
    {a len : Nat} (hr : s.getReg r = W a) (ha : a+len ≤ MEMORY_BYTES)
    (hm : ∀ kv ∈ st.mem, ∃ i < len, kv.1 = ⟨some (.reg r), W i⟩) :
    MemEqOutside [(a, a+len)] s (st.toState s pc) := by
  apply SymState.memEqOutside s pc
  intro kv hk b hb
  obtain ⟨i, hi, he⟩ := hm kv hk
  have h := hb _ (List.mem_cons_self ..)
  rw [he]
  simp only [Addr.eval, E.eval, hr, W, bv_ofNat_add]
  rintro rfl
  rw [bv_ofNat_toNat_of_lt (by simp only [MEMORY_BYTES] at ha; omega)] at h
  simp only at h
  omega


end ShrincsGolfCandidate.S2769.Machine.NttBoot
