/-
PLANNING SKELETON (ARCH stream). Never submitted. No `sorry` in this file.

The decision "prove against `ShrincsGolf` directly, keep the reference's symbolic executor unchanged",
checked: the executor (`ShrincsRv`, `ShrincsRvPath`, `ShrincsRvTactic`, ...) is stated over `Steps`,
which mentions only `fetch`, `ordinaryStep` and `instructionCycles`; `LegacyGolf` re-exports these from
the contract, so they ARE the trusted definitions. Only three lemmas of `ShrincsRv` mention the
300-cycle interpreter `LegacyGolf.Riscv.execute`. Their counterparts for the trusted interpreter are
below, with the same proofs. Nothing else of the executor has to change, and `LegacyGolfBridge` /
`ShrincsCurrentContract` are not needed.
-/
import ShrincsGolfCandidate.ShrincsRvPath

namespace ShrincsGolfCandidate.BigRung.Skeleton.RvCurrent

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsRv (Steps ordinaryStep_ne_ecall)

/-- One ordinary instruction of the trusted interpreter. -/
theorem execute_ordinary {image : Image} {s t : MachineState} {i : Instruction} (fuel : Nat)
    (hf : fetch image s = some i) (hs : ordinaryStep s i = some t) :
    execute image (fuel + 1) s =
      (fun r => r.charge (instructionCycles i) 0) <$> execute image fuel t := by
  cases i with
  | base j =>
      have hne := ordinaryStep_ne_ecall hs
      cases j <;> first | exact absurd rfl hne | simp_all [execute]
  | word op rd rs1 rs2 => simp [execute, hf, hs]
  | sraiw rd rs sh => simp [execute, hf, hs]

/-- A proved block of the reference executor, replayed on the trusted interpreter: `k` instructions,
`c` cycles, no oracle call. -/
theorem Steps.execute {image : Image} {s t : MachineState} {k c : Nat}
    (h : Steps image s k c t) (fuel : Nat) :
    Riscv.execute image (fuel + k) s =
      (fun r => r.charge c 0) <$> Riscv.execute image fuel t := by
  induction h with
  | refl => simp
  | @step s t u i k c hf hs _ ih =>
      rw [← Nat.add_assoc, execute_ordinary _ hf hs, ih, Functor.map_map]
      simp [Nat.add_comm]

/-- A HASH call of the trusted interpreter: one query, 130 cycles per block. -/
theorem execute_hash {image : Image} {s : MachineState} (fuel : Nat)
    (hf : fetch image s = some (.base .ECALL)) (ht0 : s.getReg .x5 = 0)
    (hv : hashArgumentsValid s = true) :
    Riscv.execute image (fuel + 1) s = (do
      let a ← HashSpec.query (hashInput s)
      (fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks)
        (hashInput s).blocks) <$> Riscv.execute image fuel (writeHash s a)) := by
  simp [Riscv.execute, hf, ht0, hv, map_eq_bind_pure_comp]

/-- The price is the contract's. -/
theorem hash_price : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl

end ShrincsGolfCandidate.BigRung.Skeleton.RvCurrent

#print axioms ShrincsGolfCandidate.BigRung.Skeleton.RvCurrent.Steps.execute
#print axioms ShrincsGolfCandidate.BigRung.Skeleton.RvCurrent.execute_hash
