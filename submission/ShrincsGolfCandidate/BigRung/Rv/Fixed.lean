/-
Rv.Fixed (INFRA). The run of the trusted interpreter `ShrincsGolf.Riscv.execute` under ONE fixed hash
function (decision D2 of PROOF-PLAN), as a relation between machine states:

    Reaches hash image s t k c qs

"from `s`, after exactly `k` interpreter steps, the run is at `t`, having been charged `c` cycles and
having asked the oracle inputs `qs` in this order". It is stated directly on `evalWithAnswerFn hash` of
the contract's `execute` (for every amount of remaining fuel), and on the query trace of
`Base.Trace`, so a chain of `Reaches` facts ending in a HALT gives the three things the certificate needs
of a run: its output state, its cycles, and its trace (hence its compressions, `Base.run_compressions`).

Sources of `Reaches`: a proved block of the symbolic executor (`Reaches.of_steps`, from `Steps`), one
HASH `ecall` (`Reaches.hash`); composition: `Reaches.trans`. The end of a run: `Reaches.halt`.
-/
import ShrincsGolfCandidate.BigRung.Rv.Current
import ShrincsGolfCandidate.BigRung.Base.Trace

namespace ShrincsGolfCandidate.BigRung.Rv

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.ShrincsRv (Steps charge_charge charge_zero)
open ShrincsGolfCandidate.BigRung.Base

/-- Blocks of a concatenation. -/
theorem traceBlocks_append (a b : List Query) : traceBlocks (a ++ b) = traceBlocks a + traceBlocks b := by
  simp [traceBlocks]

theorem traceBlocks_nil : traceBlocks [] = 0 := rfl

theorem traceBlocks_singleton (q : Query) : traceBlocks [q] = q.blocks := by simp [traceBlocks]

/-- **The run under a fixed hash function.** From `s`, exactly `k` steps of the trusted interpreter
reach `t`; on the way the interpreter charges `c` cycles and `traceBlocks qs` compressions, and asks
the inputs `qs` in order. Both fields hold for every amount of fuel left after the `k` steps. -/
structure Reaches (hash : Hash) (image : Image) (s t : MachineState) (k c : ℕ) (qs : List Query) :
    Prop where
  run : ∀ fuel, evalWithAnswerFn hash (Riscv.execute image (fuel + k) s) =
    (evalWithAnswerFn hash (Riscv.execute image fuel t)).charge c (traceBlocks qs)
  trace : ∀ fuel, queryTrace hash (Riscv.execute image (fuel + k) s) =
    qs ++ queryTrace hash (Riscv.execute image fuel t)

namespace Reaches

variable {H : Hash} {image : Image}

theorem refl (s : MachineState) : Reaches H image s s 0 0 [] where
  run fuel := by simp [traceBlocks_nil]
  trace fuel := by simp

theorem of_eq {s t : MachineState} {k c k' c' : ℕ} {qs qs' : List Query}
    (h : Reaches H image s t k c qs) (hk : k = k') (hc : c = c') (hq : qs = qs') :
    Reaches H image s t k' c' qs' := by
  subst hk hc hq; exact h

/-- Sequencing: steps, cycles and traces add. -/
theorem trans {s t u : MachineState} {k₁ c₁ k₂ c₂ : ℕ} {q₁ q₂ : List Query}
    (h₁ : Reaches H image s t k₁ c₁ q₁) (h₂ : Reaches H image t u k₂ c₂ q₂) :
    Reaches H image s u (k₁ + k₂) (c₁ + c₂) (q₁ ++ q₂) where
  run fuel := by
    rw [show fuel + (k₁ + k₂) = (fuel + k₂) + k₁ by omega, h₁.run, h₂.run, charge_charge,
      traceBlocks_append]
  trace fuel := by
    rw [show fuel + (k₁ + k₂) = (fuel + k₂) + k₁ by omega, h₁.trace, h₂.trace, List.append_assoc]

/-- A proved block of the symbolic executor: no oracle call. -/
theorem of_steps {s t : MachineState} {k c : ℕ} (h : Steps image s k c t) :
    Reaches H image s t k c [] where
  run fuel := by
    rw [Rv.Steps.execute h fuel, evalWithAnswerFn_map]
    rfl
  trace fuel := by
    rw [Rv.Steps.execute h fuel, queryTrace_map]
    rfl

/-- One HASH `ecall`: one step, 130 cycles per block, one oracle input. -/
theorem hash {s : MachineState} (hf : fetch image s = some (.base .ECALL))
    (h0 : s.getReg .x5 = 0) (hv : hashArgumentsValid s = true) :
    Reaches H image s (writeHash s (H (hashInput s))) 1
      (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks) [hashInput s] where
  run fuel := by
    rw [execute_hash fuel hf h0 hv, evalWithAnswerFn_bind, evalWithAnswerFn_map,
      traceBlocks_singleton]
    rfl
  trace fuel := by
    rw [execute_hash fuel hf h0 hv]
    change hashInput s :: queryTrace H
      ((fun r => r.charge (ORACLE_QUERY_RISCV_CYCLES * (hashInput s).blocks) (hashInput s).blocks) <$>
        Riscv.execute image fuel (writeHash s (H (hashInput s)))) = _
    rw [queryTrace_map]
    rfl

/-- The HALT `ecall` with exit code `a0`: what a run ends with. -/
theorem halt_eval {s : MachineState} (hf : fetch image s = some (.base .ECALL))
    (h1 : s.getReg .x5 = 1) (fuel : ℕ) :
    evalWithAnswerFn H (Riscv.execute image (fuel + 1) s) =
      { exit := if s.getReg .x10 = 0 then .success else .failure, state := s, cycles := 1,
        compressions := 0 } := by
  simp [Riscv.execute, hf, h1]

theorem halt_trace {s : MachineState} (hf : fetch image s = some (.base .ECALL))
    (h1 : s.getReg .x5 = 1) (fuel : ℕ) :
    queryTrace H (Riscv.execute image (fuel + 1) s) = [] := by
  simp [Riscv.execute, hf, h1]
  rfl

/-- **A whole run.** A chain of `Reaches` that ends on the HALT `ecall` with `a0 = 0`: the run succeeds
with `c + 1` cycles and `traceBlocks qs` compressions, and its trace is `qs`, for every fuel `≥ k + 1`. -/
theorem halt {s t : MachineState} {k c : ℕ} {qs : List Query} (h : Reaches H image s t k c qs)
    (hf : fetch image t = some (.base .ECALL)) (h1 : t.getReg .x5 = 1) (h0 : t.getReg .x10 = 0)
    (fuel : ℕ) :
    evalWithAnswerFn H (Riscv.execute image (fuel + 1 + k) s) =
        { exit := .success, state := t, cycles := c + 1, compressions := traceBlocks qs } ∧
      queryTrace H (Riscv.execute image (fuel + 1 + k) s) = qs := by
  refine ⟨?_, ?_⟩
  · rw [h.run, halt_eval hf h1]
    simp [h0, Execution.charge]
  · rw [h.trace, halt_trace hf h1, List.append_nil]

end Reaches

end ShrincsGolfCandidate.BigRung.Rv

#print axioms ShrincsGolfCandidate.BigRung.Rv.Reaches.trans
#print axioms ShrincsGolfCandidate.BigRung.Rv.Reaches.hash
#print axioms ShrincsGolfCandidate.BigRung.Rv.Reaches.halt
