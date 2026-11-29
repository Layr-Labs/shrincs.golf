import ShrincsGolfCandidate.ShrincsSecurityExecutionCalls

/-! Fixed-hash executions compose through a state reached with no fuel remaining, preserving the exact raw-query count. -/
namespace ShrincsGolfCandidate.ShrincsSecurityExecutionPrefix
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleSpec OracleComp
open ShrincsSecurityFixedCosts (calls)
open ShrincsSecurityExecutionCalls (calls_map)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

abbrev value (h : Hash) (im : Image) (f : Nat) (s : MachineState) := evalWithAnswerFn h (execute im f s)

/-- Run the continuation after a prefix has exhausted its fuel. -/
theorem append (h : Hash) (im : Image) (n m : Nat) (s t : MachineState) (c b : Nat)
    (hp : value h im n s = ⟨.unfinished,t,c,b⟩) :
    value h im (m+n) s = (value h im m t).charge c b ∧
    calls h (execute im (m+n) s) = calls h (execute im n s) + calls h (execute im m t) := by
  induction n generalizing s t c b with
  | zero =>
    simp only [value,execute,evalWithAnswerFn_pure,ShrincsGolf.Riscv.Execution.mk.injEq] at hp
    obtain ⟨_,rfl,rfl,rfl⟩ := hp
    rw [Nat.add_zero, charge_zero]
    change _ ∧ _ = 0 + _
    simp
  | succ n ih =>
    rw [←Nat.add_assoc]
    cases hf : fetch im s with
    | none => simp [value,execute,hf] at hp
    | some i =>
      by_cases he : i = .base .ECALL
      · subst i
        by_cases hd : s.getReg .x5 = 0#64 ∧ hashArgumentsValid s = true
        · let q := hashInput s
          let u := writeHash s (h q)
          have hval (a : Nat) : value h im (a+1) s = (value h im a u).charge (300*q.blocks) q.blocks := by
            simp only [value, execute_hash a hf hd.1 hd.2, evalWithAnswerFn_bind, evalWithAnswerFn_map]; rfl
          have hcost (a : Nat) : calls h (execute im (a+1) s) = 1+calls h (execute im a u) := by
            rw [execute_hash a hf hd.1 hd.2]
            change 1+calls h (_ <$> execute im a u) = _
            rw [calls_map]
          cases hv : value h im n u with
          | mk x z d e =>
            rw [hval,hv] at hp
            simp only [Execution.charge, ShrincsGolf.Riscv.Execution.mk.injEq] at hp
            obtain ⟨rfl,rfl,rfl,rfl⟩ := hp
            have hh := ih u z d e hv
            rw [hval,hcost,hcost,hh.1,hh.2,charge_charge, Nat.add_assoc]
            exact ⟨rfl,rfl⟩
        · by_cases hb : s.getReg .x5 = 1#64 <;> by_cases hc : s.getReg .x10 = 0#64 <;> simp [value,execute,hf,hd,hb,hc] at hp
      · cases hs : ordinaryStep s i with
        | none =>
          have hbad : execute im (n+1) s = pure ⟨.failure,s,1,0⟩ := by
            cases i with
            | base j => cases j <;> first | exact absurd rfl he | simp [execute,hf,hs]
            | word op rd a b => simp [execute,hf,hs]
            | sraiw rd a b => simp [execute,hf,hs]
          simp [value,hbad] at hp
        | some u =>
          have hval (a : Nat) : value h im (a+1) s = (value h im a u).charge (instructionCycles i) 0 := by
            simp only [value,execute_ordinary a hf hs,evalWithAnswerFn_map]
          have hcost (a : Nat) : calls h (execute im (a+1) s) = calls h (execute im a u) := by
            rw [execute_ordinary a hf hs,calls_map]
          cases hv : value h im n u with
          | mk x z d e =>
            rw [hval,hv] at hp
            simp only [Execution.charge,ShrincsGolf.Riscv.Execution.mk.injEq,Nat.zero_add] at hp
            obtain ⟨rfl,rfl,rfl,rfl⟩ := hp
            have hh := ih u z d e hv
            rw [hval,hcost,hcost,hh.1,hh.2,charge_charge,Nat.zero_add]
            exact ⟨rfl,rfl⟩

/-- Every ordinary instruction costs at least one cycle. A charged oracle instruction consumes one fuel unit and 300 cycles per block. -/
theorem lower (h : Hash) (im : Image) (s t : MachineState) (steps cycles blocks cost more : Nat)
    (hp : value h im steps s = ⟨.unfinished,t,cycles,blocks⟩)
    (hn : cost+cycles ≤ steps+300*blocks) :
    cost + calls h (execute im more t) ≤ calls h (execute im (more+steps) s) := by
  have he := ShrincsSecurityExecutionCalls.unfinished h im steps s
  change (value h im steps s).exit = .unfinished → _ at he
  change _ → steps+300*(value h im steps s).compressions ≤ (value h im steps s).cycles+_ at he
  rw [hp] at he
  have hl := he rfl
  dsimp only at hl
  rw [(append h im steps more s t cycles blocks hp).2]
  omega

end ShrincsGolfCandidate.ShrincsSecurityExecutionPrefix
#print axioms ShrincsGolfCandidate.ShrincsSecurityExecutionPrefix.lower
