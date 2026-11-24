import ShrincsGolfCandidate.ShrincsSecurityFixedCosts
import ShrincsGolfCandidate.ShrincsRv

/-! A fixed-answer unfinished execution prefix bounds below the number of oracle instructions reached by the machine. -/
namespace ShrincsGolfCandidate.ShrincsSecurityExecutionCalls
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleSpec OracleComp
open ShrincsSecurityFixedCosts (calls calls_bind)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32768

theorem calls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) : calls h (f <$> p) = calls h p := by
  rw [map_eq_pure_bind,calls_bind]
  simp [calls]

private theorem hash_bind {α : Type} (h : Hash) (q : Query) (f : BitVec 256 → OracleComp HashSpec α) :
    calls h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= f) = 1+calls h (f (h q)) := rfl

private theorem price (i : Instruction) : 1 ≤ instructionCycles i := by
  unfold instructionCycles
  split <;> decide

private theorem ordinary_fault (image : Image) (fuel : Nat) (s : MachineState) (i : Instruction)
    (hf : fetch image s = some i) (hi : i ≠ .base .ECALL) (hs : ordinaryStep s i = none) :
    execute image (fuel+1) s = pure ⟨.failure,s,1,0⟩ := by
  cases i with
  | base j => cases j <;> first | exact absurd rfl hi | simp [execute,hf,hs]
  | word op rd a b => simp [execute,hf,hs]
  | sraiw rd a b => simp [execute,hf,hs]

theorem unfinished (h : Hash) (image : Image) (f : Nat) (s : MachineState) :
    let p := execute image f s
    let r := evalWithAnswerFn h p
    r.exit = .unfinished → f+300*r.compressions ≤ r.cycles+calls h p := by
  dsimp only
  induction f generalizing s with
  | zero => simp [execute,calls]
  | succ n ih =>
    cases hf : fetch image s with
    | none => simp [execute,hf]
    | some i =>
      by_cases e : i = .base .ECALL
      · subst i
        by_cases hd : s.getReg .x5 = 0#64 ∧ hashArgumentsValid s = true
        · rw [execute_hash n hf hd.1 hd.2,hash_bind, calls_map,evalWithAnswerFn_bind,evalWithAnswerFn_map]
          let u := writeHash s (h (hashInput s))
          let r := evalWithAnswerFn h (execute image n u)
          change r.exit = .unfinished → n+1+300*((hashInput s).blocks+r.compressions) ≤ 300*(hashInput s).blocks+r.cycles+(1+calls h (execute image n u))
          intro he
          have h' : n+300*r.compressions ≤ r.cycles+calls h (execute image n u) := ih u he
          omega
        · by_cases hb : s.getReg .x5 = 1#64 <;> by_cases hc : s.getReg .x10 = 0#64 <;> simp [execute,hf,hd,hb,hc]
      · cases hs : ordinaryStep s i with
        | none => rw [ordinary_fault image n s i hf e hs]; simp
        | some next =>
          rw [execute_ordinary n hf hs,calls_map,evalWithAnswerFn_map]
          let r := evalWithAnswerFn h (execute image n next)
          change r.exit = .unfinished → n+1+300*(0+r.compressions) ≤ instructionCycles i+r.cycles+calls h (execute image n next)
          intro he
          have h' : n+300*r.compressions ≤ r.cycles+calls h (execute image n next) := ih next he
          have hi := price i
          omega

theorem mono (h : Hash) (image : Image) (f extra : Nat) (s : MachineState) :
    calls h (execute image f s) ≤ calls h (execute image (extra+f) s) := by
  induction f generalizing s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [←Nat.add_assoc]
    cases hf : fetch image s with
    | none => simp [execute,hf,calls]
    | some i =>
      by_cases e : i = .base .ECALL
      · subst i
        by_cases hd : s.getReg .x5 = 0#64 ∧ hashArgumentsValid s = true
        · rw [execute_hash n hf hd.1 hd.2, execute_hash (extra+n) hf hd.1 hd.2,hash_bind,hash_bind,calls_map,calls_map]
          exact Nat.add_le_add_left (ih _) 1
        · by_cases hb : s.getReg .x5 = 1#64 <;> by_cases hc : s.getReg .x10 = 0#64 <;> simp [execute,hf,hd,hb,hc,calls]
      · cases hs : ordinaryStep s i with
        | none => rw [ordinary_fault image n s i hf e hs,ordinary_fault image (extra+n) s i hf e hs]
        | some next => rw [execute_ordinary n hf hs, execute_ordinary (extra+n) hf hs,calls_map,calls_map]; exact ih next

end ShrincsGolfCandidate.ShrincsSecurityExecutionCalls
#print axioms ShrincsGolfCandidate.ShrincsSecurityExecutionCalls.unfinished
#print axioms ShrincsGolfCandidate.ShrincsSecurityExecutionCalls.mono
