import ShrincsGolfCandidate.ShrincsSecurityExecutionCalls
import ShrincsGolfCandidate.ShrincsKeygenBounds

/-! The compiled keygen executes at least the 287743 calls in the reference keygen’s raw query budget. -/
namespace ShrincsGolfCandidate.ShrincsSecurityKeygenCosts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv OracleComp
open ShrincsSecurityFixedCosts (calls calls_bind)
open ShrincsSecurityExecutionCalls (calls_map)
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem calls_bound {α : Type} (h : Hash) (p : OracleComp HashSpec α) (bound : Nat) (hb : IsTotalQueryBound p bound) :
    calls h p ≤ bound := by
  induction p using OracleComp.inductionOn generalizing bound with
  | pure x => exact Nat.zero_le _
  | query_bind q k ih =>
    obtain ⟨hp,ht⟩ := isTotalQueryBound_query_bind_iff.mp hb
    have h' := ih (h q) _ (ht (h q))
    change 1+calls h (k (h q)) ≤ bound
    omega

theorem machine_calls (h : Hash) (sub : Submission) (p : Program) (input : Input sub.sizes p) :
    calls h (ShrincsSecurityGame.machinePrograms sub p input) = calls h (execute (sub.image p) CYCLE_LIMIT (initialState sub p input)) := by
  rw [ShrincsSecurityGame.machinePrograms,calls_map,Submission.run,calls_bind]
  simp [calls]

attribute [local irreducible] execute ShrincsKeygenTerminal.tree

private theorem entry (s : MachineState) (hp : s.pc = 4096) (hsp : s.getReg .x2 = 16777216) :
    ShrincsKeygenEntry.entry.toState s 4096 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

private theorem tree_prefix (h : Hash) (s : MachineState) (hp : s.pc = 4096) (hsp : s.getReg .x2 = 16777216) :
    evalWithAnswerFn h (execute ShrincsMachine.keygenImage 236613091 s) =
      ((⟨.unfinished,ShrincsKeygenTerminal.tree h s,0,0⟩ : Execution).charge 324030640 292351).charge 8 0 := by
  have hs := (ShrincsKeygenEntry.setup_steps s).execute 236613083
  rw [entry s hp hsp] at hs
  have hroot := ShrincsKeygenTerminal.execute_root h s 0
  rw [Nat.zero_add,execute,evalWithAnswerFn_pure] at hroot
  rw [show 236613091=236613083+8 by decide,hs,evalWithAnswerFn_map]
  exact congrArg (fun t : Execution => t.charge 8 0) hroot

private theorem flatten (t : MachineState) :
    ((⟨.unfinished,t,0,0⟩ : Execution).charge 324030640 292351).charge 8 0 = ⟨.unfinished,t,324030648,292351⟩ := by
  simp only [Execution.charge, Nat.add_zero, Nat.zero_add]

private theorem prefix_count (h : Hash) (i : Image) (f : Nat) (s t : MachineState) (cy bl : Nat)
    (hr : evalWithAnswerFn h (execute i f s) = ⟨.unfinished,t,cy,bl⟩) :
    f+300*bl ≤ cy+calls h (execute i f s) := by
  have hu := ShrincsSecurityExecutionCalls.unfinished h i f s
  dsimp only at hu
  rw [hr] at hu
  exact hu rfl

private theorem prefix_floor (n : Nat) (h : 236613091+300*292351 ≤ 324030648+n) : 287743 ≤ n := by omega

private theorem fuel_mono (h : Hash) (i : Image) (s : MachineState) :
    calls h (execute i 236613091 s) ≤ calls h (execute i CYCLE_LIMIT s) := by
  have he := ShrincsSecurityExecutionCalls.mono h i 236613091 (CYCLE_LIMIT-236613091) s
  rw [Nat.sub_add_cancel (by decide : 236613091 ≤ CYCLE_LIMIT)] at he
  exact he

private theorem keygen_prefix_floor (h : Hash) (s : MachineState) (hp : s.pc = 4096) (hsp : s.getReg .x2 = 16777216) :
    287743 ≤ calls h (execute ShrincsMachine.keygenImage CYCLE_LIMIT s) := by
  have hpref := tree_prefix h s hp hsp
  have hnorm := hpref.trans (flatten (ShrincsKeygenTerminal.tree h s))
  have hc : 236613091+300*292351 ≤ 324030648+calls h (execute ShrincsMachine.keygenImage 236613091 s) :=
    prefix_count h ShrincsMachine.keygenImage 236613091 s (ShrincsKeygenTerminal.tree h s) 324030648 292351 hnorm
  have hlo : 287743 ≤ calls h (execute ShrincsMachine.keygenImage 236613091 s) := prefix_floor _ hc
  exact Nat.le_trans (m := calls h (execute ShrincsMachine.keygenImage 236613091 s)) hlo (fuel_mono h ShrincsMachine.keygenImage s)

private theorem loaded_pc (sk : SecretKey) : (initialState ShrincsMachine.submission .keygen sk).pc = 4096 := by
  simp [initialState,inputBuffers,MachineState.pc_writeBytesAsWords,initialMachine]

private theorem loaded_sp (sk : SecretKey) : (initialState ShrincsMachine.submission .keygen sk).getReg .x2 = 16777216 := rfl

theorem lower (h : Hash) (sk : SecretKey) : 287743 ≤ calls h (ShrincsSecurityGame.machinePrograms ShrincsMachine.submission .keygen sk) := by
  have hi : ShrincsMachine.submission.image .keygen = ShrincsMachine.keygenImage := rfl
  rw [machine_calls,hi]
  exact keygen_prefix_floor h _ (loaded_pc sk) (loaded_sp sk)

private theorem some_cost {α : Type} (h : Hash) (p : OracleComp HashSpec α) : calls h (p >>= fun v => pure (some v)) = calls h p := by
  rw [calls_bind]
  rfl

theorem cost (h : Hash) (sk : SecretKey) : calls h (ShrincsSecurityGame.candidate .keygen sk) ≤
    calls h (ShrincsSecurityGame.machinePrograms ShrincsMachine.submission .keygen sk) := by
  have bound := calls_bound h _ _ (ShrincsRawOracle.keygen_calls ShrincsMachine.publicSeed sk)
  change calls h (ShrincsRawOracle.keygen ShrincsMachine.publicSeed sk >>= fun pk => pure (some pk)) ≤ _
  rw [some_cost]
  exact bound.trans (lower h sk)

end ShrincsGolfCandidate.ShrincsSecurityKeygenCosts
#print axioms ShrincsGolfCandidate.ShrincsSecurityKeygenCosts.cost
