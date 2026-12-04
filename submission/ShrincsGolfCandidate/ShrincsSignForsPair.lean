import ShrincsGolfCandidate.ShrincsSignForsLeaf

/-! Parent-node hashing and return after the two recursive signing FORS calls. -/
namespace ShrincsGolfCandidate.ShrincsSignForsPair
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsLeaf (stack returnEntry returnFrame epilogue)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def entry (depth : Fin 16) : SymState :=
  { SymState.init with regs := RegFile.init.set .x2 (.c (BitVec.ofNat 64 (stack depth))) }

shrincs_block frame0 := pathRun {} ShrincsMachine.signImage 0 2000 5964 (entry 0)
shrincs_block frame1 := pathRun {} ShrincsMachine.signImage 0 2000 5964 (entry 1)
shrincs_block frame2 := pathRun {} ShrincsMachine.signImage 0 2000 5964 (entry 2)
shrincs_block frame3 := pathRun {} ShrincsMachine.signImage 0 2000 5964 (entry 3)
shrincs_block frame4 := pathRun {} ShrincsMachine.signImage 0 2000 5964 (entry 4)
shrincs_block frame5 := pathRun {} ShrincsMachine.signImage 0 2000 5964 (entry 5)
shrincs_block frame6 := pathRun {} ShrincsMachine.signImage 0 2000 5964 (entry 6)
shrincs_block frame7 := pathRun {} ShrincsMachine.signImage 0 2000 5964 (entry 7)
shrincs_block frame8 := pathRun {} ShrincsMachine.signImage 0 2000 5964 (entry 8)
shrincs_block frame9 := pathRun {} ShrincsMachine.signImage 0 2000 5964 (entry 9)
shrincs_block frame10 := pathRun {} ShrincsMachine.signImage 0 2000 5964 (entry 10)
shrincs_block frame11 := pathRun {} ShrincsMachine.signImage 0 2000 5964 (entry 11)
shrincs_block frame12 := pathRun {} ShrincsMachine.signImage 0 2000 5964 (entry 12)
shrincs_block frame13 := pathRun {} ShrincsMachine.signImage 0 2000 6124 (entry 13)
shrincs_block frame14 := pathRun {} ShrincsMachine.signImage 0 2000 6124 (entry 14)
shrincs_block frame15 := pathRun {} ShrincsMachine.signImage 0 2000 6124 (entry 15)

def frame (depth : Fin 16) : Result :=
  match depth.val with
  | 0 => frame0.res
  | 1 => frame1.res
  | 2 => frame2.res
  | 3 => frame3.res
  | 4 => frame4.res
  | 5 => frame5.res
  | 6 => frame6.res
  | 7 => frame7.res
  | 8 => frame8.res
  | 9 => frame9.res
  | 10 => frame10.res
  | 11 => frame11.res
  | 12 => frame12.res
  | 13 => frame13.res
  | 14 => frame14.res
  | _ => frame15.res

theorem frame_computed (depth : Fin 16) :
    pathRun {} ShrincsMachine.signImage 0 2000 5964 (entry depth) = some (frame depth) := by
  fin_cases depth
  · exact frame0
  · exact frame1
  · exact frame2
  · exact frame3
  · exact frame4
  · exact frame5
  · exact frame6
  · exact frame7
  · exact frame8
  · exact frame9
  · exact frame10
  · exact frame11
  · exact frame12
  · exact frame13
  · exact frame14
  · exact frame15

theorem frame_steps (depth : Fin 16) (s : MachineState) :
    Steps ShrincsMachine.signImage ((entry depth).toState s 5964)
      758 758 ((frame depth).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _
    (frame_computed depth) ((Oblig.all_iff s (frame depth).st.obl).mp
      (by fin_cases depth <;> exact True.intro))).1
  have counts : (frame depth).steps = 758 ∧ (frame depth).cycles = 758 := by
    fin_cases depth <;> exact ⟨rfl,rfl⟩
  exact h.of_eq counts.1 counts.2

theorem frame_fetch (depth : Fin 16) (s : MachineState) :
    fetch ShrincsMachine.signImage ((frame depth).toState s) = some (.base .ECALL) := by
  apply (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _
    (frame_computed depth) ((Oblig.all_iff s (frame depth).st.obl).mp
      (by fin_cases depth <;> exact True.intro))).2.2
  fin_cases depth <;> rfl

theorem execute_hash (depth : Fin 16) (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+759) ((entry depth).toState s 5964) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput ((frame depth).toState s))
      (fun r : Execution => r.charge 1058 1) <$>
        execute ShrincsMachine.signImage fuel (writeHash ((frame depth).toState s) answer)) := by
  have h0 : ((frame depth).toState s).getReg .x5 = 0 := by fin_cases depth <;> rfl
  have h10 : ((frame depth).toState s).getReg .x10 =
      BitVec.ofNat 64 (stack depth-648) := by fin_cases depth <;> rfl
  have h11 : ((frame depth).toState s).getReg .x11 = 64 := by fin_cases depth <;> rfl
  have h12 : ((frame depth).toState s).getReg .x12 =
      BitVec.ofNat 64 (stack depth-680) := by fin_cases depth <;> rfl
  have hv : hashArgumentsValid ((frame depth).toState s) = true := by
    simp only [hashArgumentsValid, h10, h11, h12]
    fin_cases depth <;> decide
  have hb : (hashInput ((frame depth).toState s)).blocks = 1 := by
    simp only [hashInput, Query.blocks, h11]
    decide
  rw [show fuel+759 = (fuel+1)+758 by omega, (frame_steps depth s).execute,
    ShrincsRv.execute_hash _ (frame_fetch depth s) h0 hv]
  simp only [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

def answer (hash : Hash) (depth : Fin 16) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec) (hashInput ((frame depth).toState s)))
def afterHash (hash : Hash) (depth : Fin 16) (s : MachineState) : MachineState :=
  writeHash ((frame depth).toState s) (answer hash depth s)
def returned (hash : Hash) (depth : Fin 16) (s : MachineState) : MachineState :=
  (returnFrame depth).toState (afterHash hash depth s)
def result (hash : Hash) (depth : Fin 16) (s : MachineState) : MachineState :=
  epilogue.res.toState (returned hash depth s)

private theorem return_entry_eq (depth : Fin 16) (s : MachineState) (hp : s.pc = 6464)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) (hr : s.getReg .x1 = 6136) :
    (returnEntry depth).toState s 6464 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact hr.symm | rfl
  · exact hp.symm

theorem afterHash_entry (hash : Hash) (depth : Fin 16) (s : MachineState) :
    (returnEntry depth).toState (afterHash hash depth s) 6464 = afterHash hash depth s := by
  apply return_entry_eq <;> fin_cases depth <;> rfl

theorem returned_pc (hash : Hash) (depth : Fin 16) (s : MachineState) :
    (returned hash depth s).pc = 6136 := by fin_cases depth <;> rfl

theorem returned_stack (hash : Hash) (depth : Fin 16) (s : MachineState) :
    (returned hash depth s).getReg .x2 = BitVec.ofNat 64 (stack depth) := by
  fin_cases depth <;> rfl

theorem execute_finish (hash : Hash) (depth : Fin 16) (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+221) (afterHash hash depth s) =
      (fun r : Execution => r.charge 221 0) <$>
        execute ShrincsMachine.signImage fuel (result hash depth s) := by
  have hr := ShrincsSignForsLeaf.returnFrame_steps depth (afterHash hash depth s)
  rw [afterHash_entry] at hr
  have he := ShrincsSignForsLeaf.epilogue_steps depth (returned hash depth s)
    (returned_pc hash depth s) (returned_stack hash depth s)
  exact (hr.trans he).execute fuel

private theorem entry_eq (depth : Fin 16) (s : MachineState) (hp : s.pc = 5964)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) :
    (entry depth).toState s 5964 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem execute_pair (hash : Hash) (depth : Fin 16) (s : MachineState) (hp : s.pc = 5964)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+980) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash depth s))).charge
        1279 1 := by
  have hh := execute_hash depth s (fuel+221)
  rw [entry_eq depth s hp hsp] at hh
  rw [show fuel+980 = (fuel+221)+759 by omega, hh,
    evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+221)
    (afterHash hash depth s))).charge 1058 1 = _
  rw [execute_finish, evalWithAnswerFn_map, charge_charge]

end ShrincsGolfCandidate.ShrincsSignForsPair
#print axioms ShrincsGolfCandidate.ShrincsSignForsPair.execute_pair
