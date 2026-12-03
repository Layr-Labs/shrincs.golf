import ShrincsGolfCandidate.ShrincsSignEntry

/-! The two hash calls for a signing FORS leaf, at every reachable stack depth. -/
namespace ShrincsGolfCandidate.ShrincsSignForsLeaf
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def stack (depth : Fin 16) : Nat := 16775920-208*depth.val

def entry (depth : Fin 16) : SymState :=
  { SymState.init with regs :=
      (RegFile.init.set .x2 (.c (BitVec.ofNat 64 (stack depth+208)))).set .x12 (.c 0) }

def secondEntry (depth : Fin 16) : SymState :=
  { SymState.init with regs :=
      (RegFile.init.set .x2 (.c (BitVec.ofNat 64 (stack depth)))).set .x1 (.c 5956) }

def returnEntry (depth : Fin 16) : SymState :=
  { SymState.init with regs :=
      (RegFile.init.set .x2 (.c (BitVec.ofNat 64 (stack depth)))).set .x1 (.c 6012) }

shrincs_block secretFrame0 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 0)
shrincs_block secretFrame1 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 1)
shrincs_block secretFrame2 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 2)
shrincs_block secretFrame3 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 3)
shrincs_block secretFrame4 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 4)
shrincs_block secretFrame5 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 5)
shrincs_block secretFrame6 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 6)
shrincs_block secretFrame7 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 7)
shrincs_block secretFrame8 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 8)
shrincs_block secretFrame9 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 9)
shrincs_block secretFrame10 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 10)
shrincs_block secretFrame11 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 11)
shrincs_block secretFrame12 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 12)
shrincs_block secretFrame13 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 13)
shrincs_block secretFrame14 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 14)
shrincs_block secretFrame15 := pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry 15)

def secretFrame (depth : Fin 16) : Result :=
  match depth.val with
  | 0 => secretFrame0.res
  | 1 => secretFrame1.res
  | 2 => secretFrame2.res
  | 3 => secretFrame3.res
  | 4 => secretFrame4.res
  | 5 => secretFrame5.res
  | 6 => secretFrame6.res
  | 7 => secretFrame7.res
  | 8 => secretFrame8.res
  | 9 => secretFrame9.res
  | 10 => secretFrame10.res
  | 11 => secretFrame11.res
  | 12 => secretFrame12.res
  | 13 => secretFrame13.res
  | 14 => secretFrame14.res
  | _ => secretFrame15.res

theorem secretFrame_computed (depth : Fin 16) :
    pathRun {} ShrincsMachine.signImage 0 2000 5732 (entry depth) = some (secretFrame depth) := by
  fin_cases depth
  · exact secretFrame0
  · exact secretFrame1
  · exact secretFrame2
  · exact secretFrame3
  · exact secretFrame4
  · exact secretFrame5
  · exact secretFrame6
  · exact secretFrame7
  · exact secretFrame8
  · exact secretFrame9
  · exact secretFrame10
  · exact secretFrame11
  · exact secretFrame12
  · exact secretFrame13
  · exact secretFrame14
  · exact secretFrame15

theorem secretFrame_steps (depth : Fin 16) (s : MachineState) :
    Steps ShrincsMachine.signImage ((entry depth).toState s 5732)
      431 431 ((secretFrame depth).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _
    (secretFrame_computed depth) ((Oblig.all_iff s (secretFrame depth).st.obl).mp
      (by fin_cases depth <;> exact True.intro))).1
  have counts : (secretFrame depth).steps = 431 ∧ (secretFrame depth).cycles = 431 := by
    fin_cases depth <;> exact ⟨rfl, rfl⟩
  exact h.of_eq counts.1 counts.2

theorem secretFrame_fetch (depth : Fin 16) (s : MachineState) :
    fetch ShrincsMachine.signImage ((secretFrame depth).toState s) = some (.base .ECALL) := by
  apply (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _
    (secretFrame_computed depth) ((Oblig.all_iff s (secretFrame depth).st.obl).mp
      (by fin_cases depth <;> exact True.intro))).2.2
  fin_cases depth <;> rfl

theorem execute_first_hash (depth : Fin 16) (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+432) ((entry depth).toState s 5732) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput ((secretFrame depth).toState s))
      (fun r : Execution => r.charge 731 1) <$>
        execute ShrincsMachine.signImage fuel (writeHash ((secretFrame depth).toState s) answer)) := by
  have h0 : ((secretFrame depth).toState s).getReg .x5 = 0 := by fin_cases depth <;> rfl
  have h10 : ((secretFrame depth).toState s).getReg .x10 =
      BitVec.ofNat 64 (stack depth-648) := by fin_cases depth <;> rfl
  have h11 : ((secretFrame depth).toState s).getReg .x11 = 64 := by fin_cases depth <;> rfl
  have h12 : ((secretFrame depth).toState s).getReg .x12 =
      BitVec.ofNat 64 (stack depth-680) := by fin_cases depth <;> rfl
  have hv : hashArgumentsValid ((secretFrame depth).toState s) = true := by
    simp only [hashArgumentsValid, h10, h11, h12]
    fin_cases depth <;> decide
  have hb : (hashInput ((secretFrame depth).toState s)).blocks = 1 := by
    simp only [hashInput, Query.blocks, h11]
    decide
  rw [show fuel+432 = (fuel+1)+431 by omega, (secretFrame_steps depth s).execute,
    execute_hash _ (secretFrame_fetch depth s) h0 hv]
  simp only [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

shrincs_block leafFrame0 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 0)
shrincs_block leafFrame1 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 1)
shrincs_block leafFrame2 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 2)
shrincs_block leafFrame3 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 3)
shrincs_block leafFrame4 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 4)
shrincs_block leafFrame5 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 5)
shrincs_block leafFrame6 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 6)
shrincs_block leafFrame7 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 7)
shrincs_block leafFrame8 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 8)
shrincs_block leafFrame9 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 9)
shrincs_block leafFrame10 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 10)
shrincs_block leafFrame11 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 11)
shrincs_block leafFrame12 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 12)
shrincs_block leafFrame13 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 13)
shrincs_block leafFrame14 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 14)
shrincs_block leafFrame15 := pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry 15)

def leafFrame (depth : Fin 16) : Result :=
  match depth.val with
  | 0 => leafFrame0.res
  | 1 => leafFrame1.res
  | 2 => leafFrame2.res
  | 3 => leafFrame3.res
  | 4 => leafFrame4.res
  | 5 => leafFrame5.res
  | 6 => leafFrame6.res
  | 7 => leafFrame7.res
  | 8 => leafFrame8.res
  | 9 => leafFrame9.res
  | 10 => leafFrame10.res
  | 11 => leafFrame11.res
  | 12 => leafFrame12.res
  | 13 => leafFrame13.res
  | 14 => leafFrame14.res
  | _ => leafFrame15.res

theorem leafFrame_computed (depth : Fin 16) :
    pathRun {} ShrincsMachine.signImage 0 2000 6328 (secondEntry depth) = some (leafFrame depth) := by
  fin_cases depth
  · exact leafFrame0
  · exact leafFrame1
  · exact leafFrame2
  · exact leafFrame3
  · exact leafFrame4
  · exact leafFrame5
  · exact leafFrame6
  · exact leafFrame7
  · exact leafFrame8
  · exact leafFrame9
  · exact leafFrame10
  · exact leafFrame11
  · exact leafFrame12
  · exact leafFrame13
  · exact leafFrame14
  · exact leafFrame15

theorem leafFrame_steps (depth : Fin 16) (s : MachineState) :
    Steps ShrincsMachine.signImage ((secondEntry depth).toState s 6328)
      805 805 ((leafFrame depth).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _
    (leafFrame_computed depth) ((Oblig.all_iff s (leafFrame depth).st.obl).mp
      (by fin_cases depth <;> exact True.intro))).1
  have counts : (leafFrame depth).steps = 805 ∧ (leafFrame depth).cycles = 805 := by
    fin_cases depth <;> exact ⟨rfl, rfl⟩
  exact h.of_eq counts.1 counts.2

theorem leafFrame_fetch (depth : Fin 16) (s : MachineState) :
    fetch ShrincsMachine.signImage ((leafFrame depth).toState s) = some (.base .ECALL) := by
  apply (pathRun_sound {} ShrincsMachine.signImage 0 s _ _ _ _
    (leafFrame_computed depth) ((Oblig.all_iff s (leafFrame depth).st.obl).mp
      (by fin_cases depth <;> exact True.intro))).2.2
  fin_cases depth <;> rfl

theorem execute_second_hash (depth : Fin 16) (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+806) ((secondEntry depth).toState s 6328) = (do
      let answer ← OracleSpec.query (spec := HashSpec) (hashInput ((leafFrame depth).toState s))
      (fun r : Execution => r.charge 1105 1) <$>
        execute ShrincsMachine.signImage fuel (writeHash ((leafFrame depth).toState s) answer)) := by
  have h0 : ((leafFrame depth).toState s).getReg .x5 = 0 := by fin_cases depth <;> rfl
  have h10 : ((leafFrame depth).toState s).getReg .x10 =
      BitVec.ofNat 64 (stack depth-648) := by fin_cases depth <;> rfl
  have h11 : ((leafFrame depth).toState s).getReg .x11 = 64 := by fin_cases depth <;> rfl
  have h12 : ((leafFrame depth).toState s).getReg .x12 =
      BitVec.ofNat 64 (stack depth-680) := by fin_cases depth <;> rfl
  have hv : hashArgumentsValid ((leafFrame depth).toState s) = true := by
    simp only [hashArgumentsValid, h10, h11, h12]
    fin_cases depth <;> decide
  have hb : (hashInput ((leafFrame depth).toState s)).blocks = 1 := by
    simp only [hashInput, Query.blocks, h11]
    decide
  rw [show fuel+806 = (fuel+1)+805 by omega, (leafFrame_steps depth s).execute,
    execute_hash _ (leafFrame_fetch depth s) h0 hv]
  simp only [hb, map_bind, Functor.map_map, charge_charge, ORACLE_QUERY_RISCV_CYCLES]

shrincs_block returnFrame0 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 0)
shrincs_block returnFrame1 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 1)
shrincs_block returnFrame2 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 2)
shrincs_block returnFrame3 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 3)
shrincs_block returnFrame4 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 4)
shrincs_block returnFrame5 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 5)
shrincs_block returnFrame6 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 6)
shrincs_block returnFrame7 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 7)
shrincs_block returnFrame8 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 8)
shrincs_block returnFrame9 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 9)
shrincs_block returnFrame10 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 10)
shrincs_block returnFrame11 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 11)
shrincs_block returnFrame12 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 12)
shrincs_block returnFrame13 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 13)
shrincs_block returnFrame14 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 14)
shrincs_block returnFrame15 := pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry 15)

def returnFrame (depth : Fin 16) : Result :=
  match depth.val with
  | 0 => returnFrame0.res
  | 1 => returnFrame1.res
  | 2 => returnFrame2.res
  | 3 => returnFrame3.res
  | 4 => returnFrame4.res
  | 5 => returnFrame5.res
  | 6 => returnFrame6.res
  | 7 => returnFrame7.res
  | 8 => returnFrame8.res
  | 9 => returnFrame9.res
  | 10 => returnFrame10.res
  | 11 => returnFrame11.res
  | 12 => returnFrame12.res
  | 13 => returnFrame13.res
  | 14 => returnFrame14.res
  | _ => returnFrame15.res

theorem returnFrame_computed (depth : Fin 16) :
    pathRun {} ShrincsMachine.signImage 6012 600 6328 (returnEntry depth) = some (returnFrame depth) := by
  fin_cases depth
  · exact returnFrame0
  · exact returnFrame1
  · exact returnFrame2
  · exact returnFrame3
  · exact returnFrame4
  · exact returnFrame5
  · exact returnFrame6
  · exact returnFrame7
  · exact returnFrame8
  · exact returnFrame9
  · exact returnFrame10
  · exact returnFrame11
  · exact returnFrame12
  · exact returnFrame13
  · exact returnFrame14
  · exact returnFrame15

theorem returnFrame_steps (depth : Fin 16) (s : MachineState) :
    Steps ShrincsMachine.signImage ((returnEntry depth).toState s 6328)
      386 386 ((returnFrame depth).toState s) := by
  have h := (pathRun_sound {} ShrincsMachine.signImage 6012 s _ _ _ _
    (returnFrame_computed depth) ((Oblig.all_iff s (returnFrame depth).st.obl).mp
      (by fin_cases depth <;> exact True.intro))).1
  have counts : (returnFrame depth).steps = 386 ∧ (returnFrame depth).cycles = 386 := by
    fin_cases depth <;> exact ⟨rfl, rfl⟩
  exact h.of_eq counts.1 counts.2


def epilogueCode : List (BitVec 32) := ShrincsMachine.signImage.code.drop 479 |>.take 11
shrincs_block epilogue := symRun {} epilogueCode 6012 11
private theorem epilogue_at : CodeAt ShrincsMachine.signImage 6012 epilogueCode := by
  unfold CodeAt epilogueCode
  decide

theorem epilogue_steps (depth : Fin 16) (s : MachineState) (hp : s.pc = 6012)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) :
    Steps ShrincsMachine.signImage s 11 11 (epilogue.res.toState s) := by
  apply symRun_sound epilogue epilogue_at s hp
  fin_cases depth <;> simp [Result.obligs, Oblig.all_iff, epilogue.res, Oblig.holds,
    Addr.eval, E.eval, hsp, stack, accessValid, rangeValid, MEMORY_BYTES]

def firstAnswer (hash : Hash) (depth : Fin 16) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec) (hashInput ((secretFrame depth).toState s)))
def afterFirst (hash : Hash) (depth : Fin 16) (s : MachineState) : MachineState :=
  writeHash ((secretFrame depth).toState s) (firstAnswer hash depth s)
def secondAnswer (hash : Hash) (depth : Fin 16) (s : MachineState) : BitVec 256 :=
  evalWithAnswerFn hash (OracleSpec.query (spec := HashSpec)
    (hashInput ((leafFrame depth).toState (afterFirst hash depth s))))
def afterSecond (hash : Hash) (depth : Fin 16) (s : MachineState) : MachineState :=
  writeHash ((leafFrame depth).toState (afterFirst hash depth s)) (secondAnswer hash depth s)
def finishHelper (hash : Hash) (depth : Fin 16) (s : MachineState) : MachineState :=
  (returnFrame depth).toState (afterSecond hash depth s)
def result (hash : Hash) (depth : Fin 16) (s : MachineState) : MachineState :=
  epilogue.res.toState (finishHelper hash depth s)

private theorem leafFrame_entry_eq (depth : Fin 16) (s : MachineState) (hp : s.pc = 6328)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) (hr : s.getReg .x1 = 5956) :
    (secondEntry depth).toState s 6328 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact hr.symm | rfl
  · exact hp.symm

private theorem return_entry_eq (depth : Fin 16) (s : MachineState) (hp : s.pc = 6328)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (stack depth)) (hr : s.getReg .x1 = 6012) :
    (returnEntry depth).toState s 6328 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact hr.symm | rfl
  · exact hp.symm

theorem afterFirst_entry (hash : Hash) (depth : Fin 16) (s : MachineState) :
    (secondEntry depth).toState (afterFirst hash depth s) 6328 = afterFirst hash depth s := by
  apply leafFrame_entry_eq <;> fin_cases depth <;> rfl

theorem afterSecond_entry (hash : Hash) (depth : Fin 16) (s : MachineState) :
    (returnEntry depth).toState (afterSecond hash depth s) 6328 = afterSecond hash depth s := by
  apply return_entry_eq <;> fin_cases depth <;> rfl

theorem execute_finish (hash : Hash) (depth : Fin 16) (s : MachineState) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+397) (afterSecond hash depth s) =
      (fun r : Execution => r.charge 397 0) <$>
        execute ShrincsMachine.signImage fuel (result hash depth s) := by
  have hr := returnFrame_steps depth (afterSecond hash depth s)
  rw [afterSecond_entry] at hr
  have hp : (finishHelper hash depth s).pc = 6012 := by fin_cases depth <;> rfl
  have hsp : (finishHelper hash depth s).getReg .x2 = BitVec.ofNat 64 (stack depth) := by
    fin_cases depth <;> rfl
  have he := epilogue_steps depth (finishHelper hash depth s) hp hsp
  exact (hr.trans he).execute fuel

theorem execute_leaf (hash : Hash) (depth : Fin 16) (s : MachineState) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+1635)
      ((entry depth).toState s 5732)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (result hash depth s))).charge
        2233 2 := by
  rw [show fuel+1635 = ((fuel+397)+806)+432 by omega, execute_first_hash,
    evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change (evalWithAnswerFn hash (execute ShrincsMachine.signImage ((fuel+397)+806)
    (afterFirst hash depth s))).charge 731 1 = _
  have h2 := execute_second_hash depth (afterFirst hash depth s) (fuel+397)
  rw [afterFirst_entry] at h2
  rw [h2, evalWithAnswerFn_bind, evalWithAnswerFn_map]
  change ((evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+397)
    (afterSecond hash depth s))).charge 1105 1).charge 731 1 = _
  rw [execute_finish, evalWithAnswerFn_map, charge_charge, charge_charge]


def savedReg (i : Fin 9) : Reg :=
  match i.val with
  | 0 => .x23
  | 1 => .x22
  | 2 => .x21
  | 3 => .x20
  | 4 => .x19
  | 5 => .x18
  | 6 => .x9
  | 7 => .x8
  | _ => .x1

theorem restored_register (hash : Hash) (depth : Fin 16) (s : MachineState) (i : Fin 9) :
    (result hash depth s).getReg (savedReg i) = s.getReg (savedReg i) := by
  fin_cases depth <;> fin_cases i <;> rfl

theorem return_pc (hash : Hash) (depth : Fin 16) (s : MachineState) :
    (result hash depth s).pc = s.getReg .x1 &&& 18446744073709551614#64 := by
  fin_cases depth <;> rfl

theorem return_stack (hash : Hash) (depth : Fin 16) (s : MachineState) :
    (result hash depth s).getReg .x2 = BitVec.ofNat 64 (stack depth+208) := by
  fin_cases depth <;> rfl

end ShrincsGolfCandidate.ShrincsSignForsLeaf
#print axioms ShrincsGolfCandidate.ShrincsSignForsLeaf.execute_leaf
#print axioms ShrincsGolfCandidate.ShrincsSignForsLeaf.restored_register
