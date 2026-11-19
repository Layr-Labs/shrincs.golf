import ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainHash

/-! Store a WOTS recovery-chain node, advance its counter, and branch. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainStep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def advanceCode : List (BitVec 32) := ShrincsMachine.signImage.code.drop 772 |>.take 4
shrincs_block advance := symRun {} advanceCode 7184 4

private theorem advance_code : CodeAt ShrincsMachine.signImage 7184 advanceCode := by
  unfold CodeAt advanceCode
  decide

theorem advance_steps (s : MachineState) (hp : s.pc = 7184)
    (hsp : s.getReg .x2 = 16776128) :
    Steps ShrincsMachine.signImage s 4 4 (advance.res.toState s) := by
  apply symRun_sound advance advance_code s hp
  simp [Result.obligs, Oblig.all_iff, advance.res, Oblig.holds, Addr.eval,
    E.eval, hsp, accessValid, rangeValid, MEMORY_BYTES]

theorem advance_counter (s : MachineState) (i : Fin 15)
    (hc : s.getReg .x25 = BitVec.ofNat 64 i.val) :
    (advance.res.toState s).getReg .x25 = BitVec.ofNat 64 (i.val+1) := by
  change ((s.getReg .x25).setWidth 32 + 1#32).signExtend 64 = _
  rw [hc]
  fin_cases i <;> rfl

def nextPc (i d : Nat) : Word := if i+1 = d then 7200 else 7136

theorem advance_pc (s : MachineState) (i : Fin 15) (d : Fin 16)
    (hc : s.getReg .x25 = BitVec.ofNat 64 i.val)
    (hl : s.getReg .x27 = BitVec.ofNat 64 d.val) :
    (advance.res.toState s).pc = nextPc i.val d.val := by
  simp only [Result.toState, SymState.toState, advance.res, E.eval, BinOp.eval, CmpOp.eval, hc, hl]
  fin_cases i <;> fin_cases d <;> rfl

def query (s : MachineState) : Query := hashInput (ShrincsSignWotsRecoveryChainHash.frame.res.toState s)
def afterHash (s : MachineState) (a : BitVec 256) : MachineState :=
  ShrincsSignWotsRecoveryChainHash.returned s a

def next (s : MachineState) (a : BitVec 256) : MachineState :=
  advance.res.toState (afterHash s a)

private theorem entry_eq (s : MachineState) (hp : s.pc = 7136)
    (hsp : s.getReg .x2 = 16776128) :
    ShrincsSignWotsRecoveryChainHash.entry.toState s 7136 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | rfl
  · exact hp.symm

theorem execute_step (s : MachineState) (hp : s.pc = 7136)
    (hsp : s.getReg .x2 = 16776128) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+807) s = (do
      let answer ← OracleSpec.query (spec := HashSpec) (query s)
      (fun r : Execution => r.charge 1106 1) <$>
        execute ShrincsMachine.signImage fuel (next s answer)) := by
  have hh := ShrincsSignWotsRecoveryChainHash.execute_chain_hash s (fuel+4)
  rw [entry_eq s hp hsp] at hh
  have ha (a : BitVec 256) :=
    (advance_steps (afterHash s a) (ShrincsSignWotsRecoveryChainHash.returned_pc s a)
      (ShrincsSignWotsRecoveryChainHash.returned_stack s a)).execute fuel
  rw [show fuel+807 = (fuel+4)+803 by omega, hh]
  simp only [afterHash] at ha
  simp only [ha, Functor.map_map, charge_charge]
  rfl

theorem hash_counter (s : MachineState) (a : BitVec 256) :
    (afterHash s a).getReg .x25 = s.getReg .x25 := rfl

theorem hash_limit (s : MachineState) (a : BitVec 256) :
    (afterHash s a).getReg .x27 = s.getReg .x27 := rfl

theorem next_counter (s : MachineState) (a : BitVec 256) (i : Fin 15)
    (hc : s.getReg .x25 = BitVec.ofNat 64 i.val) :
    (next s a).getReg .x25 = BitVec.ofNat 64 (i.val+1) :=
  advance_counter _ i ((hash_counter s a).trans hc)

theorem next_pc (s : MachineState) (a : BitVec 256) (i : Fin 15) (d : Fin 16)
    (hc : s.getReg .x25 = BitVec.ofNat 64 i.val)
    (hl : s.getReg .x27 = BitVec.ofNat 64 d.val) :
    (next s a).pc = nextPc i.val d.val :=
  advance_pc _ i d ((hash_counter s a).trans hc) ((hash_limit s a).trans hl)

theorem next_stack (s : MachineState) (a : BitVec 256) :
    (next s a).getReg .x2 = 16776128 := rfl

theorem next_limit (s : MachineState) (a : BitVec 256) :
    (next s a).getReg .x27 = s.getReg .x27 := rfl

end ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainStep
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainStep.execute_step
