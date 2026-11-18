import ShrincsGolfCandidate.ShrincsWotsChainExecution

/-! Execute a WOTS chain from its signature-node and digit loads. -/
namespace ShrincsGolfCandidate.ShrincsWotsLoadedChain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def loaded (s : MachineState) (i : Fin 35) : MachineState :=
  (ShrincsWotsChainLoad.result i).toState s

def digit (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) : Fin 16 :=
  ⟨(s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat, by omega⟩

theorem loaded_digit (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    (loaded s i).getReg .x20 = BitVec.ofNat 64 (digit s i hd).val := by
  rw [loaded, ShrincsWotsChainLoad.loaded_digit]
  apply BitVec.eq_of_toNat_eq
  simp [digit, BitVec.toNat_setWidth]

theorem loaded_parameters (s : MachineState) (i : Fin 35) :
    (loaded s i).getReg .x2 = 16776288 ∧
    (loaded s i).getReg .x23 = s.getReg .x23 ∧
    (loaded s i).getReg .x24 = s.getReg .x24 := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl⟩

theorem execute_loaded (hash : Hash) (s : MachineState) (i : Fin 35)
    (hb : (s.getReg .x27).toNat+560 ≤ 6000) (ha : (s.getReg .x27).toNat % 8 = 0)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15)
    (h14 : s.getReg .x23 = 14) (h15 : s.getReg .x24 = 15) (fuel : Nat) :
    let d := digit s i hd
    let t := ShrincsWotsChainExecution.body hash (loaded s i) d
    evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+12114)
      ((ShrincsWotsChainLoad.entry i).toState s 5588)) =
      (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage
        (fuel+12105-t.steps) t.state)).charge (9+t.cycles) (15-d.val) := by
  dsimp only
  rw [show fuel+12114 = (fuel+12106)+8 by omega,
    (ShrincsWotsChainLoad.load_steps s i hb ha).execute]
  simp only [evalWithAnswerFn_map]
  have hp : (loaded s i).pc = 5620 := (ShrincsWotsChainLoad.parameters s i).1
  have hs := loaded_parameters s i
  have he := ShrincsWotsChainExecution.execute_chain hash (loaded s i) (digit s i hd)
    hp (loaded_digit s i hd) (hs.2.1.trans h14) hs.1 (hs.2.2.trans h15) fuel
  change (evalWithAnswerFn hash (execute ShrincsMachine.verifyImage (fuel+12106) (loaded s i))).charge 8 0 = _
  rw [he, charge_charge, Nat.zero_add]
  rw [show 8+(1+(ShrincsWotsChainExecution.body hash (loaded s i) (digit s i hd)).cycles) =
    9+(ShrincsWotsChainExecution.body hash (loaded s i) (digit s i hd)).cycles by omega]

end ShrincsGolfCandidate.ShrincsWotsLoadedChain
#print axioms ShrincsGolfCandidate.ShrincsWotsLoadedChain.execute_loaded
