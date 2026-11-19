import ShrincsGolfCandidate.ShrincsSignWotsRecoveryIteration

/-! The invariant for all 35 WOTS endpoint recoveries. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryInvariant
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsRecoveryIteration
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure Invariant (n : Nat) (s : MachineState) : Prop where
  stack : s.getReg .x2 = 16776128
  counter : s.getReg .x19 = BitVec.ofNat 64 n
  base : s.getReg .x23 = 16776424
  limit : s.getReg .x26 = 35
  chainLimit : s.getReg .x27 = 15
  pointer : (s.getReg .x21).toNat+560 ≤ 6000
  alignment : (s.getReg .x21).toNat % 8 = 0
  digits : ∀ j : Fin 35, (s.getByte (BitVec.ofNat 64 (16776344+j.val))).toNat ≤ 15

theorem store_stack (s : MachineState) (i : Fin 35) :
    ((ShrincsSignWotsRecoveryStore.result i).toState s).getReg .x2 = s.getReg .x2 := by
  fin_cases i <;> rfl

theorem store_pointer (s : MachineState) (i : Fin 35) :
    ((ShrincsSignWotsRecoveryStore.result i).toState s).getReg .x21 = s.getReg .x21 := by
  fin_cases i <;> rfl

theorem store_base (s : MachineState) (i : Fin 35) :
    ((ShrincsSignWotsRecoveryStore.result i).toState s).getReg .x23 = 16776424 := by
  fin_cases i <;> rfl

theorem store_limit (s : MachineState) (i : Fin 35) :
    ((ShrincsSignWotsRecoveryStore.result i).toState s).getReg .x26 = 35 := by
  fin_cases i <;> rfl

theorem store_chainLimit (s : MachineState) (i : Fin 35) :
    ((ShrincsSignWotsRecoveryStore.result i).toState s).getReg .x27 = s.getReg .x27 := by
  fin_cases i <;> rfl

theorem pointer (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) :
    (result hash s i hd).getReg .x21 = s.getReg .x21 :=
  (store_pointer _ i).trans (chain_pointer hash s i hd)

theorem chainLimit (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15)
    (hs : Invariant i.val s) : (result hash s i hd).getReg .x27 = 15 := by
  have h : (chain hash s i hd).getReg .x27 = (ShrincsSignWotsRecoveryLoaded.loaded s i).getReg .x27 := by
    simpa only [ShrincsSignWotsRecoveryPreserved.reg] using chain_register hash s i hd (⟨10,by decide⟩ : Fin 11)
  exact (store_chainLimit _ i).trans (h.trans ((ShrincsSignWotsRecoveryLoaded.loaded_limit s i).trans hs.chainLimit))

theorem bytes (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15) (j : Fin 35) :
    (result hash s i hd).getByte (BitVec.ofNat 64 (16776344+j.val)) =
      s.getByte (BitVec.ofNat 64 (16776344+j.val)) :=
  ShrincsSignWotsRecoveryMemory.bytes s (result hash s i hd) (result_memory hash s i hd) j

theorem next (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776344+i.val))).toNat ≤ 15)
    (hs : Invariant i.val s) : Invariant (i.val+1) (result hash s i hd) := by
  refine ⟨(store_stack _ i).trans (ShrincsSignWotsRecoveryPreserved.loaded_stack hash s i hd),
    result_counter hash s i hd, store_base _ i, store_limit _ i, chainLimit hash s i hd hs, ?_, ?_, ?_⟩
  · rw [pointer hash s i hd]; exact hs.pointer
  · rw [pointer hash s i hd]; exact hs.alignment
  · intro j; rw [bytes hash s i hd j]; exact hs.digits j

end ShrincsGolfCandidate.ShrincsSignWotsRecoveryInvariant
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryInvariant.next
