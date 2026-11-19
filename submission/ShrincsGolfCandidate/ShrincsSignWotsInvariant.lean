import ShrincsGolfCandidate.ShrincsSignWotsIteration

/-! The WOTS outer-loop invariant, including all bounds on its digit buffer. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsInvariant
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsIteration
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

structure Invariant (n : Nat) (s : MachineState) : Prop where
  stack : s.getReg .x2 = 16776128
  counter : s.getReg .x19 = BitVec.ofNat 64 n
  base : s.getReg .x23 = 16776424
  limit : s.getReg .x26 = 35
  pointer : (s.getReg .x21).toNat+560 ≤ 6000
  alignment : (s.getReg .x21).toNat % 8 = 0
  digits : ∀ j : Fin 35, (s.getByte (BitVec.ofNat 64 (16776424+j.val))).toNat ≤ 15

theorem store_stack (s : MachineState) (i : Fin 35) :
    ((ShrincsSignWotsStore.frame i).toState s).getReg .x2 = s.getReg .x2 := by
  fin_cases i <;> rfl

theorem store_pointer (s : MachineState) (i : Fin 35) :
    ((ShrincsSignWotsStore.frame i).toState s).getReg .x21 = s.getReg .x21 := by
  fin_cases i <;> rfl

theorem store_base (s : MachineState) (i : Fin 35) :
    ((ShrincsSignWotsStore.frame i).toState s).getReg .x23 = s.getReg .x23 := by
  fin_cases i <;> rfl

theorem store_limit (s : MachineState) (i : Fin 35) :
    ((ShrincsSignWotsStore.frame i).toState s).getReg .x26 = 35 := by
  fin_cases i <;> rfl

theorem pointer (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15)
    (hs : Invariant i.val s) :
    (result hash s i hd).getReg .x21 = s.getReg .x21 :=
  (store_pointer _ i).trans (chain_pointer hash s i hd hs.counter hs.base)

theorem base (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15)
    (hs : Invariant i.val s) : (result hash s i hd).getReg .x23 = 16776424 := by
  have h : (chain hash s i hd).getReg .x23 = s.getReg .x23 := by
    simpa only [ShrincsSignWotsPreserved.reg] using
      chain_register hash s i hd (⟨6,by decide⟩ : Fin 10) hs.counter hs.base
  exact (store_base _ i).trans (h.trans hs.base)

theorem bytes (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15)
    (hs : Invariant i.val s) (j : Fin 35) :
    (result hash s i hd).getByte (BitVec.ofNat 64 (16776424+j.val)) =
      s.getByte (BitVec.ofNat 64 (16776424+j.val)) := by
  unfold MachineState.getByte
  rw [result_memory hash s i hd hs.counter hs.base hs.pointer _ (by fin_cases j <;> decide)]

theorem next (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15)
    (hs : Invariant i.val s) : Invariant (i.val+1) (result hash s i hd) := by
  refine ⟨(store_stack _ i).trans (ShrincsSignWotsPreserved.signing_stack hash s i hd),
    result_counter hash s i hd, base hash s i hd hs, store_limit _ i, ?_, ?_, ?_⟩
  · rw [pointer hash s i hd hs]; exact hs.pointer
  · rw [pointer hash s i hd hs]; exact hs.alignment
  · intro j; rw [bytes hash s i hd hs j]; exact hs.digits j

end ShrincsGolfCandidate.ShrincsSignWotsInvariant
#print axioms ShrincsGolfCandidate.ShrincsSignWotsInvariant.next
