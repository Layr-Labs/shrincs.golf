import ShrincsGolfCandidate.ShrincsSignForsSignatureStoreValues
import ShrincsGolfCandidate.ShrincsSignWotsElementValue
import ShrincsGolfCandidate.ShrincsSignWotsInvariant
/-! The compiled byte stores write the computed WOTS element at its signature offset. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsStoreValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignForsSignatureStoreValues (valueReg storedExpr storedExpr_eval)
open ShrincsSignWotsPublicValue (outputBits)
open ShrincsForsAuthRoot (inputNode)
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

def location (i : Fin 35) (half : Fin 2) : Addr :=
  ⟨some (.reg .x21),BitVec.ofNat 64 (16*i.val+8*half.val)⟩

def packed (atWord : Addr) (r : Reg) : E :=
  (List.range 7).foldl (fun prev k => .bin (.st .b (k+1)) prev
    (.bin .srl (.reg r) (.c (BitVec.ofNat 64 (8*(k+1))))))
    (.bin (.st .b 0) (.ld atWord.toE) (.reg r))

theorem packed_eval (s : MachineState) (a : Addr) (r : Reg) : (packed a r).eval s = s.getReg r :=
  storedExpr_eval s (a.toE.eval s) r

theorem read (i : Fin 35) (half : Fin 2) : readMem {} (location i half) (ShrincsSignWotsStore.frame i).st.mem =
    some (packed (location i half) (valueReg half),[]) := by
  fin_cases i <;> fin_cases half <;> shrincs_kernel_rfl

theorem word (s : MachineState) (i : Fin 35) (half : Fin 2) :
    ((ShrincsSignWotsStore.frame i).toState s).getMem (s.getReg .x21+BitVec.ofNat 64 (16*i.val+8*half.val)) =
      s.getReg (valueReg half) :=
  (Result.toState_getMem_of_read _ s (read i half) (by simp [Oblig.all])).trans (packed_eval s _ _)

theorem node (s : MachineState) (i : Fin 35) (base : Nat) (hb : s.getReg .x21 = BitVec.ofNat 64 base) :
    inputNode ((ShrincsSignWotsStore.frame i).toState s) base i.val = outputBits s := by
  have lo := word s i 0
  have hi := word s i 1
  simp only [hb,Fin.val_zero,Fin.val_one,Nat.mul_zero,Nat.add_zero,Nat.mul_one,← BitVec.ofNat_add,Nat.add_assoc] at lo hi
  exact congrArg₂ BitVec.append hi lo

theorem written (hash : Hash) (s : MachineState) (i : Fin 35)
    (hd : (s.getByte (BitVec.ofNat 64 (16776424+i.val))).toNat ≤ 15)
    (hs : ShrincsSignWotsInvariant.Invariant i.val s) (base : Nat) (hb : s.getReg .x21 = BitVec.ofNat 64 base) :
    inputNode (ShrincsSignWotsIteration.result hash s i hd) base i.val = outputBits (ShrincsSignWotsIteration.chain hash s i hd) :=
  node _ i base ((ShrincsSignWotsIteration.chain_pointer hash s i hd hs.counter hs.base).trans hb)
end ShrincsGolfCandidate.ShrincsSignWotsStoreValues
#print axioms ShrincsGolfCandidate.ShrincsSignWotsStoreValues.written
