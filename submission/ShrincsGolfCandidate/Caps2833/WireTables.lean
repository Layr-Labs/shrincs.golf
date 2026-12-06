import ShrincsGolfCandidate.Caps2833.WireQuotLane
import ShrincsGolfCandidate.Caps2833.WireNativeCompare

set_option Elab.async false
namespace F5Caps2833.Wire.RV
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.Caps2833
open Verify.Parameters
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def qIndex (r : Bool) (i : Fin 4) := 4*routeN r+i.val
theorem qtable_values (r : Bool) (i : Fin 4) : let k:=qIndex r i
    rom (424820+4*k) 32=qHigh r i.val ∧ rom (424916+4*k) 32=bucket r i.val ∧
    rom (429384+16*k) 64=(rawQMax r i.val).1 ∧ rom (429392+16*k) 64=(rawQMax r i.val).2 := by
  cases r <;> fin_cases i <;> decide +kernel

theorem qtables {s : MachineState} (ro : Verify.Initial.ReadOnly s) (r : Bool) (i : Fin 4) :
    let k:=qIndex r i
    (s.getWord32 (address (424820+4*k))).toNat=qHigh r i.val ∧
    (s.getWord32 (address (424916+4*k))).toNat=bucket r i.val ∧
    (s.getMem (address (429384+16*k))).toNat=qCap r i.val%2^64 ∧
    (s.getMem (address (429392+16*k))).toNat=qCap r i.val/2^64 := by
  have H : qIndex r i<8 := by have I:=i.isLt;cases r <;> simp [qIndex,routeN] <;> omega
  dsimp only
  rw [get32 ro _ (by omega) (by omega),get32 ro _ (by omega) (by omega),
    get64 ro _ (by omega) (by omega),get64 ro _ (by omega) (by omega)]
  have values:=qtable_values r i
  rw [exact_qmax _ _ i.isLt] at values
  exact values
#print axioms qtables
end F5Caps2833.Wire.RV
