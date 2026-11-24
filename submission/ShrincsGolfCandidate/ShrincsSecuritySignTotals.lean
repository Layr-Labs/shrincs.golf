import ShrincsGolfCandidate.ShrincsSecuritySignFullLayer
import ShrincsGolfCandidate.ShrincsSignLayerSemanticAdvance
import ShrincsGolfCandidate.ShrincsSignLayerSemanticMessage

/-! The first four compiled hypertree layers have a constant query floor because signing and recovery use complementary chain steps. The final layer charges only its actual signing digits. -/
namespace ShrincsGolfCandidate.ShrincsSecuritySignTotals
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSecurityFixedCosts (calls)
open ShrincsSecuritySignWotsCosts (sum)
open ShrincsSecuritySignLayerCosts (digits)
open ShrincsSignLayerSigning (trace)
open ShrincsSignLayerNext (current next)
open ShrincsSignLayerSemanticEntry (Entry)
open ShrincsSignRawXmssField (message)
set_option maxRecDepth 65536
set_option maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] execute calls sum digits message

open ShrincsSecuritySignDigits (final complement)

theorem layers (h : Hash) (sk : SecretKey) (msg : Message) (n i : Nat) (s : MachineState) (hi : i < 5)
    (hn : 0 < n) (hf : i+n=5) (hs : ShrincsSignLayerInvariant.Invariant ⟨i,hi⟩ s) (he : Entry h sk msg ⟨i,hi⟩ s) (fuel : Nat) :
    287743*(n-1) + final (message h sk msg 4) ≤ calls h (execute ShrincsMachine.signImage (fuel+237044116*n+20) s) := by
  induction n generalizing i s fuel with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n
      have hi4 : i=4 := by omega
      subst i
      have e := ShrincsSecuritySignFullLayer.last h 4 s hs (fuel+20)
      rw [he.message,show (⟨4,hi⟩ : Fin 5) = 4 from Fin.ext rfl] at e
      simpa only [Nat.reduceSub,Nat.mul_zero,Nat.zero_add,Nat.mul_one,show fuel+20+237044116=fuel+237044116+20 by omega] using e
    · let k : Fin 4 := ⟨i,by omega⟩
      let t := (trace h (current k) s).state
      let u := ShrincsSignLayerRecovery.result h k t
      have hsig := ShrincsSignLayerSemanticEntry.signed_layer h sk msg (current k) s hs he
      have hmsg := ShrincsSignLayerSemanticMessage.next_message h sk msg k s hs he
      have en := ShrincsSignLayerSemanticAdvance.advance h sk msg k s hs he hsig hmsg
      have sn := ShrincsSignLayerRecovery.result_invariant h k t (ShrincsSignLayerSigning.result_signed h (current k) s hs)
      have tail := ih (i+1) u (by omega) (by omega) (by omega) sn en fuel
      have one := ShrincsSecuritySignFullLayer.intermediate h k s hs (fuel+237044116*n+20)
      rw [show fuel+237044116*n+20+237044116=fuel+237044116*(n+1)+20 by omega] at one
      have both := (Nat.add_le_add_left tail 287743).trans one
      rwa [←Nat.add_assoc,show 287743+287743*(n-1)=287743*((n+1)-1) by omega] at both
end ShrincsGolfCandidate.ShrincsSecuritySignTotals
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignTotals.layers
