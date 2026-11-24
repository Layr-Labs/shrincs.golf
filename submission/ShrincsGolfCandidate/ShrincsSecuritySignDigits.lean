import ShrincsGolfCandidate.ShrincsSecuritySignLayerCosts

namespace ShrincsGolfCandidate.ShrincsSecuritySignDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSecurityFixedCosts (calls)
open ShrincsSecuritySignWotsCosts (sum)
open ShrincsSecuritySignLayerCosts (digits)
open ShrincsSignLayerSigning (trace)
open ShrincsSignLayerNext (current next)
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] execute

theorem sum_fin (v : Fin 35 → Nat) (n i : Nat) (hb : i+n≤35) :
    sum v n i = ∑ j : Fin n, v ⟨i+j.val,by have := j.isLt; omega⟩ := by
  induction n generalizing i with
  | zero => simp [sum]
  | succ n ih =>
    have hi : i < 35 := by omega
    rw [sum,dif_pos hi,Fin.sum_univ_succ,ih (i+1) (by omega)]
    apply congrArg₂ Nat.add
    · apply congrArg v; apply Fin.ext; simp
    · apply Finset.sum_congr rfl; intro j _; apply congrArg v; apply Fin.ext; simp; omega

theorem full_sum (v : Fin 35 → Nat) : sum v 35 0 = ∑ j : Fin 35, v j := by
  rw [sum_fin v 35 0 (by decide)]
  apply Finset.sum_congr rfl; intro j _; apply congrArg v; apply Fin.ext; exact Nat.zero_add _

def final (m : ShrincsSha2.Node) := 287173+sum (fun i => 1+digits m i) 35 0

theorem complement (m : ShrincsSha2.Node) : sum (fun i => 1+digits m i) 35 0 + sum (fun i => 15-digits m i) 35 0 = 560 := by
  rw [full_sum,full_sum,←Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin 35, (16 : Nat) := by
      apply Finset.sum_congr rfl; intro i _
      have hh : digits m i ≤ 15 := SLHDSA.chainStepsCore_le ShrincsSha2.primitives.core m i.val
      omega
    _ = _ := by simp

end ShrincsGolfCandidate.ShrincsSecuritySignDigits
#print axioms ShrincsGolfCandidate.ShrincsSecuritySignDigits.complement
