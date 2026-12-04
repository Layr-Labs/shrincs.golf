import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestTiers
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestRows
open ShrincsGolf VerifyForestTiers
set_option maxRecDepth 16000
set_option maxHeartbeats 450000

theorem row_cost (c:DigestGate.Coordinates) (l:Fin 11) :
    (terminalDigit c l).val+1+total c l (depth l.val)=41 := by
  by_cases low:l.val<10
  · let z:Fin 10:=⟨l.val,low⟩
    let w:=RankedWords.middle (c.2.2.2.2.1 z)
    have sum :=w.property.2
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero] at sum
    have digit (j:Fin 5):rawDigit c l j=w.val j := by simp only [rawDigit,dif_pos low];rfl
    have d:depth l.val=4:=by simp [depth,show l.val≠10 by omega]
    have last4:last l=4:=by apply Fin.ext;exact d
    have cap (k:Nat):count l k=6:=by simp [count,low]
    change rawDigit c l (last l)+1+total c l (depth l.val)=_
    rw [d,last4]
    simp only [total,VerifyForestTier.calls,cap,digit]
    change w.val 4+1+((6+w.val 3+1)+((6+w.val 2+1)+((6+w.val 1+1)+((6+w.val 0+1)+0))))=41
    change w.val 0+(w.val 1+(w.val 2+(w.val 3+w.val 4)))=12 at sum
    omega
  · have eq:l.val=10:=by have:=l.isLt;omega
    let w:=RankedWords.terminal c.2.2.2.2.2
    have sum:=w.property.2
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero] at sum
    have digit (j:Fin 5):rawDigit c l j=w.val ⟨min j.val 3,by omega⟩ := by simp only [rawDigit,dif_neg low];rfl
    have d:depth l.val=3:=by simp [depth,eq]
    have last3:last l=3:=by apply Fin.ext;exact d
    have cap (k:Nat):count l k=if k=3 then 11 else 7:=by simp [count,low]
    change rawDigit c l (last l)+1+total c l (depth l.val)=_
    rw [d,last3]
    simp only [total,VerifyForestTier.calls,cap,digit]
    change w.val 3+1+((7+w.val 2+1)+((7+w.val 1+1)+((7+w.val 0+1)+0)))=41
    change w.val 0+(w.val 1+(w.val 2+w.val 3))=16 at sum
    omega

end ShrincsGolfCandidate.Sparse2928.VerifyForestRows
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestRows.row_cost
