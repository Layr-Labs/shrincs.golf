import ShrincsGolfCandidate.Sparse2928.Proof.SparseAccessors
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUnrankBridge
import ShrincsGolfCandidate.Sparse2928.Proof.SparseTranscript
namespace ShrincsGolfCandidate.Sparse2928.Expected

def work (d : BitVec 256) (j : Nat) := d.toNat / 2^85 / 1190^j

theorem work_succ (d : BitVec 256) (j : Nat) : work d (j+1)=work d j / 1190 := by
  simp only [work,pow_succ,Nat.div_div_eq_div_mul,Nat.mul_assoc]

def row (d : BitVec 256) (j : Nat) : List Nat :=
  RankedWords.unrank (decide (j=10)) 0 (if j=10 then 16 else 12)
    (work d j % (if j=10 then 442 else 1190)) (if j=10 then 4 else 5)

theorem middle {d : BitVec 256} {c : DigestGate.Coordinates} (ok : DigestGate.read d=some c) (j : Fin 10) :
    row d j.val=List.ofFn (RankedWords.middle (c.2.2.2.2.1 j)).val := by
  have hn : j.val ≠ 10 := Nat.ne_of_lt j.isLt
  simp only [row,hn,decide_false,if_false]
  change RankedWords.middleDigits (d.toNat /2^85 /1190^j.val %1190)=_
  rw [Nat.div_div_eq_div_mul,←DigestGate.middle_rank_field ok j]
  exact RankedWords.middle_unrank _

theorem terminal {d : BitVec 256} {c : DigestGate.Coordinates} (ok : DigestGate.read d=some c) :
    row d 10=List.ofFn (RankedWords.terminal c.2.2.2.2.2).val := by
  change RankedWords.terminalDigits (d.toNat /2^85 /1190^10 %442)=_
  rw [Nat.div_div_eq_div_mul,←DigestGate.end_rank_field ok]
  exact RankedWords.terminal_unrank _

end ShrincsGolfCandidate.Sparse2928.Expected
#print axioms ShrincsGolfCandidate.Sparse2928.Expected.middle
#print axioms ShrincsGolfCandidate.Sparse2928.Expected.terminal
