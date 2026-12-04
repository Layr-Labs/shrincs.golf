import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.List.NodupEquivFin

namespace ShrincsGolfCandidate.Sparse2928.RankedWords
open scoped BigOperators
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

/-- Count and unrank precisely the fixed-sum, bounded tuples used by each guarded row. -/
def enumerate {n : Nat} (caps : Fin n → Nat) (v : Nat) :=
  (List.Nat.antidiagonalTuple n v).filter fun e => decide (∀ j, e j ≤ caps j)

abbrev Word {n : Nat} (caps : Fin n → Nat) (v : Nat) :=
  {e : Fin n → Nat // (∀ i, e i ≤ caps i) ∧ ∑ i, e i = v}

theorem valid {n : Nat} (caps : Fin n → Nat) (v : Nat) (e : Fin n → Nat) :
    e ∈ enumerate caps v ↔ (∀ j, e j ≤ caps j) ∧ ∑ j, e j = v := by
  simp only [enumerate,List.mem_filter,List.Nat.mem_antidiagonalTuple,decide_eq_true_eq]
  exact and_comm

theorem ordered {n : Nat} (caps : Fin n → Nat) (v : Nat) :
    (enumerate caps v).Pairwise (Pi.Lex (· < ·) @fun _ => (· < ·)) :=
  (List.Nat.antidiagonalTuple_pairwise_pi_lex n _).filter _

noncomputable def rank {n size : Nat} (caps : Fin n → Nat) (v : Nat)
    (h : (enumerate caps v).length = size) : Fin size ≃ Word caps v :=
  (finCongr h.symm).trans
    (((List.Nat.nodup_antidiagonalTuple n _).filter _).getEquiv (enumerate caps v) |>.trans
     (Equiv.subtypeEquivRight fun x => valid caps v x))

def middleCaps (_ : Fin 5) := 6
def terminalCaps (j : Fin 4) := if j.val = 3 then 11 else 7

theorem middleCount : (enumerate middleCaps 12).length = 1190 := by decide +kernel
theorem terminalCount : (enumerate terminalCaps 16).length = 442 := by decide +kernel

noncomputable def middle : Fin 1190 ≃ Word middleCaps 12 := rank _ _ middleCount
noncomputable def terminal : Fin 442 ≃ Word terminalCaps 16 := rank _ _ terminalCount

end ShrincsGolfCandidate.Sparse2928.RankedWords
#print axioms ShrincsGolfCandidate.Sparse2928.RankedWords.middle
#print axioms ShrincsGolfCandidate.Sparse2928.RankedWords.terminal
