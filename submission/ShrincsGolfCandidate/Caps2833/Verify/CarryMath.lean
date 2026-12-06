import ShrincsGolfCandidate.Caps2833.Logical.Digits

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Verify.CarryMath
open Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Descending bit loop. The enclosing physical guard has already deducted 1. -/
def scan (words : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, rem, acc => (acc,rem)
  | j+1,rem,acc =>
    if words*2^j≤rem
      then scan words j (rem-words*2^j) (acc+2^j)
      else scan words j rem acc

theorem scan_result (words j rem acc : Nat) (hw : 0<words) (bound : rem<words*2^j) :
    scan words j rem acc = (acc+rem/words,rem%words) := by
  induction j generalizing rem acc with
  | zero =>
    simp only [pow_zero,Nat.mul_one] at bound
    simp [scan,Nat.div_eq_of_lt bound,Nat.mod_eq_of_lt bound]
  | succ j ih =>
    rw [pow_succ,←Nat.mul_assoc] at bound
    rw [scan]
    split
    · rename_i large
      let tail:=rem-words*2^j
      have small : tail<words*2^j:=by dsimp [tail];omega
      rw [ih _ _ small]
      have splitRem:rem=tail+words*2^j:=by dsimp [tail];omega
      have quot:rem/words=tail/words+2^j:=by
        conv_lhs=>rw [splitRem,Nat.add_mul_div_left _ _ hw]
      have residue:rem%words=tail%words:=by
        conv_lhs=>rw [splitRem,Nat.add_mul_mod_self_left]
      change (acc+2^j+tail/words,tail%words)=_
      rw [quot,residue];congr 1;omega
    · rename_i small;exact ih _ _ (by omega)

theorem layer_bounds (r : Bool) (l : Fin 4) :
    let z:=params r l.val
    0<z.words ∧ 0<z.divisor ∧ z.divisor≤2^16 ∧ z.words*2^15<2^128 := by
  cases r <;> fin_cases l <;> decide +kernel

theorem accepted (r : Bool) (l : Fin 4) (v : Nat) (nonzero : 0<v)
    (valid : v≤(params r l.val).words*(params r l.val).divisor) :
    let z:=params r l.val
    let result:=scan z.words 16 (v-1) 0
    readRank z v=some result ∧ result.1<z.divisor ∧ result.2<z.words := by
  let z:=params r l.val
  obtain ⟨words,_,divisor,_⟩:=layer_bounds r l
  have bounded : v-1<z.words*z.divisor:=by change v≤z.words*z.divisor at valid;omega
  have lim : v-1<z.words*2^16:=lt_of_lt_of_le bounded (Nat.mul_le_mul_left _ divisor)
  change readRank z v=some (scan z.words 16 (v-1) 0) ∧ _
  rw [scan_result z.words 16 _ 0 words lim,Nat.zero_add]
  refine ⟨?_,?_,Nat.mod_lt _ words⟩
  · simp [readRank,show v≠0 by omega,show ¬z.words*z.divisor<v by omega]
  · apply (Nat.div_lt_iff_lt_mul words).mpr
    rwa [Nat.mul_comm]

#print axioms accepted
end ShrincsGolfCandidate.Caps2833.Verify.CarryMath
