import ShrincsGolfCandidate.Caps2833.WotsRank.Layers
import ShrincsGolfCandidate.Caps2833.Logical.Digits

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.Counts
open WotsRank Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem consumed (caps ds : List Nat) (ok : valid caps ds) :
    (List.zipWith Nat.sub caps ds).sum + ds.sum=caps.sum := by
  induction caps generalizing ds with
  | nil=> cases ds with
          | nil=>rfl
          | cons d more=>exact False.elim ok
  | cons c cs ih=>
    cases ds with
    | nil=>exact False.elim ok
    | cons d more=>
      obtain ⟨le,tail⟩:=ok
      have t:=ih more tail
      change ((c-d)+(List.zipWith Nat.sub cs more).sum)+(d+more.sum)=c+cs.sum
      omega

theorem accepted_digits (r : Bool) (l : Fin 4) (rank : Nat) (inside : rank<(params r l.val).words) :
    let s:=params r l.val
    let ds:=unrank 7 s.caps s.weight rank
    valid s.caps ds ∧ ds.length=s.len ∧ ds.sum=s.weight := by
  cases r <;> fin_cases l
  · exact layerDigits0 rank inside
  · exact layerDigits1 rank inside
  · exact layerDigits2 rank inside
  · exact layerDigits3 rank inside
  · exact layerDigits4 rank inside
  · exact layerDigits5 rank inside
  · exact layerDigits6 rank inside
  · exact layerDigits7 rank inside

def chainBlocks (r : Bool) (l : Fin 4) (rank : Nat) :=
   let s:=params r l.val
   (List.zipWith Nat.sub s.caps (unrank 7 s.caps s.weight rank)).sum

theorem chainBlocks_exact (r : Bool) (l : Fin 4) (rank : Nat) (inside : rank<(params r l.val).words) :
    chainBlocks r l rank=(params r l.val).caps.sum-(params r l.val).weight := by
  obtain ⟨v,_,total⟩:=accepted_digits r l rank inside
  have bal:=consumed _ _ v
  rw [total] at bal
  change chainBlocks r l rank+(params r l.val).weight=(params r l.val).caps.sum at bal
  omega

def layerBlocks (r : Bool) (l : Fin 4) (rank : Nat) :=
  1+chainBlocks r l rank+6+(params r l.val).height

theorem four_layers (r : Bool) (rank : Fin 4→Nat) (inside : ∀ l, rank l<(params r l.val).words) :
    (∑ l : Fin 4,chainBlocks r l (rank l))=(if r then 1732 else 1733) ∧
    (∑ l : Fin 4,layerBlocks r l (rank l))=(if r then 1797 else 1799) := by
  simp only [layerBlocks,fun l=>chainBlocks_exact r l (rank l) (inside l)]
  cases r <;> decide +kernel

theorem full_blocks (r : Bool) (rank : Fin 4→Nat) (inside : ∀ l,rank l<(params r l.val).words) :
    (if r then 526 else 524)+(∑ l : Fin 4,layerBlocks r l (rank l))=2323 := by
  rw [(four_layers r rank inside).2]
  cases r <;> rfl

#print axioms accepted_digits
#print axioms full_blocks
end ShrincsGolfCandidate.Caps2833.Verify.Counts
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.HtAllowance
open ShrincsGolf Logical
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Each layer includes the real 939 cycles per WOTS unrank output digit, the per-hash
    167-cycle chain, the final six-block leaf, and both Merkle orientations. -/
def layer (r : Bool) (l : Fin 4) :=
  let z:=params r l.val
  200+800+100+76+907+400+1001*z.len+167*(z.caps.sum-z.weight)+240*z.height

theorem all (r:Bool) :
    (300+((List.ofFn (layer r)).sum))=(if r then 394442 else 394849) := by
  cases r <;>decide +kernel

theorem allocation (r:Bool) (ordinary : Fin 4 → Nat) (each:∀l,ordinary l≤layer r l)
    (prologue terminal:Nat) (frame:prologue+terminal≤300) :
    prologue+(List.ofFn ordinary).sum+terminal≤394849 := by
  have sums:(List.ofFn ordinary).sum≤(List.ofFn (layer r)).sum:=by
    simp only [List.sum_ofFn]
    exact Finset.sum_le_sum (fun i _=>each i)
  have total:=all r
  cases r <;>simp only [Bool.false_eq_true,if_false,if_true] at total <;>omega

theorem contract_limit (forest ht:Nat) (f:forest≤149000) (t:ht≤417000) :
    3+(forest+(3+ht))+1+1≤566600 :=by omega

#print axioms all
#print axioms contract_limit
end ShrincsGolfCandidate.Caps2833.Verify.HtAllowance
end
