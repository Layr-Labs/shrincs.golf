import ShrincsGolfCandidate.Caps2833.Security.Disclosure
import ShrincsGolfCandidate.Caps2833.Forest.Properties

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Security.ForestReceipt
open ShrincsGolf Forest F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

def receipt (d : Decoded) : Receipt where
 pos:=d.position
 initialOwner:=⟨d.owner%16,Nat.mod_lt _ (by decide)⟩
 edge r:=⟨d.leaves r%16,Nat.mod_lt _ (by decide)⟩
 digit r j:=d.digits r j.val

theorem decoded_fields {u : BitVec 256} {d : Decoded} (ok : decode u=some d) :
    d.owner < 16 ∧ ∀ r : Fin 12, d.leaves r<2^(rowDepth r.val) := by
  unfold decode at ok
  dsimp only [Id.run] at ok
  split at ok
  · contradiction
  · cases ok
    constructor
    · change field _ 47 _ <16
      unfold field
      generalize decide (33285996544≤word64 u 0%137438953472)=b
      cases b
      · exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
      · exact Nat.mod_lt _ (by decide)
    · intro r
      change field _ _ (if r.val=11 then 3 else 4) <2^(rowDepth r.val)
      exact Nat.mod_lt _ (by positivity)

theorem leaves_lt {u : BitVec 256} {d : Decoded} (ok : decode u=some d) (r : Fin 12) :
    d.leaves r<16 := by
  have hd:=(decoded_fields ok).2 r
  by_cases h : r.val=11 <;> simp [rowDepth,h] at hd <;> omega

theorem exact_owner {u : BitVec 256} {d : Decoded} (ok : decode u=some d) :
    ∀ r, ownerNat (receipt d) r=ownerAt d r
 | 0 => Nat.mod_eq_of_lt (decoded_fields ok).1
 | r+1 => by
   let i : Fin 12 := ⟨r%12,Nat.mod_lt _ (by decide)⟩
   change (ownerNat (receipt d) r % 16)*16+(d.leaves i%16) = 16*(ownerAt d r%16)+d.leaves i
   rw [exact_owner ok r,Nat.mod_eq_of_lt (leaves_lt ok i),Nat.mul_comm 16]

theorem exact_edge {u : BitVec 256} {d : Decoded} (ok : decode u=some d)
    (r : Fin 12) : ((receipt d).edge r).val=d.leaves r := Nat.mod_eq_of_lt (leaves_lt ok r)

/-- The sibling index used by rowM, as an index in the target row's subtree. -/
theorem sibling_cut {u : BitVec 256} {d : Decoded} (ok : decode u=some d)
    (r : Fin 12) (j : Fin 5) (ordinary : j.val<rowDepth r.val) :
    Disclosure.chosen (receipt d) r j = (d.leaves r >>> (rowDepth r.val-(j.val+1))) ^^^ 1 := by
   change (if j.val=rowDepth r.val then _ else _) = _
   rw [if_neg (Nat.ne_of_lt ordinary),Nat.shiftRight_eq_div_pow]
   change ((_ : Fin 16).val / 2^(rowDepth r.val-(j.val+1))) ^^^ 1 = _
   rw [exact_edge ok]

def caps : Disclosure.Caps := fun p r j=>
   ((rowCaps (decide (124≤p.1.val)) r.val)[j.val]?).getD 0

theorem decoded_cap {u : BitVec 256} {d : Decoded} (ok : decode u=some d)
    (r : Fin 12) (j : Fin 5) :
    caps (receipt d).pos r j = ((rowCaps d.route r.val)[j.val]?).getD 0 := by
  change ((rowCaps (decide (124≤d.position.1.val)) r.val)[j.val]?).getD 0 = _
  rw [←decoded_route _ _ ok]

theorem coverage {hist : List Receipt} {u : BitVec 256} {d : Decoded} (ok : decode u=some d)
    (bounded : ∀ (r : Fin 12) (j : Fin 5), d.digits r j.val≤ ((rowCaps d.route r.val)[j.val]?).getD 0)
    (seen : ∀ (r : Fin 12) (j : Fin 5),
      j.val<rowDepth r.val+(if r.val=5 ∨ r.val=11 then 1 else 0) →
      Disclosure.Available hist caps (Disclosure.cut (receipt d) r j)
         (((rowCaps d.route r.val)[j.val]?).getD 0-d.digits r j.val)) :
    bgsCoveredList hist (receipt d) := by
  apply Disclosure.coverage (c:=caps)
  · intro r j; rw [decoded_cap ok];exact bounded _ _
  · intro r j act;rw [decoded_cap ok];exact seen _ _ act

#print axioms coverage
end ShrincsGolfCandidate.Caps2833.Security.ForestReceipt
