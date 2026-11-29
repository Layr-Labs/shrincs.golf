import ShrincsGolfCandidate.LegacyGolf
/-! Valid child indices in the FORS forest and the XMSS perfect trees. -/
namespace ShrincsGolfCandidate.ShrincsSecurityCircuitIndices

theorem children {w n : Nat} (hw : 0 < w) (hn : n < w) (i : BitVec w) (hi : i.toNat < 2^(w-(n+1))) :
    (i+i).toNat = 2*i.toNat ∧ (i+i+1).toNat = 2*i.toNat+1 ∧
    (i+i).toNat < 2^(w-n) ∧ (i+i+1).toNat < 2^(w-n) := by
  have he : w-(n+1)+1 = w-n := by omega
  have hpow : 2^(w-n) = 2^(w-(n+1))*2 := by rw [←he,pow_succ]
  have hmax := Nat.pow_le_pow_right (by decide : 0 < 2) (show w-n ≤ w by omega)
  have hsmall : 2*i.toNat+1 < 2^(w-n) := by omega
  have hb : i.toNat+i.toNat < 2^w := by omega
  have hplus : i.toNat+i.toNat+1 < 2^w := by omega
  have hone : (1 : BitVec w).toNat = 1 := by
    have htwo := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ w by omega)
    change 1 % (2^w) = 1; apply Nat.mod_eq_of_lt; omega
  have hl : (i+i).toNat = 2*i.toNat := by rw [BitVec.toNat_add,Nat.mod_eq_of_lt hb]; omega
  have hr : (i+i+1).toNat = 2*i.toNat+1 := by
    rw [BitVec.toNat_add,hl,hone,Nat.mod_eq_of_lt (by omega)]
  exact ⟨hl,hr,hl ▸ (by omega),hr ▸ hsmall⟩

end ShrincsGolfCandidate.ShrincsSecurityCircuitIndices
#print axioms ShrincsGolfCandidate.ShrincsSecurityCircuitIndices.children
