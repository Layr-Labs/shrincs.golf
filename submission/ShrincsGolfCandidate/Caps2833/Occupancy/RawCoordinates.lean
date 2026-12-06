import ShrincsGolfCandidate.Caps2833.Occupancy.RawSplit

set_option Elab.async false
namespace F5Caps2833.Occupancy.Tape
set_option autoImplicit false
abbrev Scalar := Fin (2^27) × Fin (2^37) × Fin 2 × Fin (2^191)
private def bvFin (n:Nat) : BitVec n ≃ Fin (2^n) := ⟨BitVec.toFin,BitVec.ofFin,fun _=>rfl,fun _=>rfl⟩
def rawCoordinates : BitVec 256 ≃ Scalar :=
 rawEquiv.trans ((bvFin 27).prodCongr ((bvFin 37).prodCongr ((bvFin 1).prodCongr (bvFin 191))))

theorem raw_atoms (x:BitVec 256) :
 (rawCoordinates x).1.val=(limb x 0).toNat/137438953472 ∧
 (rawCoordinates x).2.1.val=(limb x 0).toNat%137438953472 ∧
 (rawCoordinates x).2.2.1.val=(limb x 1).toNat/9223372036854775808%2 ∧
 (rawCoordinates x).2.2.2.val=(tailRaw x).toNat := by
 change (rawEquiv x).1.toNat=_ ∧ (rawEquiv x).2.1.toNat=_ ∧ (rawEquiv x).2.2.1.toNat=_ ∧ (rawEquiv x).2.2.2.toNat=_
 obtain ⟨g,i,t,y⟩:=raw_slices x
 rw [g,i,t,y]
 have gt (a:BitVec 64) : (a.extractLsb' 37 27).toNat = a.toNat/137438953472 := by
   simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
   have b:a.toNat<18446744073709551616:=a.isLt
   exact Nat.mod_eq_of_lt (by change a.toNat/137438953472<134217728;omega)
 exact ⟨gt _,by simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.pow_zero,Nat.div_one]<;>rfl,
    by simp only [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]<;>rfl,rfl⟩

#print axioms raw_atoms
end F5Caps2833.Occupancy.Tape
