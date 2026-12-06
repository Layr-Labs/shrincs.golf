import ShrincsGolf.Riscv

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
private theorem table : ∀ (i : Fin 128), (0 < i.val) →
    ((wordResult .add ((BitVec.ofNat 64 i.val).truncate 32) ((-1 : Word).truncate 32)).signExtend 64).toNat=i.val-1 := by decide +kernel

theorem midpoint_decrement (v : Word) (pos : 0<v.toNat) (small : v.toNat<128) :
    ((wordResult .add (v.truncate 32) ((-1 : Word).truncate 32)).signExtend 64).toNat=v.toNat-1 := by
  have h:=table ⟨v.toNat,small⟩ pos
  have e : BitVec.ofNat 64 v.toNat = v := BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt v.isLt)
  change ((wordResult .add ((BitVec.ofNat 64 v.toNat).truncate 32) ((-1 : Word).truncate 32)).signExtend 64).toNat=v.toNat-1 at h
  rwa [e] at h

#print axioms midpoint_decrement
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
