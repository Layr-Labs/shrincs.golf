import ShrincsGolfCandidate.Caps2833.PacketModel
import ShrincsGolfCandidate.F5_2871.Machine.Rv

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.PacketArith
open RiscvZkvm.Rv64
open ShrincsGolfCandidate.Caps2833.PacketModel
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The upper product bits in the actual RISC-V multiplication. -/
theorem mulhu_nat (a b : Word) : (rv64_mulhu a b).toNat = a.toNat*b.toNat / 2^64 := by
  have ha := a.isLt
  have hb := b.isLt
  have hm : a.toNat*b.toNat < 2^128 := calc
    _ ≤ (2^64-1)*(2^64-1) := Nat.mul_le_mul (by omega) (by omega)
    _ < _ := by decide
  have hq : a.toNat*b.toNat / 2^64 < 2^64 := by omega
  simp only [rv64_mulhu,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    BitVec.toNat_mul,Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2^128),Nat.mod_eq_of_lt (by omega : b.toNat < 2^128),
    Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt hq]

/-- The dividend register after `slli carry,32; or carry,digit`. -/
theorem join_nat (c w : Word) (hc : c.toNat < radix) (hw : w.toNat < limbBase) :
    ((c <<< 32) ||| w).toNat = c.toNat*limbBase+w.toNat := by
  have hs : c.toNat*2^32 < 2^64 := by dsimp only [radix] at hc; omega
  simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hs]
  simpa [Nat.shiftLeft_eq,limbBase] using (Nat.shiftLeft_add_eq_or_of_lt (i:=32) (b:=w.toNat) hw c.toNat).symm

theorem physical_div (c w : Word) (hc : c.toNat < radix) (hw : w.toNat < limbBase) :
    let v := (c <<< 32) ||| w
    let q := rv64_mulhu v (BitVec.ofNat 64 magic) >>> 15
    q.toNat = (c.toNat*limbBase+w.toNat)/radix ∧
      (q * BitVec.ofInt 64 (-36079) + v).toNat = (c.toNat*limbBase+w.toNat)%radix ∧
      q.toNat < limbBase := by
  dsimp only
  have hv := join_nat c w hc hw
  have hj := limb_step c.toNat w.toNat hc hw
  have hh : ((rv64_mulhu ((c <<< 32) ||| w) (BitVec.ofNat 64 magic)) >>> 15).toNat =
      (c.toNat*limbBase+w.toNat)/radix := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,mulhu_nat,hv]
    exact hj.1
  refine ⟨hh,?_,by rw [hh]; dsimp only at hj; rw [← hj.1]; exact hj.2.2.1⟩
  rw [BitVec.toNat_add,BitVec.toNat_mul,hh,hv]
  dsimp only [radix,limbBase] at *
  change (((c.toNat*4294967296+w.toNat)/36079 * 18446744073709515537) % 18446744073709551616 +
    (c.toNat*4294967296+w.toNat)) % 18446744073709551616 = _
  omega

#print axioms physical_div
end ShrincsGolfCandidate.Caps2833.PacketArith
