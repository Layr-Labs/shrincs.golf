import ShrincsGolfCandidate.Caps2833.PacketArith
import ShrincsGolfCandidate.Caps2833.WireLaws
import ShrincsGolfCandidate.Caps2833.Signer.Code

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 150000

/-- The different reciprocal used after a paired radix-pop, for every 32-bit input. -/
theorem high_div (v : Nat) (hv : v<2^32) :
    (v*0x3a206d37)/(2^45)=v/36079 := by omega

theorem physical_split (v : Word) (hv : v.toNat<36079*36079) :
    let q := rv64_mulhu (v <<< 32) 0x3a206d3700000000#64 >>> 45
    q.toNat=v.toNat/36079 ∧
      (wordResult .sub (v.truncate 32) ((q*36079#64).truncate 32)).toNat=v.toNat%36079 := by
  dsimp only
  have v32 : v.toNat<2^32 := by omega
  have wide : v.toNat*2^32<2^64 := by omega
  have qmath : (rv64_mulhu (v <<< 32) 0x3a206d3700000000#64 >>> 45).toNat = v.toNat/36079 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,PacketArith.mulhu_nat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mod_eq_of_lt wide]
    change (v.toNat*4294967296*4188467736445190144/18446744073709551616)/35184372088832=_
    rw [←high_div _ v32]
    omega
  refine ⟨qmath,?_⟩
  have prod : v.toNat/36079*36079≤v.toNat := Nat.div_mul_le_self _ _
  change (((v.truncate 32) - ((rv64_mulhu (v <<< 32) 0x3a206d3700000000#64 >>> 45)*36079#64).truncate 32)).toNat=_
  rw [BitVec.toNat_sub,BitVec.truncate_eq_setWidth,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_mul,qmath]
  change (((2^32 - (v.toNat/36079*36079%2^64)%2^32) + v.toNat%2^32)%2^32)=_
  omega
#print axioms high_div
#print axioms physical_split
end ShrincsGolfCandidate.Caps2833.WireHigh
end

section
namespace ShrincsGolfCandidate.Caps2833.WirePack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open F5Caps2833.Wire
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem counter_bounds {r : Bool} {m : Material} (valid : Valid r m) (i : Fin 4) :
    m.counters i / bucket r i.val≤182 ∧ m.counters i<2^32 ∧ 0<bucket r i.val ∧ bucket r i.val<2^16 := by
  have B : ∀ (r : Bool) (i : Fin 4), 0<bucket r i.val ∧ bucket r i.val<2^16 := by decide +kernel
  obtain ⟨pos,lim⟩:=B r i
  have sum:=valid.2.2.2
  have Q : m.counters i/bucket r i.val≤182 := by
    rw [←four_coarse]
    have each (c : Simplex.Four) (j : Fin 4) : four c j.val≤Simplex.sum4 c := by
      fin_cases j
      · change c.1 ≤ c.1+c.2.1+c.2.2.1+c.2.2.2;omega
      · change c.2.1 ≤ c.1+c.2.1+c.2.2.1+c.2.2.2;omega
      · change c.2.2.1 ≤ c.1+c.2.1+c.2.2.1+c.2.2.2;omega
      · change c.2.2.2 ≤ c.1+c.2.1+c.2.2.1+c.2.2.2;omega
    exact (each (coarse r m) i).trans sum
  have P:= (Nat.div_lt_iff_lt_mul pos).1 (show m.counters i/bucket r i.val<183 by omega)
  exact ⟨Q,by omega,pos,lim⟩

private theorem floor_op (x b : Nat) (small : x<2^64) (pos : 0<b) (room : b<2^64) :
    rv64_divu (.ofNat 64 x) (.ofNat 64 b)=.ofNat 64 (x/b) := by
  have nz : (BitVec.ofNat 64 b)≠0#64 := by
    intro e;have H:=congrArg BitVec.toNat e;change b%2^64=0 at H;omega
  unfold rv64_divu
  rw [show (BitVec.ofNat 64 b == 0#64)=false from beq_eq_false_iff_ne.mpr nz]
  apply BitVec.eq_of_toNat_eq
  have D:=Nat.div_le_self x b
  change x%2^64/(b%2^64)=(x/b)%2^64
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt room,Nat.mod_eq_of_lt (by omega : x/b<2^64)]

theorem counter_ops {r : Bool} {m : Material} (valid : Valid r m) (i : Fin 4) :
    let b:=bucket r i.val
    let x:=m.counters i
    let a:=(BitVec.ofNat 32 b).signExtend 64
    let q:=rv64_divu (.ofNat 64 x) ((a <<< 32) >>> 32)
    q.truncate 32=.ofNat 32 (x/b) ∧ ((BitVec.ofNat 64 x).truncate 32-(q*a).truncate 32)=.ofNat 32 (x%b) := by
  obtain ⟨cap,small,pos,lim⟩:=counter_bounds valid i
  let b:=bucket r i.val
  let x:=m.counters i
  have room : b<2^16 := lim
  have less : x<2^32 := small
  have a : (BitVec.ofNat 32 b).signExtend 64=.ofNat 64 b := by
    have low : (BitVec.ofNat 32 b).msb=false := by simp [BitVec.msb_eq_decide,BitVec.toNat_ofNat];omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false low]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  have z : ((BitVec.ofNat 64 b <<< 32) >>> 32)=.ofNat 64 b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
    omega
  dsimp only
  change _ ∧ _ = BitVec.ofNat 32 (x%b)
  rw [show (BitVec.ofNat 32 (bucket r i.val)).signExtend 64=.ofNat 64 b from a,z,
    floor_op x b (by omega) pos (by omega)]
  have cut (v : Nat) : (BitVec.ofNat 64 v).truncate 32=BitVec.ofNat 32 v := by
    apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide : 32≤64))]
  rw [←BitVec.ofNat_mul,cut,cut,cut]
  constructor
  · rfl
  · have E:=Nat.mod_add_div x b
    rw [show BitVec.ofNat 32 x=.ofNat 32 (x%b)+.ofNat 32 (x/b*b) from by rw [←BitVec.ofNat_add,Nat.mul_comm (x/b) b,E]]
    exact add_sub_cancel_right _ _
#print axioms counter_ops
end ShrincsGolfCandidate.Caps2833.WirePack
end
