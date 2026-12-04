import ShrincsGolfCandidate.Bgs4.Machine.WidthTailArithmetic
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 16000
set_option maxHeartbeats 600000

private theorem byte_mem (a : Nat) (bound : a<2^64) (s : MachineState) :
    (byteExpr a).eval s=(s.getByte (limb a)).zeroExtend 64 := by
  have val : (limb a).toNat=a := Nat.mod_eq_of_lt bound
  have align : alignToDword (limb a)=limb (a/8*8) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,val,BitVec.toNat_ofNat];omega
  have off : byteOffset (limb a)=a%8 := by rw [byteOffset_eq,val]
  change (extractByte (s.getMem (limb (a/8*8))) (a%8)).zeroExtend 64=_
  rw [MachineState.getByte,align,off]

theorem observed (s : MachineState) (bs : List Bool) (v : Nat) (len : bs.length=184)
    (flags : ∀ i (hi : i<bs.length), (s.getByte (limb (0x2001d+i))≠0 ↔ bs[i]=true))
    (bitmap : ∀ i, i<184 → (s.getByte (limb (3040+i/8))).toNat/2^(i%8)%2=v/2^i%2) :
    observes s 0 bs v := by
  intro i hi
  have lim : i<184 := len ▸ hi
  have hf := flags i hi
  have hm := bitmap i lim
  rw [Nat.zero_add]
  constructor
  · change (if (0#64).ult ((byteExpr (0x2001d+i)).eval s) then 1 else 0) = _
    rw [byte_mem _ (by omega) s]
    let y := s.getByte (limb (0x2001d+i))
    have ylt := y.isLt
    have cv : (y.zeroExtend 64).toNat=y.toNat := by
      simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega : y.toNat<2^64)]
    change (if (0#64).ult (y.zeroExtend 64) then 1 else 0)=_
    simp only [BitVec.ult_eq_decide,decide_eq_true_eq,cv]
    have iff : (0#64).toNat<y.toNat ↔ bs[i]=true := by
      change 0<y.toNat ↔ _
      rw [←hf]
      change 0<y.toNat ↔ y≠0
      constructor
      · intro pos e;rw [e] at pos;exact (Nat.not_lt_zero _ pos)
      · intro ne;have bad : y.toNat≠0 := fun e => ne (BitVec.eq_of_toNat_eq e);omega
    simp only [iff]
  · change (((byteExpr (3040+i/8)).eval s >>> ((limb (i%8)).toNat%64)) &&& 1#64) = _
    rw [byte_mem _ (by omega) s]
    have sh : (limb (i%8)).toNat%64=i%8 := by simp only [limb,BitVec.toNat_ofNat];omega
    rw [sh]
    apply BitVec.eq_of_toNat_eq
    let y := s.getByte (limb (3040+i/8))
    have yl := y.isLt
    simp only [BitVec.toNat_and,BitVec.toNat_ushiftRight,BitVec.zeroExtend,BitVec.toNat_setWidth,
      BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow, show 1 % 2^64 = (1:Nat) by decide,Nat.and_one_is_mod]
    change (y.toNat%2^64/2^(i%8))%2=(v/2^i%2)%2^64
    rw [Nat.mod_eq_of_lt (by omega : y.toNat<2^64),Nat.mod_eq_of_lt (by omega : v/2^i%2<2^64)]
    exact hm
#print axioms observed
end ShrincsGolfCandidate.Bgs4.Machine.WidthTail
