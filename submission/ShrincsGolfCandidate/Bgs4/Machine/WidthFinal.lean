import ShrincsGolfCandidate.Bgs4.Machine.Base

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthFinal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

def code : List (BitVec 32) := [0x00020537#32, 0x02056583#32, 0x00053603#32, 0x00853683#32, 0x00969693#32, 0x0096d693#32, 0x0405b713#32, 0x40e00733#32, 0x00b65633#32, 0x00e67633#32, 0xfff74713#32, 0x00e5f733#32, 0x00e6d6b3#32, 0x00d66633#32, 0x00c03633#32, 0x0785b513#32, 0x00154513#32, 0x00c56533#32, 0x00008067#32]
shrincs_block checked := symRun {} code 0x2c40#64 20

def cursor (s : MachineState) : Word := (extractWord32 (s.getMem 0x20020#64) 0).zeroExtend 64
def answer (c a b : Word) : Word :=
  let small : Word := if BitVec.ult c 64#64 then 1#64 else 0#64
  let m : Word := 0#64-small
  let hi := (b <<< 9) >>> 9
  let test := ((a >>> (c.toNat%64)) &&& m) ||| (hi >>> ((c &&& (m ^^^ 0xffffffffffffffff#64)).toNat%64))
  ((if BitVec.ult c 120#64 then 1#64 else 0#64) ^^^ 1#64) ||| (if BitVec.ult 0#64 test then 1#64 else 0#64)

theorem executed {img : Image} (loaded : CodeAt img 0x2c40#64 code) (s : MachineState)
    (entry : s.pc=0x2c40#64) : ∃ t : MachineState, Steps img s 19 19 t ∧
    t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64) ∧
    t.getReg .x10=answer (cursor s) (s.getMem 0x20000#64) (s.getMem 0x20008#64) ∧
    RegsPreserved [.x10,.x11,.x12,.x13,.x14] s t ∧ ∀ w,t.getMem w=s.getMem w := by
  refine ⟨checked.res.toState s, symRun_sound checked loaded s entry trivial, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · exact SymState.regsPreserved (by decide : regFilePreserved [.x10,.x11,.x12,.x13,.x14] checked.res.st.regs=true) s _
  · exact SymState.memEq_of_nil rfl s _

/-- The unsigned 119-bit bitmap held in two little-endian doublewords. -/
def bitmap (a b : Word) : Nat := a.toNat + 2^64*(b.toNat % 2^55)

private theorem hi_mask (b : Word) : ((b <<< 9) >>> 9).toNat = b.toNat % 2^55 := by
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  change b.toNat*512 % (2^55*512) / 512 = _
  rw [Nat.mul_mod_mul_right,Nat.mul_div_cancel _ (by decide)]

private theorem shiftZero (x : Word) (j : Nat) : x >>> j = 0#64 ↔ x.toNat<2^j := by
  rw [←BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_zero_iff_lt (by positivity)

private theorem predicate_zero (x : Word) : (if BitVec.ult 0#64 x then 1#64 else 0#64)=0#64 ↔ x=0#64 := by
  simp only [BitVec.ult_eq_decide,decide_eq_true_eq,BitVec.toNat_zero]
  by_cases hz : x.toNat=0
  · have he : x=0#64 := BitVec.eq_of_toNat_eq hz
    simp [he]
  · simp [show 0<x.toNat by omega,show x≠0#64 by intro he;subst x;contradiction]

theorem accepts (c a b : Word) : answer c a b=0#64 ↔ c.toNat≤119 ∧ bitmap a b < 2^c.toNat := by
  have all1 : (0xffffffffffffffff#64 : Word)=BitVec.allOnes 64 := rfl
  have all2 : (0#64)-(1#64)=BitVec.allOnes 64 := rfl
  have zero : (0#64)-(0#64)=(0#64) := rfl
  have hl : BitVec.ult c 64#64 = decide (c.toNat<64) := rfl
  have hu : BitVec.ult c 120#64 = decide (c.toNat<120) := rfl
  unfold answer
  simp only [BitVec.or_eq_zero_iff,predicate_zero,hl,hu,decide_eq_true_eq]
  by_cases invalid : 120≤c.toNat
  · rw [if_neg (by omega : ¬c.toNat<120)]
    simp [show ¬c.toNat≤119 by omega]
  rw [if_pos (by omega : c.toNat<120)]
  have fits : c.toNat≤119 := by omega
  simp only [BitVec.xor_self,true_and, fits]
  by_cases lower : c.toNat<64
  · rw [if_pos lower,all2,all1]
    simp only [BitVec.and_allOnes,BitVec.xor_self,BitVec.and_zero,BitVec.toNat_zero,Nat.zero_mod,
      BitVec.ushiftRight_zero,Nat.mod_eq_of_lt lower,shiftZero a c.toNat]
    rw [←BitVec.toNat_inj,hi_mask]
    have maxP : 2^c.toNat≤2^64 := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt lower)
    unfold bitmap
    change (a.toNat < 2 ^ c.toNat ∧ b.toNat % 2^55=0) ↔ _
    omega
  · rw [if_neg lower,zero,all1]
    simp only [BitVec.and_zero,BitVec.zero_xor,BitVec.and_allOnes,shiftZero,true_and]
    have hmod : c.toNat%64 = c.toNat-64 := by omega
    rw [hi_mask,hmod]
    have pow : 2^c.toNat=2^64*2^(c.toNat-64) := by rw [←Nat.pow_add];congr 1;omega
    rw [pow]
    unfold bitmap
    have := a.isLt
    omega

theorem final_compact {img : Image} (loaded : CodeAt img 0x2c40#64 code) (s : MachineState)
    (entry : s.pc=0x2c40#64) : ∃ t : MachineState, Steps img s 19 19 t ∧
    t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64) ∧
    (t.getReg .x10=0#64 ↔ (cursor s).toNat≤119 ∧
      bitmap (s.getMem 0x20000#64) (s.getMem 0x20008#64) < 2^(cursor s).toNat) ∧
    RegsPreserved [.x10,.x11,.x12,.x13,.x14] s t ∧ ∀ w,t.getMem w=s.getMem w := by
  obtain ⟨t,st,pc,ans,regs,mem⟩ := executed loaded s entry
  exact ⟨t,st,pc,ans ▸ accepts _ _ _,regs,mem⟩

#print axioms final_compact
#print axioms accepts
#print axioms executed
end ShrincsGolfCandidate.Bgs4.Machine.WidthFinal
