import ShrincsGolfCandidate.Bgs4.Machine.WidthTailLoop
import ShrincsGolfCandidate.Bgs4.WidthBits

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base WidthBits
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

abbrev limb (g : Nat) : Word := BitVec.ofNat 64 g
abbrev upper (g : Nat) : Word := limb (g/2^64)

private theorem carry (g : Nat) : limb g >>> 63 = limb (g%2^64/2^63) := by
  apply BitVec.eq_of_toNat_eq
  simp only [limb,BitVec.toNat_ofNat,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  omega

theorem double_lo (g b : Nat) (hb : b<2) : (limb g <<< 1) ||| limb b = limb (b+2*g) := by
  have sh : limb g <<< 1 = limb (g <<< 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [limb,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_two_pow_shiftLeft_mod_two_pow]
  rw [sh,←BitVec.ofNat_or,←Nat.shiftLeft_add_eq_or_of_lt (i:=1) hb,Nat.shiftLeft_eq]
  congr 1;omega

theorem double_hi (g b : Nat) (hb : b<2) :
    (upper g <<< 1) ||| ((limb g >>> 63) &&& 1#64) = upper (b+2*g) := by
  let c := g%2^64/2^63
  have hc : c<2 := by dsimp [c];omega
  have e : c=0 ∨ c=1 := by omega
  have mask : limb c &&& 1#64=limb c := by rcases e with e | e <;> rw [e] <;> rfl
  rw [carry,mask,double_lo (g/2^64) c hc]
  unfold upper;congr 1;dsimp [c];omega

def observes (s : MachineState) (j : Nat) (bs : List Bool) (v : Nat) : Prop :=
  ∀ k (hk : k<bs.length), (narrow (j+k)).eval s=(if bs[k] then 1 else 0) ∧
    (rawBit (j+k)).eval s=limb (v/2^k%2)

theorem observes_tail {s j b bs v} (h : observes s j (b::bs) v) :
    observes s (j+1) bs (v/2) := by
  intro k hk
  have e := h (k+1) (by simp;omega)
  simpa only [List.getElem_cons_succ, Nat.div_div_eq_div_mul, pow_succ,
    Nat.mul_comm 2, Nat.add_assoc, Nat.add_comm 1] using e

theorem observes_head {s j b bs v} (h : observes s j (b::bs) v) :
    (narrow j).eval s=(if b then 1 else 0) ∧ (rawBit j).eval s=limb (v%2) := by
  obtain ⟨x,y⟩ := h 0 (by simp)
  rw [Nat.add_zero] at x
  change (narrow j).eval s=(if b then 1 else 0) at x
  exact ⟨x, by simpa using y⟩

theorem narrow_mem {s t : MachineState} (m : ∀ a,t.getMem a=s.getMem a) (i : Nat) :
    (narrow i).eval t=(narrow i).eval s := by
  simp only [narrow,byteExpr,E.eval,m]
theorem bit_mem {s t : MachineState} (m : ∀ a,t.getMem a=s.getMem a) (i : Nat) :
    (rawBit i).eval t=(rawBit i).eval s := by
  simp only [rawBit,byteExpr,E.eval,m]

structure Acc (s : MachineState) (g k : Nat) : Prop where
  low : s.getReg .x19=limb g
  high : s.getReg .x20=upper g
  count : s.getReg .x21=limb k
  dirty : s.getReg .x22=0

theorem advance {b : Bool} {v : Nat} {bs : List Bool} {i : Nat} {s t : MachineState}
    (state : Acc s (gather bs (v/2)) (lanes bs)) (post : AfterCell s t i)
    (good : clean (b::bs) v)
    (flag : (narrow i).eval s=(if b then 1 else 0))
    (bit : (rawBit i).eval s=limb (v%2)) : Acc t (gather (b::bs) v) (lanes (b::bs)) := by
  obtain ⟨lo,hi,ct,dt⟩ := state
  obtain ⟨_,_,_,_,hlo,hhi,hct,hdt,_,_⟩ := post
  have w : (wide i).eval s = (if b then 1#64 else 0#64) ^^^ 1#64 :=
    congrArg (fun x : Word => x ^^^ 1#64) flag
  change t.getReg .x19=(s.getReg .x19 <<< (((wide i).eval s).toNat%64)) ||| (rawBit i).eval s at hlo
  change t.getReg .x20=(s.getReg .x20 <<< (((wide i).eval s).toNat%64)) |||
    ((s.getReg .x19 >>> 63) &&& (wide i).eval s) at hhi
  change t.getReg .x21=s.getReg .x21+(wide i).eval s at hct
  change t.getReg .x22=s.getReg .x22 ||| ((rawBit i).eval s &&& (narrow i).eval s) at hdt
  rw [lo,w,bit] at hlo
  rw [hi,lo,w] at hhi
  rw [ct,w] at hct
  rw [dt,bit,flag] at hdt
  cases b with
  | false =>
    have ww : (0#64 ^^^ 1#64)=1#64 := rfl
    simp only [Bool.false_eq_true,↓reduceIte,ww] at hlo hhi hct hdt
    exact ⟨hlo.trans (double_lo _ _ (by omega)),hhi.trans (double_hi _ _ (by omega)),
      hct.trans (BitVec.ofNat_add_ofNat _ 1),by simpa using hdt⟩
  | true =>
    have z : v%2=0 := good.1
    simp only [↓reduceIte,BitVec.xor_self,BitVec.toNat_zero,Nat.zero_mod,
      BitVec.shiftLeft_zero,BitVec.and_zero,BitVec.or_zero,BitVec.add_zero,z] at hlo hhi hct hdt
    exact ⟨by simpa [limb,gather] using hlo,hhi,hct,by simpa [limb] using hdt⟩

#print axioms advance
end ShrincsGolfCandidate.Bgs4.Machine.WidthTail
