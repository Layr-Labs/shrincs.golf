import ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers
import ShrincsGolfCandidate.Caps2833.WirePackStartNodes

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WireBank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Machine.CommonSub F5Caps2833.Wire.RV
set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 8192

def slot (b i : Nat) : Word := .ofNat 64 (b+4*i)
def limb (n i : Nat) := n / 2^(32*i) % 2^32
def remAbove (n d i : Nat) := (n / 2^(32*i))%d

def BankAt (s : MachineState) (b limit n : Nat) :=
  ∀ i < limit,s.getWord32 (slot b i)=BitVec.ofNat 32 (limb n i)

def mixed (s : MachineState) (b limit n d count : Nat) :=
  ∀ i < limit,s.getWord32 (slot b i)=BitVec.ofNat 32 (limb (if i<count then n else n/d) i)
open private divmod_step_math from ShrincsGolfCandidate.F5_2871.Machine.SigCodecHelpers

/-- One high-to-low 32-bit division step. Its quotient fits one word. -/
theorem limb_step (n d i : Nat) (hd : 0<d) (cap : d<2^32) :
    let r := remAbove n d (i+1)
    let w := limb n i
    let x := r*2^32+w
    x<2^64 ∧ x/d=limb (n/d) i ∧ x%d=remAbove n d i ∧ x/d<2^32 := by
  intro r w x
  have rlt : r<d := Nat.mod_lt _ hd
  have wlt : w<2^32 := Nat.mod_lt _ (by decide)
  have xlt : x<d*2^32 := by dsimp [x];omega
  have ⟨q,rem⟩:=divmod_step_math n d i hd
  exact ⟨by omega,q,rem,Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using xlt)⟩

theorem packed_nat (r w : Nat) (rlt : r<2^32) (wlt : w<2^32) :
    (BitVec.ofNat 64 r <<< 32) ||| (BitVec.ofNat 32 w).zeroExtend 64 = BitVec.ofNat 64 (r*2^32+w) := by
  have w64 : (BitVec.ofNat 32 w).zeroExtend 64=BitVec.ofNat 64 w := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt wlt,Nat.mod_eq_of_lt (by omega : w<2^64)]
  rw [w64,BitVec.or_comm]
  simpa only [Nat.add_comm] using bv_or_shift_eq_add (a:=w) (b:=r) (k:=32) wlt (by decide) (by omega)
theorem minus_product (v d : Nat) (hv : v<2^64) :
    BitVec.ofNat 64 v-BitVec.ofNat 64 (v/d)*BitVec.ofNat 64 d=BitVec.ofNat 64 (v%d) := by
  rw [←BitVec.ofNat_mul]
  have divided := Nat.div_add_mod v d
  rw [Nat.mul_comm d (v/d)] at divided
  rw [bv_ofNat_sub (by omega : v/d*d≤v) hv]
  congr 1;omega

/-- During the quotient pass only one 32-bit limb changes. This holds for 18- and 19-limb groups. -/
theorem after_store (s t : MachineState) (b limit n d i : Nat) (al : b%8=0) (room : b<0xf00000)
    (cap : limit≤19) (hi : i<limit) (old : mixed s b limit n d (i+1))
    (upd : ∀ a,t.getMem a=(s.setWord32 (slot b i) (.ofNat 32 (limb (n/d) i))).getMem a) :
    mixed t b limit n d i ∧ MemEqOutside [(b,b+80)] s t := by
  constructor
  · intro j hj
    rw [getWord32_congr _ _ upd]
    by_cases h : j=i
    · subst j;rw [read_after_store32,if_neg (Nat.lt_irrefl i)]
    · have unchanged := scratch_other b i j al room (by omega) (by omega) (Ne.symm h) s (BitVec.ofNat 32 (limb (n/d) i))
      apply unchanged.trans
      by_cases less : j < i
      · simpa only [slot,if_pos less,if_pos (Nat.lt_succ_of_lt less)] using old j hj
      · have ge : ¬ (j < i+1) := by omega
        simpa only [slot,if_neg less,if_neg ge] using old j hj
  · intro a ha;rw [upd];exact scratch_store b i al room (by omega) s _ a ha
#print axioms after_store
end ShrincsGolfCandidate.Caps2833.WireBank
