import ShrincsGolfCandidate.Caps2833.PacketSetupKeygenCode

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.PacketFields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open PacketModel PacketContract

set_option autoImplicit false
set_option maxHeartbeats 320000

def data (g : Nat) (ans : Nat→BitVec 256) (j k : Nat) : Word :=
  let lo:=plane ans 0 (lowWords g)
  let hi:=plane ans (lowWords g) (highWords g)
  BitVec.ofNat 64 (if k=0 then lo/2^(113*j)%2^64 else if k=1 then lo/2^(113*j+64)%2^49 else hi/radix^j%radix)

def exceptional (g : Nat) (ans : Nat→BitVec 256) : Prop :=
  plane ans (lowWords g) (highWords g)/radix^g=limit g
instance (g : Nat) (ans : Nat→BitVec 256) : Decidable (exceptional g ans):=inferInstanceAs (Decidable (_ = _))

theorem good (g j : Nat) (ans : Nat→BitVec 256) (h : ¬exceptional g ans) (k : Fin 3) :
    field (node g ans j) k.val=data g ans j k.val :=by
  let lo:=plane ans 0 (lowWords g)
  let high:=plane ans (lowWords g) (highWords g)
  have cut : lowRadix^j=2^(113*j):=by change ((2:Nat)^113)^j=_;exact (pow_mul 2 113 j).symm
  have shift : lo/2^(113*j+64)=lo/2^(113*j)/2^64 :=by rw [Nat.div_div_eq_div_mul,pow_add]
  have n : node g ans j=lo/2^(113*j)%2^113+2^113*(high/radix^j%radix) :=by
    unfold exceptional at h
    unfold node nodeOfPlanes;rw [if_neg h,cut]
  rw [n]
  have top := Nat.mod_lt (high/radix^j) (by decide : 0<radix)
  fin_cases k <;> simp only [data,field,Fin.val_zero,Fin.val_one,Fin.isValue,Nat.reduceEqDiff,if_true,if_false] <;> apply congrArg (BitVec.ofNat 64)
  · change (lo/2^(113*j)%2^113+2^113*(high/radix^j%radix))%2^64=lo/2^(113*j)%2^64
    omega
  · change (lo/2^(113*j)%2^113+2^113*(high/radix^j%radix))/2^64%2^49=lo/2^(113*j+64)%2^49
    rw [shift];omega
  · change (lo/2^(113*j)%2^113+2^113*(high/radix^j%radix))/2^113=high/radix^j%radix
    omega

theorem bad (g j : Nat) (ans : Nat→BitVec 256) (h : exceptional g ans) (k : Fin 3) :
    field (node g ans j) k.val=0 :=by
  unfold exceptional at h
  have n : node g ans j=0:=by unfold node nodeOfPlanes;rw [if_pos h]
  rw [n];fin_cases k <;> decide

theorem digit (g j : Nat) (ans : Nat→BitVec 256) :
  PacketLongDiv.value (PacketLongDiv.remain (PacketAlgorithm.input ans g) j)%radix=
    (data g ans j 2).toNat :=by
  have bounded:=PacketPlane.digits_lt (plane ans (lowWords g) (highWords g)) (8*highWords g)
  have value:=(PacketLongDiv.remain_spec (PacketAlgorithm.input ans g) bounded j).2
  rw [value,PacketAlgorithm.input,PacketPlane.high_input g ans]
  change _=((plane ans (lowWords g) (highWords g)/radix^j%radix)%2^64)
  have top:=Nat.mod_lt (plane ans (lowWords g) (highWords g)/radix^j) (by decide : 0<radix)
  change _<36079 at top
  omega

private theorem shrinks (xs : List Nat) : (xs.dropWhile (· == 0)).length≤xs.length :=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    by_cases h : x=0
    · subst x;simp only [List.dropWhile,beq_self_eq_true,List.length_cons];omega
    · have h' : (x==0)=false:=by simp [h]
      simp only [List.dropWhile,h',le_refl]

theorem width (xs : List Nat) (j : Nat) : (PacketLongDiv.remain xs j).length≤xs.length :=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    unfold PacketLongDiv.remain
    exact (shrinks _).trans ((le_of_eq (PacketLongDiv.pass_length _ _)).trans ih)

#print axioms good
#print axioms digit
end ShrincsGolfCandidate.Caps2833.PacketFields
