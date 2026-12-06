import ShrincsGolfCandidate.Caps2833.WireEntryArithmetic
import ShrincsGolfCandidate.Caps2833.WireBounds
import ShrincsGolfCandidate.Caps2833.WireFields
import ShrincsGolfCandidate.Caps2833.Wire

set_option Elab.async false

section
namespace F5Caps2833.Wire.Limbs
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option exponentiation.threshold 4096

def little : List Nat → Nat
 | [] => 0
 | x::xs => x+B*little xs

def appendDigit (r : Nat) : List Nat → Nat → List Nat
 | [], c => if c=0 then [] else [c]
 | x::xs, c => let z := x*r+c
               z%B :: appendDigit r xs (z/B)

theorem append_value (r : Nat) (xs : List Nat) (c : Nat) :
    little (appendDigit r xs c)=little xs*r+c := by
  induction xs generalizing c with
  | nil => by_cases z : c=0 <;> simp [appendDigit,little,z]
  | cons x xs ih =>
    change (x*r+c)%B+B*little (appendDigit r xs ((x*r+c)/B))=(x+B*little xs)*r+c
    rw [ih]
    calc
      _ = ((x*r+c)%B+B*((x*r+c)/B))+B*(little xs*r) := by ring
      _ = _ := by rw [Nat.mod_add_div];ring

theorem append_limbs (r : Nat) (hr : r≤B) (xs : List Nat) (small : ∀ x∈xs,x<B) (c : Nat) (hc : c<r) :
    ∀ x∈appendDigit r xs c,x<B := by
  induction xs generalizing c with
  | nil =>
    by_cases z : c=0 <;> simp [appendDigit,z]
    omega
  | cons a xs ih =>
    have room := append_room hr (small a (by simp)) hc
    intro x h
    rcases (List.mem_cons.mp h) with h|h
    · rw [h];exact Nat.mod_lt _ (by decide)
    · exact ih (fun y hy=>small y (List.mem_cons_of_mem _ hy)) _ room.2 x h

def minimal : List Nat → Prop
 | [] => True
 | [x] => 0<x
 | _::y::xs => minimal (y::xs)

theorem magnitude (xs : List Nat) (h : minimal xs) (ne : xs≠[]) :
    B^(xs.length-1)≤little xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simpa [little,minimal] using (Nat.succ_le_of_lt h)
    | cons y ys =>
      have z := ih (by exact h) (by simp)
      have scale := Nat.mul_le_mul_left B z
      simp only [List.length_cons,Nat.add_sub_cancel] at *
      rw [pow_succ]
      change _≤x+B*little (y::ys)
      rw [Nat.mul_comm]
      omega

theorem nineteen (xs : List Nat) (h : minimal xs) (v : little xs<2^587) : xs.length≤19 := by
  by_contra! L
  have ne : xs≠[] := by intro e;rw [e] at L;contradiction
  have n:=magnitude xs h ne
  have powers : B^19≤B^(xs.length-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have cutoff : 2^587≤B^19 := by
    change 2^587≤(2^32)^19
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by decide)
  exact (not_lt_of_ge (cutoff.trans (powers.trans n))) v
#print axioms append_value
end F5Caps2833.Wire.Limbs
end

section
namespace F5Caps2833.Wire.Cost
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option exponentiation.threshold 4096
open F5Caps2833.Wire

/-- Count active base-2^32 places up to the actual inline buffer size. -/
def limbsAux (v : Nat) : Nat → Nat
 | 0 => 0
 | j+1 => limbsAux v j + (if 2^(32*j) ≤ v then 1 else 0)

def limbs (v : Nat) := limbsAux v 19
theorem limbsAux_mono {v w : Nat} (h : v≤w) (i : Nat) : limbsAux v i≤limbsAux w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [limbsAux]
    split <;> split <;> omega

def charge (v : Nat) : List Nat → Nat
 | [] => 0
 | r::rs => limbs v+charge (v/r) rs

def after (v : Nat) : List Nat → Nat
 | [] => v
 | r::rs => after (v/r) rs

theorem charge_mono (rs : List Nat) {v w : Nat} (h : v≤w) : charge v rs≤charge w rs := by
  induction rs generalizing v w with
  | nil => rfl
  | cons r rs ih => exact Nat.add_le_add (limbsAux_mono h 19) (ih (Nat.div_le_div_right h))

theorem after_mono (rs : List Nat) {v w : Nat} (h : v≤w) : after v rs≤after w rs := by
  induction rs generalizing v w with
  | nil => exact h
  | cons r rs ih => exact ih (Nat.div_le_div_right h)

def groups := List.replicate 18 (radix*radix)
def tail := List.replicate 14 (radix*radix) ++ [radix]
def qs (r : Bool) := (List.range 4).map (qHigh r)
def bs (r : Bool) := (List.range 4).map (bucket r)
theorem group_max : charge (2^545-1) groups=171 := by decide +kernel
theorem tail_max : charge (2^587-1) tail=182 := by decide +kernel
theorem after_tail_max : after (2^587-1) tail=350128283759945871803272289972314983837264345 := by decide +kernel

theorem local_heads (r : Bool) :
    let a := after (2^587-1) tail
    limbs a=5 ∧ charge a (qs r)=18 ∧ limbs (after a (qs r))=3 ∧ charge (after a (qs r)) (bs r)=10 := by
  cases r <;> decide +kernel

theorem visit_caps (r : Bool) (g : Fin 4 → Nat) (z : Nat) (ok : ∀ i,g i<2^545) (hz : z<2^587) :
    charge (g 0) groups+charge (g 1) groups+charge (g 2) groups+charge (g 3) groups+charge z tail≤866 ∧
    charge (after z tail) (qs r)≤18 ∧ charge (after (after z tail) (qs r)) (bs r)≤10 ∧
    limbs (after z tail)+4≤9 ∧ limbs (after (after z tail) (qs r))+4≤7 := by
  have gb (i : Fin 4) : charge (g i) groups≤171 := by
    rw [←group_max];apply charge_mono;have := ok i;omega
  have zle : z≤2^587-1 := by omega
  have tz := charge_mono tail zle
  rw [tail_max] at tz
  have bound := after_mono tail zle
  obtain ⟨a,b,c,d⟩:=local_heads r
  have hq := charge_mono (qs r) bound
  have hl := limbsAux_mono bound 19
  have next := after_mono (qs r) bound
  have hb := charge_mono (bs r) next
  have hl' := limbsAux_mono next 19
  change limbs _≤limbs _ at hl hl'
  rw [b] at hq;rw [a] at hl;rw [c] at hl';rw [d] at hb
  have a0:=gb 0;have a1:=gb 1;have a2:=gb 2;have a3:=gb 3
  exact ⟨by omega,hq,hb,by omega,by omega⟩
#print axioms visit_caps
end F5Caps2833.Wire.Cost
end

section
namespace F5Caps2833.Wire
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option exponentiation.threshold 24000

def saltGroup (r : Raw) : Nat := r.toNat/2^19897%2^545

theorem cross32 (r : Raw) (k : Nat) :
    (((r.extractLsb' k 64 >>> 57) ||| (r.extractLsb' (k+64) 64 <<< 7)).truncate 32)=
      r.extractLsb' (k+57) 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases sm : i<7
  · have A : 57+i<64 := by omega
    have B : ¬ (7≤ i) := by omega
    have C : k+(57+i)=(k+57)+i := by omega
    simp [BitVec.getLsbD_extractLsb',hi,sm,A,B,C,
      show i+57<64 by omega,show k+(i+57)=(k+57)+i by omega]
  · have A : ¬ (57+i<64) := by omega
    have B : 7≤ i := by omega
    have C : i-7<64 := by omega
    have D : k+64+(i-7)=k+57+i := by omega
    simp [BitVec.getLsbD_extractLsb',hi,sm,A,B,C,D,show ¬ (i+57<64) by omega]

theorem within32 (r : Raw) (k : Nat) :
    (r.extractLsb' k 64 >>> 25).truncate 32=r.extractLsb' (k+25) 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_extractLsb',hi,show i+25<64 by omega,show 25+i<64 by omega,
    show k+(i+25)=k+25+i by omega,show k+(25+i)=k+25+i by omega]

theorem last32 (r : Raw) (k : Nat) :
    (((r.extractLsb' k 64 >>> 25) &&& 1#64).truncate 32)=
      (r.extractLsb' (k+25) 1).zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases z : i=0
  · subst i;simp [BitVec.getLsbD_extractLsb']
  · have n1 : ¬i<1 := by omega
    have zero : (1#64).getLsbD i=false := by
      change (1 : Nat).testBit i=false
      cases i with
      | zero => contradiction
      | succ i => simp [Nat.testBit_succ]
    simp [BitVec.getLsbD_extractLsb',hi,n1,z,show i+25<64 by omega,
      show 25+i<64 by omega,zero]

end F5Caps2833.Wire
end
