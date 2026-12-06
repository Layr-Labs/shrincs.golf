import Mathlib.Tactic
import Lean
import Init.Data.BitVec.Lemmas

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.PacketModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option exponentiation.threshold 16384

abbrev radix : Nat := 36079
abbrev lowRadix : Nat := 2^113
abbrev limbBase : Nat := 2^32
abbrev magic : Nat := 0xe881b4dbb4d0cebd

def lowWords (g : Nat) := if g=512 then 226 else if g=44 then 20 else 131

def highWords (g : Nat) := if g=512 then 32 else if g=44 then 4 else 19

/-- Oracle answer zero is the least significant 256-bit word on the physical tape. -/
def plane (answer : Nat → BitVec 256) (first : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => plane answer first n + (answer (first+n)).toNat * 2^(256*n)

def limit (g : Nat) := 2^(256*highWords g) / radix^g

def nodeOfPlanes (g low high j : Nat) : Nat :=
  if high / radix^g = limit g then 0 else
    low / lowRadix^j % lowRadix + lowRadix * (high / radix^j % radix)

def node (g : Nat) (answer : Nat → BitVec 256) (slot : Nat) :=
  nodeOfPlanes g (plane answer 0 (lowWords g)) (plane answer (lowWords g) (highWords g)) slot

theorem nodeOfPlanes_lt (g low high j : Nat) : nodeOfPlanes g low high j < lowRadix * radix := by
  unfold nodeOfPlanes; split
  · decide
  · have hL := Nat.mod_lt (low / lowRadix^j) (by decide : 0 < lowRadix)
    have hR := Nat.mod_lt (high / radix^j) (by decide : 0 < radix)
    dsimp only [lowRadix,radix] at *; omega

theorem node_lt (g : Nat) (answer : Nat → BitVec 256) (slot : Nat) : node g answer slot < lowRadix * radix :=
  nodeOfPlanes_lt _ _ _ _

theorem threshold_constants : ((limit 512).log2 / 32 + 1, (limit 44).log2 / 32 + 1, (limit 296).log2 / 32 + 1) = (14,12,12) := by decide +kernel

/-- Exact reciprocal used by the MULHU followed by logical shift right by 15. -/
theorem magic_div (v : Nat) (hv : v < radix*limbBase) : (v*magic / 2^64) / 2^15 = v / radix := by
  dsimp only [magic,radix,limbBase] at *
  rw [Nat.div_div_eq_div_mul]
  omega

theorem limb_step (carry digit : Nat) (hc : carry < radix) (hd : digit < limbBase) :
    let v := carry*limbBase+digit
    let q := (v*magic / 2^64) / 2^15
    q = v/radix ∧ v-q*radix = v%radix ∧ q < limbBase ∧ v < 2^64 := by
  dsimp only
  have hv : carry*limbBase+digit < radix*limbBase := by dsimp only [radix,limbBase] at *; omega
  rw [magic_div _ hv]
  refine ⟨rfl,?_,?_,?_⟩ <;> dsimp only [radix,limbBase] at * <;> omega

#print axioms node_lt
#print axioms magic_div
#print axioms limb_step
end ShrincsGolfCandidate.Caps2833.PacketModel
end

section

namespace ShrincsGolfCandidate.Caps2833.PacketBits
open PacketModel
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- The extra ninth-byte instruction restores bits lost by the narrow RV64 shift. -/
theorem ninth_byte (low high shift : Nat) (hs : 0<shift) (hs' : shift<8) :
  ((low / 2^shift) + high*2^(64-shift)) % 2^64 = ((low+2^64*high)/2^shift) % 2^64 := by
  have p : 2^64 = 2^(64-shift)*2^shift := by rw [←pow_add];congr 1;omega
  conv_rhs => rw [p]
  rw [show 2^(64-shift)*2^shift*high = (high*2^(64-shift))*2^shift by ac_rfl]
  rw [Nat.add_mul_div_right _ _ (by positivity),←p]

/-- Consuming k bytes and shifting b bits equals shifting the tape by 8k+b. -/
theorem low_at (raw k b width : Nat) (hw : width+b ≤ 64) :
    ((raw / 2^(8*k))%2^64 / 2^b) % 2^width = raw / 2^(8*k+b) % 2^width := by
  have hsub : b ≤ 64 := by omega
  have dvd : 2^width ∣ 2^(64-b) := Nat.pow_dvd_pow _ (by omega)
  have fac : 2^64 = 2^(64-b)*2^b := by rw [←pow_add];congr 1;omega
  rw [fac,Nat.mod_mul_left_div_self (raw / 2^(8*k)) (2^b) (2^(64-b)),Nat.mod_mod_of_dvd _ dvd,Nat.div_div_eq_div_mul,←pow_add]

def chunk (raw w i : Nat) := raw / 2^(w*i) % 2^w

theorem split113 (u : Nat) :
  u%2^64 + 2^64*((u/2^64)%2^49) = u % 2^113 := by
  rw [show (2^113:Nat) = 2^64 * 2^49 by decide,Nat.mod_mul]

/-- If all c 32-bit limbs represent the quotient, the exceptional physical comparison is exact. -/
theorem full_plane (g high : Nat) (hh : high < 2^(256*highWords g)) :
    high / radix^g ≤ limit g := Nat.div_le_div_right (Nat.le_of_lt hh)

theorem no_other_fallback (g high : Nat) (hh : high < 2^(256*highWords g)) :
    high/radix^g ≠ limit g ↔ high/radix^g < limit g := by
  have := full_plane g high hh; omega

#print axioms ninth_byte
#print axioms low_at
end ShrincsGolfCandidate.Caps2833.PacketBits
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketNineFacts
set_option autoImplicit false
theorem mask : ∀ j:Fin 8, ((((BitVec.ofNat 64 j.val+71#64) &&& 72#64) != 72#64))=decide (j.val=0) :=by decide +kernel
theorem shiftR : ∀ j:Fin 8,(BitVec.ofNat 64 j.val).toNat%64=j.val :=by decide +kernel
theorem shiftL : ∀ j:Fin 8,j.val≠0→(((0#32-(BitVec.ofNat 64 j.val).truncate 32).signExtend 64).toNat%64)=64-j.val :=by decide +kernel
end ShrincsGolfCandidate.Caps2833.PacketNineFacts
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketTape
open PacketModel
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem plane_lt (ans : Nat→BitVec 256) (first n : Nat) : plane ans first n<2^(256*n) := by
  induction n with
  | zero=>exact Nat.zero_lt_one
  | succ n ih=>
    rw [plane, Nat.mul_succ,pow_add]
    have hb : (ans (first+n)).toNat+1≤2^256 := (ans _).isLt
    calc
      _ < 2^(256*n)+(ans (first+n)).toNat*2^(256*n) := Nat.add_lt_add_right ih _
      _ = 2^(256*n)*((ans (first+n)).toNat+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb

/-- Appending higher bits leaves every complete earlier field unchanged. -/
theorem below (low high w offset endAt : Nat) (inside : offset+w≤endAt) :
  ((low+high*2^endAt)/2^offset)%2^w = (low/2^offset)%2^w := by
  have p : 2^endAt=2^(endAt-offset-w)*2^w*2^offset := by rw [←pow_add,←pow_add];congr 1;omega
  rw [p,show high*(2^(endAt-offset-w)*2^w*2^offset)=(high*2^(endAt-offset-w)*2^w)*2^offset by ac_rfl,
    Nat.add_mul_div_right _ _ (by positivity),Nat.add_mul_mod_self_right]

/-- Every field above a complete low plane is taken from the appended answer. -/
theorem above (low high offset endAt : Nat) (inside : low<2^endAt) :
    (low+high*2^endAt)/2^(endAt+offset) = high/2^offset := by
  rw [pow_add,←Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt inside,Nat.zero_add]

/-- Read a w-bit aligned element of an arbitrary chronological packet tape. -/
theorem field (ans : Nat→BitVec 256) (first n w k j : Nat) (wpos : 0<w) (kpos : 0<k)
    (width : w*k=256) (inside : j<k*n) :
    plane ans first n / 2^(w*j) % 2^w = (ans (first+j/k)).toNat /2^(w*(j%k)) %2^w := by
  induction n with
  | zero=>simp at inside
  | succ n ih=>
    rw [plane]
    by_cases earlier : j<k*n
    · have h : w*(j+1)≤w*(k*n) := Nat.mul_le_mul_left _ earlier
      rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,width] at h
      rw [below _ _ _ _ _ h,ih earlier]
    · have kdiv : j/k=n := by
        apply Nat.le_antisymm
        · apply Nat.le_of_lt_succ;exact (Nat.div_lt_iff_lt_mul kpos).2 (by simpa [Nat.mul_comm] using inside)
        · exact (Nat.le_div_iff_mul_le kpos).2 (by simpa [Nat.mul_comm] using Nat.le_of_not_gt earlier)
      have add : w*j=256*n+w*(j%k) := calc
        _ = w*(k*(j/k)+j%k) := by rw [Nat.div_add_mod]
        _ = _ := by rw [kdiv,Nat.mul_add,←Nat.mul_assoc,width]
      rw [add,above _ _ _ _ (plane_lt ..),kdiv]

theorem byte (ans : Nat→BitVec 256) (first n j : Nat) (inside : j<32*n) :
 plane ans first n /2^(8*j)%256 = (ans (first+j/32)).toNat/2^(8*(j%32))%256 :=
  field ans first n 8 32 j (by decide) (by decide) (by decide) inside

theorem limb (ans : Nat→BitVec 256) (first n j : Nat) (inside : j<8*n) :
 plane ans first n /2^(32*j)%2^32 = (ans (first+j/8)).toNat/2^(32*(j%8))%2^32 :=
  field ans first n 32 8 j (by decide) (by decide) (by decide) inside

#print axioms byte
#print axioms limb
end ShrincsGolfCandidate.Caps2833.PacketTape
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketTrimFacts
set_option autoImplicit false
theorem test_signed (x : BitVec 32) : (x.signExtend 64 = 0) ↔ x.toNat=0 := by
  constructor
  · intro h
    have equality : x.toInt = (0#32).toInt :=
      ((BitVec.toInt_signExtend_of_le (x:=x) (by decide : 32≤64)).symm.trans (congrArg BitVec.toInt h))
    exact congrArg BitVec.toNat (BitVec.eq_of_toInt_eq equality)
  · intro h
    have z : x=0 := BitVec.eq_of_toNat_eq h
    rw [z];rfl

private theorem finite_count : ∀ i : Fin 256,
    ((BitVec.ofNat 64 (i.val+2)).truncate 32+0xffffffff#32).signExtend 64=BitVec.ofNat 64 (i.val+1) := by
  decide +kernel

theorem sub_count (n : Nat) (size : n+1≤256) :
  ((BitVec.ofNat 64 (n+2)).truncate 32+0xffffffff#32).signExtend 64=BitVec.ofNat 64 (n+1) :=
  finite_count ⟨n,by omega⟩

theorem sub_off (n : Nat) : BitVec.ofNat 64 (4*(n+1))+0xfffffffffffffffc#64=BitVec.ofNat 64 (4*n) :=by
  rw [show 4*(n+1)=4*n+4 by omega,BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _
end ShrincsGolfCandidate.Caps2833.PacketTrimFacts
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketWindow
open PacketBits
set_option autoImplicit false
set_option maxHeartbeats 350000

def byte (raw index : Nat) := raw/256^index%256
def gather (readByte : Nat→Nat) (start : Nat) : Nat→Nat
| 0=>0
| n+1=>gather readByte start n+256^n*readByte (start+n)

theorem gather_eq (raw start n : Nat) : gather (byte raw) start n=raw/256^start%256^n :=by
  induction n with
  | zero=>exact (Nat.mod_one _).symm
  | succ n ih=> rw [gather,ih,pow_succ,Nat.mod_mul,byte,pow_add,Nat.div_div_eq_div_mul]

private theorem div_pow (raw a b : Nat) : raw/2^a/2^b=raw/2^(a+b) :=by rw [Nat.div_div_eq_div_mul,pow_add]
private theorem pow256 (n : Nat) : (256:Nat)^n=2^(8*n) :=by change ((2:Nat)^8)^n=2^(8*n); exact (pow_mul 2 8 n).symm

/-- The nonaligned ninth byte is only needed for a 64-bit destination. -/
theorem low64 (raw start shift : Nat) (hs : shift<8) :
  (if shift=0 then gather (byte raw) start 8 else
     (gather (byte raw) start 8/2^shift+byte raw (start+8)*2^(64-shift))%2^64) =
  raw/2^(8*start+shift)%2^64 :=by
  have nine := gather_eq raw start 9
  change gather (byte raw) start 8 + 2^64*byte raw (start+8) = _ at nine
  by_cases z : shift=0
  · subst shift;simp [gather_eq,pow256]
  · rw [if_neg z,ninth_byte _ _ _ (by omega) hs,nine,pow256 start]
    change ((raw/2^(8*start)%2^72)/2^shift)%2^64=_
    have rem := Nat.mod_mul_left_div_self (raw/2^(8*start)) (2^shift) (2^(72-shift))
    have prod : 2^(72-shift)*2^shift=2^72 :=by rw [←pow_add];congr 1;omega
    rw [←prod,rem,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (show 64≤72-shift by omega)),div_pow]

/-- Seven bytes always contain the following 49-bit field. -/
theorem high49 (raw start shift : Nat) (hs : shift<8) :
  gather (byte raw) (start+8) 7/2^shift%2^49 = raw/2^(8*start+shift+64)%2^49 :=by
  rw [gather_eq,pow256 (start+8)]
  change ((raw/2^(8*(start+8))%2^56)/2^shift)%2^49=_
  have factor : 2^(56-shift)*2^shift=2^56 :=by rw [←pow_add];congr 1;omega
  rw [←factor,Nat.mod_mul_left_div_self,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (show 49≤56-shift by omega)),div_pow,
     show 8*(start+8)+shift=8*start+shift+64 by omega]

/-- The real conditional AND/compare that gates the ninth input byte. -/
theorem ninth_test (j : Fin 8) : (((BitVec.ofNat 64 j.val+71#64) &&& 72#64)=72#64) ↔ j.val≠0 :=by
  fin_cases j <;> decide

/-- For every real group slot, the first and second reads fit in the padded low plane. -/
theorem ranges (g j : Nat) (ok : g=512 ∨ g=44 ∨ g=296) (hj : j<g) :
  let shift := 113*j%8
  let start := 113*j/8
  start+15≤32*PacketModel.lowWords g ∧ shift<8 ∧ 8*start+shift=113*j := by
  dsimp only
  rcases ok with rfl|rfl|rfl <;> simp only [PacketModel.lowWords] <;> norm_num <;> omega

#print axioms low64
#print axioms high49
#print axioms ranges
end ShrincsGolfCandidate.Caps2833.PacketWindow
end
