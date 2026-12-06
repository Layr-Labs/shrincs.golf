import Init.Data.BitVec.Lemmas
import Lean.Elab.Tactic.Omega
import Init.Data.Nat.Mod
import Mathlib.Tactic
import ShrincsGolfCandidate.Caps2833.PacketModel
import Init.Data.Nat.Lemmas
import Mathlib.Data.Nat.Choose.Sum

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WireSaltStart
set_option autoImplicit false
set_option maxHeartbeats 60000

theorem sp_math (sp : BitVec 64) (al : sp.toNat%16=0) (lo : 0xc00000≤sp.toNat) (hi : sp.toNat≤0xe00000) :
    let b:=sp.toNat-80
    (sp+0xffffffffffffffb0#64)=BitVec.ofNat 64 b ∧ b%8=0 ∧ 0x3000≤b ∧ b<0xf00000 := by
  let b:=sp.toNat-80
  have restore : b+80=sp.toNat := Nat.sub_add_cancel (Nat.le_trans (by decide) lo)
  have al8 : sp.toNat%8=0 := by rw [←Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16),al]
  have even : b%8=0 := by
    rw [←restore,Nat.add_mod] at al8
    simpa only [show 80%8=0 from rfl, Nat.add_zero, Nat.mod_mod] using al8
  refine ⟨?_,even,by omega,by omega⟩
  have rep : sp=BitVec.ofNat 64 (b+80) := by rw [restore,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  calc
    sp+0xffffffffffffffb0#64 = BitVec.ofNat 64 (b+80)+0xffffffffffffffb0#64 := congrArg (·+0xffffffffffffffb0#64) rep
    _ = BitVec.ofNat 64 b+(80#64+0xffffffffffffffb0#64) := by rw [BitVec.ofNat_add,BitVec.add_assoc]
    _ = BitVec.ofNat 64 b := BitVec.add_zero _
end ShrincsGolfCandidate.Caps2833.WireSaltStart
end

section
namespace F5Caps2833.Wire.Pass
set_option autoImplicit false
abbrev B : Nat := 2^32
abbrev R : Nat := 36079

def foldBase (base radix : Nat) (xs : Nat → Nat) : Nat → Nat → Nat
  | 0, c => c
  | j+1, c => foldBase base radix xs j ((c*base+xs j)%radix)

def valueBase (base : Nat) (xs : Nat → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => xs j * base^j + valueBase base xs j

abbrev fold := foldBase B R
abbrev value := valueBase B
end F5Caps2833.Wire.Pass
end

section
namespace F5Caps2833.Wire.Pass
set_option autoImplicit false
set_option maxHeartbeats 40000
set_option maxRecDepth 1024

theorem fold_succ (xs : Nat→Nat) (n c : Nat) :
    fold xs (n+1) c=fold xs n ((c*B+xs n)%R) := by
  exact foldBase.eq_2 B R xs c n

theorem join_fees (a n : Nat) : a+a*n=a*(n+1) := by
  rw [Nat.mul_succ,Nat.add_comm]
end F5Caps2833.Wire.Pass
end

section
namespace F5Caps2833.Wire.Radix
set_option autoImplicit false

def pack (rad dig : Nat → Nat) : Nat → Nat
 | 0 => 0
 | k+1 => dig 0 + rad 0 * pack (fun i => rad (i+1)) (fun i => dig (i+1)) k

def volume (rad : Nat → Nat) : Nat → Nat
 | 0 => 1
 | k+1 => rad 0 * volume (fun i => rad (i+1)) k

def digit (rad : Nat → Nat) (v : Nat) : Nat → Nat
 | 0 => v % rad 0
 | i+1 => digit (fun j => rad (j+1)) (v/rad 0) i

theorem pack_bound {n : Nat} (rad dig : Nat → Nat) (ok : ∀ i<n, dig i<rad i) :
    pack rad dig n < volume rad n := by
  induction n generalizing rad dig with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    have h0 := ok 0 (Nat.zero_lt_succ _)
    have h := ih (fun i=>rad (i+1)) (fun i=>dig (i+1)) (fun i hi=>ok (i+1) (by omega))
    have m := Nat.mul_le_mul_left (rad 0) h
    rw [Nat.mul_succ] at m
    simp only [pack,volume]; omega

theorem digit_pack {n i : Nat} (rad dig : Nat → Nat) (ok : ∀ j<n, dig j<rad j) (hi : i<n) :
    digit rad (pack rad dig n) i = dig i := by
  induction n generalizing i rad dig with
  | zero => omega
  | succ n ih =>
    have h := ok 0 (by omega)
    have hr : 0 < rad 0 := by omega
    cases i with
    | zero => simp [pack,digit,Nat.mod_eq_of_lt h]
    | succ i =>
      simp only [pack,digit,Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt h,Nat.zero_add]
      exact ih (fun j=>rad (j+1)) (fun j=>dig (j+1)) (fun j hj=>ok (j+1) (by omega)) (by omega)

theorem volume_const (r n : Nat) : volume (fun _=>r) n = r^n := by
  induction n with
  | zero => rfl
  | succ n ih => change r * volume (fun _=>r) n = _; rw [ih,pow_succ, Nat.mul_comm]

theorem digit_lt (rad : Nat → Nat) (v i : Nat) (h : 0 < rad i) : digit rad v i < rad i := by
  induction i generalizing v rad with
  | zero => exact Nat.mod_lt _ h
  | succ i ih => exact ih (fun j=>rad (j+1)) (v/rad 0) h

/-- Concatenation of two unsigned regions, less significant first. -/
def join (base low high : Nat) := low+base*high

theorem low_join (b l h : Nat) (hl : l<b) : join b l h % b = l := by
  simp [join,Nat.mod_eq_of_lt hl]

theorem high_join (b l h : Nat) (hl : l<b) : join b l h / b = h := by
  simp [join,Nat.add_mul_div_left _ _ (by omega : 0<b),Nat.div_eq_of_lt hl]

theorem join_bound (b l h cap : Nat) (hl : l<b) (hh : h<cap) : join b l h < b*cap := by
  have m := Nat.mul_le_mul_left b hh
  rw [Nat.mul_succ] at m
  unfold join; omega
end F5Caps2833.Wire.Radix
end

section
namespace F5Caps2833.Wire.Limbs
set_option autoImplicit false
abbrev B : Nat := 2^32

def val : List Nat → Nat
 | [] => 0
 | x::xs => x*B^xs.length + val xs

def pop (rad : Nat) : List Nat → Nat → List Nat × Nat
 | [], c => ([],c)
 | x::xs, c =>
   let z := B*c+x
   let q := pop rad xs (z%rad)
   (z/rad::q.1,q.2)

theorem limb_room {r x c : Nat} (hr : 0<r) (hb : r≤B) (hx : x<B) (hc : c<r) :
    B*c+x < 2^64 ∧ (B*c+x)/r<B ∧ (B*c+x)%r<r := by
  have carry : B*(c+1)≤B*r := Nat.mul_le_mul_left _ hc
  have limit : B*r≤B*B := Nat.mul_le_mul_left _ hb
  have z : B*c+x < B*r := by rw [Nat.mul_succ] at carry; omega
  exact ⟨z.trans_le limit, (Nat.div_lt_iff_lt_mul hr).2 z,Nat.mod_lt _ hr⟩

theorem pop_correct {r : Nat} (hr : 0<r) (hb : r≤B) (xs : List Nat) (c : Nat)
    (hc : c<r) (hx : ∀ x∈xs,x<B) :
    let out := pop r xs c
    out.1.length=xs.length ∧ (∀ x∈out.1,x<B) ∧ out.2<r ∧
      val out.1*r+out.2=c*B^xs.length+val xs := by
  induction xs generalizing c with
  | nil => simpa [pop,val] using hc
  | cons x xs ih =>
    let z := B*c+x
    have room := limb_room hr hb (hx x (by simp)) hc
    obtain ⟨len,within,bnd,eq⟩ := ih (z%r) room.2.2 (fun u hu=>hx u (List.mem_cons_of_mem _ hu))
    refine ⟨by simpa only [pop,List.length_cons,z] using congrArg (·+1) len,?_,bnd,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with H|H
      · exact H ▸ room.2.1
      · exact within u H
    · change (z/r*B^(pop r xs (z%r)).1.length+val (pop r xs (z%r)).1)*r+
        (pop r xs (z%r)).2=c*B^(xs.length+1)+(x*B^xs.length+val xs)
      rw [len]
      calc
        _ = (r*(z/r))*B^xs.length+(val (pop r xs (z%r)).1*r+(pop r xs (z%r)).2) := by ring
        _ = (r*(z/r)+z%r)*B^xs.length+val xs := by rw [eq]; ring
        _ = _ := by rw [Nat.div_add_mod,pow_succ]; dsimp [z]; ring

theorem pop_divmod {r : Nat} (hr : 0<r) (hb : r≤B) (xs : List Nat) (hx : ∀ x∈xs,x<B) :
    val (pop r xs 0).1=val xs/r ∧ (pop r xs 0).2=val xs%r := by
  obtain ⟨_,_,bound,eq⟩ := pop_correct hr hb xs 0 hr hx
  simp only [Nat.zero_mul,Nat.zero_add] at eq
  have e : val xs = (pop r xs 0).2 + r*val (pop r xs 0).1 := by rw [←eq]; ring
  constructor
  · rw [e,Nat.add_mul_div_left _ _ hr,Nat.div_eq_of_lt bound,Nat.zero_add]
  · rw [e,Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]

theorem double_pop (v n : Nat) (hn : 0<n) :
    v%(n*n)%n=v%n ∧ v%(n*n)/n=v/n%n ∧ v/(n*n)=v/n/n := by
  refine ⟨Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),?_,(Nat.div_div_eq_div_mul _ _ _).symm⟩
  rw [Nat.mod_mul_left_div_self]

theorem append_room {r limb carry : Nat} (hr : r≤B) (hw : limb<B) (hc : carry<r) :
    limb*r+carry<2^64 ∧ (limb*r+carry)/B<r := by
  have z : (limb+1)*r≤B*r := Nat.mul_le_mul_right _ hw
  rw [Nat.succ_mul] at z
  have z' : limb*r+carry<B*r := by omega
  have maxv : B*r≤B*B := Nat.mul_le_mul_left _ hr
  exact ⟨z'.trans_le maxv,(Nat.div_lt_iff_lt_mul (by decide : 0<B)).2 (by simpa only [Nat.mul_comm] using z')⟩
end F5Caps2833.Wire.Limbs
end

section

namespace ShrincsGolfCandidate.Caps2833.PacketLongDiv
open PacketModel
set_option autoImplicit false

/-- Limbs are visited most significant first by the physical in-place loop. -/
def value : List Nat → Nat
  | [] => 0
  | x::xs => x*limbBase^xs.length + value xs

def pass : List Nat → Nat → List Nat × Nat
  | [],c => ([],c)
  | x::xs,c =>
    let v := c*limbBase+x
    let qr := pass xs (v%radix)
    (v/radix :: qr.1, qr.2)

theorem pass_length (xs : List Nat) (c : Nat) : (pass xs c).1.length=xs.length := by
  induction xs generalizing c with
  | nil=>rfl
  | cons x xs ih=>simp only [pass,List.length_cons,ih]

private theorem same_value (xs : List Nat) : value xs=F5Caps2833.Wire.Limbs.val xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [value,F5Caps2833.Wire.Limbs.val,ih]

private theorem same_pass (xs : List Nat) (c : Nat) : pass xs c=F5Caps2833.Wire.Limbs.pop radix xs c := by
  induction xs generalizing c with
  | nil=>rfl
  | cons x xs ih=>
    simp only [pass,F5Caps2833.Wire.Limbs.pop,ih]
    rw [Nat.mul_comm c limbBase]

theorem pass_spec (xs : List Nat) (c : Nat) (hc : c<radix) (hb : ∀ x∈xs,x<limbBase) :
  let out := pass xs c
  out.1.length = xs.length ∧ (∀ q∈out.1,q<limbBase) ∧ out.2<radix ∧
  value out.1 * radix + out.2 = c*limbBase^xs.length + value xs := by
  simpa only [same_pass,same_value] using F5Caps2833.Wire.Limbs.pop_correct (r:=radix) (by decide) (by decide) xs c hc hb

theorem pass_divmod (xs : List Nat) (hb : ∀ x∈xs,x<limbBase) :
    value (pass xs 0).1 = value xs/radix ∧ (pass xs 0).2 = value xs%radix := by
  simpa only [same_pass,same_value] using F5Caps2833.Wire.Limbs.pop_divmod (r:=radix) (by decide) (by decide) xs hb

theorem trim_zeros (xs : List Nat) : value (xs.dropWhile (· == 0)) = value xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x=0
    · subst x; simpa [value] using ih
    · have hzero : (x == 0) = false := by simp [h]
      simp only [List.dropWhile,hzero]

/-- Successive in-place passes emit successive radix digits for an arbitrary tape. -/
def remain (xs : List Nat) : Nat → List Nat
  | 0 => xs
  | n+1 => ((pass (remain xs n) 0).1).dropWhile (· == 0)

theorem remain_spec (xs : List Nat) (hb : ∀ x∈xs,x<limbBase) (n : Nat) :
    (∀ x∈remain xs n,x<limbBase) ∧ value (remain xs n) = value xs/radix^n := by
  induction n with
  | zero => simpa [remain] using hb
  | succ n ih =>
    obtain ⟨well,quot⟩ := ih
    have q := pass_spec (remain xs n) 0 (by decide) well
    constructor
    · intro x hx
      exact q.2.1 x (List.dropWhile_subset (fun x : Nat=>x == 0) hx)
    · rw [remain, trim_zeros, (pass_divmod _ well).1,quot,Nat.div_div_eq_div_mul,pow_succ]

theorem emitted_digit (xs : List Nat) (hb : ∀ x∈xs,x<limbBase) (n : Nat) :
    (pass (remain xs n) 0).2 = value xs/radix^n%radix := by
  have h := remain_spec xs hb n
  rw [(pass_divmod _ h.1).2,h.2]

#print axioms emitted_digit
end ShrincsGolfCandidate.Caps2833.PacketLongDiv
end

section
namespace ShrincsGolfCandidate.Caps2833.PacketPlane
open PacketModel PacketLongDiv
set_option autoImplicit false
set_option maxHeartbeats 600000

def digits (raw : Nat) : Nat → List Nat
| 0=>[]
| n+1=> raw / limbBase^n % limbBase :: digits raw n

@[simp] theorem digits_length (raw n : Nat) : (digits raw n).length=n := by
  induction n with | zero=>rfl | succ n ih=>simp [digits,ih]

theorem digits_lt (raw n : Nat) : ∀ x∈digits raw n,x<limbBase := by
  induction n with
  | zero=>simp [digits]
  | succ n ih=>intro x hx; rcases List.mem_cons.mp hx with e|e; subst x; exact Nat.mod_lt _ (by decide); exact ih _ e

theorem digits_value (raw n : Nat) : value (digits raw n)=raw%limbBase^n := by
  induction n with
  | zero=>simp [digits,value,Nat.mod_one]
  | succ n ih=>
    rw [digits,value,digits_length,ih,pow_succ,Nat.mod_mul]
    ac_rfl

theorem data_plane_lt (ans : Nat→BitVec 256) (first n : Nat) : plane ans first n<2^(256*n) := by
  induction n with
  | zero=>exact Nat.zero_lt_one
  | succ n ih=>
    rw [plane, Nat.mul_succ,pow_add]
    have hb : (ans (first+n)).toNat+1≤2^256 := (ans _).isLt
    calc
      _ < 2^(256*n)+(ans (first+n)).toNat*2^(256*n) := Nat.add_lt_add_right ih _
      _ = 2^(256*n)*((ans (first+n)).toNat+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb

theorem physical_width (n : Nat) : limbBase^(8*n)=2^(256*n) := by
  unfold limbBase;rw [←pow_mul];congr 1;omega

theorem high_input (g : Nat) (ans : Nat→BitVec 256) :
  let raw := plane ans (lowWords g) (highWords g)
  value (digits raw (8*highWords g))=raw := by
  dsimp only;rw [digits_value,physical_width,Nat.mod_eq_of_lt (data_plane_lt ..)]

/-- The used-limb count check is valid because the machine strips all leading zero limbs. -/
def normalized : List Nat → Prop | []=>True | x::_=>0<x

theorem value_lt_pow (xs : List Nat) (hx : ∀ x∈xs,x<limbBase) : value xs < limbBase^xs.length := by
  induction xs with
  | nil=>decide
  | cons x xs ih=>
    have a:=hx x (by simp)
    have b:=ih (fun u hu=>hx u (by simp [hu]))
    simp only [value,List.length_cons,pow_succ]
    calc
      _ < x*limbBase^xs.length+limbBase^xs.length := Nat.add_lt_add_left b _
      _ = limbBase^xs.length*(x+1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ a

theorem head_lower (x : Nat) (xs : List Nat) (h : 0<x) : limbBase^xs.length ≤ value (x::xs) := by
  exact Nat.le_trans (by simpa using Nat.mul_le_mul_right (limbBase^xs.length) h) (Nat.le_add_right _ _)

theorem trim_normalized (xs : List Nat) : normalized (xs.dropWhile (· == 0)) := by
  induction xs with
  | nil=>trivial
  | cons x xs ih=>
    by_cases h : x=0
    · subst x;simpa using ih
    · have nz : (x == 0)=false :=by simp [h]
      simpa only [List.dropWhile,nz,normalized] using (Nat.pos_of_ne_zero h)

theorem norm_length {xs ys : List Nat} (nx : normalized xs) (ny : normalized ys)
  (bx : ∀ x∈xs,x<limbBase) (by' : ∀ y∈ys,y<limbBase) (eq : value xs=value ys) : xs.length=ys.length := by
  have oneWay {p q : List Nat} (hp : ∀ x∈p,x<limbBase) (hq : normalized q) (e : value p=value q) : q.length≤p.length := by
    by_contra! h
    cases q with
    | nil=>simp at h
    | cons q qs=>
      have lo:=head_lower q qs hq
      have hi:=value_lt_pow p hp
      have le : limbBase^p.length ≤ limbBase^qs.length := Nat.pow_le_pow_right (by decide) (by simpa using h)
      omega
  exact Nat.le_antisymm (oneWay by' nx eq.symm) (oneWay bx ny eq)

theorem value_inj_same {xs ys : List Nat} (len : xs.length=ys.length)
  (bx : ∀ x∈xs,x<limbBase) (by' : ∀ y∈ys,y<limbBase) (eq : value xs=value ys) : xs=ys := by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp_all
  | cons x xs ih=>
    cases ys with
    | nil=>simp at len
    | cons y ys=>
      have ly : xs.length=ys.length := by simpa using len
      have xok : ∀ t∈xs,t<limbBase := fun t ht=>bx t (by simp [ht])
      have yok : ∀ t∈ys,t<limbBase := fun t ht=>by' t (by simp [ht])
      have lo:=value_lt_pow xs xok; have lo':=value_lt_pow ys yok
      rw [value,value,ly] at eq
      rw [ly] at lo
      have dv:=congrArg (· / limbBase^ys.length) eq
      rw [Nat.mul_comm x, Nat.mul_comm y] at dv
      simp only [Nat.mul_add_div (by positivity : 0<limbBase^ys.length),Nat.div_eq_of_lt lo,Nat.div_eq_of_lt lo',Nat.add_zero] at dv
      subst y
      exact congrArg (x::·) (ih ly xok yok (Nat.add_left_cancel eq))

theorem canonical_inj {xs ys : List Nat} (nx : normalized xs) (ny : normalized ys)
  (bx : ∀ x∈xs,x<limbBase) (by' : ∀ y∈ys,y<limbBase) (eq : value xs=value ys) : xs=ys :=
  value_inj_same (norm_length nx ny bx by' eq) bx by' eq

#print axioms high_input
#print axioms canonical_inj
end ShrincsGolfCandidate.Caps2833.PacketPlane
end

section

namespace ShrincsGolfCandidate.Caps2833.PacketAlgorithm
open PacketModel PacketLongDiv PacketPlane
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option exponentiation.threshold 16384

/-- Order is most-significant limb first, as in the actual descending division loop. -/
def boundWidth (g : Nat) := if g=512 then 14 else 12
def table (g : Nat) := digits (limit g) (boundWidth g)
def input (ans : Nat→BitVec 256) (g : Nat) := digits (plane ans (lowWords g) (highWords g)) (8*highWords g)

def accepts (xs ref : List Nat) (g : Nat) := decide ((remain xs g).reverse ≠ ref.reverse)

theorem table_spec (g : Nat) (ok : g=512 ∨ g=44 ∨ g=296) :
    normalized (table g) ∧ (∀ x∈table g,x<limbBase) ∧ value (table g)=limit g := by
  refine ⟨?_,digits_lt (limit g) (boundWidth g),?_⟩
  · rcases ok with rfl|rfl|rfl <;> change 0 < _ <;> decide +kernel
  · unfold table;rw [digits_value];apply Nat.mod_eq_of_lt
    rcases ok with rfl|rfl|rfl <;> decide +kernel

theorem fallback (g : Nat) (ok : g=512 ∨ g=44 ∨ g=296) (ans : Nat→BitVec 256) :
    accepts (input ans g) (table g) g=false ↔ plane ans (lowWords g) (highWords g)/radix^g=limit g := by
  obtain ⟨tn,tb,tv⟩:=table_spec g ok
  have pos : 0<g :=by rcases ok with rfl|rfl|rfl <;> decide
  have norm : normalized (remain (input ans g) g) :=by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
    exact trim_normalized _
  have ⟨each,eq⟩:=remain_spec (input ans g) (digits_lt (plane ans (lowWords g) (highWords g)) (8*highWords g)) g
  have raw : value (input ans g)=plane ans (lowWords g) (highWords g) :=high_input .. 
  rw [raw] at eq
  have same : remain (input ans g) g=table g ↔ plane ans (lowWords g) (highWords g)/radix^g=limit g := by
    constructor
    · intro h;rw [←eq,h,tv]
    · intro h;exact canonical_inj norm tn each tb ((eq.trans h).trans tv.symm)
  simpa [accepts] using same

/-- Reconstructed three-field nodes, including the complete-array zeroing fallback. -/
def node (ans : Nat→BitVec 256) (g j : Nat) : Nat :=
  let u:=plane ans 0 (lowWords g)/lowRadix^j
  let digit:=(pass (remain (input ans g) j) 0).2
  if accepts (input ans g) (table g) g then u%2^64+2^64*((u/2^64)%2^49)+lowRadix*digit else 0

theorem exact_node (g j : Nat) (ok : g=512 ∨ g=44 ∨ g=296) (ans : Nat→BitVec 256) :
    node ans g j=PacketModel.node g ans j := by
  have digit:=emitted_digit (input ans g) (digits_lt (plane ans (lowWords g) (highWords g)) (8*highWords g)) j
  have raw : value (input ans g)=plane ans (lowWords g) (highWords g) :=high_input ..
  rw [raw] at digit
  unfold node PacketModel.node nodeOfPlanes
  dsimp only
  rw [PacketBits.split113,digit]
  by_cases h : plane ans (lowWords g) (highWords g)/radix^g=limit g
  · rw [if_pos h,(fallback g ok ans).mpr h];rfl
  · rw [if_neg h]
    cases b : accepts (input ans g) (table g) g
    · exact False.elim (h ((fallback g ok ans).mp b))
    · rfl

#print axioms exact_node
end ShrincsGolfCandidate.Caps2833.PacketAlgorithm
end

section
namespace F5Caps2833.Wire.Pass
set_option autoImplicit false
set_option maxHeartbeats 130000
theorem rpos : 0<R := by decide

theorem residue_any (a y z m : Nat) : ((a%m)*y+z)%m=(a*y+z)%m :=
  (Nat.add_mod ((a%m)*y) z m).trans
    ((congrArg (fun h : Nat => (h+z%m)%m) (Nat.mod_mul_mod a y m)).trans
      (Nat.add_mod (a*y) z m).symm)

theorem residue (a y z : Nat) : ((a%R)*y+z)%R=(a*y+z)%R := residue_any a y z R
end F5Caps2833.Wire.Pass
end

section
namespace F5Caps2833.Wire.Pass
set_option autoImplicit false
set_option maxHeartbeats 130000
private theorem distribute (a b p x t : Nat) : (a*b+x)*p+t=a*(p*b)+(x*p+t) := by
  rw [Nat.add_mul, Nat.add_assoc, Nat.mul_assoc, Nat.mul_comm b p]

private theorem generic_fold (base radix : Nat) (positive : 0<radix) (xs : Nat→Nat) (n c : Nat) (hc : c<radix) :
    foldBase base radix xs n c=(c*base^n+valueBase base xs n)%radix := by
  induction n generalizing c with
  | zero =>
    change c=(c*1+0)%radix
    rw [Nat.mul_one,Nat.add_zero,Nat.mod_eq_of_lt hc]
  | succ n ih =>
    let x := xs n
    let v := valueBase base xs n
    have H := ih ((c*base+x)%radix) (Nat.mod_lt _ positive)
    have step := residue_any (c*base+x) (base^n) v radix
    have prod := distribute c base (base^n) x v
    have pow : base^n*base=base^(n+1) := (Nat.pow_succ base n).symm
    have sum := congrArg (fun z : Nat=>c*z+(x*base^n+v)) pow
    exact H.trans (step.trans (congrArg (fun z : Nat=>z%radix) (prod.trans sum)))

theorem fold_value (xs : Nat→Nat) (n c : Nat) (hc : c<R) : fold xs n c=(c*B^n+value xs n)%R :=
  generic_fold B R rpos xs n c hc
end F5Caps2833.Wire.Pass
end

section
namespace F5Caps2833.Wire.Pass
set_option autoImplicit false
set_option maxHeartbeats 130000
theorem zero_fold (xs : Nat→Nat) (n : Nat) : fold xs n 0=value xs n%R := by
  simpa only [Nat.zero_mul,Nat.zero_add] using fold_value xs n 0 rpos

theorem slice_value (v n : Nat) :
    value (fun i=>v/B^i%B) n=v%B^n := by
  induction n with
  | zero => change 0=v%1; exact (Nat.mod_one v).symm
  | succ n ih =>
    change v/B^n%B*B^n+value (fun i=>v/B^i%B) n=v%B^(n+1)
    rw [ih,Nat.pow_succ]
    calc
      _ = v%B^n+B^n*(v/B^n%B) := by ac_rfl
      _ = _ := (Nat.mod_mul (x:=v) (a:=B^n) (b:=B)).symm
end F5Caps2833.Wire.Pass
end

section
namespace F5Caps2833.Wire.Simplex
set_option autoImplicit false
set_option maxRecDepth 10000

/-- Descending positions of four bars into 186 possible slots. -/
def legal : Nat → List Nat → Prop
  | _, [] => True
  | m, b::bs => b<m ∧ legal b bs

def rank : List Nat → Nat
  | [] => 0
  | b::bs => Nat.choose b (bs.length+1) + rank bs

private theorem mono (n m k : Nat) (hn : n ≤ m) : Nat.choose n k ≤ Nat.choose m k := by
  induction hn with
  | refl => exact le_rfl
  | step h ih =>
    cases k with
    | zero => simp
    | succ k => rw [Nat.choose_succ_succ]; simp only [Nat.succ_eq_add_one] at *; omega

theorem rank_bounded {m : Nat} {xs : List Nat} (h : legal m xs) : rank xs < Nat.choose m xs.length := by
  induction xs generalizing m with
  | nil => simp [rank]
  | cons b bs ih =>
    change b<m ∧ legal b bs at h
    change Nat.choose b (bs.length+1) + rank bs < Nat.choose m (bs.length+1)
    have hprefix := ih h.2
    have hc := mono (b+1) m (bs.length+1) (by omega)
    rw [Nat.choose_succ_succ] at hc
    simp only [Nat.succ_eq_add_one] at hc
    omega

/-- Find the last row satisfying its cumulative binomial bound. Takes the same
    upper midpoint as the binary search in the standalone RV64 C reference. -/
def boundary (k r : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi+1)/2
      if mid.choose k ≤ r then boundary k r fuel mid hi else boundary k r fuel lo (mid-1)
    else lo

theorem boundary_eq (k r n lo hi t : Nat) (hlo : lo ≤ t) (hhi : t ≤ hi) (fuel : hi-lo < 2^n)
    (low : t.choose k ≤ r) (high : r < (t+1).choose k) : boundary k r n lo hi = t := by
  induction n generalizing lo hi with
  | zero => simp only [pow_zero] at fuel; simp only [boundary]; omega
  | succ n ih =>
    simp only [boundary]
    split
    · rename_i h
      let mid := (lo+hi+1)/2
      have hh : lo < mid ∧ mid ≤ hi := by dsimp [mid]; omega
      rw [pow_succ] at fuel
      split
      · rename_i yes
        have hmid : (lo+hi+1)/2 ≤ t := by
          by_contra e
          exact (not_le_of_gt high) ((mono (t+1) ((lo+hi+1)/2) k (by omega)).trans yes)
        have width : hi-((lo+hi+1)/2) < 2^n := by omega
        exact ih _ _ hmid hhi width
      · rename_i no
        have hmid : t ≤ (lo+hi+1)/2-1 := by
          by_contra e
          exact no ((mono ((lo+hi+1)/2) t k (by omega)).trans low)
        have width : (lo+hi+1)/2-1-lo < 2^n := by omega
        exact ih _ _ hlo hmid width
    · omega

def lowerBound (k : Nat) (r : Nat) (lim : Nat) : Nat := boundary k r 8 (k-1) (lim-1)

def unrank : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, lim, r =>
    let b := lowerBound (k+1) r lim
    b :: unrank k b (r-b.choose (k+1))

theorem enough_slots {xs : List Nat} {m : Nat} (h : legal m xs) : xs.length ≤ m := by
  induction xs generalizing m with
  | nil => simp
  | cons n xs ih =>
    obtain ⟨hl,ht⟩ := h
    have := ih ht
    simp only [List.length_cons]; omega

theorem unrank_rank {xs : List Nat} {m : Nat} (h : legal m xs) (cap : m ≤ 186) :
    unrank xs.length m (rank xs) = xs := by
  induction xs generalizing m with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hlt,ht⟩ := h
    have hb := rank_bounded ht
    have hp := enough_slots ht
    let r := b.choose (bs.length+1) + rank bs
    have low : b.choose (bs.length+1) ≤ r := by dsimp [r]; omega
    have high : r < (b+1).choose (bs.length+1) := by rw [Nat.choose_succ_succ]; dsimp [r]; omega
    have cut : lowerBound (bs.length+1) r m = b := by
      apply boundary_eq _ _ _ _ _ _ _ _ _ low high
      · omega
      · omega
      · omega
    change lowerBound (bs.length+1) r m :: unrank bs.length (lowerBound (bs.length+1) r m)
      (r-(lowerBound (bs.length+1) r m).choose (bs.length+1)) = b::bs
    rw [cut,show r-b.choose (bs.length+1)=rank bs by dsimp [r]; omega,ih ht (by omega)]

theorem unrank_correct (k m r : Nat) (room : m ≤ 186) (hr : r < m.choose k) :
    let xs := unrank k m r
    xs.length = k ∧ legal m xs ∧ rank xs = r := by
  classical
  induction k generalizing m r with
  | zero => simp [Nat.choose_zero_right] at hr; simp [unrank,legal,rank,hr]
  | succ k ih =>
    have hm : 0 < m := by
      cases m with
      | zero => simp at hr
      | succ m => omega
    have hex : ∃ t, r < (t+1).choose (k+1) :=
      ⟨m-1, by rwa [show m-1+1=m by omega]⟩
    let t := Nat.find hex
    have hhigh : r < (t+1).choose (k+1) := Nat.find_spec hex
    have ht : t < m := by
      have hh : t ≤ m-1 := Nat.find_min' hex (by rwa [show m-1+1=m by omega])
      omega
    have hlow : t.choose (k+1) ≤ r := by
      by_cases hz : t=0
      · simp [hz]
      · have x := Nat.find_min hex (m := t-1) (by change t-1<t; omega)
        simpa [show t-1+1=t by omega] using x
    have hk : k ≤ t := by
      by_contra hn
      have hbad : t+1 < k+1 := by omega
      rw [Nat.choose_eq_zero_of_lt hbad] at hhigh
      omega
    have cut : lowerBound (k+1) r m = t := by
      apply boundary_eq _ _ _ _ _ _ _ _ _ hlow hhigh <;> omega
    have rest : r-t.choose (k+1) < t.choose k := by rw [Nat.choose_succ_succ] at hhigh; simp only [Nat.succ_eq_add_one] at hhigh; omega
    obtain ⟨len,leg,eq⟩ := ih t (r-t.choose (k+1)) (by omega) rest
    simp only [unrank,cut,List.length_cons,legal,rank,len,eq]
    exact ⟨trivial,⟨ht,leg⟩,by omega⟩

def bars (a b c d : Nat) : List Nat := [a+b+c+d+3,a+b+c+2,a+b+1,a]
theorem legal_bars (a b c d : Nat) (h : a+b+c+d ≤ 182) : legal 186 (bars a b c d) := by
  simp [bars,legal]; omega
theorem radix : Nat.choose 186 4 = 48277230 := by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
theorem counter_rank_bound (a b c d : Nat) (h : a+b+c+d ≤ 182) :
    rank (bars a b c d) < 48277230 := by
  rw [← radix]
  exact rank_bounded (legal_bars a b c d h)
theorem counter_roundtrip (a b c d : Nat) (h : a+b+c+d ≤ 182) :
    unrank 4 186 (rank (bars a b c d)) = bars a b c d :=
  unrank_rank (legal_bars a b c d h) (by decide)

abbrev Four := Nat × Nat × Nat × Nat
def sum4 (c : Four) := c.1+c.2.1+c.2.2.1+c.2.2.2
def encode4 (c : Four) := rank (bars c.1 c.2.1 c.2.2.1 c.2.2.2)
def decode4 (r : Nat) : Four := match unrank 4 186 r with
  | [d,c,b,a] => (a,b-a-1,c-b-1,d-c-1)
  | _ => (0,0,0,0)

theorem decode4_encode (c : Four) (h : sum4 c ≤ 182) : decode4 (encode4 c) = c := by
  obtain ⟨a,b,c,d⟩ := c
  change a+b+c+d ≤ 182 at h
  unfold decode4 encode4
  rw [counter_roundtrip a b c d h]
  simp only [bars]
  rw [show a+b+1-a-1=b by omega,
      show a+b+c+2-(a+b+1)-1=c by omega,
      show a+b+c+d+3-(a+b+c+2)-1=d by omega]

theorem encode4_decode {r : Nat} (hr : r < 48277230) :
    sum4 (decode4 r) ≤ 182 ∧ encode4 (decode4 r) = r := by
  obtain ⟨hlen,hlegal,hval⟩ := unrank_correct 4 186 r (by decide) (by rwa [radix])
  cases h : unrank 4 186 r with
  | nil => simp [h] at hlen
  | cons d tl =>
    cases tl with
    | nil => simp [h] at hlen
    | cons c tl =>
      cases tl with
      | nil => simp [h] at hlen
      | cons b tl =>
        cases tl with
        | nil => simp [h] at hlen
        | cons a tl =>
          cases tl with
          | cons e tl => simp [h] at hlen
          | nil =>
            rw [h] at hlegal hval
            simp only [legal] at hlegal
            simp only [decode4,h,sum4,encode4]
            have eb : a+(b-a-1)+1=b := by omega
            have ec : a+(b-a-1)+(c-b-1)+2=c := by omega
            have ed : a+(b-a-1)+(c-b-1)+(d-c-1)+3=d := by omega
            exact ⟨by omega,by simpa only [bars,eb,ec,ed] using hval⟩

end F5Caps2833.Wire.Simplex
end
