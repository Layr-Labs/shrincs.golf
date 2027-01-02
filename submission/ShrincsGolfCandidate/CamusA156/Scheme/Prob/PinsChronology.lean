-- SPDX-License-Identifier: Apache-2.0
import Std
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RepricingCoverage
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 22000
set_option maxRecDepth 4096
section
namespace A156.Pins
def residue (start : Nat) (z : Fin 2053) :=
 (z.val + 2053 - start % 2053) % 2053
def copies (start len : Nat) (z : Fin 2053) :=
 (len + 2052 - residue start z) / 2053
abbrev Occ (start len : Nat) (z : Fin 2053) :=
 {i : Fin len // (start + i.val) % 2053=z.val}
theorem hit_iff (s i : Nat) (z : Fin 2053) :
  (s + i) % 2053=z.val ↔ i % 2053=residue s z:=by
 rw [Nat.add_mod]
 unfold residue
 have hz:=z.isLt
 omega
def atIndex (s n : Nat) (z : Fin 2053) (i : Fin (copies s n z)) : Occ s n z:=by
 have h:=i.isLt
 unfold copies at h
 refine ⟨⟨residue s z + 2053 * i.val,by omega⟩,?_⟩
 apply (hit_iff _ _ _).mpr
 dsimp
 have hr : residue s z < 2053:=Nat.mod_lt _ (by decide)
 omega
def indexOf (s n : Nat) (z : Fin 2053) (x : Occ s n z) : Fin (copies s n z):=by
 have hp:=(hit_iff s x.val.val z).mp x.property
 have hx:=x.val.isLt
 refine ⟨x.val.val / 2053,?_⟩
 unfold copies
 omega
theorem index_at (s n : Nat) (z : Fin 2053) (x : Fin (copies s n z)) :
  indexOf s n z (atIndex s n z x)=x:=by
 apply Fin.ext
 dsimp [indexOf,atIndex]
 have hr : residue s z < 2053:=Nat.mod_lt _ (by decide)
 omega
theorem at_index (s n : Nat) (z : Fin 2053) (x : Occ s n z) :
  atIndex s n z (indexOf s n z x)=x:=by
 have hp:=(hit_iff s x.val.val z).mp x.property
 apply Subtype.ext
 apply Fin.ext
 dsimp [atIndex,indexOf]
 omega
theorem limits (s n : Nat) (z : Fin 2053) :
  n / 2053 ≤ copies s n z∧copies s n z ≤ (n + 2052) / 2053:=by
 have hr : residue s z < 2053:=Nat.mod_lt _ (by decide)
 unfold copies
 omega
abbrev PinInput (s n k w : Nat) (b : Fin k) (y z : Fin 2053) :=
 {v : Fin n × Fin w // (s + v.1.val) % 2053=y.val ∧
   (((s + v.1.val) * k + b.val) * w + v.2.val) % 2053=z.val}
abbrev Factors (s n k w : Nat) (b : Fin k) (y z : Fin 2053) :=
 Fin (copies s n y) × Fin (copies ((y.val * k + b.val) * w) w z)
theorem carry (x y k a : Nat) (h : x % 2053=y % 2053) :
  (x*k + a) % 2053=(y*k + a) % 2053:=by
 rw [Nat.add_mod,Nat.add_mod (y*k),Nat.mul_mod,Nat.mul_mod y,h]
def split (s n k w : Nat) (b : Fin k) (y z : Fin 2053)
  (v : PinInput s n k w b y z) : Factors s n k w b y z:=by
 have eq:=v.property.1.trans (Nat.mod_eq_of_lt y.isLt).symm
 refine ⟨indexOf s n y ⟨v.val.1,v.property.1⟩,
  indexOf _ w z ⟨v.val.2,?_⟩⟩
 exact (carry _ _ w v.val.2.val (carry _ _ k b.val eq)).symm.trans v.property.2
def pair (s n k w : Nat) (b : Fin k) (y z : Fin 2053)
  (x : Factors s n k w b y z) : PinInput s n k w b y z:=by
 let p:=atIndex s n y x.1
 let q:=atIndex ((y.val * k + b.val) * w) w z x.2
 have eq:=p.property.trans (Nat.mod_eq_of_lt y.isLt).symm
 exact ⟨(p.val,q.val),p.property,
  (carry _ _ w q.val.val (carry _ _ k b.val eq)).trans q.property⟩
theorem pair_split (s n k w : Nat) (b : Fin k) (y z : Fin 2053)
   (v : PinInput s n k w b y z) : pair s n k w b y z (split s n k w b y z v)=v:=by
 apply Subtype.ext
 have eq:=v.property.1.trans (Nat.mod_eq_of_lt y.isLt).symm
 let u : Occ s n y:=⟨v.val.1,v.property.1⟩
 let t : Occ ((y.val * k + b.val) * w) w z := ⟨v.val.2,
   (carry _ _ w v.val.2.val (carry _ _ k b.val eq)).symm.trans v.property.2⟩
 exact Prod.ext (congrArg Subtype.val (at_index _ _ _ u))
                (congrArg Subtype.val (at_index _ _ _ t))
end A156.Pins
end
section
namespace A156.Chronology
open A156.Pins A156.Coverage
open scoped Classical
private theorem mass_len {X : Type} (xs : List X) (P : X→ Prop) :
    mass xs (fun _ ↦ 1) P=(xs.filter fun x ↦ decide (P x)).length:=by
  induction xs with
  | nil=>simp [mass]
  | cons a xs ih =>
    by_cases h : P a <;> simp [mass,h] at ih ⊢ <;> omega
theorem inject_mass {m n : Nat} (P : Fin m→ Prop) (f : ∀ x,P x→ Fin n)
    (inj : ∀ x y hx hy,f x hx=f y hy→ x=y) :
    mass (List.finRange m) (fun _ ↦ 1) P ≤ n:=by
  let l:=(List.finRange m).filter fun x ↦ decide (P x)
  let val:=fun x ↦ if h : P x then (f x h).val else n
  have good {x} (h : x ∈ l) : P x:=of_decide_eq_true (List.mem_filter.mp h).2
  have nd : l.Nodup:=List.Pairwise.filter _ (List.nodup_finRange _)
  have mapped : (l.map val).Nodup:=by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ nd
    intro x y hx hy hne he
    have a:=good hx
    have b:=good hy
    simp only [val,dif_pos a,dif_pos b] at he
    exact hne (inj x y a b (Fin.ext he))
  have sub : (l.map val) ⊆ List.range n:=by
    intro a h
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
    apply List.mem_range.mpr
    rw [show val x=(f x (good hx)).val by simp [val,good hx]]
    exact (f x _).isLt
  rw [mass_len]
  simpa using mapped.length_le_of_subset sub
def pack {a b : Nat} (p : Fin a × Fin b) : Fin (a*b) :=
  ⟨p.1.val*b + p.2.val,by
    have z:=Nat.mul_le_mul_right b p.1.isLt
    rw [Nat.succ_mul] at z
    omega⟩
theorem pack_inj {a b : Nat} {x y : Fin a × Fin b} (e : pack x=pack y) : x=y:=by
  have h : x.1.val*b+x.2.val=y.1.val*b+y.2.val:=congrArg Fin.val e
  have hi : 0 < b:=Nat.lt_of_le_of_lt (Nat.zero_le _) x.2.isLt
  have k:=congrArg (· / b) h
  simp only [Nat.add_comm (_*b),Nat.add_mul_div_right _ _ hi,
    Nat.div_eq_of_lt x.2.isLt,Nat.div_eq_of_lt y.2.isLt,Nat.zero_add] at k
  apply Prod.ext (Fin.ext k)
  apply Fin.ext
  rw [k] at h
  omega
abbrev Fiber (s n g : Nat) (z : Fin 2053):=Fin (copies (s*g) (n*g) z)
variable {s n g : Nat} {z : Fin 2053}
def ticket (i : Fiber s n g z) : Nat:=(atIndex (s*g) (n*g) z i).val.val
def Hit (y : Fin 2053) (i : Fiber s n g z) : Prop:=(s + ticket i / g)%2053=y.val
theorem ticket_inj {x y : Fiber s n g z} (e : ticket x=ticket y) : x=y:=by
  have h : atIndex (s*g) (n*g) z x=atIndex (s*g) (n*g) z y :=
    Subtype.ext (Fin.ext e)
  rw [← index_at _ _ _ x,← index_at _ _ _ y,h]
def witness (hg : 0 < g) {y : Fin 2053} (i : Fiber s n g z) (h : Hit y i) :
    PinInput s n 1 g 0 y z:=by
  have b : ticket i < n*g:=(atIndex (s*g) (n*g) z i).val.isLt
  refine ⟨(⟨ticket i / g,(Nat.div_lt_iff_lt_mul hg).mpr b⟩,
    ⟨ticket i % g,Nat.mod_lt _ hg⟩),h,?_⟩
  change (((s + ticket i / g)*1+0)*g+ticket i%g)%2053=z.val
  rw [Nat.mul_one,Nat.add_zero,Nat.add_mul,Nat.add_assoc,Nat.div_add_mod']
  exact (atIndex (s*g) (n*g) z i).property
theorem witness_inj (hg : 0 < g) {y : Fin 2053} {x v : Fiber s n g z}
    {hx : Hit y x} {hv : Hit y v} (e : witness hg x hx=witness hg v hv) : x=v:=by
  have a : ticket x / g=ticket v / g:=congrArg (fun i ↦ i.val.1.val) e
  have b : ticket x % g=ticket v % g:=congrArg (fun i ↦ i.val.2.val) e
  exact ticket_inj (Nat.ext_div_mod a b)
theorem hit_bound (hg : 0 < g) (y : Fin 2053) :
   mass (List.finRange (copies (s*g) (n*g) z)) (fun _ ↦ 1)
     (Hit (s:=s) (n:=n) (g:=g) (z:=z) y) ≤
     copies s n y * copies (y.val*g) g z:=by
 let enc := fun (x : Fiber s n g z) (h : Hit y x) ↦
   split s n 1 g 0 y z (witness hg x h)
 have bound :
     mass (List.finRange (copies (s*g) (n*g) z)) (fun _ ↦ 1)
       (Hit (s:=s) (n:=n) (g:=g) (z:=z) y) ≤
       copies s n y * copies ((y.val*1+0)*g) g z:=by
   apply inject_mass _ (fun x h ↦ pack (enc x h))
   intro x v hx hv eq
   have same:=congrArg (pair s n 1 g 0 y z) (pack_inj eq)
   simp only [enc,pair_split] at same
   exact witness_inj hg same
 simpa using bound
end A156.Chronology
end
section
namespace A156.P2
abbrev BASE_BITS : Nat:=80
abbrev ACC_BITS : Nat:=96
abbrev BASE_SCALE : Nat:=2 ^ BASE_BITS
abbrev ACC_SCALE : Nat:=2 ^ ACC_BITS
theorem rat_mul_le_mul {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc) (Rat.mul_le_mul_of_nonneg_left hcd hb)
theorem rat_pow_nonneg {a : Rat} (ha : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n:=by
  induction n with
  | zero=>rw [Rat.pow_zero]; grind
  | succ k ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_nonneg ih ha
theorem rat_one_le_pow {a : Rat} (ha : 1 ≤ a) (n : Nat) : 1 ≤ a ^ n:=by
  induction n with
  | zero=>simp [Rat.pow_zero]
  | succ k ih =>
    rw [Rat.pow_succ]
    have h0 : (0 : Rat) ≤ a:=Rat.le_trans (by decide) ha
    have h1 : (1 : Rat) * a ≤ a ^ k * a:=Rat.mul_le_mul_of_nonneg_right ih h0
    grind
theorem rat_pow_add (a : Rat) (n m : Nat) : a ^ (n + m)=a ^ n * a ^ m:=by
 induction m with
 | zero=>simp [Rat.pow_zero]
 | succ k ih =>
  rw [show n + (k + 1)=(n + k) + 1 by omega,Rat.pow_succ,Rat.pow_succ,ih,Rat.mul_assoc]
theorem rat_pow_two_mul (a : Rat) (n : Nat) : a ^ (2 * n)=a ^ n * a ^ n:=by
 rw [show 2 * n=n + n by omega,rat_pow_add]
theorem rat_pow_mono_base {a b : Rat} (hab : a ≤ b) (ha : 0 ≤ a) (n : Nat) : a ^ n ≤ b ^ n:=by
  induction n with
  | zero=>simp [Rat.pow_zero]
  | succ k ih =>
    rw [Rat.pow_succ,Rat.pow_succ]
    exact rat_mul_le_mul ih hab ha (rat_pow_nonneg (Rat.le_trans ha hab) k)
theorem rat_pow_mono_exp {a : Rat} (ha : 1 ≤ a) {m n : Nat} (hmn : m ≤ n) : a ^ m ≤ a ^ n:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hmn
  rw [rat_pow_add]
  have h0 : 0 ≤ a ^ m:=rat_pow_nonneg (Rat.le_trans (by decide) ha) m
  have h1 : 1 ≤ a ^ k:=rat_one_le_pow ha k
  have h2 : a ^ m * 1 ≤ a ^ m * a ^ k:=Rat.mul_le_mul_of_nonneg_left h1 h0
  grind
theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat):=by
 exact_mod_cast Nat.zero_le n
theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b:=by
  rw [Rat.div_def]
  have hi : 0 ≤ b⁻¹ := by
    by_cases h0 : b=0
    · subst h0; rw [Rat.inv_zero]; exact Rat.le_refl
    · by_cases hlt : b⁻¹ < 0
      · have hle : b⁻¹ ≤ 0 := by grind
        have hmul : b * b⁻¹ ≤ b * 0:=Rat.mul_le_mul_of_nonneg_left hle hb
        have hc : b * b⁻¹ = 1:=Rat.mul_inv_cancel b h0
        grind
      · grind
  exact Rat.mul_nonneg ha hi
private theorem rat_inv_mul (x y : Rat) (hx : x ≠ 0) (hy : y ≠ 0) :
  (x * y)⁻¹ = x⁻¹ * y⁻¹ := by
 have hxy : x * y ≠ 0:=by
  intro e
  have h1:=congrArg (fun t=>x⁻¹ * t) e
  rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ hx] at h1
  grind
 have h1 : (x * y) * (x⁻¹ * y⁻¹)=1:=by
  calc
   (x * y) * (x⁻¹ * y⁻¹)=(x * x⁻¹) * (y * y⁻¹):=by grind
   _=1 * 1:=by rw [Rat.mul_inv_cancel _ hx,Rat.mul_inv_cancel _ hy]
   _=1:=by grind
 have h2:=congrArg (fun t=>(x * y)⁻¹ * t) h1
 rw [← Rat.mul_assoc,Rat.inv_mul_cancel _ hxy] at h2
 grind
theorem rat_div_le_div_of_mul {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat):=by
  have hb0 : (b : Rat) ≠ 0:=by intro e; exact Nat.ne_of_gt hb (by exact_mod_cast e)
  have hd0 : (d : Rat) ≠ 0:=by intro e; exact Nat.ne_of_gt hd (by exact_mod_cast e)
  have hbd : (0 : Rat) ≤ ((b * d : Nat) : Rat):=rat_natCast_nonneg _
  have hmul : (a : Rat) * (d : Rat) ≤ (c : Rat) * (b : Rat):=by
    rw [← Rat.natCast_mul,← Rat.natCast_mul]
    exact Rat.natCast_le_natCast.mpr h
  have hi : (0 : Rat) ≤ ((b : Rat) * (d : Rat))⁻¹ := by
    have hp : (0 : Rat) ≤ (b : Rat) * (d : Rat):=by rw [← Rat.natCast_mul]; exact hbd
    simpa [Rat.div_def] using rat_div_nonneg (a:=1) (by decide) hp
  have step:=Rat.mul_le_mul_of_nonneg_right hmul hi
  have hinv:=rat_inv_mul (b : Rat) (d : Rat) hb0 hd0
  have lhs : (a : Rat) * (d : Rat) * ((b : Rat) * (d : Rat))⁻¹ = (a : Rat) / (b : Rat):=by
    rw [Rat.div_def,hinv]
    calc
      (a : Rat) * (d : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹)
          = (a : Rat) * (b : Rat)⁻¹ * ((d : Rat) * (d : Rat)⁻¹):=by grind
      _=(a : Rat) * (b : Rat)⁻¹ * 1:=by rw [Rat.mul_inv_cancel _ hd0]
      _=(a : Rat) * (b : Rat)⁻¹ := by grind
  have rhs : (c : Rat) * (b : Rat) * ((b : Rat) * (d : Rat))⁻¹ = (c : Rat) / (d : Rat):=by
    rw [Rat.div_def,hinv]
    calc
      (c : Rat) * (b : Rat) * ((b : Rat)⁻¹ * (d : Rat)⁻¹)
          = (c : Rat) * (d : Rat)⁻¹ * ((b : Rat) * (b : Rat)⁻¹):=by grind
      _=(c : Rat) * (d : Rat)⁻¹ * 1:=by rw [Rat.mul_inv_cancel _ hb0]
      _=(c : Rat) * (d : Rat)⁻¹ := by grind
  rwa [lhs,rhs] at step
theorem rat_div_lt_div_of_mul {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    (a : Rat) / (b : Rat) < (c : Rat) / (d : Rat):=by
  have hle:=rat_div_le_div_of_mul hb hd (Nat.le_of_lt h)
  have hne : (a : Rat) / (b : Rat) ≠ (c : Rat) / (d : Rat):=by
    intro eq
    have hb0 : (b : Rat) ≠ 0:=by intro e; exact Nat.ne_of_gt hb (by exact_mod_cast e)
    have hd0 : (d : Rat) ≠ 0:=by intro e; exact Nat.ne_of_gt hd (by exact_mod_cast e)
    have hmul : (a : Rat) * (d : Rat)=(c : Rat) * (b : Rat):=by
      have h1 : (a : Rat) / (b : Rat) * (b : Rat) * (d : Rat)=(c : Rat) / (d : Rat) * (b : Rat) * (d : Rat) :=
        congrArg (fun x=>x * (b : Rat) * (d : Rat)) eq
      rw [Rat.div_mul_cancel hb0] at h1
      have h2 : (c : Rat) / (d : Rat) * (b : Rat) * (d : Rat)=(c : Rat) / (d : Rat) * (d : Rat) * (b : Rat):=by grind
      rw [h2,Rat.div_mul_cancel hd0] at h1
      exact h1
    have hnat : a * d=c * b:=by
      rw [← Rat.natCast_mul,← Rat.natCast_mul] at hmul
      exact_mod_cast hmul
    omega
  grind
def ceilDiv (a b : Nat) : Nat:=(a + b - 1) / b
theorem le_ceilDiv_mul (a b : Nat) (hb : 0 < b) : a ≤ ceilDiv a b * b:=by
 unfold ceilDiv
 have h:=Nat.div_add_mod (a + b - 1) b
 rw [Nat.mul_comm] at h
 have hm : (a + b - 1) % b < b:=Nat.mod_lt _ hb
 omega
theorem div_mul_le_nat (a b : Nat) : (a / b) * b ≤ a:=by
 have h:=Nat.div_add_mod a b
 rw [Nat.mul_comm] at h
 omega
def dyadicPowUp (base n : Nat) : Nat :=
 match n with
 | 0=>ACC_SCALE
 | n + 1 =>
  let half:=dyadicPowUp base ((n + 1) / 2)
  let sq:=ceilDiv (half * half) ACC_SCALE
  if (n + 1) % 2=0 then sq else ceilDiv (sq * base) BASE_SCALE
termination_by n
def dyadicPowLo (base n : Nat) : Nat :=
 match n with
 | 0=>ACC_SCALE
 | n + 1 =>
  let half:=dyadicPowLo base ((n + 1) / 2)
  let sq:=(half * half) / ACC_SCALE
  if (n + 1) % 2=0 then sq else (sq * base) / BASE_SCALE
termination_by n
private theorem acc_scale_pos : 0 < ACC_SCALE:=by decide
private theorem base_scale_pos : 0 < BASE_SCALE:=by decide
private theorem rat_div_mul_div (a b c d : Nat) (hb : 0 < b) (hd : 0 < d) :
  ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat))=((a * c : Nat) : Rat) / ((b * d : Nat) : Rat):=by
 have hb0 : (b : Rat) ≠ 0:=by intro e; exact Nat.ne_of_gt hb (by exact_mod_cast e)
 have hd0 : (d : Rat) ≠ 0:=by intro e; exact Nat.ne_of_gt hd (by exact_mod_cast e)
 have hbd0 : ((b * d : Nat) : Rat) ≠ 0:=by
  intro e
  have : b * d=0:=by exact_mod_cast e
  exact Nat.ne_of_gt (Nat.mul_pos hb hd) this
 have hmul : (((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat))) * ((b * d : Nat) : Rat)=((a * c : Nat) : Rat):=by
  rw [Rat.natCast_mul,Rat.natCast_mul]
  calc
   ((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat)) * ((b : Rat) * (d : Rat))
     = ((a : Rat) / (b : Rat) * (b : Rat)) * ((c : Rat) / (d : Rat) * (d : Rat)):=by grind
   _=(a : Rat) * (c : Rat):=by rw [Rat.div_mul_cancel hb0,Rat.div_mul_cancel hd0]
 have h1 : (((a : Rat) / (b : Rat)) * ((c : Rat) / (d : Rat))) * ((b * d : Nat) : Rat) / ((b * d : Nat) : Rat) =
   ((a * c : Nat) : Rat) / ((b * d : Nat) : Rat) :=
  congrArg (fun x=>x / ((b * d : Nat) : Rat)) hmul
 rwa [Rat.mul_div_cancel hbd0] at h1
theorem dyadicPowUp_sound (base : Nat) (n : Nat) :
   ((base : Rat) / (BASE_SCALE : Rat)) ^ n ≤ (dyadicPowUp base n : Rat) / (ACC_SCALE : Rat):=by
 refine Nat.strongRecOn (motive:=fun n =>
   ((base : Rat) / (BASE_SCALE : Rat)) ^ n ≤ (dyadicPowUp base n : Rat) / (ACC_SCALE : Rat)) n ?_
 intro n ih
 cases n with
 | zero =>
   rw [dyadicPowUp,Rat.pow_zero]
   have h0 : (ACC_SCALE : Rat) ≠ 0:=by intro e; exact Nat.ne_of_gt acc_scale_pos (by exact_mod_cast e)
   have : (ACC_SCALE : Rat) / (ACC_SCALE : Rat)=1:=by
     rw [Rat.div_def,Rat.mul_inv_cancel _ h0]
   rw [this]
   exact Rat.le_refl
 | succ m =>
   let k:=m + 1
   have hk : k / 2 < k:=Nat.div_lt_self (Nat.succ_pos m) (by decide)
   have ihk:=ih (k / 2) hk
   let half:=dyadicPowUp base (k / 2)
   let sq:=ceilDiv (half * half) ACC_SCALE
   have hbase_nn : (0 : Rat) ≤ (base : Rat) / (BASE_SCALE : Rat) :=
     rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)
   have hpow_nn : (0 : Rat) ≤ ((base : Rat) / (BASE_SCALE : Rat)) ^ (k / 2) :=
     rat_pow_nonneg hbase_nn (k / 2)
   have hhalf_nn : (0 : Rat) ≤ (half : Rat) / (ACC_SCALE : Rat) :=
     rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)
   have hsq_step : (((base : Rat) / (BASE_SCALE : Rat)) ^ (2 * (k / 2))) ≤ (sq : Rat) / (ACC_SCALE : Rat):=by
     rw [rat_pow_two_mul]
     have h1 : (((base : Rat) / (BASE_SCALE : Rat)) ^ (k / 2)) * (((base : Rat) / (BASE_SCALE : Rat)) ^ (k / 2))
         ≤ ((half : Rat) / (ACC_SCALE : Rat)) * ((half : Rat) / (ACC_SCALE : Rat)) :=
       rat_mul_le_mul ihk ihk hpow_nn hhalf_nn
     rw [rat_div_mul_div _ _ _ _ acc_scale_pos acc_scale_pos] at h1
     have h2 : ((half * half : Nat) : Rat) / ((ACC_SCALE * ACC_SCALE : Nat) : Rat) ≤ (sq : Rat) / (ACC_SCALE : Rat):=by
       apply rat_div_le_div_of_mul (Nat.mul_pos acc_scale_pos acc_scale_pos) acc_scale_pos
       have hc:=le_ceilDiv_mul (half * half) ACC_SCALE acc_scale_pos
       have : half * half * ACC_SCALE ≤ (sq * ACC_SCALE) * ACC_SCALE:=Nat.mul_le_mul_right ACC_SCALE hc
       simpa [Nat.mul_assoc] using this
     exact Rat.le_trans h1 h2
   rw [dyadicPowUp]
   by_cases hev : k % 2=0
   · have hk2 : k = 2 * (k / 2) := by omega
     have hev' : (m + 1) % 2 = 0 := hev
     rw [if_pos hev']
     change ((base : Rat) / (BASE_SCALE : Rat)) ^ k ≤ (sq : Rat) / (ACC_SCALE : Rat)
     rw [hk2]
     exact hsq_step
   · have hk2 : k = 2 * (k / 2) + 1 := by omega
     have hev' : (m + 1) % 2 ≠ 0 := hev
     rw [if_neg hev']
     change ((base : Rat) / (BASE_SCALE : Rat)) ^ k ≤ (ceilDiv (sq * base) BASE_SCALE : Rat) / (ACC_SCALE : Rat)
     rw [hk2,Rat.pow_succ]
     have h1 : (((base : Rat) / (BASE_SCALE : Rat)) ^ (2 * (k / 2))) * ((base : Rat) / (BASE_SCALE : Rat))
         ≤ ((sq : Rat) / (ACC_SCALE : Rat)) * ((base : Rat) / (BASE_SCALE : Rat)) :=
       Rat.mul_le_mul_of_nonneg_right hsq_step hbase_nn
     rw [rat_div_mul_div _ _ _ _ acc_scale_pos base_scale_pos] at h1
     have h2 : ((sq * base : Nat) : Rat) / ((ACC_SCALE * BASE_SCALE : Nat) : Rat)
         ≤ (ceilDiv (sq * base) BASE_SCALE : Rat) / (ACC_SCALE : Rat):=by
       apply rat_div_le_div_of_mul (Nat.mul_pos acc_scale_pos base_scale_pos) acc_scale_pos
       have hc:=le_ceilDiv_mul (sq * base) BASE_SCALE base_scale_pos
       calc
         sq * base * ACC_SCALE ≤ (ceilDiv (sq * base) BASE_SCALE * BASE_SCALE) * ACC_SCALE :=
           Nat.mul_le_mul_right ACC_SCALE hc
         _=ceilDiv (sq * base) BASE_SCALE * (ACC_SCALE * BASE_SCALE):=by
           rw [Nat.mul_assoc,Nat.mul_comm BASE_SCALE ACC_SCALE]
     exact Rat.le_trans h1 h2
theorem dyadicPowLo_sound (base : Nat) (n : Nat) :
   (dyadicPowLo base n : Rat) / (ACC_SCALE : Rat) ≤ ((base : Rat) / (BASE_SCALE : Rat)) ^ n:=by
 refine Nat.strongRecOn (motive:=fun n =>
   (dyadicPowLo base n : Rat) / (ACC_SCALE : Rat) ≤ ((base : Rat) / (BASE_SCALE : Rat)) ^ n) n ?_
 intro n ih
 cases n with
 | zero =>
   rw [dyadicPowLo,Rat.pow_zero]
   have h0 : (ACC_SCALE : Rat) ≠ 0:=by intro e; exact Nat.ne_of_gt acc_scale_pos (by exact_mod_cast e)
   have : (ACC_SCALE : Rat) / (ACC_SCALE : Rat)=1:=by
     rw [Rat.div_def,Rat.mul_inv_cancel _ h0]
   rw [this]
   exact Rat.le_refl
 | succ m =>
   let k:=m + 1
   have hk : k / 2 < k:=Nat.div_lt_self (Nat.succ_pos m) (by decide)
   have ihk:=ih (k / 2) hk
   let half:=dyadicPowLo base (k / 2)
   let sq:=(half * half) / ACC_SCALE
   have hbase_nn : (0 : Rat) ≤ (base : Rat) / (BASE_SCALE : Rat) :=
     rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)
   have hpow_nn : (0 : Rat) ≤ ((base : Rat) / (BASE_SCALE : Rat)) ^ (k / 2) :=
     rat_pow_nonneg hbase_nn (k / 2)
   have hhalf_nn : (0 : Rat) ≤ (half : Rat) / (ACC_SCALE : Rat) :=
     rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)
   have hsq_step : (sq : Rat) / (ACC_SCALE : Rat) ≤ (((base : Rat) / (BASE_SCALE : Rat)) ^ (2 * (k / 2))):=by
     rw [rat_pow_two_mul]
     have h1 : ((half : Rat) / (ACC_SCALE : Rat)) * ((half : Rat) / (ACC_SCALE : Rat))
         ≤ (((base : Rat) / (BASE_SCALE : Rat)) ^ (k / 2)) * (((base : Rat) / (BASE_SCALE : Rat)) ^ (k / 2)) :=
       rat_mul_le_mul ihk ihk hhalf_nn hpow_nn
     rw [rat_div_mul_div _ _ _ _ acc_scale_pos acc_scale_pos] at h1
     have h2 : (sq : Rat) / (ACC_SCALE : Rat) ≤ ((half * half : Nat) : Rat) / ((ACC_SCALE * ACC_SCALE : Nat) : Rat):=by
       apply rat_div_le_div_of_mul acc_scale_pos (Nat.mul_pos acc_scale_pos acc_scale_pos)
       have hd:=div_mul_le_nat (half * half) ACC_SCALE
       have : (sq * ACC_SCALE) * ACC_SCALE ≤ half * half * ACC_SCALE:=Nat.mul_le_mul_right ACC_SCALE hd
       simpa [Nat.mul_assoc] using this
     exact Rat.le_trans h2 h1
   rw [dyadicPowLo]
   by_cases hev : k % 2=0
   · have hk2 : k = 2 * (k / 2) := by omega
     have hev' : (m + 1) % 2 = 0 := hev
     rw [if_pos hev']
     change (sq : Rat) / (ACC_SCALE : Rat) ≤ ((base : Rat) / (BASE_SCALE : Rat)) ^ k
     rw [hk2]
     exact hsq_step
   · have hk2 : k = 2 * (k / 2) + 1 := by omega
     have hev' : (m + 1) % 2 ≠ 0 := hev
     rw [if_neg hev']
     change (((sq * base) / BASE_SCALE : Nat) : Rat) / (ACC_SCALE : Rat) ≤ ((base : Rat) / (BASE_SCALE : Rat)) ^ k
     rw [hk2,Rat.pow_succ]
     have h1 : ((sq : Rat) / (ACC_SCALE : Rat)) * ((base : Rat) / (BASE_SCALE : Rat))
         ≤ (((base : Rat) / (BASE_SCALE : Rat)) ^ (2 * (k / 2))) * ((base : Rat) / (BASE_SCALE : Rat)) :=
       Rat.mul_le_mul_of_nonneg_right hsq_step hbase_nn
     rw [rat_div_mul_div _ _ _ _ acc_scale_pos base_scale_pos] at h1
     have h2 : (((sq * base) / BASE_SCALE : Nat) : Rat) / (ACC_SCALE : Rat)
         ≤ ((sq * base : Nat) : Rat) / ((ACC_SCALE * BASE_SCALE : Nat) : Rat):=by
       apply rat_div_le_div_of_mul acc_scale_pos (Nat.mul_pos acc_scale_pos base_scale_pos)
       have hd:=div_mul_le_nat (sq * base) BASE_SCALE
       calc
         ((sq * base) / BASE_SCALE) * (ACC_SCALE * BASE_SCALE)
             = (((sq * base) / BASE_SCALE) * BASE_SCALE) * ACC_SCALE:=by
               rw [Nat.mul_comm ACC_SCALE BASE_SCALE,Nat.mul_assoc]
         _ ≤ (sq * base) * ACC_SCALE:=Nat.mul_le_mul_right ACC_SCALE hd
     exact Rat.le_trans h2 h1
theorem pow_le_of_dyadicUp {b : Rat} {base n tn td : Nat}
    (hb0 : 0 ≤ b) (hb : b ≤ (base : Rat) / (BASE_SCALE : Rat)) (htd : 0 < td)
    (hcert : dyadicPowUp base n * td ≤ tn * ACC_SCALE) :
    b ^ n ≤ (tn : Rat) / (td : Rat) :=
  Rat.le_trans (rat_pow_mono_base hb hb0 n)
    (Rat.le_trans (dyadicPowUp_sound base n)
      (rat_div_le_div_of_mul acc_scale_pos htd hcert))
theorem pow_lt_of_dyadicUp {b : Rat} {base n tn td : Nat}
    (hb0 : 0 ≤ b) (hb : b ≤ (base : Rat) / (BASE_SCALE : Rat)) (htd : 0 < td)
    (hcert : dyadicPowUp base n * td < tn * ACC_SCALE) :
    b ^ n < (tn : Rat) / (td : Rat):=by
  have h1:=Rat.le_trans (rat_pow_mono_base hb hb0 n) (dyadicPowUp_sound base n)
  have h2:=rat_div_lt_div_of_mul acc_scale_pos htd hcert
  grind
theorem le_pow_of_dyadicLo {b : Rat} {base n tn td : Nat}
    (hb : (base : Rat) / (BASE_SCALE : Rat) ≤ b) (htd : 0 < td)
    (hcert : tn * ACC_SCALE ≤ dyadicPowLo base n * td) :
    (tn : Rat) / (td : Rat) ≤ b ^ n :=
  Rat.le_trans (rat_div_le_div_of_mul htd acc_scale_pos hcert)
    (Rat.le_trans (dyadicPowLo_sound base n)
      (rat_pow_mono_base hb (rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)) n))
end A156.P2
end
section
set_option maxRecDepth 16000
set_option exponentiation.threshold 23000
set_option maxHeartbeats 950000
section
namespace R1R2
namespace Wire
def Digits : List Nat→ Type
 | []=>Unit
 | r :: rs=>Fin r × Digits rs
def rank : (rs : List Nat)→ Digits rs→ Nat
 | [],_=>0
 | r :: rs,x=>x.1.val + r * rank rs x.2
theorem rank_lt (rs : List Nat) (x : Digits rs) : rank rs x < rs.prod:=by
 induction rs with
 | nil=>exact Nat.zero_lt_one
 | cons r rs ih =>
  rw [rank,List.prod_cons]
  have bound:=Nat.mul_le_mul_left r (Nat.succ_le_of_lt (ih x.2))
  rw [Nat.mul_succ] at bound
  rw [Nat.add_comm]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left x.1.isLt _) bound
private theorem headPos {r n : Nat} {rs : List Nat} (h : n < (r :: rs).prod) : 0 < r:=by
  cases r with
  | zero=>simp at h
  | succ r=>exact Nat.succ_pos r
private theorem tailLt {r n : Nat} {rs : List Nat} (h : n < (r :: rs).prod) :
    n / r < rs.prod :=
  Nat.div_lt_of_lt_mul (by rwa [List.prod_cons] at h)
def unrank : (rs : List Nat)→ (n : Nat)→ n < rs.prod→ Digits rs
 | [],_,_=>()
 | r :: rs,n,h=>(⟨n % r,Nat.mod_lt n (headPos h)⟩,unrank rs (n / r) (tailLt h))
theorem rank_unrank (rs : List Nat) (n : Nat) (h : n < rs.prod) :
  rank rs (unrank rs n h)=n:=by
 induction rs generalizing n with
 | nil=>simp at h; exact h.symm
 | cons r rs ih =>
  simp only [unrank,rank,ih,Nat.mod_add_div]
theorem unrank_rank (rs : List Nat) (x : Digits rs) :
   unrank rs (rank rs x) (rank_lt rs x)=x:=by
 induction rs with
 | nil=>cases x; rfl
 | cons r rs ih =>
   rw [unrank]
   apply Prod.ext
   · apply Fin.ext
     exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt x.1.isLt)
   · have hd : rank (r :: rs) x / r=rank rs x.2:=by
       rw [rank,Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.1.isLt),
         Nat.div_eq_of_lt x.1.isLt,Nat.zero_add]
     simp only [hd,ih]
def write (w : Nat) (rs : List Nat) (x : Digits rs) : BitVec w :=
 BitVec.ofNat w (rank rs x)
def read (rs : List Nat) {w : Nat} (b : BitVec w) : Option (Digits rs) :=
  if h : b.toNat < rs.prod then some (unrank rs b.toNat h) else none
theorem read_write (rs : List Nat) (w : Nat) (h : rs.prod ≤ 2^w) (x : Digits rs) :
  read rs (write w rs x)=some x:=by
 have hw : (write w rs x).toNat=rank rs x :=
  (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (rank_lt _ _) h))
 simp only [read,hw,dif_pos (rank_lt rs x),unrank_rank]
theorem write_read (rs : List Nat) (w : Nat) (b : BitVec w) (x : Digits rs)
   (h : read rs b=some x) : write w rs x=b:=by
 unfold read at h
 split at h
 · cases Option.some.inj h
   simp [write,rank_unrank]
 · cases h
theorem reject_iff (rs : List Nat) {w : Nat} (b : BitVec w) :
    read rs b=none ↔ rs.prod ≤ b.toNat:=by
  unfold read
  split <;> simp_all
def lows : List Nat :=
 [2^97] ++ List.replicate 131 (2^121) ++ [2^4171,2^84] ++ List.replicate 4 (2^104)
def trailer : List Nat:=[7, 8, 8, 12, 22, 174, 197, 186, 201, 161]
def fields : List Nat:=lows ++ List.replicate 167 176 ++ trailer
abbrev width : Nat:=8 * 2741
def side : Nat:=24402386023335936
def groupRadix : Nat:=959512576
theorem factors :
  lows.prod=2^20619∧trailer.prod=side∧groupRadix=176^4 ∧
  fields.prod=2^20619 * (176^167 * side):=by decide +kernel
theorem capacity : 2^(8*2739) < fields.prod ∧ fields.prod ≤ 2^width:=by decide +kernel
theorem parse_after_write (x : Digits fields) : read fields (write width fields x)=some x :=
 read_write fields width capacity.2 x
theorem canonical (b : BitVec width) (x : Digits fields) (h : read fields b=some x) :
  write width fields x=b :=
 write_read fields width b x h
theorem no_alias (a b : BitVec width) (x : Digits fields)
  (ha : read fields a=some x) (hb : read fields b=some x) : a=b :=
 (canonical a x ha).symm.trans (canonical b x hb)
def base : Nat:=2^32
def step (rem d : Nat) : Nat:=rem * base + d
theorem step_width {rem d : Nat} (hr : rem < groupRadix) (hd : d < base) :
    step rem d < 2^62∧step rem d / groupRadix < base∧step rem d % groupRadix < groupRadix:=by
  unfold step base groupRadix at *
  omega
theorem divide_step (high d : Nat) :
  let t:=step (high % groupRadix) d
  (high * base + d) / groupRadix=high / groupRadix * base + t / groupRadix ∧
  (high * base + d) % groupRadix=t % groupRadix:=by
 have e : high * base + d =
   groupRadix * (high / groupRadix * base) + step (high % groupRadix) d:=by
  unfold step
  rw [← Nat.mul_assoc,← Nat.add_assoc,← Nat.add_mul,Nat.add_comm
   (groupRadix * (high / groupRadix)),Nat.mod_add_div]
 rw [e,Nat.mul_add_div (by decide : 0 < groupRadix),Nat.mul_add_mod]
 exact ⟨rfl,rfl⟩
def stage (b : BitVec width) : Nat→ Nat
 | 0=>b.toNat / 2^20619
 | j + 1=>stage b j / groupRadix
theorem stage_formula (b : BitVec width) (j : Nat) :
  stage b j=b.toNat / (2^20619 * groupRadix^j):=by
 induction j with
 | zero=>rw [stage,Nat.pow_zero,Nat.mul_one]
 | succ j ih =>
  rw [stage,ih,Nat.div_div_eq_div_mul,Nat.pow_succ groupRadix j,Nat.mul_assoc]
-- One spare digit from pass 42 is the bottom digit of the trailer.
def trailerValue (x : Nat) := x / (2^20619 * 176^167)
theorem trailer_cut (b : BitVec width) :
  read fields b=none ↔ side ≤ trailerValue b.toNat:=by
 have hp : 0 < 2^20619 * 176^167:=by decide +kernel
 rw [reject_iff,trailerValue,factors.2.2.2,← Nat.mul_assoc (2^20619) (176^167) side,
  Nat.mul_comm (2^20619 * 176^167)]
 rw [← Nat.not_lt,← Nat.not_lt (a:=b.toNat / (2^20619 * 176^167)), Nat.div_lt_iff_lt_mul hp]
theorem trailer_join (x : BitVec width) :
 trailerValue x.toNat % 176 + 176 * stage x 42 = trailerValue x.toNat:=by
 have e : stage x 42 = trailerValue x.toNat / 176:=by
  rw [stage_formula,trailerValue,Nat.div_div_eq_div_mul,Nat.mul_assoc]
  rfl
 rw [e,Nat.mod_add_div]
theorem trailer_fits (x : BitVec width) : trailerValue x.toNat < 2^64:=by
 rw [trailerValue,Nat.div_lt_iff_lt_mul (by decide +kernel)]
 exact Nat.lt_of_lt_of_le x.isLt (by decide +kernel)
def limbs (j : Nat) : Nat:=(10716 - 238*j) / 256
theorem schedule :
  (∀ j : Fin 42,2^1309 ≤ base^(limbs j.val) * groupRadix^j.val ∧
   base^(limbs j.val - 1) * groupRadix^j.val < 2^1309) ∧
  ((List.range 42).map limbs).sum=937:=by decide +kernel
theorem high_bound (b : BitVec width) : stage b 0 < 2^1309:=by
 rw [stage]
 exact Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le b.isLt (by decide +kernel))
theorem all_limb_bounds (b : BitVec width) (j : Fin 42) :
  stage b j.val < base^(limbs j.val):=by
 have hj : stage b j.val=stage b 0 / groupRadix^j.val:=by
  rw [stage_formula,stage,Nat.div_div_eq_div_mul]
 rw [hj,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < groupRadix))]
 exact Nat.lt_of_lt_of_le (high_bound b) (schedule.1 j).1
theorem last_quotient (b : BitVec width) : stage b 42 < 2^60:=by
 rw [stage_formula,Nat.div_lt_iff_lt_mul (by decide +kernel)]
 exact Nat.lt_of_lt_of_le b.isLt (by decide +kernel)
def offset (w : Nat→ Nat) : Nat→ Nat
 | 0=>0
 | j + 1=>offset w j + w j
def piece (w : Nat→ Nat) (x j : Nat):=x / 2^(offset w j) % 2^(w j)
theorem join_unique {rad r s c d : Nat} (hc : c < rad) (hd : d < rad)
    (h : rad * r + c=rad * s + d) : r=s∧c=d:=by
  have hp : 0 < rad:=by omega
  have carry:=congrArg (· % rad) h
  simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hd] at carry
  subst d
  exact ⟨Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel h),rfl⟩
def sibling (w b hi cur : Nat→ Nat) (x j : Nat) : Nat :=
 2^(b j) * (2^(w j)*hi j + piece w x j) + cur j % 2^(b j)
end Wire
namespace Cost
def Fits (blocks ordinary : Nat) : Prop :=
 5024 * blocks ≤ 4121 * 2741∧130 * blocks + ordinary ≤ 200 * 2741
theorem ceilings (blocks ordinary : Nat) :
  Fits blocks ordinary ↔ blocks ≤ 2248∧130 * blocks + ordinary ≤ 548200:=by
 unfold Fits
 omega
theorem model :
  1 + (17 + 12*9 + 15 + 49 + 5 + 38*9 + 1 + (4-1)) +
   ((437+391+438+398) + (9+10+9+9) + (3*1+2) + 1)=2248 ∧
  130 * 2248 + 251200=543440 ∧
  4121*2741 - 5024*2248=1709 ∧
  548200 < 2^36:=by decide +kernel
theorem headroom (extraBlocks extraCycles : Nat) :
  Fits (2248 + extraBlocks) (251200 + extraCycles) ↔
  extraBlocks ≤ 0∧130*extraBlocks + extraCycles ≤ 4760:=by
 unfold Fits
 omega
end Cost
end R1R2
end
section
namespace Route156
open R1R2.Wire
def mb : List (List Nat):=[[3, 7, 6, 5, 4, 4, 3], [3, 7, 6, 5, 4, 3, 2, 4], [3, 7, 6, 5, 4, 3, 4], [19, 8, 7, 6, 4, 4, 4], [3, 7, 8, 4, 4]]
def ht : List Nat:=[9,10,9,9]
def fixedSums : List Nat:=[437, 391, 438, 398]
abbrev Flag:=Fin 2
def row (l : Nat):=mb.getD l []
def ownerRow (s t : Flag) : List Nat :=
 let u:=4 + s.val + t.val
 (List.range u).map fun k=>if k=0 then 0 else (row 4).getD (u-k-1) 0
def layerRow (l f : Nat) : List Nat :=
 let h:=ht.getD l 0 - f
 (List.range (h-1-(if l=3 then 1 else 0))).map fun j =>
  if j=0 then 0 else (row l).getD (h-(j+1)-1) 0
def slots (s t : Flag) : List Nat :=
 ownerRow s t ++ layerRow 0 0 ++ layerRow 1 s.val ++ layerRow 2 0 ++ layerRow 3 t.val
def matched (s t : Flag) (j : Nat):=(slots s t).getD j 0
def sent (s t : Flag) (j : Nat):=120 - matched s t j
theorem shape :
  ∀ s t : Flag,(slots s t).length=36 ∧
   offset (sent s t) 36=4171∧(∀ j : Fin 36,matched s t j.val ≤ 9):=by
 decide +kernel
def blockModel (s t : Flag) : Nat :=
 let u:=4 + s.val + t.val
 let fts:=(17+12*9+15) + 49 + 5 + 38*9 + 1 + (u-1)
 let layers:=fixedSums.sum + (ht.sum - s.val - t.val) + (3*1+2) + 1
 1 + fts + layers
theorem exact_model : ∀ s t : Flag,blockModel s t=2248:=by decide +kernel
theorem sufficient {s t : Flag} {b o : Nat} (hb : b ≤ blockModel s t) (ho : o ≤ 255960) :
    R1R2.Cost.Fits b o:=by
  rw [exact_model] at hb
  unfold R1R2.Cost.Fits
  omega
end Route156
end
section
namespace Route156
open R1R2.Wire
private theorem digit_lt {b v q d : Nat} (hv : v < q) (hd : d < b) :
    b*v + d < b*q:=by
  have e:=Nat.mul_le_mul_left b (Nat.succ_le_of_lt hv)
  rw [Nat.mul_succ] at e
  omega
theorem pad (s t : Flag) (x : BitVec 4171) : x.toNat < 2^(offset (sent s t) 36):=by
 rw [(shape s t).2.1]
 exact x.isLt
def reconstruct (s t : Flag) (high cur : Nat→ Nat) (x : BitVec 4171) (j : Nat) : BitVec 129 :=
 let b:=matched s t j
 let e := x.extractLsb' (offset (sent s t) j) (sent s t j)
 BitVec.ofNat 129 (high j * 2^120 + e.toNat * 2^b + cur j % 2^b)
theorem physical_value (s t : Flag) (hi cur : Nat→ Nat) (x : BitVec 4171) {j : Nat}
    (hj : j < 36) (hh : hi j < 176) :
    (reconstruct s t hi cur x j).toNat =
      sibling (sent s t) (matched s t) hi cur x.toNat j ∧
    (reconstruct s t hi cur x j).toNat < 176 * 2^120:=by
  have hb : matched s t j ≤ 9:=(shape s t).2.2 ⟨j,hj⟩
  have hp : 2^(matched s t j) * 2^(sent s t j)=2^120:=by
    rw [← Nat.pow_add,show matched s t j + sent s t j=120 by unfold sent; omega]
  have hn : sibling (sent s t) (matched s t) hi cur x.toNat j < 176 * 2^120:=by
    unfold sibling
    rw [Nat.mul_comm 176,← hp,Nat.mul_assoc]
    exact digit_lt (digit_lt hh (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))))
      (Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2)))
  have he : (reconstruct s t hi cur x j).toNat =
      sibling (sent s t) (matched s t) hi cur x.toNat j:=by
    simp only [reconstruct,BitVec.toNat_ofNat,BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow]
    have eq : hi j * 2^120 + piece (sent s t) x.toNat j * 2^(matched s t j) +
        cur j % 2^(matched s t j) =
        sibling (sent s t) (matched s t) hi cur x.toNat j:=by
      unfold sibling
      rw [Nat.mul_add,← Nat.mul_assoc,hp,Nat.mul_comm (hi j),Nat.mul_comm (piece _ _ _)]
    unfold piece at eq
    rw [eq,Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide +kernel : 176*2^120 < 2^129))]
  exact ⟨he,he.symm ▸ hn⟩
def joinChecked (cap rad r c : Nat) : Option Nat :=
 if r*rad+c < cap then some (r*rad+c) else none
theorem strip_join {cap rad value : Nat} (h : value < cap) :
    joinChecked cap rad (value / rad) (value % rad)=some value:=by
  unfold joinChecked
  rw [Nat.mul_comm,Nat.div_add_mod,if_pos h]
theorem boundary {rad c q z r : Nat} (hc : c < rad) (hz : z < rad) :
    r*rad+c < q*rad+z ↔ r < q∨(r=q∧c < z):=by
  rw [Nat.mul_comm r,Nat.mul_comm q]
  rcases Nat.lt_trichotomy r q with e|e|e
  · have:=digit_lt e hc
    omega
  · subst r
    omega
  · have:=digit_lt e hz
    omega
def splice (v cur : Nat):=BitVec.ofNat 129 (v * 2^19 + cur % 2^19)
theorem top_range {v : Nat} (h : v < 176*2^101) (cur : Nat) :
    (splice v cur).toNat=v * 2^19 + cur % 2^19 ∧
    (splice v cur).toNat < 176*2^120:=by
  unfold splice
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : v*2^19+cur%2^19 < 2^129)]
  exact ⟨rfl,by omega⟩
theorem top_roundtrip (node cur : Nat) (hb : node < 176*2^120) (hm : node%2^19=cur%2^19) :
  let v:=node / 2^19
  joinChecked (176*2^101) 133219 (v/133219) (v%133219)=some v ∧
   (splice v cur).toNat=node:=by
 have hv : node/2^19 < 176*2^101:=by omega
 exact ⟨strip_join hv,by rw [(top_range hv cur).1,← hm]; omega⟩
def picked (D v : Nat):=if v < 5*D then v/5 else D + (v-5*D)/6
def extra (D v : Nat):=if v < 5*D then 0 else (v-5*D)%6/3
def owner (a b u : Nat) :=
 u%16 + 16*(if a < 4800 then extra 312 b else extra 960 a + 2*extra 312 b)
set_option maxRecDepth 4096 in
theorem owner_range (a b u : Nat) :
  owner a b u < (if a < 4800 then 1 else 2) * (if b < 1560 then 1 else 2) * 16:=by
 by_cases ha : a < 4800 <;> by_cases hb : b < 1560 <;>
  simp [owner,extra,ha,hb] <;> omega
end Route156
end
end
section
noncomputable section
namespace A156.Tail
open A156.C4 A156.Coverage
open scoped Classical
variable {A B : Type} {n : Nat}
theorem mass_rat (xs : List A) (P : A→ Prop) :
  ratSum (xs.map fun x ↦ ind (P x))=((mass xs (fun _ ↦ 1) P : Nat) : Rat):=by
 induction xs with
 | nil=>simp [mass,ratSum]
 | cons x xs ih =>
  by_cases h : P x <;> simp [ind,mass,ratSum,h,Rat.zero_add] at ih ⊢ <;> grind
theorem unique_bound (hn : 0 < n) (P : Fin n→ Prop)
  (uniq : ∀ x y,P x→ P y→ x=y) :
  (uniform n hn).prob P ≤ (n : Rat)⁻¹ := by
 have e:=A156.Chronology.inject_mass (n:=1) P (fun _ _ ↦ 0)
  (fun x y hx hy _ ↦ uniq x y hx hy)
 have er:=Rat.natCast_le_natCast.mpr e
 change (n : Rat)⁻¹ * ratSum _ ≤ _
 rw [mass_rat]
 have:=rat_mul_le_mul_of_nonneg_left
  (rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr hn)) er
 simpa only [show ((1 : Nat) : Rat)=1 by rfl,Rat.mul_one] using this
theorem sum_pick (xs : List A) (nd : xs.Nodup) (x : A) (f : A→ Rat) :
   ratSum (xs.map fun y ↦ ind (x=y) * f y)=(if x ∈ xs then f x else 0):=by
 induction xs with
 | nil=>simp [ratSum]
 | cons y ys ih =>
   obtain ⟨ny,ns⟩:=List.nodup_cons.mp nd
   simp only [List.map_cons,ratSum,ih ns,List.mem_cons]
   by_cases eq : x=y
   · subst x
     simp [ind,ny,Rat.one_mul,Rat.add_zero]
   · simp [ind,eq,Rat.zero_mul,Rat.zero_add]
theorem pick (i : Fin n) (f : Fin n→ Rat) :
  ratSum ((List.finRange n).map fun j ↦ ind (i=j)*f j)=f i:=by
 rw [sum_pick _ (List.nodup_finRange _) i f,if_pos (List.mem_finRange i)]
theorem atom (hn : 0 < n) (i : Fin n) :
  (uniform n hn).prob (fun j ↦ j=i)=(n : Rat)⁻¹ := by
 have e:=pick i (fun _ ↦ 1)
 simp only [Rat.mul_one] at e
 change (n : Rat)⁻¹ * ratSum _=_
 simp only [eq_comm (b:=i),e,Rat.mul_one]
theorem commute_sum (a : Mean A) (xs : List B) (f : A→ B→ Rat) :
  a.run (fun x ↦ ratSum (xs.map (f x)))=ratSum (xs.map fun i ↦ a.run fun x ↦ f x i):=by
 induction xs with
 | nil=>simp only [List.map_nil,ratSum,Mean.const]
 | cons x xs ih=>simp only [List.map_cons,ratSum,Mean.add,ih]
theorem reindex (a : Mean A) (hn : 0 < n) (code : A→ Fin n)
   (inj : ∀ x y,code x=code y→ x=y) (onto : ∀ i,∃ x,code x=i)
   (equal : ∀ x,a.prob (fun y ↦ y=x)=(n : Rat)⁻¹) (f : Fin n→ Rat) :
   a.run (fun x ↦ f (code x))=(uniform n hn).run f:=by
 have key : (fun i ↦ a.run fun x ↦ ind (code x=i) * f i) =
     (fun i ↦ (n : Rat)⁻¹ * f i):=by
   funext i
   obtain ⟨y,rfl⟩:=onto i
   have h (x) : code x=code y ↔ x=y:=⟨inj x y,fun e ↦ e ▸ rfl⟩
   rw [a.right]
   simp only [h]
   exact congrArg (· * f (code y)) (equal y)
 have eq:=commute_sum a (List.finRange n) (fun x j ↦ ind (code x=j)*f j)
 simp only [pick,key,ratSum_map_mul_left] at eq
 exact eq
end A156.Tail
end
end
section
namespace A156.RepairMode17
def code (a b c : Nat):=a + 4*b + 16*c
def prices : Array Nat := #[0,1048576,4503668633108480,0x1010011011100000,69005737984,286261248,17825792,3276832,0x320072b7fe22e0,0x20b20272b7fe22e0,0xb0ba0776b7fea6e0,9007417089983200,9007337565978848,603324512,0xb20072b7fe22e0,0x320032b7fe22e0,138311237856,586285152,586285088,9007346223022816,872284384,0xb20272b7fe22e0,49414176,32,9007348370506464,15859744,9007337633087712,0x32003200000020,0x20b20272003222e0,0x20b2027222f222e0,0xb0ba077626f2a6e0,0xb20072002000e0,0xb0ba0776a6f2a6e0,0x32007200200060,0x20b2027200f222e0,0x20b20272007222e0,0xb0ba0776a7f6a6e0,0x9008050400008400,32768]
def which : Array Nat := #[0,0,0,0,0,0,0,1,2,2,3,0,0,0,0,0,0,0,0,4,2,3,0,0,0,0,0,0,0,0,5,2,3,0,0,0,0,0,0,0,0,6,2,3,0,0,0,0,0,0,0,0,1,2,3,0,0,0,0,0,0,0,7,8,9,10,0,0,0,0,0,0,0,0,11,9,10,0,0,0,0,0,0,0,0,12,9,10,0,0,0,0,0,0,0,0,13,14,10,0,0,0,0,0,0,0,0,7,15,10,0,0,0,0,0,0,0,7,8,9,10,0,0,0,0,0,0,0,0,11,9,10,0,0,0,0,0,0,0,0,12,9,10,0,0,0,0,0,0,0,0,13,14,10,0,0,0,0,0,0,0,0,7,15,10,0,0,0,0,0,0,0,7,8,9,10,0,0,0,0,0,0,0,0,11,9,10,0,0,0,0,0,0,0,0,12,9,10,0,0,0,0,0,0,0,0,13,14,10,0,0,0,0,0,0,0,0,7,15,10,0,0,0,0,0,0,0,7,8,9,10,0,0,0,0,0,0,0,0,11,9,10,0,0,0,0,0,0,0,0,12,9,10,0,0,0,0,0,0,0,0,13,14,10,0,0,0,0,0,0,0,0,7,15,10,0,0,0,0,0,0,0,7,8,9,10,0,0,0,0,0,0,0,0,11,9,10,0,0,0,0,0,0,0,0,16,9,10,0,0,0,0,0,0,0,0,17,14,10,0,0,0,0,0,0,0,0,7,15,10,0,0,0,0,0,0,0,7,8,9,10,0,0,0,0,0,0,0,0,11,9,10,0,0,0,0,0,0,0,0,16,9,10,0,0,0,0,0,0,0,0,18,14,10,0,0,0,0,0,0,0,0,7,11,10,0,0,0,0,0,0,0,7,8,9,10,0,0,0,0,0,0,0,0,19,9,10,0,0,0,0,0,0,0,0,20,21,10,0,0,0,0,0,0,0,0,22,8,10,0,0,0,0,0,0,0,0,23,24,10,0,0,0,0,0,0,0,7,15,9,10,0,0,0,0,0,0,0,0,12,9,10,0,0,0,0,0,0,0,0,18,21,10,0,0,0,0,0,0,0,0,25,8,10,0,0,0,0,0,0,0,0,0,26,10,0,0,0,0,0,0,0,27,28,29,30,0,0,0,0,0,0,0,0,31,29,32,0,0,0,0,0,0,0,0,33,34,32,0,0,0,0,0,0,0,0,27,35,36,0,0,0,0,0,0,0,0,0,31,36,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,37,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38]
def domain : Array Nat := #[0x1010011011100000,0xb0ba0776b7fea6e0,0xb0ba0776b7fea6e0,0xb0ba0776b7fea6e0,0xb0ba0776b7fea6e0,0xb0ba0776b7fea6e0,0xb0ba0776b7fea6e0,0xb0ba0776b7fea6e0,0xb0ba0776b7fea6e0,0xb0ba0776b7fea6e0,0xb0ba0776b7fea6e0,0xb0ba0776b7fea6e0,42720]
def supported (w key : Nat) : Bool:=(domain[w]?.getD 0).testBit key
def broad (w m h key : Nat) : Bool :=
 let i:=(w*5 + (m-13))*11 + if h=m then 10 else h
 let id:=which[i]?.getD prices.size
 (prices[id]?.getD 0).testBit key
end A156.RepairMode17
end


