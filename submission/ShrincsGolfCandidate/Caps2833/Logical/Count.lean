import Mathlib.Tactic
import ShrincsGolf.Oracle
import ShrincsGolfCandidate.Caps2833.Arithmetic.Fees
import Mathlib.Analysis.Complex.ExponentialBounds

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Logical.Count
set_option autoImplicit false
set_option maxHeartbeats 1000000

def rootOwners (r : Bool) := if r then 16 else 8

def owners (route : Bool) (row : Nat) :=
  if row=0 then rootOwners route else if row=1 then 16*rootOwners route else 256

def childOwner (o i : Nat) := (o%16)*16+i

/-- Every next-row address reachable from the parent's live owners lies in the
newly computed row. The terminal row has no next-row read. -/
theorem childOwner_lt (r : Bool) (row o i : Nat) (live : o<owners r row) (digit : i<16) :
  childOwner o i < owners r (row+1) := by
  by_cases zero : row=0
  · subst row; cases r <;> simp [owners,rootOwners,childOwner] at * <;> omega
  · have hm:=Nat.mod_lt o (by decide : 0<16)
    simp [owners,rootOwners,childOwner,zero] <;> omega

/-- Recomputing a row only on its live prefix preserves every child read of its predecessor. -/
theorem read_restrict {α : Type} (route : Bool) (row o i : Nat)
    (live : o<owners route row) (digit : i<16) (full clipped : Nat→α)
    (same : ∀j,j<owners route (row+1) → full j=clipped j) :
    full (childOwner o i)=clipped (childOwner o i) := same _ (childOwner_lt route row o i live digit)

def shape (r : Bool) : Nat → List Nat
 | 0 => [5,8,9,10]
 | 5 => [5,6,if r then 7 else 6,6,8]
 | 9 => [6,8,8,4]
 | 11 => [7,8,10,16]
 | _ => [7,8,8,4]

def depth (row : Nat) := if row=11 then 3 else 4

def weight : Nat → Nat | 0=>10 | 5=>12 | 11=>18 | _=>11

def singleTree (r : Bool) (row : Nat) :=
  let d := depth row
  let c := shape r row
  (2^(d+1)-1) + ((List.range d).map (fun i=>2^(i+1)*c[i]!)).sum +
    (if row=5 ∨ row=11 then 2^d*c[d]! else 0)

def forestFixed (r : Bool) := 1 + (8+4)*258 + (rootOwners r-1) +
    ((List.range 12).map (fun row => owners r row * singleTree r row)).sum

def forestVerify (r : Bool) := 1 + (if r then 4 else 3) + ((List.range 12).map
    (fun row => 1 + depth row + ((shape r row).take (depth row)).sum + weight row)).sum

/-- Cost of a full WOTS tree with its private tape and all internal merges.
The six-block endpoint compression and the one-block internal merges are distinct. -/
def wotsTree (leaves chains base extra : Nat) :=
  leaves*((base-1)*chains+extra+6) + (leaves-1) + 258*(leaves*chains/512)

def top := 5*258+24+7*258+150 + 124*((53-1)*21+16+6) + 194*(65*20+6) + 317

def htFixed : Bool → Nat
 | false => top + wotsTree 1024 22 42 14 + wotsTree 1024 22 42 14 + wotsTree 512 21 53 2
 | true => top + wotsTree 1024 23 36 7 + wotsTree 1024 22 42 17 + wotsTree 512 21 53 11

def fixed (r : Bool) := forestFixed r + htFixed r

theorem exact : owners false 1=128 ∧ owners true 1=256 ∧ singleTree false 1=205 ∧
  forestFixed false=606248 ∧ forestFixed true=636984 ∧ forestVerify false=524 ∧ forestVerify true=526 ∧
  top=395087 ∧ fixed false=3483470 ∧ fixed true=3415906 ∧
  (256-owners false 1)*singleTree false 1=26240 := by decide +kernel

#print axioms childOwner_lt
#print axioms read_restrict
#print axioms exact
end ShrincsGolfCandidate.Caps2833.Logical.Count
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev Dig := BitVec 256
abbrev MerkleSize : Nat := 36079*2^112
abbrev ChainSize : Nat := 36079*2^113

/-- The SHA input's low 128 bits provide the fixed-width plane. The high 128
bits select a residue. The sixteen/fifteen unused bits in the low half vanish. -/
def project (width : Nat) (raw : Dig) : Nat :=
  raw.toNat % 2^width + 2^width * (raw.toNat / 2^128 % 36079)

theorem project_lt (width : Nat) (raw : Dig) : project width raw < 36079*2^width := by
  have low := Nat.mod_lt raw.toNat (by positivity : 0<2^width)
  have high := Nat.mod_lt (raw.toNat / 2^128) (by decide : 0<36079)
  have m := Nat.mul_le_mul_left (2^width) (show raw.toNat /2^128%36079 ≤ 36078 by omega)
  unfold project;omega

/-- A fixed-length little-endian u64 list, including word truncation by the physical stores. -/
def packWords : List Nat → Nat
 | [] => 0
 | a::w => a%2^64 + 2^64*packWords w

def oneBlock (words : List Nat) : Query := ⟨0,BitVec.ofNat 512 (packWords words)⟩

def privateQuery (sk : SecretKey) (tag l tree idx : Nat) : Query :=
  ⟨0,BitVec.ofNat 512 ((tag+256*l+4096*idx)%2^64 + 2^64*(tree%2^64) + 2^128*(sk.toNat%2^128))⟩

def chainQuery (l lf tree c step val : Nat) : Query :=
  oneBlock [24+256*l+4096*lf+2^24*c+2^32*step,tree,val,val/2^64%2^49,0,0,val/2^113,0]

/-- An endpoint's 129th bit is collected in word 47 of this six-block SHA input. -/
def leafQuery (l lf tree : Nat) (ends : List Nat) : Query :=
  let body := ends.flatMap (fun x=>[x,x/2^64])
  let hi := (List.range ends.length).foldl (fun acc i=>acc+(ends[i]!/2^128)*2^i) 0
  let words := (28+256*l+4096*lf+2^24*tree)::(body++List.replicate (46-body.length) 0++[hi])
  ⟨5,BitVec.ofNat 3072 (packWords words)⟩

def mergeQuery (l level j tree left right : Nat) : Query :=
  oneBlock [32+256*l+4096*level+65536*j,tree,left,left/2^64,right,right/2^64,0,0]

def digestQuery (l lf tree ctr : Nat) (child : Dig) : Query :=
  ⟨0,BitVec.ofNat 512 ((36+256*l+4096*lf+2^24*ctr)%2^64 + 2^64*(tree%2^64) + 2^128*child.toNat)⟩

def merkleValue (h : Hash) (q : Query) := project 112 (h q)
def chainValue (h : Hash) (q : Query) := project 113 (h q)

#print axioms project_lt
end ShrincsGolfCandidate.Caps2833.Logical
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.MomentPrice
open F5Caps2833.MomentArithmetic
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- A common multiplicative bound on the true signing moment for a single
charged SHA compression, so the remaining per-stage bounds are rational. -/
theorem step : (2:ℝ)^((16:ℝ)/3744996)≤(R:ℝ) := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  calc
   _ ≤ Real.exp (0.6931471808*(16/3744996)) := Real.exp_le_exp.mpr
       (mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (by norm_num))
   _ ≤ 1/(1-0.6931471808*(16/3744996)) :=
       Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
   _ = _ := by norm_num [R,logUpper]

def detCap (r : Bool) : ℚ := 2^14 * (if r then 150943278 else 184377775)/100000000

private theorem cap_exp (f : Nat) (x y : ℝ) (rem : 0 ≤ (16:ℝ)*f/3744996-14)
    (hx : (0.6931471808:ℝ)*(16*f/3744996-14)≤x) (ex : Real.exp x≤y) :
 (2:ℝ)^((16:ℝ)*f/3744996) ≤ (2:ℝ)^(14:Nat)*y := by
  have he:=(mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le rem).trans hx
  rw [show (16:ℝ)*f/3744996=(14:ℝ)+(16*f/3744996-14) by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),
      show (2:ℝ)^(14:ℝ)=(2:ℝ)^(14:Nat) from Real.rpow_natCast _ _,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr he).trans ex) (by positivity)

theorem fixed_real (r : Bool) : (2:ℝ)^((16:ℝ)*Count.fixed r/3744996) ≤ (detCap r : ℝ) := by
  cases r with
  | false=>
    have ex : Real.exp (6118165909/10000000000)≤184377775/100000000 := by
      refine (Real.exp_bound' (x:=6118165909/10000000000) (by norm_num) (by norm_num) (n:=12) (by decide)).trans ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    rw [show Count.fixed false=3483470 by decide +kernel]
    convert cap_exp 3483470 _ _ (by norm_num) (by norm_num) ex using 1 <;> norm_num [detCap]
  | true=>
    have ex : Real.exp (4117339371/10000000000)≤150943278/100000000 := by
      refine (Real.exp_bound' (x:=4117339371/10000000000) (by norm_num) (by norm_num) (n:=12) (by decide)).trans ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    rw [show Count.fixed true=3415906 by decide +kernel]
    convert cap_exp 3415906 _ _ (by norm_num) (by norm_num) ex using 1 <;> norm_num [detCap]

def stageCounts : Bool→List Nat
 | false=>[4708368718770033967667469472429254,4324107740631707942401869142561158,3504347682330904390901184007561194,3504347682330904390901184007561194]
 | true=>[3646688659466712044662154897644370,4064421039921872526461796897406893,3353904537035030488315156156277422,3814411267210776329190458860606108]

def conditional (r : Bool) := detCap r * ((stageCounts r).map (fun n=>geom (unit*n))).prod
def total := geom hit * ((73377:ℚ)/217325*conditional false +143948/217325*conditional true)

theorem price : 65402<total ∧ total≤65403 := by decide +kernel

#print axioms step
#print axioms fixed_real
#print axioms price
end ShrincsGolfCandidate.Caps2833.Logical.MomentPrice
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.ScanMoment
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable def avg {A : Type} [Fintype A] (f : A → ℚ) : ℚ := (∑ x,f x)/(Fintype.card A:ℚ)

theorem avg_const {A : Type} [Fintype A] [Nonempty A] (c : ℚ) : avg (fun _ : A=>c)=c := by
  have hn : (Fintype.card A:ℚ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg,nsmul_eq_mul,hn]

theorem avg_le {A : Type} [Fintype A] (f g : A→ℚ) (bound : ∀ a,f a≤g a) : avg f≤avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _=>bound i)) (Nat.cast_nonneg _)

theorem avg_mul {A : Type} [Fintype A] (c : ℚ) (f : A→ℚ) : avg (fun a=>c*f a)=c*avg f := by
  unfold avg;rw [←Finset.mul_sum];ring

theorem avg_equiv {A B : Type} [Fintype A] [Fintype B] (e : A≃B) (f : B→ℚ) : avg (fun a=>f (e a))=avg f := by
  unfold avg;rw [e.sum_comp,Fintype.card_congr e]

theorem avg_product {A B : Type} [Fintype A] [Fintype B] (f : A→B→ℚ) :
  avg (fun p : A×B=>f p.1 p.2)=avg (fun a=>avg (f a)) := by
  unfold avg;rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul]
  simp_rw [div_eq_mul_inv]
  rw [←Finset.sum_mul];ring

def headTail (A : Type) (n : Nat) : A × (Fin n→A) ≃ (Fin (n+1)→A) where
  toFun p:=Fin.cons p.1 p.2
  invFun v:=(v 0,fun j=>v j.succ)
  left_inv p:=by simp
  right_inv v:=by funext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp

noncomputable def scan {A : Type} (R : ℚ) (pay : A→Option ℚ) (base : ℚ) :
    {n : Nat} → (Fin n → A) → ℚ
 | 0,_=>base
 | _+1,f=>R*((pay (f 0)).getD (scan R pay base (fun j=>f j.succ)))

/-- An exact truncated scan backed by an actual finite table. A successful answer
can carry its own continuation weight, including a different signing cost per route. -/
theorem scan_bound {A : Type} [Fintype A] [Nonempty A] (R : ℚ) (hR : 0≤R)
   (pay : A→Option ℚ) (base C : ℚ) (terminal : base≤C)
   (fixedPoint : R*avg (fun a=>(pay a).getD C)≤C) (n : Nat) :
   avg (fun f : Fin n→A=>scan R pay base f)≤C := by
  induction n with
  | zero=>simpa [scan,avg_const] using terminal
  | succ n ih=>
    rw [←avg_equiv (headTail A n)]
    change avg (fun p : A×(Fin n→A)=>R*(pay p.1).getD (scan R pay base p.2))≤C
    rw [avg_product (fun a f=>R*(pay a).getD (scan R pay base f))]
    calc
      _ ≤ avg (fun a=>R*(pay a).getD C) := by
        apply avg_le;intro a;cases e : pay a with
        | none=>simpa [avg_mul] using mul_le_mul_of_nonneg_left ih hR
        | some v=>simp [avg_const]
      _ ≤ C := by rw [avg_mul];exact fixedPoint

/-- Heterogeneous accepted classes and their raw gate masses. -/
theorem branch_price (R a b m n C : ℚ) (hp : 0<R) (hit : 0<a+b) (den : 0<1-R*(1-(a+b)))
    (eq : C=(R*(a+b)/(1-R*(1-(a+b))))*(a/(a+b)*m+b/(a+b)*n)) :
    R*(a*m+b*n+(1-(a+b))*C)=C := by rw [eq];field_simp;ring

#print axioms scan_bound
#print axioms branch_price
end ShrincsGolfCandidate.Caps2833.Logical.ScanMoment
end

section

namespace ShrincsGolfCandidate.Caps2833.Logical.Geometric
open ScanMoment
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable def rate {A : Type} [Fintype A] (accept : A→Bool) : ℚ :=
   ((Finset.univ.filter (fun x=>accept x=true)).card:ℚ)/(Fintype.card A:ℚ)

theorem rate_mix {A : Type} [Fintype A] [Nonempty A] (g : A→Bool) (yes no : ℚ) :
  avg (fun x=>if g x then yes else no)=rate g*yes+(1-rate g)*no := by
  have tot:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset A)) (fun x=>g x=true)
  rw [Finset.card_univ] at tot
  have castTotal : ((Finset.univ.filter (fun x=>g x=true)).card:ℚ)+((Finset.univ.filter (fun x=>¬g x=true)).card:ℚ) = Fintype.card A := by exact_mod_cast tot
  have eq : ((Finset.univ.filter (fun x=>¬g x=true)).card:ℚ)=Fintype.card A-(Finset.univ.filter (fun x=>g x=true)).card := by linarith
  have nh : (Fintype.card A:ℚ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  unfold avg rate
  rw [Finset.sum_ite]
  simp only [Finset.sum_const,nsmul_eq_mul,eq]
  field_simp <;> ring

theorem zero_le_rate {A : Type} [Fintype A] (g : A→Bool) : 0≤rate g := by unfold rate;positivity

def geometric (R p : ℚ) := R*p/(1-R*(1-p))

theorem single_step (R p q : ℚ) (hr : 1≤R) (hp : 0<p) (pq : p≤q) (den : 0<1-R*(1-p)) :
   1≤geometric R p ∧ R*(q+(1-q)*geometric R p)≤geometric R p := by
  have one : 1≤geometric R p := by unfold geometric;apply (le_div_iff₀ den).mpr;nlinarith
  have hit : R*(p+(1-p)*geometric R p)=geometric R p := by unfold geometric;field_simp <;> ring
  refine ⟨one,?_⟩
  calc
   _ ≤ R*(p+(1-p)*geometric R p) := by
     apply mul_le_mul_of_nonneg_left _ (by linarith)
     nlinarith [mul_nonneg (sub_nonneg.mpr pq) (sub_nonneg.mpr one)]
   _ = _ := hit

/-- Pessimistically charging all capped attempts still obeys the rational geometric
moment, inclusive of the final hit or the final failed evaluation. -/
theorem bounded_reads {A : Type} [Fintype A] [Nonempty A] (g : A→Bool) (R p : ℚ) (hr : 1≤R) (hp : 0<p)
    (pq : p≤rate g) (den : 0<1-R*(1-p)) (n : Nat) :
   avg (fun f : Fin n→A=>scan R (fun x=>if g x then some 1 else none) 1 f)≤geometric R p := by
  obtain ⟨lo,hi⟩:=single_step R p (rate g) hr hp pq den
  apply scan_bound R (by linarith) _ 1 _ lo _ n
  have pt (x : A) : (if g x then some (1:ℚ) else none).getD (geometric R p)=if g x then 1 else geometric R p := by cases g x <;> rfl
  simp_rw [pt];rw [rate_mix];simpa using hi

#print axioms rate_mix
#print axioms bounded_reads
end ShrincsGolfCandidate.Caps2833.Logical.Geometric
end
