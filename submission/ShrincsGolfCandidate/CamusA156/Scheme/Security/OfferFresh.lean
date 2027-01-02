-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OfferTailRates
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FtsFrozen
import ShrincsGolfCandidate.CamusA156.Scheme.Security.HardPath
import ShrincsGolfCandidate.CamusA156.Scheme.Security.UsableFlow
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 22000
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen A156.Sampling
open A156.OfferCheck A156.Offer A156.Frequency A156.Numbers A156.Leaves A156.Pools A156.Retire
open scoped Classical
attribute [local irreducible] Frozen.canonical Frozen.advance Frozen.signer table
variable {a : Atlas} {xs : List World} {r : Renderer} {sk : Secret}
  {p : Position} {l : Layer} {D : List Leaf}
structure Majorant (l : Layer) (C : Nat) (w : Nat→ Nat) : Prop where
 pos : 0 < C
 high : ∀ n ≤ limit l,C * deficit l ^ n ≤ w n * M^n
def exactWeight (l : Layer) (n : Nat):=M ^ (limit l - n) * deficit l ^ n
theorem dyadic (l : Layer) : Majorant l M (approx 1 (deficit l) 21) :=
 ⟨mpos,fun _ h=>(sandwich _ _ _ (Nat.lt_of_le_of_lt h (range_ok l).2.2)).2⟩
def moment (xs : List World) (E : World→ Prop) (l : Layer)
  (tag : World→ Nat) (C : Nat) (w : Nat→ Nat) :=
 2^bits l * weighted xs tag E w (List.range (limit l + 1)) ≤ C*mass xs E
theorem mixed_bound {tag : World→ Nat} {C : Nat} {w : Nat→ Nat}
    (part : Partition sk p l tag) (high : Majorant l C w)
    (bal : BalancedKeys xs) (sub : D ⊆ pool a l) (apart : lookup p l ∉ D) :
    let E:=others (sheet r sk) D
    let B:=others (sheet r sk) (lookup p l::D)
    C * nx l ^ 14 * mass xs B ≤ nx l ^ 14 * weighted xs tag E w (List.range (limit l + 1)) +
      C * reject l ^ 14 * mass xs E:=by
  intro E B
  apply mix xs tag E B C (nx l ^ 14) (reject l ^ 14) (limit l) w part.cap
  intro n le
  exact rescale (Nat.pow_pos mpos) (high.high n le)
    (conditional_row (r:=r) part bal sub apart n le)
def Target (a : Atlas) (xs : List World) (r : Renderer) (sk : Secret) :=
 ∀ l p,∀ D : List Leaf,D.Nodup→ D ⊆ pool a l→ lookup p l ∉ D→ D.length < depth l→
  ∃ tag C w,Partition sk p l tag∧Majorant l C w∧moment xs (others (sheet r sk) D) l tag C w
theorem from_moment (bal : BalancedKeys xs) (ok : Target a xs r sk) :
  Pools.sameLayer a xs (Physical.view (Frozen.signer r) sk):=by
 have cond : Conditional a xs (sheet r sk):=by
  intro l u mem D nd sub apart size
  obtain ⟨p,rfl⟩:=of_decide_eq_true (List.mem_filter.mp mem).2
  obtain ⟨_,_,_,part,high,price⟩:=ok l p D nd sub apart size
  exact combine high.pos price (mixed_bound (r:=r) part high bal sub apart)
 intro l k size D nd sub len
 subst k
 exact joint cond l D nd sub size
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen A156.Sampling
open A156.OfferCheck A156.Offer A156.Frequency A156.Numbers A156.Leaves A156.Pools A156.Retire
open scoped Classical
attribute [local irreducible] Frozen.canonical Frozen.advance Frozen.signer table
structure Band where
 cut : Nat
 fee : Nat
 rate : Nat
def curve (base n : Nat) : List Band→ Nat
 | []=>base
 | h::tail=>(if n < h.cut then h.fee else 0) + curve base n tail
def peak (base : Nat) : List Band→ Nat
 | []=>base
 | h::tail=>h.fee + peak base tail
def costBound (base z : Nat) : List Band→ Nat
 | []=>z*base
 | h::tail=>h.fee * h.rate + costBound base z tail
def knot (l : Layer) (n v : Nat) : Bool :=
 decide (n < 2^21∧approx 1 (deficit l) 21 n ≤ v)
def checked (l : Layer) (base lo : Nat) : List Band→ Bool
 | []=>knot l lo base
 | h::tail=>decide (lo ≤ h.cut) && knot l lo (peak base (h::tail)) &&
   checked l base h.cut tail
theorem extend {l : Layer} {n v i : Nat} (ok : knot l n v=true) (le : n ≤ i) :
    M * deficit l ^ i ≤ v * M^i:=by
  obtain ⟨small,price⟩:=of_decide_eq_true ok
  have one:=Nat.le_trans (sandwich (deficit l) 21 n small).2
    (Nat.mul_le_mul_right (M^n) price)
  have rest:=Nat.pow_le_pow_left (show deficit l ≤ M from Nat.sub_le ..) (i-n)
  have total:=Nat.mul_le_mul one rest
  rw [Nat.mul_assoc,Nat.mul_assoc,←Nat.pow_add,←Nat.pow_add,Nat.add_sub_of_le le] at total
  exact total
theorem step_curve (l : Layer) (base lo : Nat) (bs : List Band)
   (ok : checked l base lo bs=true) :
   (∀ i < lo,curve base i bs=peak base bs) ∧
   ∀ i ≥ lo,M * deficit l ^ i ≤ curve base i bs * M^i:=by
 induction bs generalizing lo with
 | nil=>exact ⟨fun _ _=>rfl,fun _ le=>extend ok le⟩
 | cons h bs ih =>
   rw [checked,Bool.and_eq_true,Bool.and_eq_true] at ok
   obtain ⟨⟨start,k⟩,rest⟩:=ok
   have first:=of_decide_eq_true start
   obtain ⟨high,middle⟩:=ih h.cut rest
   constructor
   · intro i lt
     have e:=Nat.lt_of_lt_of_le lt first
     rw [curve,if_pos e,high i e,peak]
   · intro i le
     rw [curve]
     split
     · rename_i short
       rw [high i short]
       exact extend k le
     · rename_i beyond
       rw [Nat.zero_add]
       exact middle i (Nat.le_of_not_gt beyond)
theorem checked_majorant {l : Layer} {base : Nat} {bs : List Band}
    (ok : checked l base 0 bs=true) :
    Majorant l M (fun n=>curve base n bs) :=
  ⟨mpos,fun n _=>(step_curve l base _ bs ok).2 n (Nat.zero_le n)⟩
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen A156.Sampling
open A156.OfferCheck A156.Offer A156.Frequency A156.Numbers A156.Leaves A156.Pools A156.Retire
open scoped Classical
attribute [local irreducible] Frozen.canonical Frozen.advance Frozen.signer table
variable {A : Type} (xs : List A) (tag : A→ Nat) (E : A→ Prop)
def short (t : Nat):=fun g=>E g∧tag g < t
theorem base_cost (base : Nat) (ns : List Nat) (nd : ns.Nodup) :
  weighted xs tag E (fun _=>base) ns=base * mass xs (portion tag E ns):=by
 induction ns with
 | nil=>simp [weighted,portion,mass]
 | cons n ns ih =>
  obtain ⟨ne,tail⟩:=List.nodup_cons.mp nd
  rw [pop_mass xs tag E ne,Nat.mul_add,← ih tail]
  rfl
theorem part_cost (t u n : Nat) :
   (if n < t then u else 0) * mass xs (row tag E n) =
     u * mass xs (row tag (short tag E t) n):=by
 by_cases lt : n < t
 · rw [if_pos lt]
   apply congrArg (u * ·)
   apply mass_congr
   intro g
   exact ⟨fun h=>⟨⟨h.1,h.2.symm ▸ lt⟩,h.2⟩,fun h=>⟨h.1.1,h.2⟩⟩
 · have eq : mass xs (row tag (short tag E t) n)=mass xs (fun _=>False):=by
     apply mass_congr
     intro g
     exact ⟨fun h=>lt (h.2 ▸ h.1.2),False.elim⟩
   rw [if_neg lt,eq]
   simp [mass]
theorem increment (base : Nat) (h : Band) (bs : List Band)
  (ns : List Nat) (nd : ns.Nodup) :
  weighted xs tag E (fun n=>curve base n (h::bs)) ns =
   h.fee * mass xs (portion tag (short tag E h.cut) ns) +
    weighted xs tag E (fun n=>curve base n bs) ns:=by
 induction ns with
 | nil=>simp [weighted,portion,mass]
 | cons n ns ih =>
  obtain ⟨miss,tail⟩:=List.nodup_cons.mp nd
  rw [pop_mass xs tag _ miss,Nat.mul_add]
  specialize ih tail
  unfold weighted at ih ⊢
  simp only [List.map_cons,List.sum_cons,ih]
  rw [curve,Nat.add_mul,part_cost]
  ac_rfl
def TailLaw (z : Nat) (bs : List Band) :=
 ∀ h ∈ bs,z*mass xs (short tag E h.cut) ≤ h.rate * mass xs E
theorem price_tails (z base : Nat) (bs : List Band) (tails : TailLaw xs tag E z bs)
  (ns : List Nat) (nd : ns.Nodup) :
  z * weighted xs tag E (fun n=>curve base n bs) ns ≤ costBound base z bs * mass xs E:=by
 induction bs with
 | nil =>
  rw [costBound,Nat.mul_assoc]
  change z * weighted xs tag E (fun _=>base) ns ≤ _
  rw [base_cost xs tag E base ns nd]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Counts.mono fun _ p=>p.1))
 | cons h bs ih =>
  have each:=tails h List.mem_cons_self
  have bill:=ih (fun b hb=>tails b (List.mem_cons_of_mem _ hb))
  rw [increment xs tag E base h bs ns nd,Nat.mul_add,costBound,Nat.add_mul]
  apply Nat.add_le_add _ bill
  rw [Nat.mul_left_comm,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_left _ (Counts.mono
   fun _ p=>p.1)) each)
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen A156.Sampling
open A156.OfferCheck A156.Offer A156.Frequency A156.Numbers A156.Leaves A156.Pools A156.Retire
open scoped Classical
attribute [local irreducible] Frozen.canonical Frozen.advance Frozen.signer table
structure Profile where
 z : Nat
 base : Nat
 bands : List Band
def certified (l : Layer) (t : Profile) : Bool :=
 decide (0 < t.z∧2^bits l * costBound t.base t.z t.bands ≤ t.z*M) &&
  checked l t.base 0 t.bands
variable {a : Atlas} {xs : List World} {r : Renderer} {sk : Secret}
def Envelope (a : Atlas) (xs : List World) (r : Renderer) (sk : Secret)
  (t : Layer→ Profile) :=
 ∀ l p,∀ D : List Leaf,D.Nodup→ D ⊆ pool a l→ lookup p l ∉ D→ D.length < depth l→
  TailLaw xs (actual sk p l) (others (sheet r sk) D) (t l).z (t l).bands
theorem from_envelope (t : Layer→ Profile) (pass : ∀ l,certified l (t l)=true)
  (bal : BalancedKeys xs) (h : Envelope a xs r sk t) :
  Pools.sameLayer a xs (Physical.view (Frozen.signer r) sk):=by
 apply from_moment bal
 intro l p D nd sub apart size
 obtain ⟨test,ok⟩:=Bool.and_eq_true_iff.mp (pass l)
 obtain ⟨pos,price⟩:=of_decide_eq_true test
 refine ⟨_,_,_,actual_part sk p l,checked_majorant ok,?_⟩
 have bill:=price_tails _ _ _ _ (t l).base _ (h l p D nd sub apart size)
  (List.range (limit l+1)) List.nodup_range
 unfold moment
 apply Nat.le_of_mul_le_mul_left _ pos
 rw [Nat.mul_left_comm]
 apply Nat.le_trans (Nat.mul_le_mul_left _ bill)
 rw [←Nat.mul_assoc,←Nat.mul_assoc]
 exact Nat.mul_le_mul_right _ price
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Trace A156.Frozen A156.Sampling
open A156.OfferCheck A156.Offer A156.Frequency A156.Numbers A156.Leaves A156.Pools A156.Retire
open scoped Classical
attribute [local irreducible] Frozen.canonical Frozen.advance Frozen.signer table
abbrev Cuts:=List (Nat × Nat)
def upper (l : Layer) (n : Nat):=approx 1 (deficit l) 21 n
def baseline (l : Layer) (lo : Nat) : Cuts→ Nat
 | []=>upper l lo
 | (n,_)::more=>baseline l n more
def steps (l : Layer) (lo : Nat) : Cuts→ List Band
 | []=>[]
 | (n,b)::more=>⟨n,upper l lo - upper l n,2^(64-b)⟩ :: steps l n more
def profile (l : Layer) (cuts : Cuts) : Profile :=
 ⟨2^64,baseline l 0 cuts,steps l 0 cuts⟩
def dyadic_law {A : Type} (xs : List A) (tag : A→ Nat) (E : A→ Prop) (cuts : Cuts) :=
  ∀ c ∈ cuts,2^c.2 * mass xs (short tag E c.1) ≤ mass xs E
theorem dyadic_tail {A : Type} {xs : List A} {tag : A→ Nat} {E : A→ Prop}
    (l : Layer) (lo : Nat) {cuts : Cuts} (law : dyadic_law xs tag E cuts) :
    TailLaw xs tag E (2^64) (steps l lo cuts):=by
  induction cuts generalizing lo with
  | nil=>intro h e; simp [steps] at e
  | cons c more ih =>
    obtain ⟨n,b⟩:=c
    intro h e
    rw [steps] at e
    rcases List.mem_cons.mp e with rfl|mem
    · have ne : (2:Nat)^64 ≤ 2^(64-b) * 2^b:=by
        rw [←Nat.pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      apply Nat.le_trans (Nat.mul_le_mul_right _ ne)
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (law (n,b) List.mem_cons_self)
    · exact ih n (fun x m=>law x (List.mem_cons_of_mem _ m)) h mem
def Bounds (a : Atlas) (xs : List World) (r : Renderer) (sk : Secret)
  (cs : Layer→ Cuts) :=
 ∀ l p,∀ D : List Leaf,D.Nodup→ D ⊆ pool a l→ lookup p l ∉ D→ D.length < depth l→
  dyadic_law xs (actual sk p l) (others (sheet r sk) D) (cs l)
theorem from_bounds {a : Atlas} {xs : List World} {r : Renderer} {sk : Secret}
    (cs : Layer→ Cuts) (pass : ∀ l,certified l (profile l (cs l))=true)
    (bal : BalancedKeys xs) (h : Bounds a xs r sk cs) :
    Pools.sameLayer a xs (Physical.view (Frozen.signer r) sk):=by
  apply from_envelope (fun l=>profile l (cs l)) pass bal
  intro l p D nd sub apart size
  exact dyadic_tail l 0 (h l p D nd sub apart size)
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.OfferFresh
open A156.Flow A156.Window A156.Frozen A156.OfferCheck A156.Pools A156.Leaves
def schedules : Fin 3→ Layer→ Cuts
 | _,0=>[(741824,29)]
 | _,1=>[(938651,25)]
 | _,2=>[(1059662,38)]
 | _,_=>[(1305551,44)]
theorem certificates : ∀ i : Fin 3,∀ l : Layer,
  certified l (profile l (schedules i l))=true:=by
 decide +kernel
theorem from_schedules {a : Atlas} {xs : List World} {r : Renderer} {sk : Secret}
    (choice : Layer→ Fin 3) (bal : BalancedKeys xs)
    (h : Bounds a xs r sk (fun l=>schedules (choice l) l)) :
    Pools.sameLayer a xs (Physical.view (Frozen.signer r) sk) :=
  from_bounds _ (fun l=>certificates (choice l) l) bal h
end A156.OfferFresh
end
end
section
noncomputable section
namespace A156.Physical
open A156.Flow A156.Trace A156.Window A156.Frequency A156.Sampling
open A156.Leaves A156.Retire A156.Numbers A156.Paid
open scoped Classical
variable {M : Type} (s : Signer M) (sk : Secret) (xs : List World)
    (a : Atlas) (u : Verifier)
attribute [local irreducible] table attempt sign
def prices : Prop :=
 ∀ l : Layer,∀ k ≤ Pools.depth l,∀ D : List Leaf,D.Nodup→ D ⊆ Pools.pool a l→
  D.length=k→ den l ^ k * mass xs (fun g ↦ ∀ w ∈ D,hit s sk g w) ≤
   num l ^ k * xs.length
theorem top_mass (valid : Valid s sk) :
  mass xs (fun g ↦ ¬ Detach.HasSheet (Detach.background s sk g)) =
   mass xs (noTop s sk):=by
 apply mass_congr
 exact fun g ↦ (not_congr (top_iff s sk valid g)).trans (by simp)
theorem ready (sep : Detach.Detached s sk)
   (unif : ∀ r m,Balanced xs (hashMsg r m)) :
   Run.Separate (Detach.background s sk)∧Run.Uniform a xs project Detach.HasSheet ∧
   ∀ g ∈ xs,Within.qualified a project Detach.HasSheet (Detach.background s sk g)→
     Run.Available s sk (view s sk g) g :=
 ⟨Detach.background_separate sep,fun _ _ m _ _ ↦ unif _ m,
    fun g _ ok ↦ available s sk g ok.1⟩
end A156.Physical
end
end
section
noncomputable section
namespace A156.MaskFloor
open A156.Sampling A156.Weights A156.Sums A156.Frequency A156.Counts
open A156.Leaves A156.Flow A156.Retire A156.Tiers A156.Pools A156.Numbers A156.Window
open A156.Factorial (fall moment)
open scoped Classical
theorem fall_mono {m n : Nat} (h : m ≤ n) (k : Nat) : fall m k ≤ fall n k:=by
  induction k with
  | zero=>exact Nat.le_refl _
  | succ k ih =>
    rw [fall,fall]
    exact Nat.mul_le_mul (by omega) ih
theorem mark_fall {A : Type} (xs : List A) (f : A→ Nat) (t k : Nat) :
    fall t k * mass xs (fun x=>t ≤ f x) ≤ Sums.sum xs (fun x=>fall (f x) k):=by
  rw [← Sums.ind,Sums.times]
  apply Sums.le
  intro x _
  split
  · rename_i hge
    rw [Nat.mul_one]
    exact fall_mono hge k
  · rw [Nat.mul_zero]
    exact Nat.zero_le _
private theorem reprice_nat {s b c d k y z : Nat} (pos : 0 < d)
    (hf : d ^ k * y ≤ c ^ k * z) (hc : s * c ≤ d * b) : s ^ k * y ≤ b ^ k * z:=by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos pos (n:=k))
  rw [Nat.mul_left_comm]
  apply Nat.le_trans (Nat.mul_le_mul_left (s ^ k) hf)
  rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_pow,← Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc k)
theorem tail_exact_fall {A : Type} (a : Atlas) (xs : List A) (view : A→ Sheet)
    (law : Pools.sameLayer a xs view) (l : Fin 4) (k t m : Nat)
    (hk : k ≤ depth l) (hm : m * drive l ^ k ≤ scale l ^ k * fall t k) :
    m * mass xs (fun g=>t ≤ Tiers.count a (view g) [] l) ≤ xs.length:=by
  have hd : ∀ i : Fin 4,0 < drive i:=by decide +kernel
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (hd l) (n:=k))
  rw [← Nat.mul_assoc,Nat.mul_comm _ m]
  apply Nat.le_trans (Nat.mul_le_mul_right _ hm)
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (mark_fall xs _ t k))
    (TailRates.scaled a xs view law l k hk)
theorem layer0_tail {A : Type} (a : Atlas) (xs : List A) (view : A→ Sheet)
    (law : Pools.sameLayer a xs view) :
    2 ^ 185 * mass xs (fun g=>614408 ≤ Tiers.count a (view g) [] 0) ≤ xs.length:=by
  have h0:=TailRates.layer a xs view law 0
  change 2 ^ 185 * mass xs (fun g=>600000 ≤ Tiers.count a (view g) [] 0) ≤ xs.length at h0
  exact Nat.le_trans
    (Nat.mul_le_mul_left _ (Counts.mono (fun _ h=>Nat.le_trans (by decide : 600000 ≤ 614408) h)))
    h0
theorem layer1_strong_tail {A : Type} (a : Atlas) (xs : List A) (view : A→ Sheet)
    (law : Pools.sameLayer a xs view) :
    2 ^ 28 * mass xs (fun g=>83 ≤ Tiers.count a (view g) [] 1) ≤ xs.length :=
  tail_exact_fall a xs view law 1 83 83 (2 ^ 28) (by decide) (by decide +kernel)
theorem layer1_weak_tail {A : Type} (a : Atlas) (xs : List A) (view : A→ Sheet)
    (law : Pools.sameLayer a xs view) :
    2 ^ 187 * mass xs (fun g=>146 ≤ Tiers.count a (view g) [] 1) ≤ xs.length :=
  tail_exact_fall a xs view law 1 100 146 (2 ^ 187) (by decide) (by decide +kernel)
theorem layer2_strong_tail {A : Type} (a : Atlas) (xs : List A) (view : A→ Sheet)
    (law : Pools.sameLayer a xs view) :
    2 ^ 32 * mass xs (fun g=>3 ≤ Tiers.count a (view g) [] 2) ≤ xs.length :=
  tail_exact_fall a xs view law 2 3 3 (2 ^ 32) (by decide) (by decide +kernel)
theorem layer2_weak_tail {A : Type} (a : Atlas) (xs : List A) (view : A→ Sheet)
    (law : Pools.sameLayer a xs view) :
    2 ^ 162 * mass xs (fun g=>13 ≤ Tiers.count a (view g) [] 2) ≤ xs.length :=
  tail_exact_fall a xs view law 2 13 13 (2 ^ 162) (by decide) (by decide +kernel)
theorem layer3_sharp_cost : 16 * 2 ^ 25 * (num 3 * size 3) ≤ 13 * den 3:=by
 decide +kernel
theorem layer3_scaled_sharp {A : Type} (a : Atlas) (xs : List A) (view : A→ Sheet)
    (law : Pools.sameLayer a xs view) (k : Nat) (hk : k ≤ depth 3) :
    (16 * 2 ^ 25) ^ k * Sums.sum xs (fun g=>fall (Tiers.count a (view g) [] 3) k) ≤
      13 ^ k * xs.length:=by
  simp only [Pools.equal_count,Sums.sum]
  have h:=moment xs (pool a 3) (fun g=>failed (view g)) k (num 3) (den 3)
    (nd a 3) (law 3 k hk)
  exact reprice_nat (leaf 3).1 h
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (pop a 3))) layer3_sharp_cost)
theorem layer3_strong_tail {A : Type} (a : Atlas) (xs : List A) (view : A→ Sheet)
    (law : Pools.sameLayer a xs view) :
    2 ^ 29 * mass xs (fun g=>1 ≤ Tiers.count a (view g) [] 3) ≤ 13 * xs.length:=by
  have h:=layer3_scaled_sharp a xs view law 1 (by decide)
  have hm:=mark_fall xs (fun g=>Tiers.count a (view g) [] 3) 1 1
  have hfall : fall 1 1=1:=rfl
  rw [hfall,Nat.one_mul] at hm
  have hpow1 : (16 * 2 ^ 25) ^ 1=2 ^ 29:=by decide +kernel
  have h13 : 13 ^ 1=13:=by decide
  rw [hpow1,h13] at h
  exact Nat.le_trans (Nat.mul_le_mul_left (2 ^ 29) hm) h
theorem layer3_weak_tail {A : Type} (a : Atlas) (xs : List A) (view : A→ Sheet)
    (law : Pools.sameLayer a xs view) :
    2 ^ 161 * mass xs (fun g=>6 ≤ Tiers.count a (view g) [] 3) ≤ xs.length:=by
  have h:=layer3_scaled_sharp a xs view law 6 (by decide)
  have hm:=mark_fall xs (fun g=>Tiers.count a (view g) [] 3) 6 6
  have hc : 2 ^ 161 * 13 ^ 6 ≤ (16 * 2 ^ 25) ^ 6 * fall 6 6:=by decide +kernel
  have hpos : 0 < 13 ^ 6:=by decide
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [← Nat.mul_assoc,Nat.mul_comm (13 ^ 6) (2 ^ 161)]
  apply Nat.le_trans (Nat.mul_le_mul_right _ hc)
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ hm) h
private theorem mass_exists_fin4 {A : Type} (xs : List A) (P : Fin 4→ A→ Prop) :
    mass xs (fun x => ∃ l : Fin 4,P l x) ≤
      mass xs (P 0) + mass xs (P 1) + mass xs (P 2) + mass xs (P 3):=by
  have hsub : ∀ x,(∃ l : Fin 4,P l x)→ (((P 0 x∨P 1 x)∨P 2 x)∨P 3 x):=by
    intro x ⟨l,hl⟩
    have e : l=0∨l=1∨l=2∨l=3:=by omega
    rcases e with rfl | rfl | rfl | rfl
    · exact .inl (.inl (.inl hl))
    · exact .inl (.inl (.inr hl))
    · exact .inl (.inr hl)
    · exact .inr hl
  have h1:=Counts.mono (xs:=xs) hsub
  have h2:=Counts.union (xs:=xs) (fun x=>(P 0 x∨P 1 x)∨P 2 x) (P 3)
  have h3:=Counts.union (xs:=xs) (fun x=>P 0 x∨P 1 x) (P 2)
  have h4:=Counts.union (xs:=xs) (P 0) (P 1)
  omega
theorem strong_bad_bound_sharp {A : Type} (a : Atlas) (xs : List A) (view : A→ Sheet)
    (law : Pools.sameLayer a xs view) :
    2 ^ 25 * mass xs (fun g=>badStrong a (view g)) ≤ xs.length:=by
  have hu:=mass_exists_fin4 xs (fun l g=>strongCut l ≤ Tiers.count a (view g) [] l)
  have h0:=layer0_tail a xs view law
  have h1:=Nat.mul_le_mul_left (2 ^ 157) (layer1_strong_tail a xs view law)
  have h2:=Nat.mul_le_mul_left (2 ^ 153) (layer2_strong_tail a xs view law)
  have h3:=Nat.mul_le_mul_left (2 ^ 156) (layer3_strong_tail a xs view law)
  rw [← Nat.mul_assoc,← Nat.pow_add] at h1 h2 h3
  have hs0 : 2 ^ 185 * mass xs (fun g=>badStrong a (view g)) ≤
      (1 + 2 ^ 157 + 2 ^ 153 + 2 ^ 156 * 13) * xs.length:=by
    have hm:=Nat.mul_le_mul_left (2 ^ 185) hu
    simp only [Nat.mul_add] at hm
    change 2 ^ 185 * mass xs (fun g=>badStrong a (view g)) ≤ _ at hm
    simp only [strongCut] at hm
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc (2 ^ 156) 13]
    exact Nat.le_trans hm (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3)
  have hcoeff : 1 + 2 ^ 157 + 2 ^ 153 + 2 ^ 156 * 13 ≤ 2 ^ 160:=by decide +kernel
  have htot:=Nat.le_trans hs0 (Nat.mul_le_mul_right _ hcoeff)
  have hsplit : 2 ^ 185=2 ^ 160 * 2 ^ 25:=by decide +kernel
  rw [hsplit,Nat.mul_assoc] at htot
  exact Nat.le_of_mul_le_mul_left htot (Nat.two_pow_pos 160)
theorem weak_bad_bound {A : Type} (a : Atlas) (xs : List A) (view : A→ Sheet)
    (law : Pools.sameLayer a xs view) :
    2 ^ 160 * mass xs (fun g=>badWeak a (view g)) ≤ xs.length:=by
  have hu:=mass_exists_fin4 xs (fun l g=>weakCut l ≤ Tiers.count a (view g) [] l)
  have h0:=Nat.mul_le_mul_left 4 (layer0_tail a xs view law)
  have h1:=layer1_weak_tail a xs view law
  have h2:=Nat.mul_le_mul_left (2 ^ 25) (layer2_weak_tail a xs view law)
  have h3:=Nat.mul_le_mul_left (2 ^ 26) (layer3_weak_tail a xs view law)
  have h4 : 4 * 2 ^ 185=2 ^ 187:=by decide +kernel
  rw [← Nat.mul_assoc,h4] at h0
  rw [← Nat.mul_assoc,← Nat.pow_add] at h2 h3
  have hs0 : 2 ^ 187 * mass xs (fun g=>badWeak a (view g)) ≤
      (4 + 1 + 2 ^ 25 + 2 ^ 26) * xs.length:=by
    have hm:=Nat.mul_le_mul_left (2 ^ 187) hu
    simp only [Nat.mul_add] at hm
    change 2 ^ 187 * mass xs (fun g=>badWeak a (view g)) ≤ _ at hm
    simp only [weakCut] at hm
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    exact Nat.le_trans hm (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3)
  have hcoeff : 4 + 1 + 2 ^ 25 + 2 ^ 26 ≤ 2 ^ 27:=by decide +kernel
  have htot:=Nat.le_trans hs0 (Nat.mul_le_mul_right _ hcoeff)
  have hsplit : 2 ^ 187=2 ^ 27 * 2 ^ 160:=by decide +kernel
  rw [hsplit,Nat.mul_assoc] at htot
  exact Nat.le_of_mul_le_mul_left htot (Nat.two_pow_pos 27)
end A156.MaskFloor
end
end
section
noncomputable section
namespace A156.Support
open A156.Flow A156.Trace A156.Window A156.Frequency A156.Sampling
open A156.Physical A156.Paid
open scoped Classical
def words (n : Nat):=(List.finRange (2^n)).map BitVec.ofFin
theorem word {n : Nat} (x : BitVec n) : x ∈ words n :=
  List.mem_map.mpr ⟨x.toFin,List.mem_finRange _,rfl⟩
def sites {A : Type} : Job A→ List Query
  | .done _=>[]
  | .ask q k=>q :: (words 256).flatMap (fun z ↦ sites (k z))
theorem touches {A : Type} (p : Job A) (g : World) :
    (play g p).1.map Prod.fst ⊆ sites p:=by
  induction p with
  | done _=>simp [play]
  | ask x k ih =>
    intro y hy
    simp only [play,List.map_cons,List.mem_cons] at hy
    rw [sites]
    exact List.mem_cons.mpr (hy.imp_right fun m ↦
      List.mem_flatMap.mpr ⟨g x,word _,ih (g x) m⟩)
def raw (z : World) : List Query→ List World
 | []=>[z]
 | x :: xs=>(raw z xs).flatMap fun g ↦ (words 256).map (put g x)
theorem raw_spec (z : World) (D : List Query) (g : World) :
   g ∈ raw z D ↔ ∀ y ∉ D,g y=z y:=by
 induction D generalizing g with
 | nil =>
   simp only [raw,List.mem_singleton,List.not_mem_nil,not_false_eq_true,forall_const]
   exact ⟨fun e y ↦ congrFun e y,fun e ↦ funext e⟩
 | cons x D ih =>
   rw [raw,List.mem_flatMap]
   constructor
   · rintro ⟨h,mem,e⟩ y hy
     obtain ⟨a,_,rfl⟩:=List.mem_map.mp e
     have ne : y ≠ x:=fun eq ↦ hy (List.mem_cons.mpr (.inl eq))
     rw [show put h x a y=h y by simp [put,ne]]
     exact (ih h).mp mem y (fun m ↦ hy (List.mem_cons.mpr (.inr m)))
   · intro h
     refine ⟨put g x (z x),(ih _).mpr ?_,List.mem_map.mpr ⟨g x,word _,?_⟩⟩
     · intro y hy
       by_cases eq : y=x
       · subst y; exact put_self _ _ _
       · simp only [put,if_neg eq]
         exact h y (by simp [eq,hy])
     · funext y
       by_cases eq : y=x
       · subst y; exact put_self _ _ _
       · simp [put,eq]
theorem enumerate (z : World) (D : List Query) :
  ∃ xs : List World,xs.Nodup ∧ ∀ g,g ∈ xs ↔ ∀ y ∉ D,g y=z y:=by
 obtain ⟨bs,nd,mem⟩:=Counts.names (raw z D)
 refine ⟨bs.filter fun g ↦ decide (g ∈ raw z D),List.Pairwise.filter _ nd,?_⟩
 intro g
 simp only [List.mem_filter,decide_eq_true_eq,← raw_spec]
 exact ⟨And.right,fun h ↦ ⟨mem g h,h⟩⟩
def allTables (z : World) (D : List Query):=Classical.choose (enumerate z D)
theorem complete (z : World) (D : List Query) (g : World) :
  g ∈ allTables z D ↔ ∀ y ∉ D,g y=z y :=
 (Classical.choose_spec (enumerate z D)).2 g
theorem not_empty (z : World) (D : List Query) :
  0 < (allTables z D).length :=
 List.length_pos_of_mem ((complete z D z).mpr (fun _ _ ↦ rfl))
theorem balanced (z : World) {D : List Query} {x : Query} (mem : x ∈ D) :
    Balanced (allTables z D) x :=
  Finite.uniform_at _ D z x mem (Classical.choose_spec (enumerate z D)).1 (complete z D)
end A156.Support
end
end
section
noncomputable section
namespace A156.Support
open A156.Flow A156.Trace A156.Window A156.Frequency A156.Sampling
open A156.Physical A156.Paid A156.Leaves
open scoped Classical
variable {M : Type} (s : Signer M) (sk : Secret) (u : Verifier)
attribute [local irreducible] keygen sign verify
def union {n : Nat} (f : BitVec n→ List Query) :=
  (words n).flatMap f
theorem part {n : Nat} (f : BitVec n→ List Query) (x : BitVec n) :
    f x ⊆ union f :=
  fun _ h ↦ List.mem_flatMap.mpr ⟨x,word x,h⟩
def domain : List Query :=
 union (n:=512) (fun v ↦ [⟨0,v⟩]) ++ (sites (keygen s sk) ++
  (union (fun m ↦ sites (sign s sk m)) ++
   union (fun pk ↦ union (fun m ↦ union (fun v ↦ sites (verify u pk m v))))))
theorem one_block (v : BitVec 512) : (⟨0,v⟩ : Query) ∈ domain s sk u :=
 List.mem_append.mpr (.inl (part (n:=512) (fun w ↦ [⟨0,w⟩]) v (by simp)))
theorem verify_domain (pk : Key) (m : Message) (v : Signature) :
  sites (verify u pk m v) ⊆ domain s sk u:=by
 intro x hx
 have one:=part (fun w ↦ sites (verify u pk m w)) v hx
 have two:=part (fun t ↦ union (fun w ↦ sites (verify u pk t w))) m one
 have three:=part (fun k ↦ union (fun t ↦ union (fun w ↦ sites (verify u k t w)))) pk two
 exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
  (List.mem_append.mpr (.inr three)))))
def restrict (z : World) (D : List Query) (g : World) : World :=
 fun q ↦ if q ∈ D then g q else z q
theorem present (z : World) (D : List Query) (g : World) :
  restrict z D g ∈ allTables z D :=
 (complete z D _).mpr fun _ h ↦ if_neg h
theorem preserved {A : Type} (z : World) (D : List Query) (g : World)
    (p : Job A) (inc : sites p ⊆ D) :
    play (restrict z D g) p=play g p:=by
  apply (play_eq_iff p g _).mpr
  intro q seen
  exact if_pos (inc (touches p g seen))
end A156.Support
end
end
section
noncomputable section
namespace A156.Shared
open A156.Flow A156.Trace A156.Window A156.Frequency A156.Sampling
open A156.Physical A156.Paid A156.Leaves A156.Support
open A156.Frozen (signer signFull Packer generate)
open scoped Classical
variable (pack : Packer) (sk : Secret) (u : Verifier) (z : World)
attribute [local irreducible] keygen sign verify signFull generate signer table play Detach.background
abbrev control:=signer (Frozen.renderWith pack default)
def cells:=domain (control pack) sk u ++ (sites (generate sk) ++
  union (fun m ↦ sites (signFull pack sk m)))
def worlds:=allTables z (cells pack sk u)
theorem nonempty : 0 < (worlds pack sk u z).length :=
 not_empty z _
theorem all_logs (g : World) :
   let h:=restrict z (cells pack sk u) g
   h ∈ worlds pack sk u z ∧
   play h (generate sk)=play g (generate sk) ∧
   (∀ m,play h (signFull pack sk m)=play g (signFull pack sk m)) ∧
   (∀ pk m v,play h (verify u pk m v)=play g (verify u pk m v)):=by
 refine ⟨present z _ g,preserved z _ g _ ?_,fun m ↦ preserved z _ g _ ?_,
    fun pk m v ↦ preserved z _ g _ ?_⟩
 · exact fun _ e ↦ List.mem_append.mpr (.inr (List.mem_append.mpr (.inl e)))
 · intro x hx
   exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
     (part (fun t ↦ sites (signFull pack sk t)) m hx))))
 · exact fun _ e ↦ List.mem_append.mpr (.inl (verify_domain _ _ _ pk m v e))
theorem one_balanced (v : BitVec 512) :
  Balanced (worlds pack sk u z) (⟨0,v⟩ : Query) :=
 balanced z (List.mem_append.mpr (.inl (one_block _ _ _ v)))
theorem valid : Valid (control pack) sk:=by
 unfold control Valid
 intro h good
 exact Frozen.hasSheet (Frozen.renderWith pack default) sk h good
theorem separated : Detach.Detached (control pack) sk :=
 Frozen.detached (Frozen.renderWith pack default) sk
end A156.Shared
end
end
section
noncomputable section
namespace A156.Supply
open A156.Flow A156.Window A156.Trace A156.Frequency A156.Sampling
open A156.Support A156.OfferFresh A156.Counts A156.Pools A156.Retire A156.Numbers
open scoped Classical
def ClosedOn (xs : List World) (S : List Query) : Prop :=
 xs.Nodup ∧ ∀ g ∈ xs,∀ q ∈ S,∀ a : Answer,put g q a ∈ xs
def AgreeOutside (S : List Query) (g h : World) : Prop :=
 ∀ y,y ∉ S→ h y=g y
def AgreeOn (S : List Query) (g h : World) : Prop :=
 ∀ y,y ∈ S→ h y=g y
def InvariantOutside (S : List Query) (E : World→ Prop) : Prop :=
 ∀ g h,AgreeOutside S g h→ (E h ↔ E g)
def DependsOnlyOn (S : List Query) {α : Type} (f : World→ α) : Prop :=
  ∀ g h,AgreeOn S g h→ f h=f g
def maskOut (S : List Query) (z g : World) : World :=
 fun q=>if q ∈ S then z q else g q
def rebind (S : List Query) (z g : World) : World :=
 fun q=>if q ∈ S then g q else z q
def fiber (xs : List World) (S : List Query) (z u : World) : List World :=
 xs.filter (fun g=>decide (maskOut S z g=u))
theorem allTables_nodup (z : World) (D : List Query) : (allTables z D).Nodup :=
 (Classical.choose_spec (Support.enumerate z D)).1
theorem closedOn_allTables (z : World) {D S : List Query} (sub : S ⊆ D) :
    ClosedOn (allTables z D) S:=by
  refine ⟨allTables_nodup z D,?_⟩
  intro g hg q hq a
  apply (complete z D _).mpr
  intro y hy
  have ne : y ≠ q:=fun eq=>hy (eq.symm ▸ sub hq)
  simpa [put,ne] using (complete z D g).mp hg y hy
theorem agreeOutside_symm {S : List Query} {g h : World}
    (e : AgreeOutside S g h) : AgreeOutside S h g :=
  fun y hy=>(e y hy).symm
theorem put_many_mem {xs : List World} {S : List Query}
    (cl : ClosedOn xs S) {g₀ g : World} (hg₀ : g₀ ∈ xs)
    (eq : AgreeOutside S g₀ g) : g ∈ xs:=by
  have go : ∀ (L : List Query),(∀ h ∈ xs,∀ q ∈ L,∀ a,put h q a ∈ xs)→
      ∀ h₀ ∈ xs,AgreeOutside L h₀ g→ g ∈ xs:=by
    intro L
    induction L with
    | nil =>
      intro _ h₀ hh₀ e
      have h_eq : g=h₀ := funext fun y=>e y (by simp)
      exact h_eq.symm ▸ hh₀
    | cons q L ih =>
      intro hcl h₀ hh₀ e
      let h₁ := put h₀ q (g q)
      have hh₁ : h₁ ∈ xs:=hcl h₀ hh₀ q List.mem_cons_self (g q)
      apply ih (fun h hh x hx a=>hcl h hh x (List.mem_cons_of_mem _ hx) a) h₁ hh₁
      intro y hy
      by_cases hq : y=q
      · subst hq
        simp [h₁,put]
      · simp only [h₁,put,if_neg hq]
        exact e y (by simp [hq,hy])
  exact go S cl.2 g₀ hg₀ eq
theorem maskOut_eq_iff (S : List Query) (z g h : World) :
   maskOut S z g=maskOut S z h ↔ AgreeOutside S g h:=by
 constructor
 · intro e y hy
   have hq:=congrFun e y
   simp only [maskOut,if_neg hy] at hq
   exact hq.symm
 · intro e
   funext y
   by_cases hy : y ∈ S
   · simp [maskOut,hy]
   · simp only [maskOut,if_neg hy]
     exact (e y hy).symm
theorem fiber_perm_allTables {xs : List World} {S : List Query}
    (cl : ClosedOn xs S) (z : World) {g₀ : World} (hg₀ : g₀ ∈ xs) :
    (fiber xs S z (maskOut S z g₀)).Perm (allTables g₀ S):=by
  apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ cl.1) (allTables_nodup g₀ S)).mpr
  intro g
  simp only [List.mem_filter,decide_eq_true_eq,complete,maskOut_eq_iff]
  constructor
  · rintro ⟨_,eq⟩ y hy
    exact (eq y hy).symm
  · intro eq
    exact ⟨put_many_mem cl hg₀ eq,agreeOutside_symm eq⟩
theorem mass_congr_mem {A : Type} (xs : List A) {P Q : A→ Prop}
    (h : ∀ x ∈ xs,P x ↔ Q x) : mass xs P=mass xs Q:=by
  apply List.countP_congr
  intro x hx
  simp only [decide_eq_true_eq]
  exact h x hx
theorem mass_true {A : Type} (xs : List A) : mass xs (fun _=>True)=xs.length:=by
  simp [mass]
theorem mass_false {A : Type} (xs : List A) : mass xs (fun _=>False)=0:=by
  simp [mass]
theorem mass_filter_eq {A : Type} (xs : List A) (P Q : A→ Prop) :
    mass (xs.filter (fun x=>decide (P x))) Q=mass xs (fun x=>P x∧Q x):=by
  induction xs with
  | nil=>simp [mass]
  | cons a xs ih =>
    unfold mass at ih ⊢
    by_cases hP : P a <;> by_cases hQ : Q a <;> simp [hP,hQ,ih]
theorem mass_fiber_eq {xs : List World} {S : List Query}
    (cl : ClosedOn xs S) (z : World) {g₀ : World} (hg₀ : g₀ ∈ xs) (P : World→ Prop) :
    mass xs (fun g=>maskOut S z g=maskOut S z g₀ ∧ P g)=mass (allTables g₀ S) P:=by
  rw [← mass_filter_eq]
  exact List.Perm.countP_eq _ (fiber_perm_allTables cl z hg₀)
theorem tail_of_closedOn {xs : List World} {S : List Query}
    (cl : ClosedOn xs S) {E : World→ Prop} (inv : InvariantOutside S E)
    (tag : World→ Nat) (cut K C : Nat)
    (bound : ∀ g₀ ∈ xs,E g₀ →
      K * mass (allTables g₀ S) (fun g=>tag g < cut) ≤ C * (allTables g₀ S).length) :
    K * mass xs (short tag E cut) ≤ C * mass xs E:=by
  let z : World:=fun _=>0
  have hstrat : K * mass xs (short tag E cut) ≤ C * mass xs E:=by
    let atS:=fun bs : List World=>fun P : World→ Prop=>fun g=>maskOut S z g ∈ bs∧P g
    have claim : ∀ bs : List World,bs.Nodup→
        K * mass xs (atS bs (short tag E cut)) ≤ C * mass xs (atS bs E):=by
      intro bs
      induction bs with
      | nil =>
        intro _
        have h0 : mass xs (atS [] (short tag E cut))=0:=by
          rw [mass_congr xs _ (fun _=>False) (fun _=>by simp [atS])]
          exact mass_false xs
        rw [h0,Nat.mul_zero]
        exact Nat.zero_le _
      | cons u bs ih =>
        intro nd
        obtain ⟨no,tail⟩:=List.nodup_cons.mp nd
        have step (P : World→ Prop) :
            mass xs (atS (u :: bs) P) =
              mass xs (fun g=>maskOut S z g=u∧P g) + mass xs (atS bs P):=by
          rw [← mass_sum xs (fun g=>maskOut S z g=u∧P g) (atS bs P)
            (fun _ h1 h2=>no (h1.1 ▸ h2.1))]
          apply mass_congr
          intro g
          simp [atS,or_and_right]
        rw [step,step,Nat.mul_add,Nat.mul_add]
        refine Nat.add_le_add ?_ (ih tail)
        by_cases hex : ∃ g₀ ∈ xs,maskOut S z g₀ = u
        · obtain ⟨g₀,hg₀,rfl⟩:=hex
          by_cases hE : E g₀
          · have h1 : mass xs (fun g=>maskOut S z g=maskOut S z g₀ ∧ short tag E cut g) =
                mass (allTables g₀ S) (fun g=>tag g < cut):=by
              rw [← mass_fiber_eq cl z hg₀]
              apply mass_congr
              intro g
              refine and_congr_right fun hmask => ?_
              have hout:=agreeOutside_symm ((maskOut_eq_iff S z g g₀).mp hmask)
              simp [short,(inv g₀ g hout).mpr hE]
            have h2 : mass xs (fun g=>maskOut S z g=maskOut S z g₀ ∧ E g) =
                (allTables g₀ S).length:=by
              rw [← mass_true (allTables g₀ S),← mass_fiber_eq cl z hg₀]
              apply mass_congr
              intro g
              refine and_congr_right fun hmask => ?_
              have hout:=agreeOutside_symm ((maskOut_eq_iff S z g g₀).mp hmask)
              simp [(inv g₀ g hout).mpr hE]
            rw [h1,h2]
            exact bound g₀ hg₀ hE
          · have h0 : mass xs (fun g=>maskOut S z g=maskOut S z g₀ ∧ short tag E cut g)=0:=by
              rw [mass_congr xs _ (fun _=>False)]
              · exact mass_false xs
              intro g
              simp only [short,iff_false,not_and]
              intro hmask hEg _
              have hout:=agreeOutside_symm ((maskOut_eq_iff S z g g₀).mp hmask)
              exact hE ((inv g₀ g hout).mp hEg)
            rw [h0,Nat.mul_zero]
            exact Nat.zero_le _
        · have h0 : mass xs (fun g=>maskOut S z g=u∧short tag E cut g)=0:=by
            rw [mass_congr_mem xs (Q:=fun _=>False)]
            · exact mass_false xs
            intro g hg
            simp only [iff_false,not_and]
            intro hu _
            exact hex ⟨g,hg,hu⟩
          rw [h0,Nat.mul_zero]
          exact Nat.zero_le _
    obtain ⟨bs,nd,all⟩:=Counts.names (xs.map (maskOut S z))
    have eqP (P : World→ Prop) : mass xs (atS bs P)=mass xs P :=
      mass_congr_mem xs (fun g hg=>by
        simp [atS,all (maskOut S z g) (List.mem_map.mpr ⟨g,hg,rfl⟩)])
    simpa only [eqP] using claim bs nd
  exact hstrat
theorem dyadic_law_of_closedOn {xs : List World} {S : List Query}
    (cl : ClosedOn xs S) {E : World→ Prop} (inv : InvariantOutside S E)
    (tag : World→ Nat) (cuts : Cuts)
    (bound : ∀ g₀ ∈ xs,E g₀ → ∀ c ∈ cuts,
      2 ^ c.2 * mass (allTables g₀ S) (fun g=>tag g < c.1) ≤ (allTables g₀ S).length) :
    OfferFresh.dyadic_law xs tag E cuts:=by
  intro c hc
  simpa only [Nat.one_mul] using
    tail_of_closedOn cl inv tag c.1 (2 ^ c.2) 1 (fun g₀ hg₀ hE=>by
      simpa only [Nat.one_mul] using bound g₀ hg₀ hE c hc)
theorem rebind_mem (S : List Query) (z₂ : World) (g : World) :
  rebind S z₂ g ∈ allTables z₂ S:=by
 apply (complete z₂ S _).mpr
 intro y hy
 simp [rebind,hy]
theorem rebind_inv (S : List Query) (z₁ z₂ : World) {g : World}
    (hg : g ∈ allTables z₁ S) : rebind S z₁ (rebind S z₂ g)=g:=by
  funext y
  by_cases hy : y ∈ S
  · simp [rebind,hy]
  · simp only [rebind,if_neg hy]
    exact ((complete z₁ S g).mp hg y hy).symm
theorem allTables_rebind_perm (S : List Query) (z₁ z₂ : World) :
   ((allTables z₁ S).map (rebind S z₂)).Perm (allTables z₂ S):=by
 have nd : ((allTables z₁ S).map (rebind S z₂)).Nodup:=by
   rw [List.Nodup,List.pairwise_map]
   exact (allTables_nodup z₁ S).imp_of_mem fun ha hb ne eq =>
     ne (by rw [← rebind_inv S z₁ z₂ ha,← rebind_inv S z₁ z₂ hb,eq])
 apply (List.perm_ext_iff_of_nodup nd (allTables_nodup z₂ S)).mpr
 intro g
 rw [List.mem_map]
 constructor
 · rintro ⟨h,_,rfl⟩
   exact rebind_mem S z₂ h
 · intro hg
   exact ⟨rebind S z₁ g,rebind_mem S z₁ g,rebind_inv S z₂ z₁ hg⟩
theorem allTables_length_eq (S : List Query) (z₁ z₂ : World) :
  (allTables z₁ S).length=(allTables z₂ S).length:=by
 have h:=(allTables_rebind_perm S z₁ z₂).length_eq
 simpa [List.length_map] using h
theorem mass_rebind_eq {S : List Query} {P : World→ Prop}
    (dep : ∀ g h,AgreeOn S g h→ (P h ↔ P g)) (z₁ z₂ : World) :
    mass (allTables z₁ S) P=mass (allTables z₂ S) P:=by
  have hperm:=List.Perm.countP_eq (fun g=>decide (P g)) (allTables_rebind_perm S z₁ z₂)
  unfold mass
  rw [← hperm,List.countP_map]
  apply List.countP_congr
  intro g _
  simp only [Function.comp_apply,decide_eq_true_eq]
  exact (dep g (rebind S z₂ g) (fun y hy=>by simp [rebind,hy])).symm
theorem tail_of_subsupport {P S : List Query} (sub : P ⊆ S)
    {tag : World→ Nat} (dep : DependsOnlyOn P tag)
    (cut K C : Nat) (z₀ g₀ : World)
    (bound : K * mass (allTables z₀ P) (fun g=>tag g < cut) ≤
      C * (allTables z₀ P).length) :
    K * mass (allTables g₀ S) (fun g=>tag g < cut) ≤
      C * (allTables g₀ S).length:=by
  have h:=tail_of_closedOn (closedOn_allTables g₀ sub)
    (E:=fun _=>True) (fun _ _ _=>Iff.rfl) tag cut K C (fun h₀ _ _=>by
      rw [mass_rebind_eq (P := fun g => tag g < cut) (fun g h eq => by rw [dep g h eq]) h₀ z₀,
        allTables_length_eq P h₀ z₀]
      exact bound)
  have hshort : mass (allTables g₀ S) (short tag (fun _=>True) cut) =
      mass (allTables g₀ S) (fun g=>tag g < cut) :=
    mass_congr _ _ _ (fun _=>by simp [short])
  simpa only [hshort,mass_true] using h
end A156.Supply
end
end
section
noncomputable section
namespace A156.Early.FiniteO3
open A156.Trace A156.Frequency A156.Window A156.Sampling A156.Paid
open A156.Flow A156.Detach A156.Frozen A156.Support A156.Shared
open A156.Early.Weighted A156.Early.Falling
open A156.Early.FlowBridge A156.Early.FrozenO1
open scoped Classical
attribute [local irreducible] keygen sign verify signFull generate signer table play
 Detach.background retained after scan attempt stage search
theorem one_block_in_cells (pack : Packer) (sk : Secret) (u : Verifier) (v : BitVec 512) :
  (⟨0,v⟩ : Query) ∈ A156.Shared.cells pack sk u :=
 List.mem_append.mpr (.inl (one_block (A156.Shared.control pack) sk u v))
end A156.Early.FiniteO3
end
end
section
noncomputable section
namespace A156.P2.Hard
open A156.Trace A156.Frequency A156.Window A156.Paid A156.Sampling A156.Finite
open A156.Flow A156.Detach A156.Frozen A156.P2 A156.P2.Wire A156.Support A156.Shared
open scoped Classical
attribute [local irreducible] topRows topMatch scan attempt search
theorem ownerCtx_ask_blocks (pos : Nat) (tops : List Pair) (h : World)
   (k i n : Nat) (x y : Node) :
   blocks (play h ((ownerCtx pos tops).ask k i n x y).run).1 ≤ 1:=by
 unfold ownerCtx
 dsimp only
 split
 · rw [coreJob_hash_blocks, if_neg (by decide)]
   exact Nat.le_refl 1
 · rw [coreJob_hash_blocks, if_neg (by decide)]
   exact Nat.le_refl 1
theorem treeCtx_ask_blocks (l t : Nat) (rs : List Node) (h : World)
  (k i n : Nat) (x y : Node) :
  blocks (play h ((treeCtx l t rs).ask k i n x y).run).1 ≤ 1:=by
 unfold treeCtx
 dsimp only
 rw [coreJob_hash_blocks,if_neg (by decide)]
 exact Nat.le_refl 1
theorem frozen_ownerShape_hard_le (p : Position) :
   (ownerShape (ownerLog p)).hard ≤ 52572:=by
 obtain ⟨_,_,_,_,h4,h5,h6⟩:=frozen_hard_shapes
 have hlog : ownerLog p=4∨ownerLog p=5∨ownerLog p=6:=by
   unfold ownerLog shorten
   split <;> split <;> omega
 rcases hlog with e4 | e5 | e6
 · rw [e4,h4]; decide
 · rw [e5,h5]; decide
 · rw [e6,h6]; decide
theorem frozen_htShape_hard_eq (v : Fin 3) :
  (htShape v.val).hard + limit ⟨v.val + 1,by omega⟩=a156TreeHardPre v:=by
 obtain ⟨h0,h1,h2,_,_,_,_⟩:=frozen_hard_shapes
 rcases v with ⟨v,hv⟩
 match v with
 | 0 =>
  change (htShape 0).hard + limit 1=1022803
  rw [h0]; decide
 | 1 =>
  change (htShape 1).hard + limit 2=1173990
  rw [h1]; decide
 | 2 =>
  change (htShape 2).hard + limit 3=1402903
  rw [h2]; decide
 | _ + 3=>omega
theorem frozen_fts_paused_blocks_le (seed : Key) (p : Position) (nd : Node)
  (m rem : Nat) (f : Forest) (x : Material) (h : World) :
  blocks (play h (search (fun u=>(pull seed p 0 u).run) p 0 nd m rem
   {x with paused:=some (.fts f,ownerCursor p f)})).1 ≤
   (ownerShape (ownerLog p)).hard + m:=by
 have hinv:=startCursor_inv h (ownerCtx (positionWord p) (ownerPairs f))
  (ownerCtx_ask_blocks (positionWord p) (ownerPairs f) h) (ownerLog p) (ownerShape (ownerLog p))
 have hle:=paused_search_blocks_le seed p 0 nd m rem x (.fts f) (ownerCursor p f) h hinv
 have hpot : cursorPot (ownerCursor p f)=(ownerShape (ownerLog p)).hard :=
  startCursor_pot _ _ _
 rwa [hpot] at hle
theorem frozen_fts_hard (seed : Key) (p : Position) (nd : Node) (f : Forest)
  (x : Material) (h : World) :
  blocks (play h (pausedFtsSearch seed p nd f x)).1 ≤ a156FtsHardPre:=by
 unfold pausedFtsSearch
 have h1:=frozen_fts_paused_blocks_le seed p nd (limit 0) 13 f x h
 have h2:=frozen_ownerShape_hard_le p
 change blocks _ ≤ 794396
 have hlim : limit 0=741824:=rfl
 omega
theorem frozen_tree_paused_blocks_le (seed : Key) (p : Position) (v : Fin 3) (nd : Node)
   (m rem : Nat) (rs : List Row) (x : Material) (h : World) :
   blocks (play h (search (fun u => (pull seed p ⟨v.val + 1, by omega⟩ u).run)
     p ⟨v.val + 1,by omega⟩ nd m rem
     {x with paused := some (.lower rs, treeCursor ⟨v.val, by omega⟩
       (treeAt p ⟨v.val,by omega⟩) (rs.map Row.node))})).1 ≤
     (htShape v.val).hard + m:=by
 have hinv := startCursor_inv h (treeCtx v.val (treeAt p ⟨v.val, by omega⟩) (rs.map Row.node))
   (treeCtx_ask_blocks v.val (treeAt p ⟨v.val,by omega⟩) (rs.map Row.node) h)
   (ht v.val) (htShape v.val)
 have hle := paused_search_blocks_le seed p ⟨v.val + 1, by omega⟩ nd m rem x (.lower rs)
   (treeCursor ⟨v.val,by omega⟩ (treeAt p ⟨v.val,by omega⟩) (rs.map Row.node)) h hinv
 have hpot : cursorPot (treeCursor ⟨v.val, by omega⟩ (treeAt p ⟨v.val, by omega⟩)
     (rs.map Row.node))=(htShape v.val).hard :=
   startCursor_pot _ _ _
 rwa [hpot] at hle
theorem frozen_tree_hard (seed : Key) (p : Position) (v : Fin 3) (nd : Node)
  (rs : List Row) (x : Material) (h : World) :
  blocks (play h (pausedTreeSearch seed p v nd rs x)).1 ≤ a156TreeHardPre v:=by
 unfold pausedTreeSearch
 have h1:=frozen_tree_paused_blocks_le seed p v nd (limit ⟨v.val + 1,by omega⟩) 13 rs x h
 have h2:=frozen_htShape_hard_eq v
 omega
theorem frozen_fts_search_factor_fuel (seed : Key) (p : Position) (nd : Node)
   (m rem : Nat) (x : Material) (hx : x.paused=none) :
   search (fun u=>(pull seed p 0 u).run) p 0 nd (m + 1) rem x =
     link (Frozen.forest seed p).run fun f =>
       search (fun u=>(pull seed p 0 u).run) p 0 nd (m + 1) rem
         {x with paused:=some (.fts f,ownerCursor p f)}:=by
 rw [search]
 have hpull : (pull seed p 0 x).run =
     link (Frozen.forest seed p).run fun f =>
       link (advance (ownerCursor p f)).run fun found =>
         .done (found.map fun y=>(pause x (.fts f) y.1 y.2,nodes y.2)):=by
   unfold pull launch
   rw [hx]
   simp only [↓reduceIte]
   change link (link (Frozen.forest seed p).run fun f => .done (Basis.fts f,ownerCursor p f))
     (fun live=>link (advance live.2).run fun found =>
       .done (found.map fun y=>(pause x live.1 y.1 y.2,nodes y.2)))=_
   rw [link_assoc]
   rfl
 rw [hpull,link_assoc]
 congr 1; funext f
 rw [search]
 have hpull2 : (pull seed p 0 {x with paused:=some (.fts f,ownerCursor p f)}).run =
     link (advance (ownerCursor p f)).run fun found =>
       .done (found.map fun y=>(pause x (.fts f) y.1 y.2,nodes y.2)):=rfl
 rw [hpull2]
theorem frozen_tree_search_factor_fuel (seed : Key) (p : Position) (v : Fin 3) (nd : Node)
   (m rem : Nat) (x : Material) (hx : x.paused=none) :
   search (fun u => (pull seed p ⟨v.val + 1, by omega⟩ u).run)
     p ⟨v.val + 1,by omega⟩ nd (m + 1) rem x =
     link (Frozen.rows seed ⟨v.val, by omega⟩ (treeAt p ⟨v.val, by omega⟩) x.prior).run fun rs =>
       search (fun u => (pull seed p ⟨v.val + 1, by omega⟩ u).run)
         p ⟨v.val + 1,by omega⟩ nd (m + 1) rem
         {x with paused := some (.lower rs, treeCursor ⟨v.val, by omega⟩
           (treeAt p ⟨v.val,by omega⟩) (rs.map Row.node))}:=by
 let lv : Layer:=⟨v.val + 1,by omega⟩
 let vl : Layer:=⟨v.val,by omega⟩
 have hne0 : lv ≠ 0:=fun e=>by have:=congrArg Fin.val e; dsimp only [lv] at this; omega
 have hlow : Frozen.lower lv=vl:=Fin.ext (by dsimp only [Frozen.lower,lv,vl]; omega)
 change search (fun u=>(pull seed p lv u).run) p lv nd (m + 1) rem x=_
 rw [search]
 have hpull : (pull seed p lv x).run =
     link (Frozen.rows seed vl (treeAt p vl) x.prior).run fun rs =>
       link (advance (treeCursor vl (treeAt p vl) (rs.map Row.node))).run fun found =>
         .done (found.map fun y=>(pause x (.lower rs) y.1 y.2,nodes y.2)):=by
   unfold pull launch
   rw [hx,if_neg hne0,hlow]
   change link (link (Frozen.rows seed vl (treeAt p vl) x.prior).run fun rs =>
     .done (Basis.lower rs,treeCursor vl (treeAt p vl) (rs.map Row.node)))
     (fun live=>link (advance live.2).run fun found =>
       .done (found.map fun y=>(pause x live.1 y.1 y.2,nodes y.2)))=_
   rw [link_assoc]
   rfl
 rw [hpull,link_assoc]
 congr 1; funext rs
 change _=search (fun u=>(pull seed p lv u).run) p lv nd (m + 1) rem
   {x with paused:=some (.lower rs,treeCursor vl (treeAt p vl) (rs.map Row.node))}
 rw [search]
 have hpull2 : (pull seed p lv
     {x with paused:=some (.lower rs,treeCursor vl (treeAt p vl) (rs.map Row.node))}).run =
     link (advance (treeCursor vl (treeAt p vl) (rs.map Row.node))).run fun found =>
       .done (found.map fun y=>(pause x (.lower rs) y.1 y.2,nodes y.2)):=rfl
 rw [hpull2]
theorem launch_fts_blocks_le (seed : Key) (p : Position) (nd : Node)
  (m rem : Nat) (x : Material) (hx : x.paused=none) (h : World) :
  blocks (play h (search (fun u=>(pull seed p 0 u).run) p 0 nd m rem x)).1 ≤
   if m=0 then 0
   else (2053 * (16 + 38 * 9) + owners p * ((2*5 + 4*7 + 8*8 + 16*9 + 32*9 + 64*10) + 62)) + (ownerShape (ownerLog p)).hard + m:=by
 cases m with
 | zero =>
  rw [search]
  simp [play,blocks]
 | succ m =>
  rw [if_neg (Nat.succ_ne_zero m),frozen_fts_search_factor_fuel seed p nd m rem x hx,
   link_blocks,frozen_forest_blocks]
  have h2:=frozen_fts_paused_blocks_le seed p nd (m + 1) rem
   (play h (Frozen.forest seed p).run).2 x h
  omega
theorem launch_tree_blocks_le (seed : Key) (p : Position) (v : Fin 3) (nd : Node)
   (m rem : Nat) (x : Material) (hx : x.paused=none) (hpre : x.prior.lf < Frozen.N v.val)
   (h : World) :
   blocks (play h (search (fun u => (pull seed p ⟨v.val + 1, by omega⟩ u).run)
     p ⟨v.val + 1,by omega⟩ nd m rem x)).1 ≤
     if m=0 then 0 else a156LvsC v + (htShape v.val).hard + m:=by
 cases m with
 | zero =>
   rw [search]
   simp [play,blocks]
 | succ m =>
   rw [if_neg (Nat.succ_ne_zero m),frozen_tree_search_factor_fuel seed p v nd m rem x hx,
     link_blocks,frozen_rows_blocks seed v (treeAt p ⟨v.val,by omega⟩) x.prior hpre h]
   have h2:=frozen_tree_paused_blocks_le seed p v nd (m + 1) rem
     (play h (Frozen.rows seed ⟨v.val,by omega⟩ (treeAt p ⟨v.val,by omega⟩) x.prior).run).2 x h
   omega
theorem launch_tree_limit_blocks_le (seed : Key) (p : Position) (v : Fin 3) (nd : Node)
   (x : Material) (hx : x.paused=none) (hpre : x.prior.lf < Frozen.N v.val) (h : World) :
   blocks (play h (search (fun u => (pull seed p ⟨v.val + 1, by omega⟩ u).run)
     p ⟨v.val + 1,by omega⟩ nd (limit ⟨v.val + 1,by omega⟩) 13 x)).1 ≤
     a156LvsC v + a156TreeHardPre v:=by
 rw [frozen_tree_search_factor seed p v nd x hx,link_blocks,
   frozen_rows_blocks seed v (treeAt p ⟨v.val,by omega⟩) x.prior hpre h]
 have h2:=frozen_tree_hard seed p v nd
   (play h (Frozen.rows seed ⟨v.val,by omega⟩ (treeAt p ⟨v.val,by omega⟩) x.prior).run).2 x h
 omega
theorem treeCtx_top_reads1 (sk : Secret) (msg : Message) (t : Nat) (rs : List Node)
  (k i n : Nat) (x y : Node) :
  Reads (flowQueryLayout1 sk msg).isTopQ ((treeCtx 3 t rs).ask k i n x y).run:=by
 unfold treeCtx Frozen.hash
 exact read_ask _ _ (circuit_top_isTopQ1 sk msg t i (k - 1) n [x,y]) fun _=>read_done _
theorem treeCtx_lower_reads1 (sk : Secret) (msg : Message) (l : Fin 3) (p : Position)
  (rs : List Node) (k i n : Nat) (x y : Node) :
  Reads ((flowQueryLayout1 sk msg).isTQ l p)
   ((treeCtx l.val (treeAt p ⟨l.val,by omega⟩) rs).ask k i n x y).run:=by
 unfold treeCtx Frozen.hash
 exact read_ask _ _ (circuit_tree_isTQ1 sk msg l p i (k - 1) n [x,y]) fun _=>read_done _
theorem ownerCtx_reads1 (sk : Secret) (msg : Message) (p : Position) (tops : List Pair)
   (k i n : Nat) (x y : Node) :
   Reads ((flowQueryLayout1 sk msg).isFQ p)
     ((ownerCtx (positionWord p) tops).ask k i n x y).run:=by
 unfold ownerCtx Frozen.hash
 dsimp only
 split
 · refine read_ask _ _ (circuit_owner_isFQ1 sk msg (.inl rfl) p 0 _ i 0 n [x,y] ?_) fun _=>read_done _
   unfold bg
   have hlt:=positionWord_lt p
   omega
 · refine read_ask _ _ (circuit_owner_isFQ1 sk msg (.inr rfl) p (k - 1) _ i 0 0 [x,y] ?_) fun _=>read_done _
   unfold bg
   have hlt:=positionWord_lt p
   omega
theorem frozen_topMatch_reads1 (sk : Secret) (msg : Message) (rs : List Node) :
  Reads (flowQueryLayout1 sk msg).isTopQ (topMatch rs).run:=by
 unfold topMatch
 exact searchM_reads _ (treeCtx_top_reads1 sk msg 0 rs) (htShape 3) (ht 3)
theorem frozen_chooseTop_reads1 (render : Renderer) (sk : Secret) (msg : Message) (rs : List Node) :
  Reads (fun q=>(flowQueryLayout1 sk msg).isPlain q∨(flowQueryLayout1 sk msg).isTopQ q)
   ((Frozen.signer render).chooseTop rs):=by
 change Reads _ (Frozen.choose rs).run
 unfold Frozen.choose
 exact read_link (weaker (frozen_topMatch_reads1 sk msg rs) fun _ hq => .inr hq) fun _=>read_done _
theorem paused_search_reads1 {P : Query→ Prop} (sk : Secret) (msg : Message)
    (k : Key) (p : Position) (l : Layer) (nd : Node) :
    ∀ n j (x : Material) (b : Basis) (cur : Cursor),
      CursorReads P cur→
      Reads (fun q=>(flowQueryLayout1 sk msg).isCov l p q∨P q)
        (search (fun u=>(pull k p l u).run) p l nd n j {x with paused:=some (b,cur)})
  | 0,_,_,_,_,_=>by rw [search]; exact read_done _
  | n + 1,j,x,b,cur,hc=>by
    rw [search]
    have hpull_eq : (pull k p l {x with paused:=some (b,cur)}).run =
        link (advance cur).run fun found =>
          .done (found.map fun y=>(pause {x with paused:=some (b,cur)} b y.1 y.2,nodes y.2)):=rfl
    rw [hpull_eq,link_assoc]
    intro h q hmem
    rw [play_link,List.map_append,List.mem_append] at hmem
    rcases hmem with h1 | h2
    · exact .inr (advance_reads cur hc h q h1)
    · cases hres : (play h (advance cur).run).2 with
      | none =>
        rw [hres] at h2
        simp only [Option.map_none,link,play,List.map_nil,List.not_mem_nil] at h2
      | some y =>
        rcases y with ⟨cur',pk⟩
        rw [hres] at h2
        change q ∈ (play h (.ask (wotsKey p l (nodes pk)) fun z =>
          let verdict:=judge l nd z
          if verdict = .take then .done (some (pause {x with paused := some (b, cur)} b cur' pk, nodes pk))
          else match transition j verdict with
            | none => .done none
            | some k' => search (fun u => (pull k p l u).run) p l nd n k'
                (pause {x with paused := some (b, cur)} b cur' pk))).1.map Prod.fst at h2
        rw [play,List.map_cons,List.mem_cons] at h2
        rcases h2 with rfl | h3
        · exact .inl (wotsKey_isCov1 sk msg p l (nodes pk))
        · have hc' : CursorReads P cur' :=
            advance_preserves_cursorReads cur hc h cur' pk hres
          dsimp only at h3
          split at h3
          · simp [play] at h3
          · split at h3
            · simp [play] at h3
            · exact paused_search_reads1 sk msg k p l nd n _
                {x with paused := some (b, cur), pick := pk} b cur' hc' h q h3
structure FrozenSignerStochasticPremises (sk : Secret) (msg : Message) : Prop where
 topMatch_mgf : ∀ rows xs,
   (∀ q,(flowQueryLayout1 sk msg).isTopQ q→ Balanced xs q)→
   mgfLe zSignHi (topMatch rows).run xs (zSignHi ^ (a156RowBlocks 0 - 390679))
 fts_fresh_mgf : ∀ p nd f x xs,
   (∀ q,(flowQueryLayout1 sk msg).isCov 0 p q∨(flowQueryLayout1 sk msg).isFQ p q→ Balanced xs q)→
   mgfLe zSignHi (pausedFtsSearch (seedOf sk) p nd f x) xs
     (a156Sr 0 * zSignHi ^ a156FtsSearchExp (shClass p))
 fts_fresh_fail : ∀ p nd f x xs,
   (∀ q,(flowQueryLayout1 sk msg).isCov 0 p q∨(flowQueryLayout1 sk msg).isFQ p q→ Balanced xs q)→
   failLe (pausedFtsSearch (seedOf sk) p nd f x) xs (a156pL 0)
 tree_fresh_mgf : ∀ (v : Fin 3) p nd rs x xs,
   (∀ q, (flowQueryLayout1 sk msg).isCov ⟨v.val + 1, by omega⟩ p q ∨
     (flowQueryLayout1 sk msg).isTQ v p q→ Balanced xs q)→
   mgfLe zSignHi (pausedTreeSearch (seedOf sk) p v nd rs x) xs
     (a156Sr ⟨v.val + 1,by omega⟩ * zSignHi ^ a156TreeSearchExp v)
 tree_fresh_fail : ∀ (v : Fin 3) p nd rs x xs,
   (∀ q, (flowQueryLayout1 sk msg).isCov ⟨v.val + 1, by omega⟩ p q ∨
     (flowQueryLayout1 sk msg).isTQ v p q→ Balanced xs q)→
   failLe (pausedTreeSearch (seedOf sk) p v nd rs x) xs (a156pL ⟨v.val + 1,by omega⟩)
structure FrozenKeygenPremises1 (sk : Secret) : Prop where
 topMatch_mgf_key : ∀ rows xs,
  (∀ q,(flowQueryLayout1 sk 0).isTopQ q→ Balanced xs q)→
  mgfLe zKeyHi (topMatch rows).run xs (zKeyHi ^ (KEYGEN_TOP_BLOCKS - 390679))
private theorem xor_one_lt_of_even {a n : Nat} (ha : a < n) (heven : n % 2=0) : a ^^^ 1 < n:=by
  have hdiv : (a ^^^ 1) / 2=a / 2:=by
    rw [show 2=2 ^ 1 by decide,Nat.xor_div_two_pow]
    simp
  omega
private theorem leafAt_xor_lt (p : Position) (l : Fin 3) :
  leafAt p ⟨l.val,by omega⟩ ^^^ 1 < Frozen.N l.val:=by
 rcases l with ⟨l,hl⟩
 match l with
 | 0 =>
  change p.f0.val ^^^ 1 < 512
  exact xor_one_lt_of_even p.f0.isLt (by decide)
 | 1 =>
  change p.f1.val ^^^ 1 < 992
  exact xor_one_lt_of_even p.f1.isLt (by decide)
 | 2 =>
  change p.f2.val ^^^ 1 < 512
  exact xor_one_lt_of_even p.f2.isLt (by decide)
 | _ + 3=>omega
def frozenSignerAssumptions1 (render : Renderer) (sk : Secret) (msg : Message)
   (P : FrozenSignerStochasticPremises sk msg) :
   FlowSignerAssumptions1 sk msg a156Sheet (Frozen.signer render) where
 StateOK:=fun _ _ l x =>
   x.paused=none ∧
   (l=1→ x.prior.lf < Frozen.N 0) ∧
   (l=2→ x.prior.lf < Frozen.N 1) ∧
   (l=3→ x.prior.lf < Frozen.N 2)
 PreOK:=fun _ _ l x =>
   x.paused=none ∧
   (l=0→ x.pending.lf < Frozen.N 0) ∧
   (l=1→ x.prior.lf < Frozen.N 0∧x.pending.lf < Frozen.N 1) ∧
   (l=2→ x.prior.lf < Frozen.N 1∧x.pending.lf < Frozen.N 2) ∧
   (l=3→ x.prior.lf < Frozen.N 2)
 h_top_split:=by decide
 h_rejCap:=rfl
 init_ok:=fun _ _ _=>⟨rfl,(fun h=>by cases h),(fun h=>by cases h),(fun h=>by cases h)⟩
 prepare_ok:=fun top d l x h hx=>by
   have hpre_eq : (play h ((Frozen.signer render).prepare (seedOf sk) top d ⟨l.val, by omega⟩ x)).2.1 =
       {x with pending := eval h (sibling (seedOf sk) ⟨l.val, by omega⟩
         (treeAt d.pos ⟨l.val,by omega⟩) (leafAt d.pos ⟨l.val,by omega⟩))}:=by
     change (eval h (Frozen.prepare (seedOf sk) d.pos ⟨l.val,by omega⟩ x)).1=_
     simp only [Frozen.prepare,eval_bind,eval_pure]
   have hlf_eq : (eval h (sibling (seedOf sk) ⟨l.val, by omega⟩
       (treeAt d.pos ⟨l.val,by omega⟩) (leafAt d.pos ⟨l.val,by omega⟩))).lf =
       leafAt d.pos ⟨l.val,by omega⟩ ^^^ 1:=by
     simp only [sibling,eval_bind,eval_pure]
   have hlt:=leafAt_xor_lt d.pos l
   rw [hpre_eq]
   refine ⟨hx.1,?_,?_,?_,?_⟩
   · intro h0
     have hl0 : l=0:=Fin.ext (by have:=congrArg Fin.val h0; simpa using this)
     subst hl0; rw [hlf_eq]; exact hlt
   · intro h1
     have hl1 : l=1:=Fin.ext (by have:=congrArg Fin.val h1; simpa using this)
     subst hl1; exact ⟨hx.2.1 rfl,by rw [hlf_eq]; exact hlt⟩
   · intro h2
     have hl2 : l=2:=Fin.ext (by have:=congrArg Fin.val h2; simpa using this)
     subst hl2; exact ⟨hx.2.2.1 rfl,by rw [hlf_eq]; exact hlt⟩
   · intro h3
     have h3v : l.val=3:=congrArg Fin.val h3
     have:=l.isLt; omega
 layer3_ok:=fun _ _ _ hx =>
   ⟨hx.1,(fun h=>by cases h),(fun h=>by cases h),(fun h=>by cases h),hx.2.2.2⟩
 save_ok:=fun top d l nd x h u pair r hx hwon=>by
   have hpend : u.pending=x.pending :=
     (Frozen.mirror h (seedOf sk) d.pos ⟨l.val,by omega⟩ nd _ 13 x).2 u pair hwon
   change (Frozen.save u r).paused=none∧_
   refine ⟨rfl,?_,?_,?_⟩
   · intro h1
     have hl0 : l=0:=Fin.ext (by have:=congrArg Fin.val h1; simp at this; omega)
     subst hl0; change u.pending.lf < Frozen.N 0; rw [hpend]; exact hx.2.1 rfl
   · intro h2
     have hl1 : l=1:=Fin.ext (by have:=congrArg Fin.val h2; simp at this; omega)
     subst hl1; change u.pending.lf < Frozen.N 1; rw [hpend]; exact (hx.2.2.1 rfl).2
   · intro h3
     have hl2 : l=2:=Fin.ext (by have:=congrArg Fin.val h3; simp at this; omega)
     subst hl2; change u.pending.lf < Frozen.N 2; rw [hpend]; exact (hx.2.2.2.1 rfl).2
 chooseTop_reads:=fun rows=>frozen_chooseTop_reads1 render sk msg rows
 chooseTop_mgf:=fun rows xs hbal=>by
   change mgfLe zSignHi (Frozen.choose rows).run xs _
   unfold Frozen.choose
   exact mgfLe_link_done (topMatch rows).run (fun sel=>sel.map (projectTop rows)) xs
     (P.topMatch_mgf rows xs hbal)
 prepare_reads:=fun top d l x=>frozen_prepare_reads render sk msg top d l x
 prepare_blocks:=fun top d l x h=>Nat.le_of_eq (frozen_prepare_blocks render (seedOf sk) top d l x h)
 finish_reads:=fun top r d x=>frozen_finish_reads render sk msg top r d x
 finish_blocks:=fun top r d x h=>Nat.le_of_eq (frozen_finish_blocks render (seedOf sk) top r d x h)
 fts_split:=fun top d nd x hx =>
   { PrepOut := Forest
     prep:=(Frozen.forest (seedOf sk) d.pos).run
     core:=fun f=>pausedFtsSearch (seedOf sk) d.pos nd f x
     eq_plan:=frozen_fts_search_factor (seedOf sk) d.pos nd x hx.1
     prep_reads:=frozen_forest_reads sk msg (seedOf sk) d.pos
     prep_blocks:=fun h=>frozen_forest_blocks_le_rdC (seedOf sk) d.pos h
     core_reads:=fun f =>
       paused_search_reads1 sk msg (seedOf sk) d.pos 0 nd (limit 0) 13 x (.fts f)
         (ownerCursor d.pos f)
         (startCursor_reads _ (ownerCtx_reads1 sk msg d.pos (ownerPairs f)) _ _)
     core_hard:=fun f h=>frozen_fts_hard (seedOf sk) d.pos nd f x h
     core_fresh_mgf:=fun f xs hbal=>P.fts_fresh_mgf d.pos nd f x xs hbal
     core_fresh_fail:=fun f xs hbal=>P.fts_fresh_fail d.pos nd f x xs hbal }
 tree_split:=fun top d v nd x hx =>
   { PrepOut := List Row
     prep:=(Frozen.rows (seedOf sk) ⟨v.val,by omega⟩ (treeAt d.pos ⟨v.val,by omega⟩) x.prior).run
     core:=fun rs=>pausedTreeSearch (seedOf sk) d.pos v nd rs x
     eq_plan:=frozen_tree_search_factor (seedOf sk) d.pos v nd x hx.1
     prep_reads:=frozen_rows_reads sk msg (seedOf sk) ⟨v.val,by omega⟩ _ x.prior
     prep_blocks:=fun h=>by
       have hpre : x.prior.lf < Frozen.N v.val:=by
         rcases v with ⟨v,hv⟩
         match v with
         | 0=>exact (hx.2.2.1 rfl).1
         | 1=>exact (hx.2.2.2.1 rfl).1
         | 2=>exact hx.2.2.2.2 rfl
         | _ + 3=>omega
       exact Nat.le_of_eq (frozen_rows_blocks (seedOf sk) v _ x.prior hpre h)
     core_reads:=fun rs =>
       paused_search_reads1 sk msg (seedOf sk) d.pos ⟨v.val + 1, by omega⟩ nd
         (limit ⟨v.val + 1,by omega⟩) 13 x (.lower rs)
         (treeCursor ⟨v.val,by omega⟩ (treeAt d.pos ⟨v.val,by omega⟩) (rs.map Row.node))
         (startCursor_reads _ (treeCtx_lower_reads1 sk msg v d.pos _) _ _)
     core_hard:=fun rs h=>frozen_tree_hard (seedOf sk) d.pos v nd rs x h
     core_fresh_mgf:=fun rs xs hbal=>P.tree_fresh_mgf v d.pos nd rs x xs hbal
     core_fresh_fail:=fun rs xs hbal=>P.tree_fresh_fail v d.pos nd rs x xs hbal }
theorem frozen_sign_budget1 (render : Renderer) (sk : Secret) (msg : Message)
  (P : FrozenSignerStochasticPremises sk msg) (xs : List World) (hbal : OneBlockBalanced xs) :
  mgfLe zSignHi (Flow.sign (Frozen.signer render) sk msg) xs (TARGET_MGF : Rat) :=
 flow_sign_budget1 (frozenSignerAssumptions1 render sk msg P) xs hbal
theorem frozen_signFull_budget1 (pack : Packer) (sk : Secret) (msg : Message)
  (P : FrozenSignerStochasticPremises sk msg) (xs : List World) (hbal : OneBlockBalanced xs) :
  mgfLe zSignHi (Frozen.signFull pack sk msg) xs (TARGET_MGF : Rat):=by
 let render : Renderer:=renderWith pack default
 have hbase:=frozen_sign_budget1 render sk msg P xs hbal
 unfold mgfLe mgfSum at hbase ⊢
 have hcongr : ∀ h ∈ xs,
   zSignHi ^ blocks (play h (Frozen.signFull pack sk msg)).1 =
   zSignHi ^ blocks (play h (Flow.sign (Frozen.signer render) sk msg)).1:=fun h _=>by
  have hlog:=congrArg Prod.fst (Frozen.physical render h sk msg pack)
  change (play h (Frozen.signFull pack sk msg)).1 =
   (play h (Flow.sign (Frozen.signer render) sk msg)).1 at hlog
  rw [hlog]
 rwa [ratSum_congr xs _ _ hcongr]
theorem frozen_honest_signFull_budget1 (pack : Packer) (sk : Secret) (msg : Message)
  (P : FrozenSignerStochasticPremises sk msg) (kgOk : World→ Bool)
  (xs : List World) (hbal : OneBlockBalanced xs) :
  ratSum xs (fun h=>if kgOk h then
   zSignHi ^ blocks (play h (Frozen.signFull pack sk msg)).1 else 1) ≤
   (TARGET_MGF : Rat) * (xs.length : Rat) :=
 honest_sign_mgfLe zSignHi_ge_one kgOk (Frozen.signFull pack sk msg) xs
  (frozen_signFull_budget1 pack sk msg P xs hbal)
theorem frozen_generate_budget1 (sk : Secret)
   (P : FrozenKeygenPremises1 sk) (xs : List World) (hbal : OneBlockBalanced xs) :
   mgfLe zKeyHi (Frozen.generate sk) xs (TARGET_MGF : Rat):=by
 let L:=flowQueryLayout1 sk 0
 have hz1 : (1 : Rat) ≤ zKeyHi:=zKeyHi_ge_one
 have hz0 : (0 : Rat) ≤ zKeyHi:=zKeyHi_nonneg
 unfold Frozen.generate retained witnessRows
 have h1 : mgfLe zKeyHi
     (link (link (topRows (seedOf sk)) fun rs=>link (topMatch rs).run fun v => .done (rs,v))
       fun v => .ask (rootKey (root (forget v))) fun z => .done (pkOf z)) xs
     ((zKeyHi ^ 390679 * zKeyHi ^ (KEYGEN_TOP_BLOCKS - 390679)) * zKeyHi ^ 1):=by
   refine mgfLe_link hz0 _ (fun v => .ask (rootKey (root (forget v))) fun z => .done (pkOf z)) xs
     (rat_pow_nonneg hz0 1) ?_ ?_
   · refine mgfLe_link hz0 (topRows (seedOf sk))
       (fun rs=>link (topMatch rs).run fun v => .done (rs,v)) xs
       (rat_pow_nonneg hz0 (KEYGEN_TOP_BLOCKS - 390679))
       (mgfLe_of_blocks_le hz1 fun h _=>Nat.le_of_eq (table_size (seedOf sk) h).2) ?_
     intro h _
     let rs:=(play h (topRows (seedOf sk))).2
     let ys:=fiber (topRows (seedOf sk)) (play h (topRows (seedOf sk))) xs
     have hbal_top : ∀ q,L.isTopQ q→ Balanced ys q:=fun q hq =>
       balanced_fiber_of_reads (topRows_reads_plain1 sk 0 (seedOf sk))
         (fun hp=>L.plain_not_top q hp hq) (hbal q hq.1) _
     exact mgfLe_link_done (topMatch rs).run (fun v=>(rs,v)) ys
       (P.topMatch_mgf_key rs ys hbal_top)
   · intro h _
     refine mgfLe_of_blocks_le hz1 fun g _ => ?_
     simp [play,blocks,rootKey_block]
 have h2 : mgfLe zKeyHi (Frozen.generate sk) xs
     (zKeyHi ^ (390679 + (KEYGEN_TOP_BLOCKS - 390679) + 1)):=by
   refine mgfLe_mono h1 ?_
   rw [← rat_pow_add,← rat_pow_add]
   exact Rat.le_refl
 have heq : 390679 + (KEYGEN_TOP_BLOCKS - 390679) + 1=KEYGEN_TOP_BLOCKS + 1:=rfl
 rw [heq] at h2
 exact mgfLe_mono h2 zKeyHi_keygen_le
theorem shared_worlds_oneBlockBalanced (pack : Packer) (sk : Secret) (u : Verifier) (z : World) :
  OneBlockBalanced (Shared.worlds pack sk u z) :=
 (oneBlockBalanced_iff _).mpr (Shared.one_balanced pack sk u z)
theorem shared_honest_signFull_budget (pack : Packer) (sk : Secret) (msg : Message)
  (u : Verifier) (z : World) (P : FrozenSignerStochasticPremises sk msg)
  (kgOk : World→ Bool) :
  ratSum (Shared.worlds pack sk u z) (fun h=>if kgOk h then
   zSignHi ^ blocks (play h (Frozen.signFull pack sk msg)).1 else 1) ≤
   (TARGET_MGF : Rat) * ((Shared.worlds pack sk u z).length : Rat) :=
 frozen_honest_signFull_budget1 pack sk msg P kgOk (Shared.worlds pack sk u z)
  (shared_worlds_oneBlockBalanced pack sk u z)
theorem shared_generate_budget (pack : Packer) (sk : Secret) (u : Verifier) (z : World)
  (P : FrozenKeygenPremises1 sk) :
  mgfLe zKeyHi (Frozen.generate sk) (Shared.worlds pack sk u z) (TARGET_MGF : Rat) :=
 frozen_generate_budget1 sk P (Shared.worlds pack sk u z)
  (shared_worlds_oneBlockBalanced pack sk u z)
end A156.P2.Hard
end
end
section
noncomputable section
namespace A156.Shared
open A156.Flow A156.Trace A156.Window A156.Frequency A156.Sampling
open A156.Physical A156.Paid A156.Leaves A156.Support A156.Run
open A156.Retire A156.Numbers
open A156.Frozen (signer signFull Packer generate)
open scoped Classical
variable (pack : Packer) (sk : Secret) (u : Verifier) (z : World) (a : Atlas)
attribute [local irreducible] keygen sign verify signFull generate signer play table
 Detach.background
def works (g : World) :=
 ∀ m,∃ v,(play g (signFull pack sk m)).2=some v ∧
  (play g (verify u (play g (generate sk)).2 m v)).2=true
def honest (g : World) :=
 ∀ m v,(play g (signFull pack sk m)).2=some v→
  (play g (verify u (play g (generate sk)).2 m v)).2=true
theorem restrict_works (g : World) :
  works pack sk u (restrict z (cells pack sk u) g) ↔ works pack sk u g:=by
 obtain ⟨_,k,s,v⟩:=all_logs pack sk u z g
 unfold works
 simp only [k,s,v]
theorem loss (g : World) (cb : honest pack sk u g) (bad : ¬ works pack sk u g) :
  Missing (control pack) sk g:=by
 apply Classical.byContradiction
 intro no
 apply bad
 intro m
 cases e : (play g (signFull pack sk m)).2 with
 | some v=>exact ⟨v,rfl,cb m v e⟩
 | none =>
  exact False.elim (no ⟨m,(Frozen.same_failure (Frozen.renderWith pack default) g sk m pack).mp e⟩)
theorem balances : OfferCheck.BalancedKeys (worlds pack sk u z) :=
 fun _ _ _ ↦ one_balanced pack sk u z _
abbrev cost:=OfferCheck.Residual a (worlds pack sk u z) (Frozen.renderWith pack default) sk
theorem layer_law (res : cost pack sk u z a) :
  Pools.sameLayer a (worlds pack sk u z) (view (control pack) sk) :=
 OfferCheck.batch (balances pack sk u z) res
abbrev tag:=Detach.background (control pack) sk
abbrev ok:=Within.qualified a project Detach.HasSheet
def topError:=noTop (control pack) sk
def heavy (g : World) := ¬ Tiers.light a (view (control pack) sk g) []
theorem alternatives (g : World) (cb : ¬ topError pack sk g→ honest pack sk u g)
   (bad : ¬ works pack sk u g) :
   (topError pack sk g∨heavy pack sk a g) ∨
     (ok a (tag pack sk g)∧Missing (control pack) sk g):=by
 by_cases gone : topError pack sk g
 · exact .inl (.inl gone)
 by_cases large : heavy pack sk a g
 · exact .inl (.inr large)
 exact .inr ⟨⟨(top_iff _ _ (valid pack sk) g).mpr gone,Classical.byContradiction large⟩,
   loss pack sk u g (cb gone) bad⟩
theorem pieces (res : cost pack sk u z a)
   (cb : ∀ g ∈ worlds pack sk u z,¬topError pack sk g→ honest pack sk u g) :
   let xs:=worlds pack sk u z
   let ext:=mass xs (heavy pack sk a)
   let fuelN:=mass xs (exhausted a (tag pack sk) project (ok a))
   let capN:=mass xs (rejected a (tag pack sk) project (ok a))
   mass xs (fun g ↦ ¬works pack sk u g) ≤ mass xs (topError pack sk) + ext + (fuelN+capN) ∧
   2^148 * ext ≤ xs.length∧2^284 * fuelN ≤ xs.length∧2^146 * capN ≤ xs.length:=by
 let xs:=worlds pack sk u z
 let miss:=fun g ↦ ok a (tag pack sk g)∧Missing (control pack) sk g
 have peel : mass xs (fun g ↦ ¬works pack sk u g) ≤ mass xs (topError pack sk) +
     mass xs (heavy pack sk a) + mass xs miss:=by
   apply Nat.le_trans _ (Nat.add_le_add_right
     (Counts.union (xs:=xs) (topError pack sk) (heavy pack sk a)) (mass xs miss))
   apply Nat.le_trans _ (Counts.union (fun g ↦ topError pack sk g∨heavy pack sk a g) miss)
   apply List.countP_mono_left
   intro g hg
   simp only [decide_eq_true_eq]
   exact alternatives pack sk u a g (cb g hg)
 obtain ⟨sep,uni,av⟩:=ready (control pack) sk xs a (separated pack sk)
   (fun _ _ ↦ one_balanced pack sk u z _)
 have law:=layer_law pack sk u z a res
 have uni' : Uniform a xs project (ok a) := fun j h ↦ uni j h.1
 have stream:=fresh a xs (tag pack sk) project (ok a) sep uni'
 have floor : ∀ j,ok a j→ 2296633098240 ≤ Weights.totalWeight (line a (project j)).good :=
   fun _ h ↦ Tolls.retain a _ h.2
 refine ⟨Nat.le_trans peel (Nat.add_le_add_left
     (classify (control pack) sk a xs (tag pack sk) project (ok a) av) _),
   TailRates.rare a xs (view (control pack) sk) law,?_,?_⟩
 · exact Nat.le_trans (Masks.mix (b:=284) (tag pack sk) (fun j ↦ line a (project j)) (ok a)
     stream floor conservative_fuel) List.countP_le_length
 · exact Within.together a xs (tag pack sk) project Detach.HasSheet sep uni law
end A156.Shared
end
end
section
noncomputable section
namespace A156.Early.KeyHiding
open A156.Trace A156.Frequency A156.Window A156.Sampling A156.Paid
open A156.Flow A156.Detach A156.Frozen A156.Support A156.Shared
open A156.Early.Weighted A156.Early.Falling
open A156.Early.FlowBridge A156.Early.FrozenO1 A156.Early.FiniteO3
open scoped Classical
attribute [local irreducible] keygen sign verify signFull generate signer table play
 Detach.background retained after scan attempt stage search
def mkSecret (seed k : Key) : Secret :=
 BitVec.ofNat 256 (seed.toNat * 2^128 + k.toNat)
theorem mkSecret_toNat (seed k : Key) :
  (mkSecret seed k).toNat=seed.toNat * 2^128 + k.toNat:=by
 unfold mkSecret
 rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
 have hs:=seed.isLt
 have hk:=k.isLt
 omega
theorem seedOf_mkSecret (seed k : Key) : seedOf (mkSecret seed k)=seed:=by
 apply BitVec.eq_of_toNat_eq
 unfold seedOf
 simp only [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
 rw [mkSecret_toNat]
 have hs:=seed.isLt
 have hk:=k.isLt
 have hdiv : (seed.toNat * 2^128 + k.toNat) / 2^128=seed.toNat:=by omega
 rw [hdiv,Nat.mod_eq_of_lt hs]
theorem prfOf_mkSecret (seed k : Key) : prfOf (mkSecret seed k)=k:=by
 apply BitVec.eq_of_toNat_eq
 unfold prfOf
 simp only [BitVec.extractLsb',BitVec.toNat_ofNat,Nat.shiftRight_zero]
 rw [mkSecret_toNat]
 have hk:=k.isLt
 rw [Nat.mul_comm,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hk]
def classifyPrf (q : Query) : Option (Key × Message) :=
 if PrfShape q then
  some (BitVec.ofNat 128 (A156.Flow.value q / 2^64),BitVec.ofNat 256 (A156.Flow.value q / 2^192))
 else none
theorem classifyPrf_iff (q : Query) (k : Key) (m : Message) :
   classifyPrf q=some (k,m) ↔ q=secretMsg k m:=by
 constructor
 · intro h
   unfold classifyPrf at h
   by_cases hp : PrfShape q
   · rw [if_pos hp] at h
     obtain ⟨k',m',hq⟩:=(prf_shape q).mp hp
     subst hq
     have hval := prf_bits k' m'
     have hk' := k'.isLt
     have hm' := m'.isLt
     obtain ⟨hk_eq,hm_eq⟩:=Prod.mk.inj (Option.some.inj h)
     have hk : k = k' := by
       rw [← hk_eq]
       apply BitVec.eq_of_toNat_eq
       rw [BitVec.toNat_ofNat,hval]
       have hdiv : (2 + k'.toNat * 2^64 + m'.toNat * 2^192) / 2^64 =
           k'.toNat + m'.toNat * 2^128:=by omega
       rw [hdiv,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hk']
     have hm : m = m' := by
       rw [← hm_eq]
       apply BitVec.eq_of_toNat_eq
       rw [BitVec.toNat_ofNat,hval]
       have hdiv : (2 + k'.toNat * 2^64 + m'.toNat * 2^192) / 2^192=m'.toNat:=by omega
       rw [hdiv,Nat.mod_eq_of_lt hm']
     subst hk; subst hm; rfl
   · rw [if_neg hp] at h
     cases h
 · intro h
   subst h
   have hp : PrfShape (secretMsg k m):=(prf_shape (secretMsg k m)).mpr ⟨k,m,rfl⟩
   unfold classifyPrf
   rw [if_pos hp]
   have hval:=prf_bits k m
   have hk:=k.isLt
   have hm:=m.isLt
   congr 1
   apply Prod.ext
   · apply BitVec.eq_of_toNat_eq
     rw [BitVec.toNat_ofNat,hval]
     have hdiv : (2 + k.toNat * 2^64 + m.toNat * 2^192) / 2^64 =
         k.toNat + m.toNat * 2^128:=by omega
     rw [hdiv,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hk]
   · apply BitVec.eq_of_toNat_eq
     rw [BitVec.toNat_ofNat,hval]
     have hdiv : (2 + k.toNat * 2^64 + m.toNat * 2^192) / 2^192=m.toNat:=by omega
     rw [hdiv,Nat.mod_eq_of_lt hm]
theorem classifyPrf_none_of_noPrf {q : Query} (h : NoPrf q) : classifyPrf q=none:=by
  cases hc : classifyPrf q with
  | none=>rfl
  | some p =>
    have hq:=(classifyPrf_iff q p.1 p.2).mp hc
    exact absurd hq (h p.1 p.2)
def patchPrfRow (k : Key) (g r : World) : World :=
 fun q =>
  match classifyPrf q with
  | some (k', m) => if k' = k then r (secretMsg 0#128 m) else g q
  | none=>g q
def swapPrfRow (k : Key) (p : World × World) : World × World :=
 (patchPrfRow k p.1 p.2,
  fun q =>
    match classifyPrf q with
    | some (k', m) => if k' = 0#128 then p.1 (secretMsg k m) else p.2 q
    | none=>p.2 q)
theorem patchPrfRow_eq_key (k : Key) (g r : World) (m : Message) :
  patchPrfRow k g r (secretMsg k m)=r (secretMsg 0#128 m):=by
 unfold patchPrfRow
 rw [(classifyPrf_iff (secretMsg k m) k m).mpr rfl]
 simp
theorem patchPrfRow_ne_key (k : Key) (g r : World) {q : Query}
    (hne : ∀ m,q ≠ secretMsg k m) :
    patchPrfRow k g r q=g q:=by
  unfold patchPrfRow
  cases hc : classifyPrf q with
  | none=>rfl
  | some pair =>
    have hq:=(classifyPrf_iff q pair.1 pair.2).mp hc
    have hnk : pair.1 ≠ k:=fun he=>hne pair.2 (he ▸ hq)
    simp [hnk]
theorem patchPrfRow_noPrf (k : Key) (g r : World) {q : Query} (h : NoPrf q) :
    patchPrfRow k g r q=g q :=
  patchPrfRow_ne_key k g r (fun m=>h k m)
theorem swapPrfRow_fst_ne_key (k : Key) (g r : World) {q : Query}
    (hne : ∀ m,q ≠ secretMsg k m) :
    (swapPrfRow k (g,r)).1 q=g q :=
  patchPrfRow_ne_key k g r hne
theorem swapPrfRow_fst_noPrf (k : Key) (g r : World) {q : Query} (h : NoPrf q) :
    (swapPrfRow k (g,r)).1 q=g q :=
  patchPrfRow_noPrf k g r h
theorem swapPrfRow_snd_zero (k : Key) (g r : World) (m : Message) :
  (swapPrfRow k (g,r)).2 (secretMsg 0#128 m)=g (secretMsg k m):=by
 unfold swapPrfRow
 dsimp only
 rw [(classifyPrf_iff (secretMsg 0#128 m) 0#128 m).mpr rfl]
 simp
theorem swapPrfRow_involution (k : Key) (p : World × World) :
   swapPrfRow k (swapPrfRow k p)=p:=by
 rcases p with ⟨g,r⟩
 apply Prod.ext
 · funext q
   cases hc : classifyPrf q with
   | none =>
     unfold swapPrfRow patchPrfRow
     simp [hc]
   | some pair =>
     rcases pair with ⟨k',m⟩
     have hq := (classifyPrf_iff q k' m).mp hc
     subst hq
     by_cases hk : k' = k
     · subst hk
       change patchPrfRow k' (swapPrfRow k' (g, r)).1 (swapPrfRow k' (g, r)).2 (secretMsg k' m) = g (secretMsg k' m)
       rw [patchPrfRow_eq_key,swapPrfRow_snd_zero]
     · have hne : ∀ m', secretMsg k' m ≠ secretMsg k m' := fun m' he => hk (secretMsg_inj_both he).1
       change patchPrfRow k (swapPrfRow k (g, r)).1 (swapPrfRow k (g, r)).2 (secretMsg k' m) = g (secretMsg k' m)
       rw [patchPrfRow_ne_key k _ _ hne,swapPrfRow_fst_ne_key k _ _ hne]
 · funext q
   cases hc : classifyPrf q with
   | none =>
     unfold swapPrfRow
     simp [hc]
   | some pair =>
     rcases pair with ⟨k',m⟩
     have hq := (classifyPrf_iff q k' m).mp hc
     subst hq
     by_cases hk : k' = 0#128
     · subst hk
       rw [swapPrfRow_snd_zero]
       exact patchPrfRow_eq_key k g r m
     · unfold swapPrfRow
       simp [hc,hk]
theorem retained_noPrf (seed : Key) : Reads NoPrf (Frozen.retained seed):=by
 unfold Frozen.retained Frozen.witnessRows
 exact read_link (weaker (top_core seed) (fun _=>core_noPrf))
  (fun rs=>read_link (Frozen.topMatch rs).noPrf (fun v=>read_done (rs,v)))
theorem generate_blind_eq (pack : Packer) (seed k : Key) (g r : World) :
  let g' := (swapPrfRow k (g, r)).1
  (play g' (Frozen.generate (mkSecret seed 0#128))).2 =
   (play g (Frozen.generate (mkSecret seed k))).2:=by
 intro g'
 have hgen_eq : Frozen.generate (mkSecret seed 0#128)=Frozen.generate (mkSecret seed k):=by
  unfold Frozen.generate
  rw [seedOf_mkSecret,seedOf_mkSecret]
 rw [hgen_eq]
 exact drop_result_noPrf (generate_noPrf pack (mkSecret seed k))
  (fun x hx=>swapPrfRow_fst_noPrf k g r hx)
theorem verify_blind_eq (u : Verifier) (hu : VerifierNoPrf u)
  (pk : Key) (m : Message) (sig : Signature) (k : Key) (g r : World) :
  let g' := (swapPrfRow k (g, r)).1
  (play g' (verify u pk m sig)).2 = (play g (verify u pk m sig)).2 :=
 drop_result_noPrf (verify_noPrf u hu pk m sig)
  (fun _ hx=>swapPrfRow_fst_noPrf k g r hx)
theorem signFull_blind_eq (pack : Packer) (seed k : Key) (m : Message) (g r : World) :
  let p' := swapPrfRow k (g, r)
  (play (patchPrfRow 0#128 p'.1 p'.2) (Frozen.signFull pack (mkSecret seed 0#128) m)).2 =
   (play g (Frozen.signFull pack (mkSecret seed k) m)).2:=by
 intro p'
 let hb:=patchPrfRow 0#128 p'.1 p'.2
 have hsame : SameNoPrf hb g:=by
  intro x hx
  exact (patchPrfRow_noPrf 0#128 p'.1 p'.2 hx).trans (swapPrfRow_fst_noPrf k g r hx)
 have hprf : patchPrfRow 0#128 p'.1 p'.2 (secretMsg 0#128 m)=g (secretMsg k m):=by
  rw [patchPrfRow_eq_key,swapPrfRow_snd_zero]
 unfold Frozen.signFull
 rw [link_result,link_result,seedOf_mkSecret,seedOf_mkSecret]
 have hret : (play hb (Frozen.retained seed)).2=(play g (Frozen.retained seed)).2 :=
  drop_result_noPrf (retained_noPrf seed) hsame
 rw [hret]
 cases hv : (play g (Frozen.retained seed)).2 with
 | mk rs opt =>
  cases opt with
  | none =>
   simp only [Frozen.forget,Option.map_none,after,done_result]
  | some pickTop =>
   simp only [Frozen.forget,Option.map_some,after]
   rw [ask_result,ask_result,prfOf_mkSecret,prfOf_mkSecret,hprf,
     link_result,link_result,done_result,done_result,
     seedOf_mkSecret,seedOf_mkSecret]
   have hsc : Reads NoPrf (scan (projectTop rs pickTop).target m (saltOf (g (secretMsg k m)))
     (attempt (Frozen.signer (withTop pack (rs,some pickTop))) seed rs (projectTop rs pickTop))
     (2^26) 0 0 ⟨[],[]⟩):=by
    have hpol:=Frozen.prfPolicy (withTop pack (rs,some pickTop)) (mkSecret seed 0#128)
    have hseed : seedOf (mkSecret seed 0#128)=seed:=seedOf_mkSecret seed 0#128
    simpa only [hseed] using scan_noPrf hpol (projectTop rs pickTop).target m
     (saltOf (g (secretMsg k m))) rs (projectTop rs pickTop) (2^26) 0 0 ⟨[],[]⟩
   rw [drop_result_noPrf hsc hsame]
inductive Adv (R : Type) where
 | done (r : R)
 | askDirect (q : Query) (k : Answer→ Adv R)
 | askSign (m : Message) (k : Option Signature→ Adv R)
 | askVerify (pk : Key) (m : Message) (sig : Signature) (k : Bool→ Adv R)
def compileAdv {R : Type} (pack : Packer) (sk : Secret) (u : Verifier) : Adv R→ Job R
  | .done r => .done r
  | .askDirect q cont => .ask q fun a=>compileAdv pack sk u (cont a)
  | .askSign m cont=>link (Frozen.signFull pack sk m) fun out=>compileAdv pack sk u (cont out)
  | .askVerify pk m sig cont=>link (verify u pk m sig) fun ok=>compileAdv pack sk u (cont ok)
def compileGame {R : Type} (pack : Packer) (sk : Secret) (u : Verifier) (adv : Key→ Adv R) : Job R :=
  link (Frozen.generate sk) fun pk=>compileAdv pack sk u (adv pk)
def advMsgs {R : Type} (pack : Packer) (sk : Secret) (u : Verifier) (g : World) : Adv R→ List Message
  | .done _=>[]
  | .askDirect q cont=>advMsgs pack sk u g (cont (g q))
  | .askSign m cont=>m :: advMsgs pack sk u g (cont (play g (Frozen.signFull pack sk m)).2)
  | .askVerify pk m sig cont=>advMsgs pack sk u g (cont (play g (verify u pk m sig)).2)
def advDirectLog {R : Type} (pack : Packer) (sk : Secret) (u : Verifier) (g : World) : Adv R→ A156.Paid.Log
  | .done _=>[]
  | .askDirect q cont=>(q,g q) :: advDirectLog pack sk u g (cont (g q))
  | .askSign m cont=>advDirectLog pack sk u g (cont (play g (Frozen.signFull pack sk m)).2)
  | .askVerify pk m sig cont=>advDirectLog pack sk u g (cont (play g (verify u pk m sig)).2)
def advVerifyLog {R : Type} (pack : Packer) (sk : Secret) (u : Verifier) (g : World) : Adv R→ A156.Paid.Log
  | .done _=>[]
  | .askDirect q cont=>advVerifyLog pack sk u g (cont (g q))
  | .askSign m cont=>advVerifyLog pack sk u g (cont (play g (Frozen.signFull pack sk m)).2)
  | .askVerify pk m sig cont =>
      (play g (verify u pk m sig)).1 ++ advVerifyLog pack sk u g (cont (play g (verify u pk m sig)).2)
def gameMsgs {R : Type} (pack : Packer) (sk : Secret) (u : Verifier) (g : World) (adv : Key→ Adv R) :
    List Message :=
  advMsgs pack sk u g (adv (play g (Frozen.generate sk)).2)
def gameDirectLog {R : Type} (pack : Packer) (sk : Secret) (u : Verifier) (g : World) (adv : Key→ Adv R) :
    A156.Paid.Log :=
  advDirectLog pack sk u g (adv (play g (Frozen.generate sk)).2)
def gameVerifyLog {R : Type} (pack : Packer) (sk : Secret) (u : Verifier) (g : World) (adv : Key→ Adv R) :
    A156.Paid.Log :=
  advVerifyLog pack sk u g (adv (play g (Frozen.generate sk)).2)
def HitPrfKey (k : Key) (log : A156.Paid.Log) : Prop :=
 ∃ m : Message,secretMsg k m ∈ log.map Prod.fst
def prodList {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x=>ys.map fun y=>(x,y)
theorem prodList_length {α β : Type} (xs : List α) (ys : List β) :
    (prodList xs ys).length=xs.length * ys.length:=by
  induction xs with
  | nil=>simp [prodList]
  | cons x t ih =>
    simp only [prodList,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at ih ⊢
    rw [ih,Nat.succ_mul,Nat.add_comm]
theorem mem_prodList {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β} :
    (x,y) ∈ prodList xs ys ↔ x ∈ xs∧y ∈ ys:=by
  simp [prodList]
theorem nodup_prodList {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (prodList xs ys).Nodup:=by
  induction xs with
  | nil=>simp [prodList]
  | cons a t ih =>
    rw [List.nodup_cons] at hx
    obtain ⟨hnot,hndt⟩:=hx
    simp only [prodList,List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨?_,ih hndt,?_⟩
    · apply List.Pairwise.map _ _ hy
      intro y₁ y₂ hne heq
      exact hne (Prod.mk.inj heq).2
    · intro p hp1 q hp2 heq
      subst heq
      obtain ⟨y,_,rfl⟩:=List.mem_map.mp hp1
      have ha : a ∈ t:=(mem_prodList.mp hp2).1
      exact hnot ha
private theorem wsum_append_list {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    wsum (l₁ ++ l₂) f=wsum l₁ f + wsum l₂ f:=by
  simp [wsum,List.map_append,List.sum_append]
theorem wsum_prodList_left {α β : Type} (xs : List α) (ys : List β) (f : α × β → Nat) :
    wsum (prodList xs ys) f=wsum xs (fun x=>wsum ys (fun y=>f (x,y))):=by
  induction xs with
  | nil=>simp [prodList,wsum]
  | cons x t ih =>
    simp only [prodList,List.flatMap_cons] at ih ⊢
    rw [wsum_append_list,wsum_map,ih]
    rfl
theorem wsum_prodList_swap {α β : Type} (xs : List α) (ys : List β) (f : α × β → Nat) :
    wsum (prodList xs ys) f=wsum ys (fun y=>wsum xs (fun x=>f (x,y))):=by
  rw [wsum_prodList_left]
  induction xs with
  | nil =>
    simp only [wsum,List.map_nil,List.sum_nil]
    symm
    exact wsum_zero ys
  | cons x t ih =>
    have hL : wsum (x :: t) (fun a=>wsum ys (fun y=>f (a,y))) =
        wsum ys (fun y=>f (x,y)) + wsum t (fun a=>wsum ys (fun y=>f (a,y))):=rfl
    have hR : wsum ys (fun y=>wsum (x :: t) (fun a=>f (a,y))) =
        wsum ys (fun y=>f (x,y) + wsum t (fun a=>f (a,y))):=rfl
    rw [hL,hR,ih,← wsum_add]
theorem mass_prodList_left {α β : Type} (xs : List α) (ys : List β) (P : α × β → Prop) :
    mass (prodList xs ys) P=wsum xs (fun x=>mass ys (fun y=>P (x,y))):=by
  rw [← wsum_ind_eq_mass,wsum_prodList_left]
  apply wsum_congr
  intro x _
  exact wsum_ind_eq_mass ys (fun y=>P (x,y))
theorem mass_prodList_swap {α β : Type} (xs : List α) (ys : List β) (P : α × β → Prop) :
    mass (prodList xs ys) P=wsum ys (fun y=>mass xs (fun x=>P (x,y))):=by
  rw [← wsum_ind_eq_mass,wsum_prodList_swap]
  apply wsum_congr
  intro y _
  exact wsum_ind_eq_mass xs (fun x=>P (x,y))
theorem mass_prodList_fst {α β : Type} (xs : List α) (ys : List β) (P : α → Prop) :
    mass (prodList xs ys) (fun p=>P p.1)=ys.length * mass xs P:=by
  rw [mass_prodList_swap]
  exact (wsum_const ys (mass xs P))
theorem mass_perm {α : Type} {l₁ l₂ : List α} (hp : l₁.Perm l₂) (P : α → Prop) :
    mass l₁ P=mass l₂ P:=by
  rw [← wsum_ind_eq_mass,← wsum_ind_eq_mass]
  exact wsum_perm hp _
theorem words_nodup (n : Nat) : (A156.Support.words n).Nodup:=by
 unfold A156.Support.words
 apply List.Pairwise.map _ _ (List.nodup_finRange (2^n))
 intro i j hne heq
 exact hne (congrArg BitVec.toFin heq)
theorem words_length (n : Nat) : (A156.Support.words n).length=2^n:=by
 simp [A156.Support.words]
theorem mass_words128_hitPrfKey_le (log : A156.Paid.Log) :
  mass (A156.Support.words 128) (fun k=>HitPrfKey k log) ≤ log.length:=by
 have hmf : mass (A156.Support.words 128) (fun k=>HitPrfKey k log) =
   ((A156.Support.words 128).filter (fun k => @decide (HitPrfKey k log) (Classical.propDecidable _))).length :=
  List.countP_eq_length_filter
 rw [hmf]
 let l:=(A156.Support.words 128).filter (fun k => @decide (HitPrfKey k log) (Classical.propDecidable _))
 let ks:=log.filterMap fun e=>(classifyPrf e.1).map Prod.fst
 have hnd : l.Nodup:=(words_nodup 128).filter _
 have hsub : ∀ k ∈ l,k ∈ ks:=by
  intro k hk
  have hhit : HitPrfKey k log := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hk).2
  obtain ⟨m,hm⟩:=hhit
  obtain ⟨e,he,hq⟩:=List.mem_map.mp hm
  refine List.mem_filterMap.mpr ⟨e,he,?_⟩
  rw [(classifyPrf_iff e.1 k m).mpr hq]
  rfl
 have h1 : l.length ≤ ks.length:=nodup_length_le_of_subset l ks hnd hsub
 have h2 : ks.length ≤ log.length:=List.length_filterMap_le _ _
 exact Nat.le_trans h1 h2
def prfRowDomain : List Query :=
 (A156.Support.words 256).map (secretMsg 0#128)
def prfRowWorlds (z : World) : List World :=
 allTables z prfRowDomain
theorem prfRowWorlds_nonempty (z : World) : 0 < (prfRowWorlds z).length :=
 not_empty z _
theorem swapPrfRow_mem {z : World} {D : List Query} (hD : ∀ k m,secretMsg k m ∈ D)
    (k : Key) {p : World × World}
    (hp : p ∈ prodList (allTables z D) (prfRowWorlds z)) :
    swapPrfRow k p ∈ prodList (allTables z D) (prfRowWorlds z):=by
  rcases p with ⟨g,r⟩
  obtain ⟨hg,hr⟩:=mem_prodList.mp hp
  apply mem_prodList.mpr
  constructor
  · apply (complete z D _).mpr
    intro y hy
    have hne : ∀ m,y ≠ secretMsg k m:=fun m he=>hy (he ▸ hD k m)
    dsimp only [swapPrfRow]
    rw [patchPrfRow_ne_key k g r hne]
    exact (complete z D g).mp hg y hy
  · apply (complete z prfRowDomain _).mpr
    intro y hy
    dsimp only [swapPrfRow]
    cases hc : classifyPrf y with
    | none=>exact (complete z prfRowDomain r).mp hr y hy
    | some pair =>
      rcases pair with ⟨k',m'⟩
      have hq := (classifyPrf_iff y k' m').mp hc
      have hne : k' ≠ 0#128 := by
        intro h0
        subst h0
        apply hy
        exact List.mem_map.mpr ⟨m',word m',hq.symm⟩
      dsimp only
      rw [if_neg hne]
      exact (complete z prfRowDomain r).mp hr y hy
theorem swapPrfRow_perm {z : World} {D : List Query} (hD : ∀ k m,secretMsg k m ∈ D) (k : Key) :
    ((prodList (allTables z D) (prfRowWorlds z)).map (swapPrfRow k)).Perm
      (prodList (allTables z D) (prfRowWorlds z)):=by
  let S:=prodList (allTables z D) (prfRowWorlds z)
  have hndS : S.Nodup :=
    nodup_prodList (Classical.choose_spec (enumerate z D)).1
      (Classical.choose_spec (enumerate z prfRowDomain)).1
  have hndM : (S.map (swapPrfRow k)).Nodup:=by
    apply List.Pairwise.map _ _ hndS
    intro a b hne heq
    exact hne (by rw [← swapPrfRow_involution k a,heq,swapPrfRow_involution k b])
  apply (List.perm_ext_iff_of_nodup hndM hndS).mpr
  intro p
  rw [List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact swapPrfRow_mem hD k hq
  · intro hp
    exact ⟨swapPrfRow k p,swapPrfRow_mem hD k hp,swapPrfRow_involution k p⟩
end A156.Early.KeyHiding
end
end

