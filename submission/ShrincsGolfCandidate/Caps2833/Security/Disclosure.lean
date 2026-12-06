import ShrincsGolfCandidate.Caps2833.Occupancy.CDFCore
import ShrincsGolfCandidate.Caps2833.Logical.Count

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Security.Disclosure
open F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 600000

abbrev Caps := Site → Fin 12 → Fin 5 → Nat

structure Slot where
  site : Site
  row : Fin 12
  owner : Nat
  col : Fin 5
  idx : Nat
  deriving DecidableEq

def chosen (t : Receipt) (r : Fin 12) (j : Fin 5) : Nat :=
  if j.val = depth r then (t.edge r).val else block r j (t.edge r) ^^^ 1

def cut (t : Receipt) (r : Fin 12) (j : Fin 5) : Slot :=
  ⟨t.pos,r,ownerNat t r.val,j,chosen t r j⟩

def path (t : Receipt) (r : Fin 12) (j : Fin 5) : Slot :=
  ⟨t.pos,r,ownerNat t r.val,j,block r j (t.edge r)⟩

/-- Which finished row roots can be obtained from the signed paths. At guarded
rows the unknown guard prevents combining all the public child roots. -/
inductive RootKnown (hist : List Receipt) (p : Site) : Nat → Nat → Prop
 | signed {r : Fin 12} {o : Nat} (h : visited hist p r.val o) :
      RootKnown hist p (11-r.val) o
 | combined {k o} (range : k+1≤11) (ordinary : k+1≠6)
      (children : ∀ x : Fin 16, RootKnown hist p k (childOwner o x.val)) :
      RootKnown hist p (k+1) o

theorem root_known {hist : List Receipt} {p : Site} {k o : Nat} :
    RootKnown hist p k o → knownRev hist p k o := by
  intro know
  induction know with
  | @signed r o hv =>
    have hr := r.isLt
    generalize he : 11-r.val = k
    cases k with
    | zero => have er : r.val=11 := by omega
              simpa [knownRev,er] using hv
    | succ k =>
      unfold knownRev
      split_ifs with h g
      · have er : r.val=5 := by omega
        simpa [er] using hv
      · left; have er : 11-(k+1)=r.val := by omega
        rwa [er]
      · omega
  | @combined k o hk hg ch ih =>
    unfold knownRev
    rw [if_neg hg, if_pos hk]
    exact Or.inr ih

/-- Chain starting points made visible by one signer opening, reconstructed
along its path, or assembled from a complete guardless sibling subtree. -/
inductive Issued (hist : List Receipt) (cap : Caps) : Slot → Nat → Prop
 | signed (d : Receipt) (hd : d ∈ hist) (r : Fin 12) (j : Fin 5) :
      Issued hist cap (cut d r j) (cap d.pos r j-d.digit r j)
 | pathStart (d : Receipt) (hd : d ∈ hist) (r : Fin 12) (j : Fin 5) (hj : j.val<depth r) :
      Issued hist cap (path d r j) 0
 | subtree (p : Site) (r : Fin 12) (o : Nat) (j : Fin 5) (b : Nat)
      (ordinary : r.val≠5 ∧ r.val≠11) (hj : j.val<depth r)
      (children : ∀x:Fin 16, block r j x=b →
        RootKnown hist p (11-(r.val+1)) (childOwner o x.val)) :
      Issued hist cap ⟨p,r,o,j,b⟩ 0

/-- The adversary can advance a known value by evaluating the addressed chain. -/
inductive Available (hist : List Receipt) (cap : Caps) (a : Slot) : Nat → Prop
 | start {i : Nat} (h : Issued hist cap a i) : Available hist cap a i
 | advance {i : Nat} (h : Available hist cap a i) : Available hist cap a (i+1)

theorem origin {h : List Receipt} {c : Caps} {a : Slot} {i : Nat} :
    Available h c a i → ∃ k ≤ i, Issued h c a k := by
  intro known
  induction known with
  | start h => exact ⟨_,le_rfl,h⟩
  | advance _ ih =>
    obtain ⟨k,le,h⟩ := ih
    exact ⟨k,le.trans (Nat.le_succ _),h⟩

theorem slot_coverage {hist : List Receipt} {c : Caps} {a : Slot} {k : Nat}
    (issued : Issued hist c a k) (t : Receipt) (r : Fin 12) (j : Fin 5)
    (aligned : a = cut t r j) (progress : k ≤ c t.pos r j - t.digit r j)
    (valid : t.digit r j≤c t.pos r j) :
    direct hist t r j ∨ ((r.val≠5 ∧ r.val≠11) ∧ bottomUp hist t r j) := by
  cases issued with
  | signed d hd rr jj =>
    obtain ⟨ep,er,eo,ej,ei⟩ := Slot.mk.inj aligned
    subst rr;subst jj
    left;refine ⟨d,hd,ep,eo,?_⟩
    rw [ep] at progress
    have le : t.digit r j≤d.digit r j := by omega
    unfold meets
    by_cases hj : j.val=depth r
    · simp only [chosen,hj,if_true] at ei
      rw [if_pos hj]; exact ⟨Fin.ext ei,le⟩
    · simp only [chosen,hj,if_false] at ei
      rw [if_neg hj]
      exact Or.inr ⟨by simpa [Nat.xor_assoc] using congrArg (fun x : Nat => x ^^^ 1) ei,le⟩
  | pathStart d hd rr jj hdepth =>
    obtain ⟨ep,er,eo,ej,ei⟩ := Slot.mk.inj aligned
    subst rr;subst jj
    left;refine ⟨d,hd,ep,eo,?_⟩
    simp only [meets,chosen,Nat.ne_of_lt hdepth,if_false] at ei ⊢
    exact Or.inl ei
  | subtree p rr o jj b ord hdepth ch =>
    obtain ⟨ep,er,eo,ej,ei⟩ := Slot.mk.inj aligned
    subst rr;subst jj;subst p;subst o;subst b
    right;refine ⟨ord,?_⟩
    intro x hx
    apply root_known
    apply ch
    simpa only [chosen,Nat.ne_of_lt hdepth,if_false] using hx

theorem coverage {hist : List Receipt} {c : Caps} (t : Receipt)
    (bounded : ∀ r j, t.digit r j≤c t.pos r j)
    (visible : ∀ (r : Fin 12) (j : Fin 5),
      j.val<depth r+(if r.val=5 ∨ r.val=11 then 1 else 0) →
      Available hist c (cut t r j) (c t.pos r j-t.digit r j)) :
    bgsCoveredList hist t := by
  intro r j active
  obtain ⟨k,le,src⟩ := origin (visible r j active)
  exact slot_coverage src t r j rfl le (bounded r j)

#print axioms coverage
end ShrincsGolfCandidate.Caps2833.Security.Disclosure
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.LeafWords
open ShrincsGolf Logical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

abbrev R : Nat := 2^64

def limb : Nat → Nat → Nat
 | 0,v=>v%R
 | i+1,v=>limb i (v/R)

theorem limb_pack (xs : List Nat) (i : Nat) :
    limb i (packWords xs)=((xs[i]?).getD 0)%R := by
   induction xs generalizing i with
   | nil=>induction i with
          | zero=>rfl
          | succ i ih=>simpa [limb,packWords] using ih
   | cons x xs ih=>
     cases i with
     | zero=>change (x%R+R*packWords xs)%R=x%R
             rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
     | succ i=>
       simp only [limb,packWords,List.getElem?_cons_succ]
       have div : (x%R + R*packWords xs)/R=packWords xs := by
         rw [Nat.add_mul_div_left _ _ (by decide : 0<R),Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))]
         simp
       rw [div,ih]

theorem pack_bound (xs : List Nat) : packWords xs < 2^(64*xs.length) := by
   induction xs with
   | nil=>decide
   | cons x xs ih=>
     change x%R+R*packWords xs < 2^(64*(xs.length+1))
     rw [show 64*(xs.length+1)=64*xs.length+64 by omega,Nat.pow_add]
     have a := Nat.mod_lt x (by decide : 0<R)
     change x%R+R*packWords xs < 2^(64*xs.length)*R
     calc
       _ < R+R*packWords xs := Nat.add_lt_add_right a _
       _ = R*(packWords xs+1) := by ring
       _ ≤ R*2^(64*xs.length) := Nat.mul_le_mul_left R ih
       _ = _ := Nat.mul_comm _ _

/-- All 48 u64 words are recovered independently of the 6-block SHA padding convention. -/
theorem pack_recover (as bs : List Nat) (al : as.length≤48) (bl : bs.length≤48)
    (eq : BitVec.ofNat 3072 (packWords as)=BitVec.ofNat 3072 (packWords bs)) (i : Nat) :
    ((as[i]?).getD 0)%R=((bs[i]?).getD 0)%R := by
  have bound (ls : List Nat) (len : ls.length ≤48) : packWords ls<2^3072 :=
    (pack_bound ls).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have e:=congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound as al),Nat.mod_eq_of_lt (bound bs bl)] at e
  simpa only [limb_pack] using congrArg (limb i) e

def body (xs : List Nat) := xs.flatMap (fun x=>[x,x/2^64])
def flags (xs : List Nat) := (List.range xs.length).foldl (fun acc i=>acc+(xs[i]!/2^128)*2^i) 0
def words (tag : Nat) (xs : List Nat) :=
  tag::(body xs++List.replicate (46-(body xs).length) 0++[flags xs])

@[simp] theorem body_len (xs : List Nat) : (body xs).length=2*xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [body,List.flatMap_cons] at ih ⊢;omega

theorem words_len (tag : Nat) (xs : List Nat) (len : xs.length≤23) : (words tag xs).length=48 := by
  simp only [words,List.length_cons,List.length_append,body_len,List.length_replicate,List.length_nil]
  omega

theorem congr_words {l lf tree l' lf' tree' : Nat} {xs ys : List Nat} (hx : xs.length≤23)
    (hy : ys.length≤23) (eq : leafQuery l lf tree xs=leafQuery l' lf' tree' ys) (i : Nat) :
   (((words (28+256*l+4096*lf+2^24*tree) xs)[i]?).getD 0)%R=
    (((words (28+256*l'+4096*lf'+2^24*tree') ys)[i]?).getD 0)%R := by
    apply pack_recover _ _ (le_of_eq (words_len _ _ hx)) (le_of_eq (words_len _ _ hy))
    exact eq_of_heq (Sigma.mk.inj eq).2

#print axioms congr_words
end ShrincsGolfCandidate.Caps2833.Security.LeafWords
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.LeafWords
open ShrincsGolf Logical
set_option autoImplicit false
set_option maxHeartbeats 650000

def field (f : Nat→Nat) (n : Nat) := ∑ i ∈ Finset.range n,f i*2^i

theorem flags_sum (xs : List Nat) : flags xs=field (fun i=>xs[i]!/2^128) xs.length := by
   let f:=fun i:Nat=>xs[i]!/2^128
   have r (n a : Nat) : (List.range n).foldl (fun u i=>u+f i*2^i) a=a+field f n := by
     induction n with
     | zero=>simp [field]
     | succ n ih=>rw [List.range_succ,List.foldl_append];simp only [List.foldl_cons,List.foldl_nil,ih,field,Finset.sum_range_succ];ac_rfl
   exact (r xs.length 0).trans (Nat.zero_add _)

theorem small_field (f : Nat→Nat) (n : Nat) (bound : ∀j<n,f j<2) : field f n<2^n := by
   induction n with
   | zero=>simp [field]
   | succ n ih=>
     have last:=Nat.mul_le_mul_right (2^n) (show f n≤1 by have e:=bound n (by omega);omega)
     have rest:=ih (fun j hj=>bound j (by omega))
     change (∑ i ∈ Finset.range (n+1),f i*2^i)<2^(n+1)
     rw [Finset.sum_range_succ,Nat.pow_succ]
     change field f n+f n*2^n<2^n*2
     omega

theorem limb_field (f : Nat→Nat) (n i : Nat) (bound : ∀j<n,f j<2) (inside : i<n) :
    field f n/2^i%2=f i := by
   induction n with
   | zero=>omega
   | succ n ih=>
     have bound' : ∀j<n,f j<2:=fun j hj=>bound j (by omega)
     have hfs : field f (n+1)=field f n+f n*2^n:=Finset.sum_range_succ ..
     rw [hfs]
     by_cases eq:i=n
     · subst i
       rw [Nat.mul_comm (f n),Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (small_field _ _ bound'),Nat.zero_add,
           Nat.mod_eq_of_lt (bound n (by omega))]
     · have hi : i<n:=by omega
       have e : 2^n=2^i*(2*2^(n-i-1)) := by
         conv_lhs=>rw [show n=i+(1+(n-i-1)) by omega,Nat.pow_add,Nat.pow_add]
       rw [e,show f n*(2^i*(2*2^(n-i-1)))=2^i*(2*(f n*2^(n-i-1))) by ring,
         Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left,ih bound' hi]

theorem flags_bit (xs : List Nat) (i : Nat) (inside : i<xs.length) (bounded : ∀x∈xs,x<2^129) :
    flags xs/2^i%2=xs[i]!/2^128 := by
   rw [flags_sum]
   apply limb_field _ _ _ _ inside
   intro j hj
   rw [getElem!_pos xs j hj]
   have b:=bounded xs[j] (List.getElem_mem hj)
   omega

theorem flags_bound (xs : List Nat) (bound : ∀x∈xs,x<2^129) : flags xs<2^xs.length := by
   rw [flags_sum];apply small_field _ _;intro j hj
   rw [getElem!_pos xs j hj]
   have b:=bound xs[j] (List.getElem_mem hj)
   omega

#print axioms flags_bit
end ShrincsGolfCandidate.Caps2833.Security.LeafWords
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.LeafWords
open ShrincsGolf Logical
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem body_low (xs : List Nat) (i : Nat) : (body xs)[2*i]?=xs[i]? := by
   induction xs generalizing i with
   | nil=>simp [body]
   | cons x xs ih=>
     cases i with
     | zero=>rfl
     | succ i=>change (x::(x/2^64)::body xs)[2*(i+1)]?=xs[i]?
               rw [show 2*(i+1)=2*i+1+1 by omega,List.getElem?_cons_succ,List.getElem?_cons_succ,ih]

theorem body_high (xs : List Nat) (i : Nat) : (body xs)[2*i+1]?= (xs[i]?).map (fun x=>x/2^64) := by
   induction xs generalizing i with
   | nil=>simp [body]
   | cons x xs ih=>
     cases i with
     | zero=>rfl
     | succ i=>change (x::(x/2^64)::body xs)[2*(i+1)+1]?= (xs[i]?).map _
               rw [show 2*(i+1)+1=2*i+1+1+1 by omega,List.getElem?_cons_succ,List.getElem?_cons_succ,ih]

theorem in_body (tag : Nat) (xs : List Nat) (i : Nat) (hi : i<2*xs.length) :
    (words tag xs)[i+1]?=(body xs)[i]? := by
   change ((body xs++List.replicate (46-(body xs).length) 0)++[flags xs])[i]?=_
   rw [List.getElem?_append_left (by simp [body_len];omega),List.getElem?_append_left (by simpa using hi)]

theorem in_flags (tag : Nat) (xs : List Nat) (hx : xs.length ≤23) :
    (words tag xs)[47]?=some (flags xs) := by
   let base:=body xs++List.replicate (46-(body xs).length) 0
   have n:base.length=46 := by simp [base];omega
   change (base++[flags xs])[46]?=some _
   rw [List.getElem?_append_right (by omega),n];rfl

/-- Equality of compressed endpoint queries recovers all 129 bits of every
transmitted endpoint in each of the eight actual families, including length 23. -/
theorem equal {l lf tree l' lf' tree' : Nat} {xs ys : List Nat}
    (size : xs.length=ys.length) (hx : xs.length≤23)
    (boundX : ∀x∈xs,x<2^129) (boundY : ∀y∈ys,y<2^129)
    (eq : leafQuery l lf tree xs=leafQuery l' lf' tree' ys) : xs=ys := by
   have hy : ys.length≤23:=size ▸ hx
   have pair := congr_words hx hy eq
   have flag := pair 47
   rw [in_flags _ _ hx,in_flags _ _ hy] at flag
   have smallX : flags xs<2^64 := (flags_bound xs boundX).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
   have smallY : flags ys<2^64 := (flags_bound ys boundY).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
   simp only [Option.getD_some,Nat.mod_eq_of_lt smallX,Nat.mod_eq_of_lt smallY] at flag
   apply List.ext_getElem size
   intro i ix iy
   have lo := pair (2*i+1)
   simp only [in_body _ _ _ (by omega : 2*i<2*xs.length),in_body _ _ _ (by omega : 2*i<2*ys.length),
        body_low,List.getElem?_eq_getElem ix,List.getElem?_eq_getElem iy,Option.getD_some] at lo
   have mid:=pair ((2*i+1)+1)
   simp only [in_body _ _ _ (by omega : 2*i+1<2*xs.length),in_body _ _ _ (by omega : 2*i+1<2*ys.length),
       body_high,List.getElem?_eq_getElem ix,List.getElem?_eq_getElem iy,Option.map_some,Option.getD_some] at mid
   have hi:= (flags_bit xs i ix boundX).symm.trans ((congrArg (fun x=>x/2^i%2) flag).trans (flags_bit ys i iy boundY))
   rw [getElem!_pos xs i ix,getElem!_pos ys i iy] at hi
   change xs[i]%2^64=ys[i]%2^64 at lo
   change xs[i]/2^64%2^64=ys[i]/2^64%2^64 at mid
   omega

#print axioms equal
end ShrincsGolfCandidate.Caps2833.Security.LeafWords
end
