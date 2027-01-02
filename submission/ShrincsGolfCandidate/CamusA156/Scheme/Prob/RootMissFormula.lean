-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.ClipBridge.ScalarGridStrata
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.Root17TwoSector
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningB1
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 20000
section
namespace A156.Episodes.Fast.Injection
def mass (c h : Nat) : List Nat→ Nat
 | []=>1
 | z::zs=>c * mass (c-1) h zs + h * ((1+z)*mass c (h-1) zs)
def labels {X : Type} [DecidableEq X] (hot : X→ Bool) (xs : List X) : List Nat→ Nat
  | []=>1
  | z::zs=>(xs.map (fun i ↦ (if hot i then 1+z else 1)*labels hot (xs.erase i) zs)).sum
theorem split {X : Type} (hot : X→ Bool) (xs : List X) (a b : Nat) :
    (xs.map (fun i ↦ if hot i then b else a)).sum =
      (xs.length-xs.countP hot)*a+xs.countP hot*b:=by
  induction xs with
  | nil=>simp
  | cons i xs ih =>
    have cnt : xs.countP hot ≤ xs.length:=List.countP_le_length
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.countP_cons]
    cases e : hot i <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.add_zero]
    · rw [show xs.length+1-xs.countP hot=(xs.length-xs.countP hot)+1 by omega,Nat.add_mul]
      omega
    · rw [Nat.succ_sub_succ,Nat.add_mul]
      omega
theorem exact_labels {X : Type} [DecidableEq X] (hot : X→ Bool) (xs : List X) (zs : List Nat) :
    labels hot xs zs=mass (xs.length-xs.countP hot) (xs.countP hot) zs:=by
  induction zs generalizing xs with
  | nil=>rfl
  | cons z zs ih =>
    rw [labels,mass,←split hot xs]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i m
    have cnt:=List.Perm.countP_eq hot (List.perm_cons_erase m)
    rw [List.countP_cons] at cnt
    have good : (xs.erase i).countP hot≤(xs.erase i).length:=List.countP_le_length
    rw [ih]
    have size:=List.length_erase_of_mem m
    cases e : hot i <;> simp only [e,Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,
      Nat.one_mul] at cnt ⊢
    · rw [show (xs.erase i).length-(xs.erase i).countP hot=xs.length-xs.countP hot-1 by omega,
          show (xs.erase i).countP hot=xs.countP hot by omega]
    · rw [show (xs.erase i).length-(xs.erase i).countP hot=xs.length-xs.countP hot by omega,
          show (xs.erase i).countP hot=xs.countP hot-1 by omega]
theorem distinguished (c h : Nat) (zs : List Nat) :
   c*mass (c-1) h zs + h*mass c (h-1) zs=(c+h-zs.length)*mass c h zs:=by
 induction zs generalizing c h with
 | nil=>simp [mass]
 | cons z zs ih =>
   calc
     _=c*((c-1)*mass (c-1-1) h zs + h*mass (c-1) (h-1) zs)
         + h*((1+z)*(c*mass (c-1) (h-1) zs + (h-1)*mass c (h-1-1) zs)):=by
           simp only [mass]
           grind
     _=c*((c-1+h-zs.length)*mass (c-1) h zs)
         + h*((1+z)*((c+(h-1)-zs.length)*mass c (h-1) zs)):=by
           rw [ih (c-1) h,ih c (h-1)]
     _=_:=by
       rw [mass,List.length_cons]
       by_cases cc : c=0
       · subst c
         rw [show 0+(h-1)-zs.length=0+h-(zs.length+1) by omega]
         grind
       by_cases hh : h=0
       · subst h
         rw [show c-1+0-zs.length=c+0-(zs.length+1) by omega]
         grind
       rw [show c-1+h-zs.length=c+h-(zs.length+1) by omega,
         show c+(h-1)-zs.length=c+h-(zs.length+1) by omega]
       grind
theorem remove (c h z : Nat) (zs : List Nat) :
  mass c h (z::zs) =
   (c+h-zs.length)*mass c h zs + z*h*mass c (h-1) zs:=by
 rw [mass,←distinguished]
 grind
def fall : Nat→ Nat→ Nat
 | _,0=>1
 | n,k+1=>n * fall (n-1) k
theorem reverse_fall (n k : Nat) : fall n (k+1)=(n-k)*fall n k:=by
 induction k generalizing n with
 | zero=>simp [fall]
 | succ k ih =>
  cases n with
  | zero=>simp [fall]
  | succ n =>
   change (n+1)*fall n (k+1)=(n+1-(k+1))*((n+1)*fall n k)
   rw [ih,Nat.mul_left_comm,Nat.succ_sub_succ]
def estimate (d m : Nat) : List Nat→ Nat
 | []=>1
 | z::zs=>(d+z*m)*estimate d m zs
theorem cap (d m c h : Nat) (zs : List Nat) (small : m≤d) (frac : h*d≤(c+h)*m) :
   mass c h zs * d^zs.length ≤ fall (c+h) zs.length * estimate d m zs:=by
 induction zs generalizing c h with
 | nil=>simp [mass,estimate,fall]
 | cons z zs ih =>
   have u:=ih c h frac
   have v : (h-1)*d≤(c+(h-1))*m:=by
     by_cases w : h=0
     · simp [w]
     have same : c+h=c+(h-1)+1:=by omega
     rw [same,Nat.add_mul,Nat.one_mul] at frac
     rw [Nat.sub_mul,Nat.one_mul]
     omega
   have w:=ih c (h-1) v
   let n:=zs.length
   let B:=estimate d m zs
   have base : (c+h-n)*mass c h zs*d^(n+1) ≤ fall (c+h) (n+1)*(d*B):=by
     rw [Nat.pow_succ,reverse_fall]
     have g:=Nat.mul_le_mul_left ((c+h-n)*d) u
     dsimp only [n,B] at *
     grind
   have step : z*h*mass c (h-1) zs*d^(n+1) ≤ fall (c+h) (n+1)*(z*m*B):=by
     by_cases hh : h=0
     · simp [hh]
     have coup:=Nat.mul_le_mul_left z (Nat.mul_le_mul frac w)
     rw [Nat.pow_succ,fall,show c+h-1=c+(h-1) by omega]
     dsimp only [n,B] at *
     grind
   rw [remove,List.length_cons,estimate,Nat.add_mul _ _ (d^_),Nat.add_mul d (z*m),
       Nat.mul_add (fall _ _)]
   exact Nat.add_le_add base step
theorem ordered {X : Type} [DecidableEq X] (hot : X→ Bool) (xs : List X)
    (zs : List Nat) (m : Nat) (h : xs.countP hot≤m) (v : m≤xs.length) :
    labels hot xs zs * xs.length^zs.length ≤ fall xs.length zs.length * estimate xs.length m zs:=by
  have size : xs.length-xs.countP hot + xs.countP hot=xs.length:=by omega
  have w : xs.countP hot*xs.length≤(xs.length-xs.countP hot+xs.countP hot)*m:=by
    rw [size,Nat.mul_comm _ m]
    exact Nat.mul_le_mul_right _ h
  rw [exact_labels]
  have z:=cap _ _ _ _ zs v w
  rw [size] at z
  exact z
end A156.Episodes.Fast.Injection
end
section
namespace A156.Episodes.Fast.Injection
theorem release_chord_aux (d M z : Nat) (hM : M ≤ d) (hz : 1 ≤ z) :
  (d + 3 * M) ^ z ≤ ((d - M) + 2 * M * 2 ^ z) * (d + M) ^ (z - 1):=by
 induction z with
 | zero=>omega
 | succ k ih =>
  cases k with
  | zero =>
   simp only [Nat.zero_add,Nat.pow_one,Nat.sub_self,Nat.pow_zero,Nat.mul_one]
   omega
  | succ k' =>
   have hk1 : 1 ≤ k' + 1 := by omega
   have hih:=ih hk1
   have hstep : (d + 3 * M) ^ (k' + 2) = (d + 3 * M) ^ (k' + 1) * (d + 3 * M) :=
    Nat.pow_succ _ _
   rw [hstep]
   have h1 : (d + 3 * M) ^ (k' + 1) * (d + 3 * M) ≤
     ((d - M) + 2 * M * 2 ^ (k' + 1)) * (d + M) ^ k' * (d + 3 * M) := by
    simpa [Nat.add_sub_cancel] using Nat.mul_le_mul_right (d + 3 * M) hih
   have hpow2 : 2 ^ (k' + 2) = 2 * 2 ^ (k' + 1) := by
    rw [Nat.pow_succ,Nat.mul_comm]
   have h2pow_ge2 : 2 ≤ 2 ^ (k' + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (k' + 1) := Nat.pow_le_pow_right (by decide) hk1
    simpa using this
   have hcoef : ((d - M) + 2 * M * 2 ^ (k' + 1)) * (d + 3 * M) ≤
     ((d - M) + 2 * M * 2 ^ (k' + 2)) * (d + M) := by
    rw [hpow2]
    have hdiff : d=(d - M) + M:=by omega
    have hp_eq : 2 ^ (k' + 1) = (2 ^ (k' + 1) - 1) + 1 := by omega
    have hpoly : ∀ a b q : Nat,
      (a + 2 * b * (q + 1)) * (a + b + 3 * b) + 2 * b * q * a =
      (a + 2 * b * (2 * (q + 1))) * (a + b + b):=by
     intro a b q
     have hl : (a + 2 * b * (q + 1)) * (a + b + 3 * b) + 2 * b * q * a =
       a * a + 6 * (b * a) + 4 * (b * q * a) + 8 * (b * b * q) + 8 * (b * b):=by
      simp only [Nat.mul_add,Nat.add_mul]
      grind
     have hr : (a + 2 * b * (2 * (q + 1))) * (a + b + b) =
       a * a + 6 * (b * a) + 4 * (b * q * a) + 8 * (b * b * q) + 8 * (b * b):=by
      simp only [Nat.mul_add,Nat.add_mul]
      grind
     rw [hl,hr]
    have hmain := hpoly (d - M) M (2 ^ (k' + 1) - 1)
    rw [← hp_eq] at hmain
    have hd_rw : (d - M) + M=d:=hdiff.symm
    have h1' : (d - M + 2 * M * 2 ^ (k' + 1)) * (d + 3 * M) +
      2 * M * (2 ^ (k' + 1) - 1) * (d - M) =
      (d - M + 2 * M * (2 * 2 ^ (k' + 1))) * (d + M) := by
     simpa [hd_rw] using hmain
    omega
   have h2 : ((d - M) + 2 * M * 2 ^ (k' + 1)) * (d + M) ^ k' * (d + 3 * M) ≤
     ((d - M) + 2 * M * 2 ^ (k' + 2)) * (d + M) ^ (k' + 1) := by
    have hmul:=Nat.mul_le_mul_right ((d + M) ^ k') hcoef
    have hl : ((d - M) + 2 * M * 2 ^ (k' + 1)) * (d + M) ^ k' * (d + 3 * M) =
      ((d - M) + 2 * M * 2 ^ (k' + 1)) * (d + 3 * M) * (d + M) ^ k' := by ac_rfl
    have hr : ((d - M) + 2 * M * 2 ^ (k' + 2)) * (d + M) ^ (k' + 1) =
      ((d - M) + 2 * M * 2 ^ (k' + 2)) * (d + M) * (d + M) ^ k' := by
     rw [Nat.pow_succ (d + M) k']; ac_rfl
    rw [hl,hr]
    exact hmul
   simpa [Nat.add_sub_cancel] using Nat.le_trans h1 h2
theorem release_chord_bound (d M r z : Nat) (hM : M ≤ d) (hr : 1 ≤ r) (hz : z ≤ r) :
  (d + M) ^ (r - z) * (d + 3 * M) ^ z ≤
   (d - M) * (d + M) ^ (r - 1) + 2 * M * (d + M) ^ (r - 1) * 2 ^ z:=by
 cases z with
 | zero =>
  simp only [Nat.sub_zero,Nat.pow_zero,Nat.mul_one]
  have hpow : (d + M) ^ r=(d + M) * (d + M) ^ (r - 1):=by
   have hr' : r = (r - 1) + 1 := by omega
   calc
    (d + M) ^ r=(d + M) ^ ((r - 1) + 1):=by rw [← hr']
    _=(d + M) ^ (r - 1) * (d + M):=Nat.pow_succ _ _
    _=(d + M) * (d + M) ^ (r - 1):=Nat.mul_comm _ _
  rw [hpow]
  have hdm : d + M=(d - M) + 2 * M:=by omega
  rw [hdm,Nat.add_mul]
  exact Nat.le_refl _
 | succ k =>
  have haux:=release_chord_aux d M (k + 1) hM (by omega)
  have hmul:=Nat.mul_le_mul_left ((d + M) ^ (r - (k + 1))) haux
  have hexp : (r - (k + 1)) + k=r - 1:=by omega
  have hrhs : (d + M) ^ (r - (k + 1)) *
    (((d - M) + 2 * M * 2 ^ (k + 1)) * (d + M) ^ (k + 1 - 1)) =
    (d - M) * (d + M) ^ (r - 1) + 2 * M * (d + M) ^ (r - 1) * 2 ^ (k + 1):=by
   simp only [Nat.add_sub_cancel]
   calc
    (d + M) ^ (r - (k + 1)) * (((d - M) + 2 * M * 2 ^ (k + 1)) * (d + M) ^ k)
      = ((d - M) + 2 * M * 2 ^ (k + 1)) * ((d + M) ^ (r - (k + 1)) * (d + M) ^ k):=by
       ac_rfl
    _=((d - M) + 2 * M * 2 ^ (k + 1)) * (d + M) ^ (r - 1):=by
       rw [← Nat.pow_add,hexp]
    _=(d - M) * (d + M) ^ (r - 1) + 2 * M * 2 ^ (k + 1) * (d + M) ^ (r - 1):=by
       rw [Nat.add_mul]
    _=(d - M) * (d + M) ^ (r - 1) + 2 * M * (d + M) ^ (r - 1) * 2 ^ (k + 1):=by
       congr 1; ac_rfl
  rw [← hrhs]
  exact hmul
end A156.Episodes.Fast.Injection
end
section
namespace A156.Episodes.Fast
namespace Injection
theorem more_cold {c t : Nat} (le : c≤t) (h : Nat) (zs : List Nat) :
    mass c h zs ≤ mass t h zs:=by
  induction zs generalizing h with
  | nil=>exact Nat.le_refl _
  | cons x xs ih =>
    rw [remove,remove]
    exact Nat.add_le_add (Nat.mul_le_mul (by omega) (ih h)) (Nat.mul_le_mul_left _ (ih (h-1)))
theorem loose {X : Type} [DecidableEq X] (hot : X→ Bool) (xs : List X)
    (zs : List Nat) (d m : Nat) (len : xs.length≤d)
    (h : xs.countP hot≤m) (v : m≤d) :
    labels hot xs zs * d^zs.length ≤ fall d zs.length * estimate d m zs:=by
  rw [exact_labels]
  have size : d-xs.countP hot+xs.countP hot=d:=by omega
  have w : xs.countP hot*d≤(d-xs.countP hot+xs.countP hot)*m:=by
    rw [size,Nat.mul_comm _ m]
    exact Nat.mul_le_mul_right _ h
  have z:=cap _ _ _ _ zs v w
  rw [size] at z
  exact Nat.le_trans (Nat.mul_le_mul_right _
    (more_cold (show xs.length-xs.countP hot≤d-xs.countP hot by omega) _ _)) z
def excess : Exit→ Nat
 | .ordinary=>1
 | .signed | .outer=>3
def ordinary (L : List Exit):=L.countP fun x ↦ x==.ordinary
def signs (L : List Exit):=L.countP fun x ↦ x==.signed
def pins (L : List Exit):=L.countP fun x ↦ x==.outer
theorem tallies (L : List Exit) : L.length=ordinary L + signs L + pins L:=by
 unfold signs pins ordinary
 induction L with
 | nil=>rfl
 | cons x xs ih =>
  cases x <;> simp <;> omega
theorem explicit (d m : Nat) (L : List Exit) :
  estimate d m (L.map excess)=
   (d+m)^ordinary L*(d+3*m)^signs L*(d+3*m)^pins L:=by
 unfold signs pins ordinary
 induction L with
 | nil=>rfl
 | cons x xs ih =>
  rw [List.map_cons,estimate,ih]
  cases x <;> simp [excess,Nat.pow_succ] <;> ac_rfl
def mix (d m r h z : Nat) :=
 (d+3*m)^h *
 (if r=h then 1 else (d+m)^(r-h-1)*((d-m) + 2*m*2^z))
theorem aligned (d m : Nat) (L : List Exit) (le : m≤d) :
   estimate d m (L.map excess) ≤ mix d m L.length (pins L) (signs L):=by
 have t:=tallies L
 rw [explicit,mix,Nat.mul_comm _ ((d+3*m)^pins L)]
 apply Nat.mul_le_mul_left
 split
 · rw [show ordinary L=0 by omega,show signs L=0 by omega]
   simp
 · have w := release_chord_bound d m (L.length-pins L) (signs L) le (by omega) (by omega)
   rw [show L.length-pins L-signs L=ordinary L by omega] at w
   rw [Nat.mul_add]
   exact Nat.le_trans w (Nat.le_of_eq (by ac_rfl))
theorem ordered_release {X : Type} [DecidableEq X] (hot : X→ Bool) (xs : List X)
    (L : List Exit) (d m : Nat) (len : xs.length≤d)
    (h : xs.countP hot≤m) (v : m≤d) :
    labels hot xs (L.map excess) * d^L.length ≤
      fall d L.length * mix d m L.length (pins L) (signs L):=by
  have w:=loose hot xs (L.map excess) d m len h v
  rw [List.length_map] at w
  exact Nat.le_trans w (Nat.mul_le_mul_left _ (aligned _ _ L v))
theorem positive_denominator {a d r : Nat} (le : r≤d) (ha : d≤a) :
    0 < d^r * fall a r:=by
  have v : 0<fall a r:=by
    induction r generalizing a d with
    | zero=>exact Nat.zero_lt_succ _
    | succ r ih =>
      rw [reverse_fall]
      exact Nat.mul_pos (by omega) (ih (by omega) ha)
  apply Nat.mul_pos _ v
  cases r with
  | zero=>exact Nat.zero_lt_succ _
  | succ r=>exact Nat.pow_pos (by omega)
end Injection
end A156.Episodes.Fast
end
section
noncomputable section
namespace A156.Episodes.Fast
open A156.Partition A156.Prices A156.Three A156.Cone A156.Calendar
open scoped Classical
variable {q : Nat} {H : Tape q} {t : Mark} {S : Pool q} {i : Fin q} {e j k : Nat}
def names (P : Fin q→ Prop):=(List.finRange q).filter (fun i ↦ decide (P i))
theorem names_mem (P : Fin q→ Prop) : i∈names P ↔ P i:=by simp [names]
theorem names_unique (P : Fin q→ Prop) : (names P).Nodup :=
 (List.nodup_finRange q).sublist List.filter_sublist
theorem shorter {X : Type} [DecidableEq X] {a b : List X} (ha : a.Nodup) (sub : a⊆b) :
    a.length≤b.length:=by
  induction a generalizing b with
  | nil=>simp
  | cons x xs ih =>
    obtain ⟨absent,ok⟩:=List.nodup_cons.mp ha
    have mem : x∈b:=sub List.mem_cons_self
    have small : xs⊆b.erase x:=by
      intro u m
      have l:=sub (List.mem_cons_of_mem x m)
      have ne : u ≠ x:=fun eq ↦ absent (eq ▸ m)
      exact (List.mem_erase_of_ne ne).mpr l
    have z:=ih ok small
    rw [List.length_erase_of_mem mem] at z
    have p:=List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega
theorem same_length {X : Type} [DecidableEq X] {a b : List X} (ha : a.Nodup) (hb : b.Nodup)
    (same : ∀ i,i∈a ↔ i∈b) : a.length=b.length :=
  Nat.le_antisymm (shorter ha (fun {_} w ↦ (same _).mp w))
    (shorter hb (fun {_} w ↦ (same _).mpr w))
variable (H t S) in
def date (f : Nat):=names (fun i ↦ f<38∧newRole H t S i f)
variable (H t S) in
def slots (j k : Nat):=(List.range k).flatMap (fun h ↦ date H t S (j+h))
theorem date_mem : i∈date H t S e ↔ e<38∧newRole H t S i e:=names_mem _
theorem slots_mem : i∈slots H t S j k ↔
   ∃ f,j≤f∧f<j+k∧f<38∧newRole H t S i f:=by
 rw [slots,List.mem_flatMap]
 constructor
 · rintro ⟨u,m,r⟩
   refine ⟨j+u,by omega,?_,date_mem.mp r⟩
   have:=List.mem_range.mp m
   omega
 · rintro ⟨f,r,s,v,w⟩
   exact ⟨f-j,List.mem_range.mpr (by omega),date_mem.mpr
     (by rw [Nat.add_sub_of_le r]; exact ⟨v,w⟩)⟩
theorem bookend (H : Tape q) (t : Mark) (S : Pool q) (j n k : Nat) :
  slots H t S j (n+k)=slots H t S j n ++ slots H t S (j+n) k:=by
 simp [slots,List.range_add,List.flatMap_append,List.flatMap_map,Nat.add_assoc]
theorem slots_unique (b : Basis H t S) (c : Assigned H t 19) (j : Nat) (cap : k≤9) :
  (slots H t S j k).Nodup:=by
 unfold slots List.Nodup
 apply List.pairwise_flatMap.mpr
 refine ⟨fun _ _ ↦ names_unique _,?_⟩
 apply List.Pairwise.imp_of_mem _ (List.nodup_range (n:=k))
 intro x y mx my ne a u d v eq
 subst d
 have hi:=List.mem_range.mp mx
 have lo:=List.mem_range.mp my
 have w:=distinct_dates b c (date_mem.mp u).2 (date_mem.mp v).2 (by omega) (by omega)
 omega
variable (H t) in
def exits (j : Nat):=names (fun i ↦ j+3<38∧live (H i) t (j+3))
variable (H t S) in
def forbidden (j : Nat):=exits H t j ++ slots H t S (j+3) 6
variable (H t S) in
def available (j : Nat):=names (fun i ↦ i∉forbidden H t S j)
variable (H t S) in
def costly (j : Nat) (i : Fin q):=decide (i∈slots H t S (j+9) 6)
theorem forbid_unique (b : Basis H t S) (c : Assigned H t 19) (j : Nat) :
  (forbidden H t S j).Nodup:=by
 apply List.nodup_append.mpr
 refine ⟨names_unique _,slots_unique b c j.succ.succ.succ (by decide),?_⟩
 intro x l y r eq
 subst y
 obtain ⟨_,w⟩:=(names_mem _).mp l
 obtain ⟨f,lo,hi,_,g⟩:=slots_mem.mp r
 exact live_excluded b c w g lo (by omega)
theorem size (b : Basis H t S) (c : Assigned H t 19) (j : Nat) :
  (exits H t j).length + (slots H t S (j+3) 6).length +
   (available H t S j).length=q:=by
 have nodup : (forbidden H t S j ++ available H t S j).Nodup:=by
  apply List.nodup_append.mpr
  refine ⟨forbid_unique b c j,names_unique _,?_⟩
  intro i a w v u
  subst w
  exact (names_mem _).mp v a
 have same:=same_length nodup (List.nodup_finRange q) (by
  intro i
  simp [available,names_mem]
  exact Classical.em _)
 simpa only [List.length_append,forbidden,List.length_finRange] using same
theorem costly_size (H : Tape q) (t : Mark) (S : Pool q) (j : Nat) :
   (available H t S j).countP (costly H t S j) ≤ (slots H t S (j+9) 6).length:=by
 rw [List.countP_eq_length_filter]
 apply shorter
 · exact (names_unique _).sublist List.filter_sublist
 intro i v
 exact of_decide_eq_true (List.mem_filter.mp v).2
end A156.Episodes.Fast
end
end
section
noncomputable section
namespace A156.RootProj
open A156.Partition A156.Three A156.Tail A156.C4 A156.Sampling A156.Accepted
open A156.Geometry A156.Episodes A156.Episodes.DirectRoot A156.Episodes.FoldWord
def bucketDiv (b : Fin 63) : Fin 6 :=
 let k:=b.val + 1
 if 32 ≤ k then ⟨0,by decide⟩
 else if 16 ≤ k then ⟨1,by decide⟩
 else if 8 ≤ k then ⟨2,by decide⟩
 else if 4 ≤ k then ⟨3,by decide⟩
 else if 2 ≤ k then ⟨4,by decide⟩
 else ⟨5,by decide⟩
def bucketFlip (b : Fin 63) : Bool :=
 (b.val + 1) % 2 == 1
def bucketGuard (g : Fin 2) (b : Fin 63) : Fin 2 :=
 if bucketFlip b then oppositeColor g else g
def bucketLabel (b : Fin 63) : Label :=
 ⟨4 + (bucketDiv b).val,by have:=(bucketDiv b).isLt; omega⟩
def wSame (d : Nat) : Nat :=
 if d < 5 then 2 ^ (4 - d) else 0
def wOpp (d : Nat) : Nat :=
 if d < 5 then 2 ^ (4 - d) else 1
theorem bucket_same_count (d : Fin 6) :
  ((List.finRange 63).filter fun b=>bucketDiv b == d && !bucketFlip b).length=wSame d.val:=by
 revert d
 decide +kernel
theorem bucket_opp_count (d : Fin 6) :
  ((List.finRange 63).filter fun b=>bucketDiv b == d && bucketFlip b).length=wOpp d.val:=by
 revert d
 decide +kernel
def xorLeaf (tLeaf : Fin 64) (b : Fin 63) : Fin 64 :=
 ⟨tLeaf.val ^^^ (b.val + 1),by
  have ht:=tLeaf.isLt
  have hb:=b.isLt
  have h1 : tLeaf.val < 2 ^ 6:=ht
  have h2 : b.val + 1 < 2 ^ 6:=by omega
  exact Nat.xor_lt_two_pow h1 h2⟩
theorem xorLeaf_geom (tLeaf : Fin 64) (b : Fin 63) :
  xorLeaf tLeaf b ≠ tLeaf ∧
  window tLeaf (bucketDiv b).val (xorLeaf tLeaf b) ∧
  (xorLeaf tLeaf b).val % 2=(bucketGuard ⟨tLeaf.val % 2,Nat.mod_lt _ (by decide)⟩ b).val:=by
 unfold window branch
 revert tLeaf b
 decide +kernel
theorem xorLeaf_inj (tLeaf : Fin 64) (b₁ b₂ : Fin 63) (h : xorLeaf tLeaf b₁ = xorLeaf tLeaf b₂) :
  b₁ = b₂ := by
 have hv : tLeaf.val ^^^ (b₁.val + 1)=tLeaf.val ^^^ (b₂.val + 1):=congrArg Fin.val h
 have hcancel : tLeaf.val ^^^ (tLeaf.val ^^^ (b₁.val + 1))=tLeaf.val ^^^ (tLeaf.val ^^^ (b₂.val + 1)) :=
  congrArg (fun u=>tLeaf.val ^^^ u) hv
 rw [← Nat.xor_assoc,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,Nat.zero_xor] at hcancel
 exact Fin.ext (by omega)
def hasBit (mask i : Nat) : Bool :=
 (mask >>> i) % 2 == 1
def maskBelow (mask d : Nat) : Nat :=
 mask % (2 ^ d)
def pop6 (mask : Nat) : Nat :=
 (if hasBit mask 0 then 1 else 0) + (if hasBit mask 1 then 1 else 0) +
 (if hasBit mask 2 then 1 else 0) + (if hasBit mask 3 then 1 else 0) +
 (if hasBit mask 4 then 1 else 0) + (if hasBit mask 5 then 1 else 0)
def ieSign (mask : Nat) : Int :=
 if pop6 mask % 2 == 0 then 1 else -1
theorem hasBit_maskBelow_fin {mask : Nat} (hm : mask < 64) (d i : Fin 6) :
    hasBit (maskBelow mask d.val) i.val=(decide (i.val < d.val) && hasBit mask i.val):=by
  have h : ∀ m : Fin 64,∀ d i : Fin 6,
      hasBit (maskBelow m.val d.val) i.val=(decide (i.val < d.val) && hasBit m.val i.val):=by
    decide +kernel
  exact h ⟨mask,hm⟩ d i
theorem hasBit_add_pow_hi (mask d i : Nat) (hm : mask < 64) (hmod : mask % 2 ^ (d + 1)=0)
  (hi : i < 6) (hd : d < 6) :
  hasBit (mask + 2 ^ d) i=(decide (i=d) || hasBit mask i):=by
 have h : ∀ d : Fin 6,∀ m : Fin 64,m.val % 2 ^ (d.val + 1)=0→ ∀ i : Fin 6,
   hasBit (m.val + 2 ^ d.val) i.val=(decide (i.val=d.val) || hasBit m.val i.val):=by
  decide +kernel
 exact h ⟨d,hd⟩ ⟨mask,hm⟩ hmod ⟨i,hi⟩
theorem mask_add_pow_lt64 (mask d : Nat) (hm : mask < 64) (hmod : mask % 2 ^ (d + 1)=0) (hd : d < 6) :
  mask + 2 ^ d < 64:=by
 have h : ∀ d : Fin 6,∀ m : Fin 64,m.val % 2 ^ (d.val + 1)=0→ m.val + 2 ^ d.val < 64:=by
  decide +kernel
 exact h ⟨d,hd⟩ ⟨mask,hm⟩ hmod
theorem ieSign_add_pow (k mask j : Nat) (hk : k < 6) (hm : mask < 64)
  (hmod : mask % 2 ^ (k + 1)=0) (hj : j < 2 ^ k) :
  ieSign (mask + 2 ^ k + j) = -ieSign (mask + j):=by
 have h : ∀ k : Fin 6,∀ m : Fin 64,m.val % 2 ^ (k.val + 1)=0→ ∀ j : Fin 64,j.val < 2 ^ k.val→
   ieSign (m.val + 2 ^ k.val + j.val) = -ieSign (m.val + j.val):=by
  decide +kernel
 have hj64 : j < 64:=by
  have : 2 ^ k ≤ 64:=Nat.pow_le_pow_right (by decide) (by omega : k ≤ 6)
  omega
 exact h ⟨k,hk⟩ ⟨mask,hm⟩ hmod ⟨j,hj64⟩ hj
open scoped Classical
def mkProfile (n t : Nat) (bs : Fin t→ Fin 63) : DirectRoot.Profile (n + t) :=
 fun i =>
  if h : i.val < n then ⟨10,by decide⟩
  else bucketLabel (bs ⟨i.val - n,by omega⟩)
def mkPalette (n t : Nat) (g : Fin 2) (bs : Fin t→ Fin 63) : DirectRoot.Palette (n + t) :=
 fun i =>
  if h0 : i.val=0 then g
  else if h1 : i.val - 1 < n then g
  else bucketGuard g (bs ⟨i.val - 1 - n,by omega⟩)
def uniform2 : Mean (Fin 2):=uniform 2 (by decide)
def uniform63 : Mean (Fin 63):=uniform 63 (by decide)
def balancedDirectProb (β : Books) (n t : Nat) : Rat :=
 uniform2.run fun g =>
  (uniform63.iid t).run fun bs =>
   DirectRoot.charge β (mkProfile n t bs) (mkPalette n t g bs)
theorem balancedDirectProb_le_one (β : Books) (n t : Nat) :
  balancedDirectProb β n t ≤ 1:=by
 unfold balancedDirectProb
 apply Mean.upper
 intro g
 apply Mean.upper
 intro bs
 apply Mean.upper
 intro r
 unfold ind
 split <;> decide
theorem mean_run_sub {A : Type} (a : Mean A) (f g : A→ Rat) :
    a.run (fun x=>f x - g x)=a.run f - a.run g:=by
  have h1 : a.run (fun x=>(f x - g x) + g x)=a.run f :=
    a.cong (fun x=>by grind)
  rw [a.add] at h1
  grind
theorem mean_run_scale_left {A : Type} (a : Mean A) (c : Rat) (f : A→ Rat) :
    a.run (fun x=>c * f x)=c * a.run f:=by
  have h:=a.right f c
  have hc : a.run (fun x=>c * f x)=a.run (fun x=>f x * c) :=
    a.cong (fun x=>Rat.mul_comm c (f x))
  rw [hc,h,Rat.mul_comm]
theorem rat_inv_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0:=by
    intro h
    have h1:=congrArg (fun x=>a⁻¹ * x) h
    have ha' := Rat.inv_mul_cancel a ha
    grind
  have h1 : (a * b) * (a * b)⁻¹ = 1:=Rat.mul_inv_cancel (a * b) hab
  have h2 : (a * b) * (a⁻¹ * b⁻¹)=1:=by
    have ha' := Rat.mul_inv_cancel a ha
    have hb' := Rat.mul_inv_cancel b hb
    grind
  have h3:=congrArg (fun x=>(a * b)⁻¹ * x) (h1.trans h2.symm)
  have h4:=Rat.inv_mul_cancel (a * b) hab
  grind
theorem rat_nat_ne_zero {n : Nat} (hn : 0 < n) : (n : Rat) ≠ 0:=by
  intro h
  have hpos : (0 : Rat) < (n : Rat):=by
    have : ((0 : Nat) : Rat) < (n : Rat):=Rat.natCast_lt_natCast.mpr hn
    simpa using this
  rw [h] at hpos
  exact (by decide : ¬ ((0 : Rat) < 0)) hpos
theorem ratSum_scale_left {A : Type} (xs : List A) (c : Rat) (f : A→ Rat) :
    ratSum (xs.map fun x=>c * f x)=c * ratSum (xs.map f):=by
  induction xs with
  | nil=>simp [ratSum]
  | cons x xs ih =>
    simp only [List.map_cons,ratSum,ih,Rat.mul_add]
theorem ratSum_swap {A B : Type} (xs : List A) (ys : List B) (f : A→ B→ Rat) :
    ratSum (xs.map fun x=>ratSum (ys.map fun y=>f x y)) =
      ratSum (ys.map fun y=>ratSum (xs.map fun x=>f x y)):=by
  induction xs with
  | nil =>
    simp only [List.map_nil,ratSum]
    induction ys with
    | nil=>rfl
    | cons y ys ihy =>
      simp only [List.map_cons,ratSum,← ihy,Rat.zero_add]
  | cons x xs ih =>
    simp only [List.map_cons,ratSum,ih]
    rw [← sum_add]
theorem mean_run_ratSum {A B : Type} (a : Mean A) (xs : List B) (f : B→ A→ Rat) :
    a.run (fun x=>ratSum (xs.map fun b=>f b x)) =
      ratSum (xs.map fun b=>a.run (f b)):=by
  induction xs with
  | nil =>
    simp only [List.map_nil,ratSum]
    exact a.const 0
  | cons b bs ih =>
    simp only [List.map_cons,ratSum]
    rw [a.add,ih]
theorem uniform_swap {m n : Nat} (hm : 0 < m) (hn : 0 < n) (f : Fin m→ Fin n→ Rat) :
    (uniform m hm).run (fun x=>(uniform n hn).run (fun y=>f x y)) =
      (uniform n hn).run (fun y=>(uniform m hm).run (fun x=>f x y)):=by
  change (m : Rat)⁻¹ * ratSum ((List.finRange m).map fun x =>
      (n : Rat)⁻¹ * ratSum ((List.finRange n).map fun y=>f x y)) =
    (n : Rat)⁻¹ * ratSum ((List.finRange n).map fun y =>
      (m : Rat)⁻¹ * ratSum ((List.finRange m).map fun x=>f x y))
  rw [ratSum_scale_left,ratSum_scale_left,ratSum_swap]
  grind
theorem iid_swap_left {A B : Type} (a : Mean A) (b : Mean B)
    (hswap : ∀ f : A→ B→ Rat,a.run (fun x=>b.run (fun y=>f x y))=b.run (fun y=>a.run (fun x=>f x y)))
    (k : Nat) (f : A→ (Fin k→ B)→ Rat) :
    a.run (fun x=>(b.iid k).run (fun ys=>f x ys)) =
      (b.iid k).run (fun ys=>a.run (fun x=>f x ys)):=by
  induction k with
  | zero=>rfl
  | succ k ih =>
    simp only [Mean.iid,Mean.bind,Mean.point]
    rw [hswap]
    apply b.cong
    intro y
    exact ih (fun x ys=>f x (Fin.cases y ys))
theorem iid_fubini {A B : Type} (a : Mean A) (b : Mean B)
    (hswap : ∀ f : A→ B→ Rat,a.run (fun x=>b.run (fun y=>f x y))=b.run (fun y=>a.run (fun x=>f x y)))
    (m n : Nat) (f : (Fin m→ A)→ (Fin n→ B)→ Rat) :
    (a.iid m).run (fun xs=>(b.iid n).run (fun ys=>f xs ys)) =
      (b.iid n).run (fun ys=>(a.iid m).run (fun xs=>f xs ys)):=by
  induction m with
  | zero=>rfl
  | succ m ih =>
    simp only [Mean.iid,Mean.bind,Mean.point]
    have step1 : a.run (fun x=>(a.iid m).run (fun xs=>(b.iid n).run (fun ys=>f (Fin.cases x xs) ys))) =
        a.run (fun x=>(b.iid n).run (fun ys=>(a.iid m).run (fun xs=>f (Fin.cases x xs) ys))) :=
      a.cong (fun x=>ih (fun xs ys=>f (Fin.cases x xs) ys))
    rw [step1]
    exact iid_swap_left a b hswap n (fun x ys=>(a.iid m).run (fun xs=>f (Fin.cases x xs) ys))
theorem iid_cast {A : Type} (a : Mean A) {m k : Nat} (h : m=k) (f : (Fin m→ A)→ Rat) :
    (a.iid m).run f=(a.iid k).run (fun xs=>f (fun i=>xs ⟨i.val,by omega⟩)):=by
  subst h
  rfl
def vecAppend {A : Type} {n t : Nat} (xs : Fin n→ A) (ys : Fin t→ A) : Fin (n + t)→ A :=
  fun i=>if h : i.val < n then xs ⟨i.val,h⟩ else ys ⟨i.val - n,by omega⟩
theorem vecAppend_succ_left {A : Type} {n t : Nat} (x : A) (xs : Fin n→ A) (ys : Fin t→ A) :
    (fun i : Fin (n + 1 + t) =>
      Fin.cases (motive:=fun _=>A) x
        (fun j : Fin (n + t)=>vecAppend xs ys j)
        ⟨i.val,by omega⟩) =
      vecAppend (Fin.cases x xs) ys:=by
  funext i
  cases i with
  | mk v hv =>
    cases v with
    | zero=>simp [vecAppend]
    | succ v' =>
      simp only [vecAppend]
      by_cases h : v' < n
      · have h' : v' + 1 < n + 1 := by omega
        simp [h,h']
      · have h' : ¬ (v' + 1 < n + 1) := by omega
        simp [h,h']
theorem iid_add_split {A : Type} (a : Mean A) (n t : Nat) (f : (Fin (n + t)→ A)→ Rat) :
    (a.iid (n + t)).run f =
      (a.iid n).run (fun xs=>(a.iid t).run (fun ys=>f (vecAppend xs ys))):=by
  induction n with
  | zero =>
    rw [iid_cast a (Nat.zero_add t)]
    simp only [Mean.iid,Mean.point]
    apply (a.iid t).cong
    intro ys
    have h : (fun i : Fin (0 + t) => ys ⟨i.val, by omega⟩) =
        vecAppend (fun i : Fin 0=>Fin.elim0 i) ys:=by
      funext i; simp [vecAppend]
    rw [h]
  | succ n ih =>
    rw [iid_cast a (show n + 1 + t=(n + t) + 1 by omega)]
    simp only [Mean.iid,Mean.bind,Mean.point]
    apply a.cong
    intro x
    rw [ih]
    apply (a.iid n).cong
    intro xs
    apply (a.iid t).cong
    intro ys
    rw [vecAppend_succ_left]
theorem iid_zip {A B : Type} (a : Mean A) (b : Mean B)
    (hswap : ∀ f : A→ B→ Rat,a.run (fun x=>b.run (fun y=>f x y))=b.run (fun y=>a.run (fun x=>f x y)))
    (t : Nat) (f : (Fin t→ A × B)→ Rat) :
    (a.iid t).run (fun xs=>(b.iid t).run (fun ys=>f (fun j=>(xs j,ys j)))) =
      ((Tail.joint a b).iid t).run f:=by
  induction t with
  | zero =>
    simp only [Mean.iid,Mean.point]
    have h : (fun j : Fin 0=>((Fin.elim0 j : A),(Fin.elim0 j : B)))=Fin.elim0:=by
      funext j; exact Fin.elim0 j
    rw [h]
  | succ t ih =>
    have hrhs : ((Tail.joint a b).iid (t + 1)).run f =
        a.run (fun x=>b.run (fun y=>((Tail.joint a b).iid t).run (fun ps=>f (Fin.cases (x,y) ps)))):=rfl
    rw [hrhs]
    simp only [Mean.iid,Mean.bind,Mean.point]
    apply a.cong
    intro x
    have hsw : (a.iid t).run (fun xs=>b.run (fun y=>(b.iid t).run (fun ys =>
        f (fun j=>(Fin.cases x xs j,Fin.cases y ys j))))) =
        b.run (fun y=>(a.iid t).run (fun xs=>(b.iid t).run (fun ys =>
        f (fun j=>(Fin.cases x xs j,Fin.cases y ys j))))) :=
      (iid_swap_left b a (fun g=>(hswap (fun u v=>g v u)).symm) t
        (fun y xs=>(b.iid t).run (fun ys=>f (fun j=>(Fin.cases x xs j,Fin.cases y ys j))))).symm
    rw [hsw]
    apply b.cong
    intro y
    rw [← ih (fun ps=>f (Fin.cases (x,y) ps))]
    apply (a.iid t).cong
    intro xs
    apply (b.iid t).cong
    intro ys
    have hfun : (fun j : Fin (t + 1)=>(Fin.cases x xs j,Fin.cases y ys j)) =
        Fin.cases (x,y) (fun j=>(xs j,ys j)):=by
      funext j
      cases j using Fin.cases with
      | zero=>rfl
      | succ j' => rfl
    rw [hfun]
theorem times_const (k : Nat) (c : Rat) :
  times k (fun _=>c)=c ^ k:=by
 induction k with
 | zero=>simp [times,Rat.pow_zero]
 | succ k ih =>
  simp only [times,ih,Rat.pow_succ,Rat.mul_comm]
theorem joint_prob_and {A B : Type} (a : Mean A) (b : Mean B) (P : A→ Prop) (Q : B→ Prop) :
    (Tail.joint a b).prob (fun p=>P p.1∧Q p.2)=a.prob P * b.prob Q:=by
  simp only [Mean.prob,Tail.joint,Mean.bind,Mean.point]
  have h : ∀ x : A,b.run (fun y=>ind (P x∧Q y))=ind (P x) * b.run (fun y=>ind (Q y)):=by
    intro x
    have hc : b.run (fun y=>ind (P x∧Q y))=b.run (fun y=>ind (P x) * ind (Q y)) :=
      b.cong (fun y=>ind_and (P x) (Q y))
    rw [hc,mean_run_scale_left]
  rw [a.cong h,a.right]
theorem uniform_prob_eq_count {m : Nat} (hm : 0 < m) (P : Fin m→ Prop) :
    (uniform m hm).prob P =
      ((((List.finRange m).filter (fun x=>decide (P x))).length : Nat) : Rat) / (m : Rat):=by
  have hsum : ∀ (xs : List (Fin m)),
      ratSum (xs.map fun x=>ind (P x))=((xs.filter (fun x=>decide (P x))).length : Rat):=by
    intro xs
    induction xs with
    | nil=>rfl
    | cons x xs ih =>
      simp only [List.map_cons,ratSum,List.filter_cons,ih]
      by_cases hx : P x
      · simp [ind,hx,Rat.natCast_add]
        grind
      · simp [ind,hx,Rat.zero_add]
  simp only [Mean.prob,uniform,hsum,Rat.div_def,Rat.mul_comm]
def strictBelow (β : Books) (g g' : Fin 2) (x y : Fin 3264) (mask : Nat) : Prop :=
 ∀ i : Fin 6, hasBit mask i.val = true → β.roots g' y i.val < β.roots g x i.val
def countStrict (β : Books) (g g' : Fin 2) (x : Fin 3264) (mask : Nat) : Nat :=
 ((List.finRange 3264).filter fun y => decide (strictBelow β g g' x y mask)).length
def countA (β : Books) (g : Fin 2) (x : Fin 3264) (mask : Nat) : Nat :=
 countStrict β g g x mask
def countB (β : Books) (g : Fin 2) (x : Fin 3264) (mask : Nat) : Nat :=
 ((List.finRange 6).map fun d =>
  if hasBit mask d.val then 0
  else
   wSame d.val * countStrict β g g x (maskBelow mask d.val) +
   wOpp d.val * countStrict β g (oppositeColor g) x (maskBelow mask d.val)).sum
def ieSum (β : Books) (n t : Nat) : Int :=
 ((List.finRange 2).map fun g =>
  ((List.finRange 3264).map fun x =>
   ((List.finRange 64).map fun m =>
    ieSign m.val * ((countA β g x m.val : Int) ^ n) * ((countB β g x m.val : Int) ^ t)).sum).sum).sum
def ieDen (n t : Nat) : Nat :=
 2 * 3264 ^ (n + 1) * (63 * 3264) ^ t
theorem ieDen_pos (n t : Nat) : 0 < ieDen n t:=by
 unfold ieDen
 exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
def exactMiss (β : Books) (g : Fin 2) (x : Fin 3264) (mask : Nat) (y : Fin 3264) : Prop :=
 strictBelow β g g x y mask
def otherMiss (β : Books) (g : Fin 2) (x : Fin 3264) (mask : Nat) (p : Fin 63 × Fin 3264) : Prop :=
 hasBit mask (bucketDiv p.1).val=false ∧
 strictBelow β g (bucketGuard g p.1) x p.2 (maskBelow mask (bucketDiv p.1).val)
def digitHit (β : Books) (g : Fin 2) (x : Fin 3264) {n t : Nat}
    (ys : Fin n→ Fin 3264) (zs : Fin t→ Fin 63 × Fin 3264) (d : Nat) : Prop :=
  (∃ j : Fin t,(bucketDiv (zs j).1).val=d) ∨
  (∃ i : Fin n,β.roots g x d ≤ β.roots g (ys i) d) ∨
  (∃ j : Fin t,d < (bucketDiv (zs j).1).val ∧
    β.roots g x d ≤ β.roots (bucketGuard g (zs j).1) (zs j).2 d)
theorem exactMiss_add_bit (β : Books) (g : Fin 2) (x y : Fin 3264) (mask d : Nat)
   (hm : mask < 64) (hmod : mask % 2 ^ (d + 1)=0) (hd : d < 6) :
   exactMiss β g x (mask + 2 ^ d) y ↔ exactMiss β g x mask y ∧ β.roots g y d < β.roots g x d:=by
 unfold exactMiss strictBelow
 constructor
 · intro h
   refine ⟨fun i hi=>h i ?_,h ⟨d,hd⟩ ?_⟩
   · rw [hasBit_add_pow_hi mask d i.val hm hmod i.isLt hd,hi,Bool.or_true]
   · rw [hasBit_add_pow_hi mask d d hm hmod hd hd]; simp
 · rintro ⟨h1,h2⟩ i hi
   rw [hasBit_add_pow_hi mask d i.val hm hmod i.isLt hd] at hi
   rcases Bool.or_eq_true_iff.mp hi with heq | hbit
   · have hid : i.val=d:=of_decide_eq_true heq
     rw [hid]; exact h2
   · exact h1 i hbit
theorem otherMiss_add_bit (β : Books) (g : Fin 2) (x : Fin 3264) (p : Fin 63 × Fin 3264)
   (mask d : Nat) (hm : mask < 64) (hmod : mask % 2 ^ (d + 1)=0) (hd : d < 6) :
   otherMiss β g x (mask + 2 ^ d) p ↔
     otherMiss β g x mask p ∧
     (bucketDiv p.1).val ≠ d ∧
     (d < (bucketDiv p.1).val→ β.roots (bucketGuard g p.1) p.2 d < β.roots g x d):=by
 have hm2 : mask + 2 ^ d < 64:=mask_add_pow_lt64 mask d hm hmod hd
 unfold otherMiss strictBelow
 constructor
 · rintro ⟨hdiv,hstr⟩
   rw [hasBit_add_pow_hi mask d (bucketDiv p.1).val hm hmod (bucketDiv p.1).isLt hd] at hdiv
   have hne : (bucketDiv p.1).val ≠ d:=by
     intro heq
     rw [heq] at hdiv
     simp at hdiv
   have hdiv0 : hasBit mask (bucketDiv p.1).val=false:=by
     cases hb : hasBit mask (bucketDiv p.1).val
     · rfl
     · rw [hb,Bool.or_true] at hdiv; cases hdiv
   refine ⟨⟨hdiv0,fun i hi=>hstr i ?_⟩,hne,fun hlt=>hstr ⟨d,hd⟩ ?_⟩
   · rw [hasBit_maskBelow_fin hm (bucketDiv p.1) i] at hi
     rw [hasBit_maskBelow_fin hm2 (bucketDiv p.1) i]
     rcases Bool.and_eq_true_iff.mp hi with ⟨hlt',hbit⟩
     rw [hlt',Bool.true_and,hasBit_add_pow_hi mask d i.val hm hmod i.isLt hd,hbit,Bool.or_true]
   · rw [hasBit_maskBelow_fin hm2 (bucketDiv p.1) ⟨d,hd⟩]
     rw [decide_eq_true hlt,Bool.true_and,hasBit_add_pow_hi mask d d hm hmod hd hd]
     simp
 · rintro ⟨⟨hdiv0,hstr0⟩,hne,hlt⟩
   refine ⟨?_,fun i hi => ?_⟩
   · rw [hasBit_add_pow_hi mask d (bucketDiv p.1).val hm hmod (bucketDiv p.1).isLt hd,hdiv0,Bool.or_false]
     exact decide_eq_false hne
   · rw [hasBit_maskBelow_fin hm2 (bucketDiv p.1) i] at hi
     rcases Bool.and_eq_true_iff.mp hi with ⟨hid,hbit⟩
     rw [hasBit_add_pow_hi mask d i.val hm hmod i.isLt hd] at hbit
     rcases Bool.or_eq_true_iff.mp hbit with heq | hbit'
     · have hval : i.val=d:=of_decide_eq_true heq
       rw [hval]
       exact hlt (hval ▸ of_decide_eq_true hid)
     · exact hstr0 i (by rw [hasBit_maskBelow_fin hm (bucketDiv p.1) i,hid,hbit']; rfl)
theorem both_miss_add_bit (β : Books) (g : Fin 2) (x : Fin 3264) {n t : Nat}
    (ys : Fin n→ Fin 3264) (zs : Fin t→ Fin 63 × Fin 3264)
    (mask d : Nat) (hm : mask < 64) (hmod : mask % 2 ^ (d + 1)=0) (hd : d < 6) :
    ((∀ i,exactMiss β g x (mask + 2 ^ d) (ys i)) ∧
     (∀ j,otherMiss β g x (mask + 2 ^ d) (zs j))) ↔
    (((∀ i,exactMiss β g x mask (ys i)) ∧
      (∀ j,otherMiss β g x mask (zs j))) ∧
     ¬ digitHit β g x ys zs d):=by
  unfold digitHit
  simp only [exactMiss_add_bit β g x _ mask d hm hmod hd,
    otherMiss_add_bit β g x _ mask d hm hmod hd,forall_and,not_or,not_exists,not_and]
  constructor
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4,h5⟩⟩
    refine ⟨⟨h1,h3⟩,h4,fun i=>Nat.not_le.mpr (h2 i),fun j hlt=>Nat.not_le.mpr (h5 j hlt)⟩
  · rintro ⟨⟨h1,h3⟩,h4,h2,h5⟩
    refine ⟨⟨h1,fun i=>Nat.lt_of_not_ge (h2 i)⟩,⟨h3,h4,fun j hlt=>Nat.lt_of_not_ge (h5 j hlt)⟩⟩
theorem otherMiss_prob (β : Books) (g : Fin 2) (x : Fin 3264) (mask : Nat) :
   (Tail.joint uniform63 roots).prob (otherMiss β g x mask) =
     (countB β g x mask : Rat) / ((63 * 3264 : Nat) : Rat):=by
 simp only [Mean.prob,Tail.joint,Mean.bind,Mean.point]
 have hinner : ∀ b : Fin 63,
     roots.run (fun y=>ind (otherMiss β g x mask (b,y))) =
       if hasBit mask (bucketDiv b).val then 0
       else (countStrict β g (bucketGuard g b) x (maskBelow mask (bucketDiv b).val) : Rat) / (3264 : Rat):=by
   intro b
   by_cases hb : hasBit mask (bucketDiv b).val=true
   · simp only [hb,ite_true]
     have h0 : ∀ y,ind (otherMiss β g x mask (b,y))=0:=by
       intro y; simp [ind,otherMiss,hb]
     rw [roots.cong h0,roots.const 0]
   · have hbf : hasBit mask (bucketDiv b).val = false := by cases h : hasBit mask (bucketDiv b).val <;> simp_all
     simp only [hbf,Bool.false_eq_true,ite_false]
     have heq : ∀ y,ind (otherMiss β g x mask (b,y)) =
         ind (strictBelow β g (bucketGuard g b) x y (maskBelow mask (bucketDiv b).val)):=by
       intro y; simp [otherMiss,hbf]
     rw [roots.cong heq]
     exact uniform_prob_eq_count (by decide) _
 rw [uniform63.cong hinner]
 have hgroup : ∀ (f : Fin 6→ Bool→ Rat),
     ratSum ((List.finRange 63).map fun b=>f (bucketDiv b) (bucketFlip b)) =
       ratSum ((List.finRange 6).map fun d =>
         (wSame d.val : Rat) * f d false + (wOpp d.val : Rat) * f d true):=by
   intro f
   have hcount : ∀ (xs : List (Fin 63)),
       ratSum (xs.map fun b=>f (bucketDiv b) (bucketFlip b)) =
         ratSum ((List.finRange 6).map fun d =>
           (((xs.filter fun b=>bucketDiv b == d && !bucketFlip b).length : Nat) : Rat) * f d false +
           (((xs.filter fun b=>bucketDiv b == d && bucketFlip b).length : Nat) : Rat) * f d true):=by
     intro xs
     induction xs with
     | nil =>
       have hz : ∀ (ds : List (Fin 6)),
           ratSum (ds.map fun d =>
             ((0 : Nat) : Rat) * f d false + ((0 : Nat) : Rat) * f d true)=0:=by
         intro ds
         induction ds with
         | nil=>rfl
         | cons d ds ihd =>
           simp only [List.map_cons,ratSum,ihd]
           grind
       simpa [ratSum,List.filter_nil] using (hz (List.finRange 6)).symm
     | cons b bs ih =>
       simp only [List.map_cons,ratSum,ih]
       have hstep : ∀ (d : Fin 6),
           ((((b :: bs).filter fun b' => bucketDiv b' == d && !bucketFlip b').length : Nat) : Rat) * f d false +
           ((((b :: bs).filter fun b' => bucketDiv b' == d && bucketFlip b').length : Nat) : Rat) * f d true =
           (if bucketDiv b=d then f (bucketDiv b) (bucketFlip b) else 0) +
           ((((bs.filter fun b' => bucketDiv b' == d && !bucketFlip b').length : Nat) : Rat) * f d false +
            (((bs.filter fun b' => bucketDiv b' == d && bucketFlip b').length : Nat) * f d true)) := by
         intro d
         by_cases hd : bucketDiv b=d
         · subst hd
           cases hf : bucketFlip b
           · simp only [List.filter_cons,beq_self_eq_true,hf,Bool.not_false,Bool.and_self,
               ite_true,Bool.and_false,List.length_cons,Rat.natCast_add]
             grind
           · simp only [List.filter_cons,beq_self_eq_true,hf,Bool.not_true,Bool.and_false,
               Bool.and_self,ite_true,List.length_cons,Rat.natCast_add]
             grind
         · have hbeq : (bucketDiv b == d)=false:=beq_false_of_ne hd
           simp only [List.filter_cons,hbeq,Bool.false_and,ite_false,hd]
           grind
       have hrw:=congrArg ratSum (List.map_congr_left (l:=List.finRange 6) fun d _=>hstep d)
       rw [hrw]
       have hsplit:=sum_add (List.finRange 6)
         (fun d=>if bucketDiv b=d then f (bucketDiv b) (bucketFlip b) else 0)
         (fun d =>
           (((bs.filter fun b' => bucketDiv b' == d && !bucketFlip b').length : Nat) : Rat) * f d false +
           (((bs.filter fun b' => bucketDiv b' == d && bucketFlip b').length : Nat) : Rat) * f d true)
       rw [hsplit]
       have hpick : ratSum ((List.finRange 6).map fun d =>
           if bucketDiv b=d then f (bucketDiv b) (bucketFlip b) else 0) =
           f (bucketDiv b) (bucketFlip b):=by
         have hmem : bucketDiv b ∈ List.finRange 6:=List.mem_finRange _
         have hnodup : (List.finRange 6).Nodup:=List.nodup_finRange 6
         have haux : ∀ (ds : List (Fin 6)),ds.Nodup→
             ratSum (ds.map fun d=>if bucketDiv b=d then f (bucketDiv b) (bucketFlip b) else 0) =
               if bucketDiv b ∈ ds then f (bucketDiv b) (bucketFlip b) else 0:=by
           intro ds hnd
           induction ds with
           | nil=>rfl
           | cons d ds ihd =>
             have hcons:=List.nodup_cons.mp hnd
             simp only [List.map_cons,ratSum,ihd hcons.2,List.mem_cons]
             by_cases he : bucketDiv b=d
             · subst he
               simp [hcons.1,Rat.add_zero]
             · simp [he,Rat.zero_add]
         rw [haux _ hnodup,if_pos hmem]
       rw [hpick]
   rw [hcount (List.finRange 63)]
   apply congrArg ratSum
   apply List.map_congr_left
   intro d _
   rw [bucket_same_count d,bucket_opp_count d]
 change (63 : Rat)⁻¹ * ratSum ((List.finRange 63).map fun b =>
     (fun d fl=>if hasBit mask d.val then (0 : Rat)
       else (countStrict β g (if fl then oppositeColor g else g) x (maskBelow mask d.val) : Rat) / (3264 : Rat))
     (bucketDiv b) (bucketFlip b))=_
 rw [hgroup (fun d fl=>if hasBit mask d.val then (0 : Rat)
       else (countStrict β g (if fl then oppositeColor g else g) x (maskBelow mask d.val) : Rat) / (3264 : Rat))]
 simp only [Bool.false_eq_true,ite_false,ite_true]
 have hterm : ∀ d : Fin 6,
     (wSame d.val : Rat) * (if hasBit mask d.val=true then (0 : Rat)
       else (countStrict β g g x (maskBelow mask d.val) : Rat) / (3264 : Rat)) +
     (wOpp d.val : Rat) * (if hasBit mask d.val=true then (0 : Rat)
       else (countStrict β g (oppositeColor g) x (maskBelow mask d.val) : Rat) / (3264 : Rat)) =
     (3264 : Rat)⁻¹ * ((if hasBit mask d.val=true then (0 : Nat)
       else wSame d.val * countStrict β g g x (maskBelow mask d.val) +
            wOpp d.val * countStrict β g (oppositeColor g) x (maskBelow mask d.val) : Nat) : Rat):=by
   intro d
   by_cases hm : hasBit mask d.val=true
   · simp only [if_pos hm]; grind
   · simp only [if_neg hm,Rat.natCast_add,Rat.natCast_mul,Rat.div_def]
     grind
 have hrw:=congrArg ratSum (List.map_congr_left (l:=List.finRange 6) fun d _=>hterm d)
 rw [hrw,ratSum_scale_left]
 have hsumNat : ∀ (xs : List Nat),ratSum (xs.map fun (k : Nat)=>(k : Rat))=(xs.sum : Rat):=by
   intro xs
   induction xs with
   | nil=>rfl
   | cons k ks ihk=>simp only [List.map_cons,ratSum,List.sum_cons,ihk,Rat.natCast_add]
 have hmap : ((List.finRange 6).map fun d =>
     ((if hasBit mask d.val=true then 0
       else wSame d.val * countStrict β g g x (maskBelow mask d.val) +
            wOpp d.val * countStrict β g (oppositeColor g) x (maskBelow mask d.val) : Nat) : Rat)) =
     (((List.finRange 6).map fun d =>
       if hasBit mask d.val=true then 0
       else wSame d.val * countStrict β g g x (maskBelow mask d.val) +
            wOpp d.val * countStrict β g (oppositeColor g) x (maskBelow mask d.val)).map fun (k : Nat)=>(k : Rat)):=by
   rw [List.map_map]; rfl
 rw [hmap,hsumNat]
 change (63 : Rat)⁻¹ * ((3264 : Rat)⁻¹ * (countB β g x mask : Rat)) =
   (countB β g x mask : Rat) / ((63 * 3264 : Nat) : Rat)
 have hdiv : ((63 * 3264 : Nat) : Rat)=(63 : Rat) * (3264 : Rat):=by
   rw [Rat.natCast_mul]; rfl
 rw [hdiv,Rat.div_def,rat_inv_mul (by decide) (by decide)]
 grind
theorem mask_miss_prob (β : Books) (g : Fin 2) (x : Fin 3264) (n t mask : Nat) :
  (Tail.joint (roots.iid n) ((Tail.joint uniform63 roots).iid t)).prob
   (fun p=>(∀ i,exactMiss β g x mask (p.1 i))∧(∀ j,otherMiss β g x mask (p.2 j))) =
  ((countA β g x mask : Rat) ^ n * (countB β g x mask : Rat) ^ t) /
   (((3264 ^ n * (63 * 3264) ^ t : Nat) : Rat)):=by
 rw [joint_prob_and (roots.iid n) ((Tail.joint uniform63 roots).iid t)
    (fun ys => ∀ i,exactMiss β g x mask (ys i))
    (fun zs => ∀ j,otherMiss β g x mask (zs j)),
   independent_rows,independent_rows,times_const,times_const]
 have hA : roots.prob (exactMiss β g x mask)=(countA β g x mask : Rat) / (3264 : Rat) :=
  uniform_prob_eq_count (by decide) _
 have hB : (Tail.joint uniform63 roots).prob (otherMiss β g x mask) =
   (countB β g x mask : Rat) / ((63 * 3264 : Nat) : Rat) :=
  otherMiss_prob β g x mask
 rw [hA,hB]
 have hcast : ∀ (a k : Nat),((a ^ k : Nat) : Rat)=(a : Rat) ^ k:=by
  intro a k
  induction k with
  | zero=>rfl
  | succ k ih=>simp only [Nat.pow_succ,Rat.natCast_mul,Rat.pow_succ,ih]
 have hpowDiv : ∀ (a b : Rat),b ≠ 0→ ∀ (k : Nat),(a / b) ^ k=(a ^ k) / (b ^ k):=by
  intro a b hb k
  induction k with
  | zero =>
   simp only [Rat.pow_zero]
   grind
  | succ k ih =>
   have hbk : b ^ k ≠ 0:=by
    clear ih
    induction k with
    | zero=>simp [Rat.pow_zero]
    | succ k' ihk =>
     intro hz
     rw [Rat.pow_succ] at hz
     have h1:=congrArg (fun u=>u * b⁻¹) hz
     have h2:=Rat.mul_inv_cancel b hb
     have : b ^ k' = 0 := by grind
     exact ihk this
   rw [Rat.pow_succ,ih,Rat.pow_succ,Rat.pow_succ,Rat.div_def,Rat.div_def,Rat.div_def,
     rat_inv_mul hbk hb]
   grind
 rw [hpowDiv _ _ (by decide),hpowDiv _ _ (by decide)]
 have hc8112 : ((3264 ^ n : Nat) : Rat)=(3264 : Rat) ^ n:=hcast 3264 n
 have hn1 : (3264 : Rat) ^ n ≠ 0:=by rw [← hc8112]; exact rat_nat_ne_zero (Nat.pow_pos (by decide))
 have hn2 : ((63 * 3264 : Nat) : Rat) ^ t ≠ 0:=by rw [← hcast]; exact rat_nat_ne_zero (Nat.pow_pos (by decide))
 have hden : ((3264 ^ n * (63 * 3264) ^ t : Nat) : Rat) =
   (3264 : Rat) ^ n * ((63 * 3264 : Nat) : Rat) ^ t:=by
  rw [Rat.natCast_mul,hc8112,hcast]
 rw [hden,Rat.div_def,Rat.div_def,Rat.div_def,rat_inv_mul hn1 hn2]
 grind
def ieTree (f : Nat→ Rat) : Nat→ Nat→ Rat
 | 0,mask=>f mask
 | k + 1,mask=>ieTree f k mask - ieTree f k (mask + 2 ^ k)
def ieRec (β : Books) (g : Fin 2) (x : Fin 3264) (n t : Nat) (k mask : Nat) : Rat :=
 ieTree (fun m =>
  ((countA β g x m : Rat) ^ n * (countB β g x m : Rat) ^ t) /
   (((3264 ^ n * (63 * 3264) ^ t : Nat) : Rat))) k mask
theorem ieRec_eq_prob (β : Books) (g : Fin 2) (x : Fin 3264) (n t : Nat) :
   ∀ (k : Nat),k ≤ 6→ ∀ (mask : Nat),mask < 64→ mask % 2 ^ k=0→
     (Tail.joint (roots.iid n) ((Tail.joint uniform63 roots).iid t)).prob
       (fun p =>
         ((∀ i,exactMiss β g x mask (p.1 i))∧(∀ j,otherMiss β g x mask (p.2 j))) ∧
         (∀ d,d < k→ digitHit β g x p.1 p.2 d)) =
     ieRec β g x n t k mask
 | 0,_,mask,_,_=>by
   have htriv : ∀ p : (Fin n→ Fin 3264) × (Fin t→ Fin 63 × Fin 3264),
       (((∀ i,exactMiss β g x mask (p.1 i))∧(∀ j,otherMiss β g x mask (p.2 j))) ∧
         (∀ d,d < 0→ digitHit β g x p.1 p.2 d)) ↔
       ((∀ i,exactMiss β g x mask (p.1 i))∧(∀ j,otherMiss β g x mask (p.2 j))):=by
     intro p
     constructor
     · exact And.left
     · intro h; exact ⟨h,fun d hlt=>by omega⟩
   have heq0 : (Tail.joint (roots.iid n) ((Tail.joint uniform63 roots).iid t)).prob
       (fun p =>
         ((∀ i,exactMiss β g x mask (p.1 i))∧(∀ j,otherMiss β g x mask (p.2 j))) ∧
         (∀ d,d < 0→ digitHit β g x p.1 p.2 d)) =
       (Tail.joint (roots.iid n) ((Tail.joint uniform63 roots).iid t)).prob
         (fun p=>(∀ i,exactMiss β g x mask (p.1 i))∧(∀ j,otherMiss β g x mask (p.2 j))) :=
     (Tail.joint (roots.iid n) ((Tail.joint uniform63 roots).iid t)).cong (fun p=>by simp only [htriv p])
   rw [heq0]
   exact mask_miss_prob β g x n t mask
 | k + 1,hk,mask,hm64,hmod=>by
   have hk6 : k < 6:=by omega
   have hmod1 : mask % 2 ^ k=0:=by
     have hdiv : 2 ^ k ∣ 2 ^ (k + 1):=⟨2,by rw [Nat.pow_succ]⟩
     have h1 : mask % 2 ^ k=(mask % 2 ^ (k + 1)) % 2 ^ k:=(Nat.mod_mod_of_dvd mask hdiv).symm
     rw [h1,hmod]; simp
   have hmod2 : (mask + 2 ^ k) % 2 ^ k=0:=by
     rw [Nat.add_mod,hmod1,Nat.mod_self]; simp
   have hm2 : mask + 2 ^ k < 64:=mask_add_pow_lt64 mask k hm64 hmod hk6
   have hsplit : ∀ p : (Fin n→ Fin 3264) × (Fin t→ Fin 63 × Fin 3264),
       (((∀ i,exactMiss β g x mask (p.1 i))∧(∀ j,otherMiss β g x mask (p.2 j))) ∧
         (∀ d,d < k + 1→ digitHit β g x p.1 p.2 d)) ↔
       ((((∀ i,exactMiss β g x mask (p.1 i))∧(∀ j,otherMiss β g x mask (p.2 j))) ∧
         (∀ d,d < k→ digitHit β g x p.1 p.2 d)) ∧
         digitHit β g x p.1 p.2 k):=by
     intro p
     constructor
     · rintro ⟨hm,hall⟩
       exact ⟨⟨hm,fun d h1=>hall d (by omega)⟩,hall k (by omega)⟩
     · rintro ⟨⟨hm,hrest⟩,h0⟩
       refine ⟨hm,fun d h1 => ?_⟩
       by_cases heq : d=k
       · exact heq ▸ h0
       · exact hrest d (by omega)
   have heq1 : (Tail.joint (roots.iid n) ((Tail.joint uniform63 roots).iid t)).prob
       (fun p =>
         ((∀ i,exactMiss β g x mask (p.1 i))∧(∀ j,otherMiss β g x mask (p.2 j))) ∧
         (∀ d,d < k + 1→ digitHit β g x p.1 p.2 d)) =
       (Tail.joint (roots.iid n) ((Tail.joint uniform63 roots).iid t)).prob
         (fun p =>
           (((∀ i,exactMiss β g x mask (p.1 i))∧(∀ j,otherMiss β g x mask (p.2 j))) ∧
             (∀ d,d < k→ digitHit β g x p.1 p.2 d)) ∧
           digitHit β g x p.1 p.2 k) :=
     (Tail.joint (roots.iid n) ((Tail.joint uniform63 roots).iid t)).cong (fun p=>by simp only [hsplit p])
   rw [heq1,FoldWord.split]
   have hneg : ∀ p : (Fin n→ Fin 3264) × (Fin t→ Fin 63 × Fin 3264),
       ((((∀ i,exactMiss β g x mask (p.1 i))∧(∀ j,otherMiss β g x mask (p.2 j))) ∧
         (∀ d,d < k→ digitHit β g x p.1 p.2 d)) ∧
         ¬ digitHit β g x p.1 p.2 k) ↔
       (((∀ i,exactMiss β g x (mask + 2 ^ k) (p.1 i)) ∧
         (∀ j,otherMiss β g x (mask + 2 ^ k) (p.2 j))) ∧
         (∀ d,d < k→ digitHit β g x p.1 p.2 d)):=by
     intro p
     have hb:=both_miss_add_bit β g x p.1 p.2 mask k hm64 hmod hk6
     grind
   have heq2 : (Tail.joint (roots.iid n) ((Tail.joint uniform63 roots).iid t)).prob
       (fun p =>
         (((∀ i,exactMiss β g x mask (p.1 i))∧(∀ j,otherMiss β g x mask (p.2 j))) ∧
           (∀ d,d < k→ digitHit β g x p.1 p.2 d)) ∧
         ¬ digitHit β g x p.1 p.2 k) =
       (Tail.joint (roots.iid n) ((Tail.joint uniform63 roots).iid t)).prob
         (fun p =>
           ((∀ i,exactMiss β g x (mask + 2 ^ k) (p.1 i)) ∧
             (∀ j,otherMiss β g x (mask + 2 ^ k) (p.2 j))) ∧
           (∀ d,d < k→ digitHit β g x p.1 p.2 d)) :=
     (Tail.joint (roots.iid n) ((Tail.joint uniform63 roots).iid t)).cong (fun p=>by simp only [hneg p])
   rw [heq2, ieRec_eq_prob β g x n t k (by omega) mask hm64 hmod1,
       ieRec_eq_prob β g x n t k (by omega) (mask + 2 ^ k) hm2 hmod2]
   rfl
theorem ratSum_append (xs ys : List Rat) :
  ratSum (xs ++ ys)=ratSum xs + ratSum ys:=by
 induction xs with
 | nil=>simp [ratSum,Rat.zero_add]
 | cons x xs ih =>
  simp only [List.cons_append,ratSum,ih]
  grind
theorem ieTree_eq_range (f : Nat→ Rat) :
   ∀ (k : Nat),k ≤ 6→ ∀ (mask : Nat),mask < 64→ mask % 2 ^ k=0→
     (ieSign mask : Rat) * ieTree f k mask =
       ratSum ((List.range (2 ^ k)).map fun j=>(ieSign (mask + j) : Rat) * f (mask + j))
 | 0,_,mask,_,_=>by
   simp [ieTree,ratSum,Rat.add_zero]
 | k + 1,hk,mask,hm64,hmod=>by
   have hk6 : k < 6:=by omega
   have hmod1 : mask % 2 ^ k=0:=by
     have hdiv : 2 ^ k ∣ 2 ^ (k + 1):=⟨2,by rw [Nat.pow_succ]⟩
     have h1 : mask % 2 ^ k=(mask % 2 ^ (k + 1)) % 2 ^ k:=(Nat.mod_mod_of_dvd mask hdiv).symm
     rw [h1,hmod]; simp
   have hmod2 : (mask + 2 ^ k) % 2 ^ k=0:=by
     rw [Nat.add_mod,hmod1,Nat.mod_self]; simp
   have hm2 : mask + 2 ^ k < 64:=mask_add_pow_lt64 mask k hm64 hmod hk6
   have ih1:=ieTree_eq_range f k (by omega) mask hm64 hmod1
   have ih2:=ieTree_eq_range f k (by omega) (mask + 2 ^ k) hm2 hmod2
   have hsgn : ieSign (mask + 2 ^ k) = -ieSign mask:=by
     simpa using ieSign_add_pow k mask 0 hk6 hm64 hmod (Nat.pow_pos (by decide))
   have hpow : 2 ^ (k + 1)=2 ^ k + 2 ^ k:=by rw [Nat.pow_succ]; omega
   rw [hpow,List.range_add,List.map_append,ratSum_append,List.map_map]
   have hmap2 : ((List.range (2 ^ k)).map ((fun j=>(ieSign (mask + j) : Rat) * f (mask + j)) ∘ (2 ^ k + ·))) =
       ((List.range (2 ^ k)).map fun j=>(ieSign (mask + 2 ^ k + j) : Rat) * f (mask + 2 ^ k + j)):=by
     apply List.map_congr_left
     intro j _
     simp only [Function.comp,Nat.add_assoc]
   rw [hmap2,← ih1,← ih2,hsgn,Rat.intCast_neg]
   simp only [ieTree]
   grind
theorem ratSum_int_cast {A : Type} (xs : List A) (f : A→ Int) :
    ratSum (xs.map fun x=>(f x : Rat))=(((xs.map f).sum : Int) : Rat):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih =>
    simp only [List.map_cons,ratSum,List.sum_cons,ih,Rat.intCast_add]
theorem rat_intCast_pow (a : Int) (k : Nat) : ((a ^ k : Int) : Rat)=(a : Rat) ^ k:=by
 induction k with
 | zero=>rfl
 | succ k ih =>
  simp only [Int.pow_succ,Rat.intCast_mul,Rat.pow_succ,ih]
theorem ieRec_eq_flat (β : Books) (g : Fin 2) (x : Fin 3264) (n t : Nat) :
  ieRec β g x n t 6 0 =
   ((((List.finRange 64).map fun m =>
    ieSign m.val * ((countA β g x m.val : Int) ^ n) * ((countB β g x m.val : Int) ^ t)).sum : Int) : Rat) /
   (((3264 ^ n * (63 * 3264) ^ t : Nat) : Rat)):=by
 unfold ieRec
 have ht:=ieTree_eq_range (fun m =>
   ((countA β g x m : Rat) ^ n * (countB β g x m : Rat) ^ t) /
    (((3264 ^ n * (63 * 3264) ^ t : Nat) : Rat)))
  6 (Nat.le_refl 6) 0 (by decide) (by decide)
 have hs0 : (ieSign 0 : Rat)=1:=rfl
 rw [hs0,Rat.one_mul] at ht
 rw [ht]
 have hfin : ∀ (h : Nat→ Rat),
   ratSum ((List.range 64).map h)=ratSum ((List.finRange 64).map fun m=>h m.val):=by
  intro h
  have hmap : (List.finRange 64).map (fun m : Fin 64=>m.val)=List.range 64:=by decide +kernel
  rw [← hmap,List.map_map]
  rfl
 rw [hfin]
 have hterm : ∀ m : Fin 64,
   (ieSign (0 + m.val) : Rat) * (((countA β g x (0 + m.val) : Rat) ^ n * (countB β g x (0 + m.val) : Rat) ^ t) /
    (((3264 ^ n * (63 * 3264) ^ t : Nat) : Rat))) =
   ((((3264 ^ n * (63 * 3264) ^ t : Nat) : Rat))⁻¹) *
    ((ieSign m.val * ((countA β g x m.val : Int) ^ n) * ((countB β g x m.val : Int) ^ t) : Int) : Rat):=by
  intro m
  simp only [Nat.zero_add,Rat.intCast_mul,rat_intCast_pow,Rat.intCast_natCast,Rat.div_def]
  grind
 rw [congrArg ratSum (List.map_congr_left fun m _=>hterm m),ratSum_scale_left,ratSum_int_cast,Rat.div_def,Rat.mul_comm]
theorem directRoot_good_iff_digitHit (β : Books) (n t : Nat) (g : Fin 2) (x : Fin 3264)
   (ys : Fin n→ Fin 3264) (bs : Fin t→ Fin 63) (zs : Fin t→ Fin 3264) :
   DirectRoot.good β (mkProfile n t bs) (mkPalette n t g bs)
     (Fin.cases x (vecAppend ys zs)) ↔
   ∀ d,d < 6→ digitHit β g x ys (fun j=>(bs j,zs j)) d:=by
 unfold DirectRoot.good digitHit
 apply forall_congr'
 intro d
 apply imp_congr_right
 intro hd
 have hpal0 : mkPalette n t g bs 0=g:=rfl
 have hfix : ∀ i : Fin (n + t),
     fixedColor (mkProfile n t bs i) g (mkPalette n t g bs i.succ) =
       if h : i.val < n then g else bucketGuard g (bs ⟨i.val - n,by omega⟩):=by
   intro i
   simp only [mkProfile,mkPalette,Fin.val_succ,Nat.add_sub_cancel]
   split
   · next h =>
     have hne0 : ¬ (i.val + 1=0):=Nat.succ_ne_zero i.val
     simp only [fixedColor,hne0,dite_false,ite_true]
   · next h =>
     have hne0 : ¬ (i.val + 1=0):=Nat.succ_ne_zero i.val
     simp only [hne0,dite_false]
     unfold fixedColor bucketLabel bucketGuard
     have hne10 : 4 + (bucketDiv (bs ⟨i.val - n, by omega⟩)).val ≠ 10 := by
       have:=(bucketDiv (bs ⟨i.val - n,by omega⟩)).isLt; omega
     simp only [hne10,ite_false]
     by_cases h9 : 4 + (bucketDiv (bs ⟨i.val - n,by omega⟩)).val=9
     · have hd5 : (bucketDiv (bs ⟨i.val - n, by omega⟩)).val = 5 := by omega
       have hfl : bucketFlip (bs ⟨i.val - n, by omega⟩) = true := by
         have hall : ∀ b : Fin 63,(bucketDiv b).val=5→ bucketFlip b=true:=by decide
         exact hall _ hd5
       simp [h9,hfl]
     · simp [h9]
 rw [hpal0]
 simp only [Fin.cases_zero,Fin.cases_succ]
 constructor
 · rintro (⟨i,hi⟩ | ⟨i,hlt,hle⟩)
   · left
     by_cases hn : i.val < n
     · simp [mkProfile,hn] at hi; omega
     · simp only [mkProfile,hn,dite_false,bucketLabel] at hi
       exact ⟨⟨i.val - n,by omega⟩,by omega⟩
   · rw [hfix i] at hle
     by_cases hn : i.val < n
     · right; left
       simp only [hn,dite_true,vecAppend] at hle
       exact ⟨⟨i.val,hn⟩,hle⟩
     · right; right
       simp only [mkProfile,hn,dite_false,bucketLabel] at hlt
       simp only [hn,dite_false,vecAppend] at hle
       exact ⟨⟨i.val - n,by omega⟩,by omega,hle⟩
 · rintro (⟨j,hj⟩ | ⟨i,hi⟩ | ⟨j,hlt,hle⟩)
   · left
     refine ⟨⟨n + j.val,by omega⟩,?_⟩
     have hnot : ¬ (n + j.val < n):=by omega
     simp only [mkProfile,hnot,dite_false,bucketLabel,Nat.add_sub_cancel_left]
     exact congrArg (4 + ·) hj
   · right
     refine ⟨⟨i.val,by omega⟩,?_,?_⟩
     · simp only [mkProfile,i.isLt,dite_true]; omega
     · rw [hfix ⟨i.val, by omega⟩]
       simp only [i.isLt,dite_true,vecAppend]
       exact hi
   · right
     refine ⟨⟨n + j.val,by omega⟩,?_,?_⟩
     · have hnot : ¬ (n + j.val < n) := by omega
       simp only [mkProfile,hnot,dite_false,bucketLabel,Nat.add_sub_cancel_left]
       exact Nat.add_lt_add_left hlt 4
     · rw [hfix ⟨n + j.val, by omega⟩]
       have hnot : ¬ (n + j.val < n):=by omega
       simp only [hnot,dite_false,vecAppend,Nat.add_sub_cancel_left]
       exact hle
theorem directRoot_balanced_avg_eq_ie (β : Books) (n t : Nat) :
   balancedDirectProb β n t=(ieSum β n t : Rat) / (ieDen n t : Rat):=by
 unfold balancedDirectProb
 have hperG : ∀ g : Fin 2,
     (uniform63.iid t).run (fun bs =>
       DirectRoot.charge β (mkProfile n t bs) (mkPalette n t g bs)) =
     roots.run (fun x =>
       ((((List.finRange 64).map fun m =>
         ieSign m.val * ((countA β g x m.val : Int) ^ n) * ((countB β g x m.val : Int) ^ t)).sum : Int) : Rat) /
       (((3264 ^ n * (63 * 3264) ^ t : Nat) : Rat))):=by
   intro g
   have hcharge : ∀ bs : Fin t→ Fin 63,
       DirectRoot.charge β (mkProfile n t bs) (mkPalette n t g bs) =
         roots.run (fun x =>
           (roots.iid n).run (fun ys =>
             (roots.iid t).run (fun zs =>
               ind (∀ d,d < 6→ digitHit β g x ys (fun j=>(bs j,zs j)) d)))):=by
     intro bs
     unfold DirectRoot.charge Mean.prob
     simp only [Mean.iid,Mean.bind,Mean.point]
     apply roots.cong
     intro x
     rw [iid_add_split]
     apply (roots.iid n).cong
     intro ys
     apply (roots.iid t).cong
     intro zs
     simp only [directRoot_good_iff_digitHit]
   rw [(uniform63.iid t).cong hcharge]
   rw [(iid_swap_left roots uniform63 (fun f=>uniform_swap (by decide) (by decide) f) t _).symm]
   apply roots.cong
   intro x
   rw [iid_fubini uniform63 roots (fun f=>uniform_swap (by decide) (by decide) f) t n]
   have hzip : ∀ ys : Fin n→ Fin 3264,
       (uniform63.iid t).run (fun bs =>
         (roots.iid t).run (fun zs =>
           ind (∀ d,d < 6→ digitHit β g x ys (fun j=>(bs j,zs j)) d))) =
       ((Tail.joint uniform63 roots).iid t).run (fun ps =>
         ind (∀ d,d < 6→ digitHit β g x ys ps d)) :=
     fun ys => iid_zip uniform63 roots (fun f => uniform_swap (by decide) (by decide) f) t
       (fun ps=>ind (∀ d,d < 6→ digitHit β g x ys ps d))
   rw [(roots.iid n).cong hzip]
   have hprob0 : (roots.iid n).run (fun ys =>
       ((Tail.joint uniform63 roots).iid t).run (fun ps =>
         ind (∀ d,d < 6→ digitHit β g x ys ps d))) =
     (Tail.joint (roots.iid n) ((Tail.joint uniform63 roots).iid t)).prob
       (fun p =>
         ((∀ i,exactMiss β g x 0 (p.1 i))∧(∀ j,otherMiss β g x 0 (p.2 j))) ∧
         (∀ d,d < 6→ digitHit β g x p.1 p.2 d)):=by
     simp only [Mean.prob,Tail.joint,Mean.bind,Mean.point]
     apply (roots.iid n).cong
     intro ys
     apply ((Tail.joint uniform63 roots).iid t).cong
     intro ps
     have hm0 : (∀ i,exactMiss β g x 0 (ys i))∧(∀ j,otherMiss β g x 0 (ps j)):=by
       refine ⟨fun i d hd => ?_,fun j=>⟨?_,fun d hd => ?_⟩⟩
       · simp [hasBit] at hd
       · simp [hasBit]
       · simp [maskBelow,hasBit] at hd
     simp only [hm0.1,hm0.2,implies_true,and_self,true_and]
   rw [hprob0, ieRec_eq_prob β g x n t 6 (Nat.le_refl 6) 0 (by decide) (by decide),
       ieRec_eq_flat]
 rw [uniform2.cong hperG]
 have hinner : ∀ g : Fin 2,
     roots.run (fun x =>
       ((((List.finRange 64).map fun m =>
         ieSign m.val * ((countA β g x m.val : Int) ^ n) * ((countB β g x m.val : Int) ^ t)).sum : Int) : Rat) /
       (((3264 ^ n * (63 * 3264) ^ t : Nat) : Rat))) =
     (((((List.finRange 3264).map fun x =>
       ((List.finRange 64).map fun m =>
         ieSign m.val * ((countA β g x m.val : Int) ^ n) * ((countB β g x m.val : Int) ^ t)).sum).sum : Int) : Rat)) /
     (((3264 ^ (n + 1) * (63 * 3264) ^ t : Nat) : Rat)):=by
   intro g
   change (3264 : Rat)⁻¹ * ratSum ((List.finRange 3264).map fun x =>
       ((((List.finRange 64).map fun m =>
         ieSign m.val * ((countA β g x m.val : Int) ^ n) * ((countB β g x m.val : Int) ^ t)).sum : Int) : Rat) /
       (((3264 ^ n * (63 * 3264) ^ t : Nat) : Rat)))=_
   have hscale : ∀ x : Fin 3264,
       ((((List.finRange 64).map fun m =>
         ieSign m.val * ((countA β g x m.val : Int) ^ n) * ((countB β g x m.val : Int) ^ t)).sum : Int) : Rat) /
       (((3264 ^ n * (63 * 3264) ^ t : Nat) : Rat)) =
       ((((3264 ^ n * (63 * 3264) ^ t : Nat) : Rat))⁻¹) *
       ((((List.finRange 64).map fun m =>
         ieSign m.val * ((countA β g x m.val : Int) ^ n) * ((countB β g x m.val : Int) ^ t)).sum : Int) : Rat):=by
     intro x; rw [Rat.div_def,Rat.mul_comm]
   rw [congrArg ratSum (List.map_congr_left fun x _=>hscale x),ratSum_scale_left,ratSum_int_cast]
   have hpow : ((3264 ^ (n + 1) * (63 * 3264) ^ t : Nat) : Rat) =
       (3264 : Rat) * ((3264 ^ n * (63 * 3264) ^ t : Nat) : Rat):=by
     have hnat : 3264 ^ (n + 1) * (63 * 3264) ^ t=3264 * (3264 ^ n * (63 * 3264) ^ t):=by
       rw [Nat.pow_succ,Nat.mul_comm (3264 ^ n) 3264,Nat.mul_assoc]
     rw [hnat,Rat.natCast_mul]
     rfl
   have hne : ((3264 ^ n * (63 * 3264) ^ t : Nat) : Rat) ≠ 0 :=
     rat_nat_ne_zero (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
   rw [hpow,Rat.div_def,rat_inv_mul (by decide) hne]
   grind
 rw [uniform2.cong hinner]
 change (2 : Rat)⁻¹ * ratSum ((List.finRange 2).map fun g =>
     (((((List.finRange 3264).map fun x =>
       ((List.finRange 64).map fun m =>
         ieSign m.val * ((countA β g x m.val : Int) ^ n) * ((countB β g x m.val : Int) ^ t)).sum).sum : Int) : Rat)) /
     (((3264 ^ (n + 1) * (63 * 3264) ^ t : Nat) : Rat)))=(ieSum β n t : Rat) / (ieDen n t : Rat)
 have hscale2 : ∀ g : Fin 2,
     (((((List.finRange 3264).map fun x =>
       ((List.finRange 64).map fun m =>
         ieSign m.val * ((countA β g x m.val : Int) ^ n) * ((countB β g x m.val : Int) ^ t)).sum).sum : Int) : Rat)) /
     (((3264 ^ (n + 1) * (63 * 3264) ^ t : Nat) : Rat)) =
     ((((3264 ^ (n + 1) * (63 * 3264) ^ t : Nat) : Rat))⁻¹) *
     (((((List.finRange 3264).map fun x =>
       ((List.finRange 64).map fun m =>
         ieSign m.val * ((countA β g x m.val : Int) ^ n) * ((countB β g x m.val : Int) ^ t)).sum).sum : Int) : Rat)):=by
   intro g; rw [Rat.div_def,Rat.mul_comm]
 rw [congrArg ratSum (List.map_congr_left fun g _=>hscale2 g),ratSum_scale_left,ratSum_int_cast]
 unfold ieSum ieDen
 have hden : ((2 * 3264 ^ (n + 1) * (63 * 3264) ^ t : Nat) : Rat) =
     (2 : Rat) * ((3264 ^ (n + 1) * (63 * 3264) ^ t : Nat) : Rat):=by
   rw [Nat.mul_assoc,Rat.natCast_mul]
   rfl
 have hne2 : ((3264 ^ (n + 1) * (63 * 3264) ^ t : Nat) : Rat) ≠ 0 :=
   rat_nat_ne_zero (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
 rw [hden,Rat.div_def,rat_inv_mul (by decide) hne2]
 grind
theorem balancedDirectProb_le_ceil192 (β : Books) (n t C : Nat)
  (h : ieSum β n t * ((2 ^ 192 : Nat) : Int) ≤ (C : Int) * (ieDen n t : Int)) :
  balancedDirectProb β n t ≤ (C : Rat) / ((2 ^ 192 : Nat) : Rat):=by
 rw [directRoot_balanced_avg_eq_ie]
 have hden : (0 : Rat) < (ieDen n t : Rat):=by
  have hp:=ieDen_pos n t
  exact_mod_cast hp
 have hq : (0 : Rat) < ((2 ^ 192 : Nat) : Rat):=by decide
 have hmul : (ieSum β n t : Rat) * ((2 ^ 192 : Nat) : Rat) ≤ (C : Rat) * (ieDen n t : Rat):=by
  have hcast : ((ieSum β n t * ((2 ^ 192 : Nat) : Int) : Int) : Rat) ≤
    (((C : Int) * (ieDen n t : Int) : Int) : Rat) :=
   Rat.intCast_le_intCast.mpr h
  simpa only [Rat.intCast_mul,Rat.intCast_natCast] using hcast
 rw [Rat.div_def,Rat.div_def]
 have hinv1 : (0 : Rat) < (ieDen n t : Rat)⁻¹ := Rat.inv_pos.mpr hden
 have hinv2 : (0 : Rat) < ((2 ^ 192 : Nat) : Rat)⁻¹ := Rat.inv_pos.mpr hq
 have hstep1:=Rat.mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt hinv1)
 have hstep2:=Rat.mul_le_mul_of_nonneg_right hstep1 (Rat.le_of_lt hinv2)
 have hne1 : (ieDen n t : Rat) ≠ 0:=fun hz=>by rw [hz] at hden; exact (by decide : ¬ ((0 : Rat) < 0)) hden
 have hne2 : ((2 ^ 192 : Nat) : Rat) ≠ 0:=by decide
 have hl : (ieSum β n t : Rat) * ((2 ^ 192 : Nat) : Rat) * (ieDen n t : Rat)⁻¹ * ((2 ^ 192 : Nat) : Rat)⁻¹ =
   (ieSum β n t : Rat) * (ieDen n t : Rat)⁻¹ := by
  have hc:=Rat.mul_inv_cancel ((2 ^ 192 : Nat) : Rat) hne2
  grind
 have hr : (C : Rat) * (ieDen n t : Rat) * (ieDen n t : Rat)⁻¹ * ((2 ^ 192 : Nat) : Rat)⁻¹ =
   (C : Rat) * ((2 ^ 192 : Nat) : Rat)⁻¹ := by
  have hc:=Rat.mul_inv_cancel (ieDen n t : Rat) hne1
  grind
 rw [hl,hr] at hstep2
 exact hstep2
end A156.RootProj
end
end
section
namespace A156.RootProj
open A156.GuardedRoots A156.Fts A156.Accepted
def countGeBooks (g : Fin 2) (d : Nat) (u : Nat→ Nat) : Nat :=
 ((List.finRange 3264).filter fun r =>
  (List.range d).all fun i=>decide (u i ≤ A156.Close.books.roots g r i)).length
private theorem books_roots_eq_rootWord (g : Fin 2) (r : Fin 3264) (i : Nat) :
  A156.Close.books.roots g r i=(rootWord g.val r.val).getD i 0:=rfl
private theorem allLe_iff_forall {a b : List Nat} (hlen : a.length=b.length) :
    allLe a b=true ↔ ∀ i < a.length,a.getD i 0 ≤ b.getD i 0:=by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil=>simp [allLe]
    | cons _ _=>simp at hlen
  | cons x xs ih =>
    cases b with
    | nil=>simp at hlen
    | cons y ys =>
      simp only [List.length_cons] at hlen ⊢
      have hl : xs.length=ys.length:=by omega
      simp only [allLe,Bool.and_eq_true,decide_eq_true_eq,ih hl]
      constructor
      · rintro ⟨hxy,hrest⟩ i hi
        cases i with
        | zero=>simpa using hxy
        | succ i' => exact hrest i' (by omega)
      · intro hall
        refine ⟨by simpa using hall 0 (by omega), fun i' hi' => ?_⟩
        exact hall (i' + 1) (by omega)
private theorem suffSum_histOf_eq_filter (k : Nat) (ws : List (List Nat))
  (hws : ∀ w ∈ ws,ValidCoord k w) (u : List Nat) :
  suffSum k (histOf ws) u=(ws.filter fun w=>allLe u w).length:=by
 have h1 : suffSum k (histOf ws) u =
   boxSum k (fun v=>histOf ws v * (if allLe u v then 1 else 0)):=by
  unfold suffSum
  apply boxSum_congr k
  intro v _
  cases allLe u v <;> simp
 rw [h1,boxSum_mul_histOf k ws hws]
 clear h1 hws
 induction ws with
 | nil=>rfl
 | cons w ws ih =>
  simp only [List.map_cons,List.sum_cons,List.filter_cons,ih]
  cases allLe u w <;> simp [Nat.add_comm]
private theorem proj_prefix_getD (d : Nat) (w : List Nat) (i : Nat) (hi : i < d) :
  (proj (List.range d) w).getD i 0=w.getD i 0:=by
 unfold proj
 have hlen : i < (List.range d).length:=by simp [hi]
 have hget : ((List.range d).map fun j=>w.getD j 0).getD i 0 =
   w.getD ((List.range d)[i]'hlen) 0:=by
  simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hlen]
 rw [hget,List.getElem_range]
private theorem proj_prefix_length (d : Nat) (w : List Nat) :
  (proj (List.range d) w).length=d:=by
 simp [proj]
private theorem bookList_proj_valid (g : Fin 2) (k : Nat) (hk : k + 1 ≤ 6) :
  ∀ w ∈ (bookList g).map (proj (List.range (k + 1))),ValidCoord k w:=by
 intro w hw
 rw [List.mem_map] at hw
 obtain ⟨v,hv,rfl⟩:=hw
 obtain ⟨_,_,hbd⟩:=bookList_mem_spec hv
 refine ⟨proj_prefix_length (k + 1) v,fun x hx => ?_⟩
 rw [proj,List.mem_map] at hx
 obtain ⟨j,hj,rfl⟩:=hx
 rw [List.mem_range] at hj
 exact hbd j (by omega)
private theorem bookList_proj_zeroAbove (g : Fin 2) (k : Nat) (hk : k + 1 ≤ 6) :
   ZeroAbove 17 k (histOf ((bookList g).map (proj (List.range (k + 1))))):=by
 intro u hu hgt
 unfold histOf
 rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
 intro w hw
 rw [List.mem_map] at hw
 obtain ⟨v,hv,rfl⟩:=hw
 obtain ⟨hvlen,hvsum,_⟩:=bookList_mem_spec hv
 intro hbeq
 have heq : proj (List.range (k + 1)) v=u:=of_decide_eq_true (by simpa using hbeq)
 have hle : (proj (List.range (k + 1)) v).sum ≤ v.sum:=by
   have haux : ∀ (m : Nat) (xs : List Nat),m ≤ xs.length→ (proj (List.range m) xs).sum ≤ xs.sum:=by
     intro m
     induction m with
     | zero=>intro xs _; simp [proj]
     | succ m ihm =>
       intro xs hml
       cases xs with
       | nil=>simp at hml
       | cons x xs' =>
         have hrange : List.range (m + 1)=0 :: (List.range m).map (· + 1):=by
           simpa using (List.range_succ_eq_map (n:=m))
         have hproj : proj (List.range (m + 1)) (x :: xs') = x :: proj (List.range m) xs' := by
           unfold proj
           rw [hrange,List.map_cons,List.map_map]
           rfl
         rw [hproj,List.sum_cons,List.sum_cons]
         have := ihm xs' (by simp at hml; omega)
         omega
   exact haux (k + 1) v (by omega)
 rw [heq] at hle
 omega
private theorem bookList_proj_boxSum (g : Fin 2) (k : Nat) (hk : k + 1 ≤ 6) :
  boxSum k (histOf ((bookList g).map (proj (List.range (k + 1))))) < B:=by
 have hws:=bookList_proj_valid g k hk
 have hsum : boxSum k (histOf ((bookList g).map (proj (List.range (k + 1))))) =
   ((bookList g).map (proj (List.range (k + 1)))).length:=by
  have hmul:=boxSum_mul_histOf k ((bookList g).map (proj (List.range (k + 1)))) hws (fun _=>1)
  have h1 : boxSum k (fun u=>histOf ((bookList g).map (proj (List.range (k + 1)))) u * 1) =
    boxSum k (histOf ((bookList g).map (proj (List.range (k + 1))))) :=
   boxSum_congr k fun _ _=>Nat.mul_one _
  rw [← h1,hmul]
  have hones : ∀ (xs : List (List Nat)),(xs.map fun _=>(1 : Nat)).sum=xs.length:=by
   intro xs; induction xs with | nil=>rfl | cons _ xs ih=>simp [ih,Nat.add_comm]
  exact hones _
 rw [hsum,List.length_map,bookList_length]
 decide
private theorem countGeBooks_eq_suffSum (g : Fin 2) (k : Nat) (hk : k + 1 ≤ 6) (u : Nat→ Nat)
   (_hubd : ∀ i < k + 1,u i ≤ 10) :
   let uL:=(List.range (k + 1)).map u
   countGeBooks g (k + 1) u =
     suffSum k (histOf ((bookList g).map (proj (List.range (k + 1))))) uL:=by
 intro uL
 rw [suffSum_histOf_eq_filter k _ (bookList_proj_valid g k hk) uL]
 unfold countGeBooks
 rw [bookList_eq,List.map_map,list_filter_map,List.length_map]
 congr 1
 apply List.filter_congr
 intro r _
 dsimp only [Function.comp]
 apply Bool.eq_iff_iff.mpr
 simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq]
 have hlen : uL.length=(proj (List.range (k + 1)) (rootWord g.val r.val)).length:=by
   simp [uL,proj_prefix_length]
 rw [allLe_iff_forall hlen]
 have hul : uL.length=k + 1:=by simp [uL]
 rw [hul]
 constructor
 · intro hall i hi
   have hget : uL.getD i 0=u i:=by
     have hlt : i < (List.range (k + 1)).length:=by simp [hi]
     simp [uL,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hlt]
   rw [hget,proj_prefix_getD (k + 1) _ i hi,← books_roots_eq_rootWord]
   exact hall i hi
 · intro hall i hi
   have hget : uL.getD i 0=u i:=by
     have hlt : i < (List.range (k + 1)).length:=by simp [hi]
     simp [uL,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hlt]
   rw [books_roots_eq_rootWord,← proj_prefix_getD (k + 1) (rootWord g.val r.val) i hi,← hget]
   exact hall i hi
private theorem countGeBooks_eq_zero_of_gt10 (g : Fin 2) (d : Nat) (hd : d ≤ 6) (u : Nat→ Nat)
  {i : Nat} (hi : i < d) (hgt : 10 < u i) :
  countGeBooks g d u=0:=by
 unfold countGeBooks
 rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
 intro r _ hall
 rw [List.all_eq_true] at hall
 have hle : u i ≤ A156.Close.books.roots g r i :=
  of_decide_eq_true (hall i (List.mem_range.mpr hi))
 rw [books_roots_eq_rootWord] at hle
 have hbd:=(rootWord_spec g.val r).2.2.2 i (by omega)
 have hcap := rootCap_bounds i
 omega
private theorem range1_eq : List.range 1=[0]:=by decide
private theorem range2_eq : List.range 2=[0,1]:=by decide
private theorem range3_eq : List.range 3=[0,1,2]:=by decide
private theorem range4_eq : List.range 4=[0,1,2,3]:=by decide
private theorem sem_hist4 (g : Fin 2) :
  Sem (hist4 g) (histOf ((bookList g).map (proj [0,1,2,3]))):=by
 unfold hist4
 rw [fastBook_eq]
 have hvalid : ∀ w ∈ (bookList g).map (proj [0,1,2,3]),ValidCoord 3 w:=by
  rw [← range4_eq]
  exact bookList_proj_valid g 3 (by decide)
 have hlen : ((bookList g).map (proj [0,1,2,3])).length < B:=by
  rw [List.length_map,bookList_length]; decide
 exact sem_buildHist 3 _ hvalid hlen
private theorem list_eq_five {a b c d e a' b' c' d' e' : Nat}
    (h : [a,b,c,d,e]=[a',b',c',d',e']) :
    b = b' ∧ c = c' ∧ d = d' ∧ e = e' := by
  injection h with _ h1
  injection h1 with hb h2
  injection h2 with hc h3
  injection h3 with hd h4
  injection h4 with he _
  exact ⟨hb,hc,hd,he⟩
private theorem guard_bound_of_trees (g0 g1 : Fin 2) (h4_0 h4_1 : DTree 3)
   (hh0 : Sem h4_0 (histOf ((bookList g0).map (proj [0,1,2,3]))))
   (hh1 : Sem h4_1 (histOf ((bookList g1).map (proj [0,1,2,3]))))
   (heval : evalGuardFrom4 h4_0 h4_1=[0,0,0,0,21])
   (d : Fin 5) (u : Nat→ Nat) :
   Int.natAbs ((countGeBooks g0 d.val u : Int) - (countGeBooks g1 d.val u : Int)) ≤
     guardBound d.val:=by
 rw [← natAbsDiff_eq_int]
 by_cases h0 : d.val=0
 · have hzero : ∀ g : Fin 2,countGeBooks g 0 u=3264:=by
     intro g
     unfold countGeBooks
     simp only [List.range_zero,List.all_nil]
     have hft : ∀ {α : Type} (xs : List α),(xs.filter fun _=>true)=xs:=by
       intro α xs; induction xs with | nil=>rfl | cons a xs ih=>simp [ih]
     rw [hft,List.length_finRange]
   rw [h0,hzero g0,hzero g1]
   decide
 · by_cases hbig : ∃ i < d.val,10 < u i
   · obtain ⟨i,hi,hgt⟩:=hbig
     rw [countGeBooks_eq_zero_of_gt10 g0 d.val (by omega) u hi hgt,
         countGeBooks_eq_zero_of_gt10 g1 d.val (by omega) u hi hgt]
     exact Nat.zero_le _
   · have hubd : ∀ i < d.val,u i ≤ 10:=by
       intro i hi
       by_cases h10 : u i ≤ 10
       · exact h10
       · exact False.elim (hbig ⟨i,hi,by omega⟩)
     obtain ⟨hb1,hb2,hb3,hb4⟩:=list_eq_five heval
     have hdc3 : dropCoord 3 [0,1,2,3]=[0,1,2]:=by decide
     have hdc2 : dropCoord 2 [0,1,2]=[0,1]:=by decide
     have hdc1 : dropCoord 1 [0,1]=[0]:=by decide
     have h3_0:=sem_dropAt_proj g0 2 3 [0,1,2,3] (by decide) (by decide) (by decide) hh0
     rw [hdc3] at h3_0
     have h3_1:=sem_dropAt_proj g1 2 3 [0,1,2,3] (by decide) (by decide) (by decide) hh1
     rw [hdc3] at h3_1
     have h2_0:=sem_dropAt_proj g0 1 2 [0,1,2] (by decide) (by decide) (by decide) h3_0
     rw [hdc2] at h2_0
     have h2_1:=sem_dropAt_proj g1 1 2 [0,1,2] (by decide) (by decide) (by decide) h3_1
     rw [hdc2] at h2_1
     have h1_0:=sem_dropAt_proj g0 0 1 [0,1] (by decide) (by decide) (by decide) h2_0
     rw [hdc1] at h1_0
     have h1_1:=sem_dropAt_proj g1 0 1 [0,1] (by decide) (by decide) (by decide) h2_1
     rw [hdc1] at h1_1
     have hc : d.val=1∨d.val=2∨d.val=3∨d.val=4:=by omega
     rcases hc with hd | hd | hd | hd
     · have hza0 := bookList_proj_zeroAbove g0 0 (by decide); rw [range1_eq] at hza0
       have hza1:=bookList_proj_zeroAbove g1 0 (by decide); rw [range1_eq] at hza1
       have hbs0:=bookList_proj_boxSum g0 0 (by decide); rw [range1_eq] at hbs0
       have hbs1:=bookList_proj_boxSum g1 0 (by decide); rw [range1_eq] at hbs1
       have hs0:=sem_suffixTree 0 17 h1_0 hza0 hbs0
       have hs1:=sem_suffixTree 0 17 h1_1 hza1 hbs1
       rw [hd] at hubd ⊢
       rw [countGeBooks_eq_suffSum g0 0 (by decide) u hubd,
           countGeBooks_eq_suffSum g1 0 (by decide) u hubd,range1_eq]
       have huV : ValidCoord 0 ([0].map u):=by
         refine ⟨by simp,fun x hx => ?_⟩
         simp at hx; subst hx; exact hubd 0 (by decide)
       exact Nat.le_trans (sem_maxDiffTree 0 hs0 hs1 _ huV) (by rw [hb1]; decide)
     · have hza0 := bookList_proj_zeroAbove g0 1 (by decide); rw [range2_eq] at hza0
       have hza1:=bookList_proj_zeroAbove g1 1 (by decide); rw [range2_eq] at hza1
       have hbs0:=bookList_proj_boxSum g0 1 (by decide); rw [range2_eq] at hbs0
       have hbs1:=bookList_proj_boxSum g1 1 (by decide); rw [range2_eq] at hbs1
       have hs0:=sem_suffixTree 1 17 h2_0 hza0 hbs0
       have hs1:=sem_suffixTree 1 17 h2_1 hza1 hbs1
       rw [hd] at hubd ⊢
       rw [countGeBooks_eq_suffSum g0 1 (by decide) u hubd,
           countGeBooks_eq_suffSum g1 1 (by decide) u hubd,range2_eq]
       have huV : ValidCoord 1 ([0,1].map u):=by
         refine ⟨by simp,fun x hx => ?_⟩
         simp at hx; rcases hx with rfl | rfl
         · exact hubd 0 (by decide)
         · exact hubd 1 (by decide)
       exact Nat.le_trans (sem_maxDiffTree 1 hs0 hs1 _ huV) (by rw [hb2]; decide)
     · have hza0 := bookList_proj_zeroAbove g0 2 (by decide); rw [range3_eq] at hza0
       have hza1:=bookList_proj_zeroAbove g1 2 (by decide); rw [range3_eq] at hza1
       have hbs0:=bookList_proj_boxSum g0 2 (by decide); rw [range3_eq] at hbs0
       have hbs1:=bookList_proj_boxSum g1 2 (by decide); rw [range3_eq] at hbs1
       have hs0:=sem_suffixTree 2 17 h3_0 hza0 hbs0
       have hs1:=sem_suffixTree 2 17 h3_1 hza1 hbs1
       rw [hd] at hubd ⊢
       rw [countGeBooks_eq_suffSum g0 2 (by decide) u hubd,
           countGeBooks_eq_suffSum g1 2 (by decide) u hubd,range3_eq]
       have huV : ValidCoord 2 ([0,1,2].map u):=by
         refine ⟨by simp,fun x hx => ?_⟩
         simp at hx; rcases hx with rfl | rfl | rfl
         · exact hubd 0 (by decide)
         · exact hubd 1 (by decide)
         · exact hubd 2 (by decide)
       exact Nat.le_trans (sem_maxDiffTree 2 hs0 hs1 _ huV) (by rw [hb3]; decide)
     · have hza0 := bookList_proj_zeroAbove g0 3 (by decide); rw [range4_eq] at hza0
       have hza1:=bookList_proj_zeroAbove g1 3 (by decide); rw [range4_eq] at hza1
       have hbs0:=bookList_proj_boxSum g0 3 (by decide); rw [range4_eq] at hbs0
       have hbs1:=bookList_proj_boxSum g1 3 (by decide); rw [range4_eq] at hbs1
       have hs0:=sem_suffixTree 3 17 hh0 hza0 hbs0
       have hs1:=sem_suffixTree 3 17 hh1 hza1 hbs1
       rw [hd] at hubd ⊢
       rw [countGeBooks_eq_suffSum g0 3 (by decide) u hubd,
           countGeBooks_eq_suffSum g1 3 (by decide) u hubd,range4_eq]
       have huV : ValidCoord 3 ([0,1,2,3].map u):=by
         refine ⟨by simp,fun x hx => ?_⟩
         simp at hx; rcases hx with rfl | rfl | rfl | rfl
         · exact hubd 0 (by decide)
         · exact hubd 1 (by decide)
         · exact hubd 2 (by decide)
         · exact hubd 3 (by decide)
       exact Nat.le_trans (sem_maxDiffTree 3 hs0 hs1 _ huV) (by rw [hb4]; decide)
private theorem guard_bound_gen (g0 g1 : Fin 2)
  (heval : evalGuardFrom4 (hist4 g0) (hist4 g1)=[0,0,0,0,21])
  (d : Fin 5) (u : Nat→ Nat) :
  Int.natAbs ((countGeBooks g0 d.val u : Int) - (countGeBooks g1 d.val u : Int)) ≤
   guardBound d.val :=
 guard_bound_of_trees g0 g1 (hist4 g0) (hist4 g1) (sem_hist4 g0) (sem_hist4 g1) heval d u
theorem guard_bound_ge (d : Fin 5) (u : Nat→ Nat) :
  Int.natAbs ((countGeBooks 0 d.val u : Int) - (countGeBooks 1 d.val u : Int)) ≤
   guardBound d.val :=
 guard_bound_gen 0 1 evalGuardBounds_eq d u
theorem countGeBooks_eq_forall (g : Fin 2) (d : Nat) (u : Nat→ Nat) :
  countGeBooks g d u =
   ((List.finRange 3264).filter fun r =>
    decide (∀ i,i < d→ u i ≤ A156.Close.books.roots g r i)).length:=by
 unfold countGeBooks
 congr 1
 apply List.filter_congr
 intro r _
 apply Bool.eq_iff_iff.mpr
 simp [List.all_eq_true,List.mem_range]
end A156.RootProj
end
section
noncomputable section
namespace A156.Root17.RootMiss
open A156.Partition A156.Tail A156.C4 A156.Accepted A156.Sampling A156.Three
open A156.Two A156.Geometry A156.U16Q17 A156.Episodes A156.Episodes.Window A156.Episodes.DirectRoot
open A156.RootProj A156.GuardedRoots A156.Fts A156.Bill17 A156.Root17.Hist1D
open scoped Classical
theorem cdf_nonneg (β : Books) (d : Nat) (g : Fin 2) (x : Fin 3264) :
  0 ≤ Window.cdf β d g x :=
 Mean.nonneg roots _
theorem cdf_le_one (β : Books) (d : Nat) (g : Fin 2) (x : Fin 3264) :
  Window.cdf β d g x ≤ 1:=by
 unfold Window.cdf Mean.prob
 apply Mean.upper
 intro y
 unfold ind
 split <;> decide +kernel
theorem rat_pow_nonneg {r : Rat} (hr : 0 ≤ r) : ∀ n : Nat,0 ≤ r ^ n
  | 0=>by rw [Rat.pow_zero]; decide +kernel
  | n + 1=>by rw [Rat.pow_succ]; exact Rat.mul_nonneg (rat_pow_nonneg hr n) hr
theorem rat_pow_antitone_unit {r : Rat} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∀ {m n : Nat},m ≤ n→ r ^ n ≤ r ^ m:=by
  intro m n hle
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero=>rw [Nat.add_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [← Nat.add_assoc,Rat.pow_succ]
    have hstep : r ^ (m + k) * r ≤ r ^ (m + k) * 1 :=
      Rat.mul_le_mul_of_nonneg_left h1 (rat_pow_nonneg h0 (m + k))
    rw [Rat.mul_one] at hstep
    exact Rat.le_trans hstep ih
theorem rate_antitone (β : Books) (d : Nat) (g : Fin 2) {m n : Nat} (hle : m ≤ n) :
    Window.rate β d n g ≤ Window.rate β d m g:=by
  unfold Window.rate
  apply roots.mono
  intro x
  exact rat_pow_antitone_unit (cdf_nonneg β d g x) (cdf_le_one β d g x) hle
theorem cap_antitone (β : Books) (d : Nat) {m n : Nat} (hle : m ≤ n) :
    Window.cap β d n ≤ Window.cap β d m:=by
  unfold Window.cap
  have h0:=rate_antitone β d 0 hle
  have h1:=rate_antitone β d 1 hle
  split <;> split <;> grind
private theorem hist1DTripleFast_eq (ws : List (List Nat)) (hlen : ∀ w ∈ ws,w.length=6) :
   hist1DTripleFast ws=(hist1DPack ws 3,hist1DPack ws 4,hist1DPack ws 5):=by
 have aux : ∀ (xs : List (List Nat)),(∀ w ∈ xs,w.length=6)→ ∀ (a3 a4 a5 : Nat),
     xs.foldl (fun (p3,p4,p5) w =>
       match w with
       | [_,_,_,x3,x4,x5]=>(p3 + powB x3,p4 + powB x4,p5 + powB x5)
       | _=>(p3,p4,p5)) (a3,a4,a5) =
     (xs.foldl (fun a w=>a + powB (w.getD 3 0)) a3,
      xs.foldl (fun a w=>a + powB (w.getD 4 0)) a4,
      xs.foldl (fun a w=>a + powB (w.getD 5 0)) a5):=by
   intro xs
   induction xs with
   | nil=>intro _ a3 a4 a5; rfl
   | cons w xs ih =>
     intro hxs a3 a4 a5
     have hw:=hxs w List.mem_cons_self
     have hrest : ∀ u ∈ xs,u.length=6:=fun u hu=>hxs u (List.mem_cons_of_mem _ hu)
     rcases w with _ | ⟨x0,_ | ⟨x1,_ | ⟨x2,_ | ⟨x3,_ | ⟨x4,_ | ⟨x5,_ | _⟩⟩⟩⟩⟩⟩ <;> simp at hw
     exact ih hrest _ _ _
 exact aux ws hlen 0 0 0
private theorem triple_proj_of_eq {x y : Nat × Nat × Nat} (h1 : x=y)
    {a3 a4 a5 b3 b4 b5 : Nat} (hx : x=(a3,a4,a5)) (hy : y=(b3,b4,b5)) :
    a3=b3∧a4=b4∧a5=b5:=by
  have h2 : (a3,a4,a5)=(b3,b4,b5):=hx.symm.trans (h1.trans hy)
  exact ⟨congrArg Prod.fst h2,congrArg (fun p=>p.2.1) h2,congrArg (fun p=>p.2.2) h2⟩
theorem hist1DPack_bookList_eq (g : Fin 2) (d : Nat) (hd : d=3∨d=4∨d=5) :
   hist1DPack (bookList g) d=litHist1D g d:=by
 have hlen : ∀ w ∈ bookList g,w.length=6:=fun w hw=>(bookList_mem_spec hw).1
 rw [← fastBook_eq g] at hlen ⊢
 have h01 : g=0∨g=1:=by omega
 rcases h01 with rfl | rfl
 · have ⟨h3,h4,h5⟩:=triple_proj_of_eq hist1DTriple_g0_verified
     (hist1DTripleFast_eq (fastBook 0) hlen) rfl
   rcases hd with rfl | rfl | rfl
   · exact h3
   · exact h4
   · exact h5
 · have ⟨h3,h4,h5⟩:=triple_proj_of_eq hist1DTriple_g1_verified
     (hist1DTripleFast_eq (fastBook 1) hlen) rfl
   rcases hd with rfl | rfl | rfl
   · exact h3
   · exact h4
   · exact h5
private theorem hist1DPack_eq_pack (ws : List (List Nat)) (d : Nat)
   (hbd : ∀ w ∈ ws,w.getD d 0 ≤ 10) :
   hist1DPack ws d =
     Pack (fun v=>(ws.filter fun w=>decide (w.getD d 0=v)).length):=by
 have hfold : hist1DPack ws d=(ws.map fun w=>powB (w.getD d 0)).sum:=by
   unfold hist1DPack
   have haux:=foldl_add_eq ws (fun w=>powB (w.getD d 0)) 0
   simpa using haux
 rw [hfold]
 clear hfold
 have hpack_add : ∀ (f : Nat→ Nat) (k : Nat),k ≤ 10→
     Pack (fun v=>if k=v then f v + 1 else f v)=powB k + Pack f:=by
   intro f k hk
   have hgen : ∀ (b : Nat→ Nat),
       (if k=0 then f 0 + 1 else f 0) * b 0 + (if k=1 then f 1 + 1 else f 1) * b 1 +
       (if k=2 then f 2 + 1 else f 2) * b 2 + (if k=3 then f 3 + 1 else f 3) * b 3 +
       (if k=4 then f 4 + 1 else f 4) * b 4 + (if k=5 then f 5 + 1 else f 5) * b 5 +
       (if k=6 then f 6 + 1 else f 6) * b 6 + (if k=7 then f 7 + 1 else f 7) * b 7 +
       (if k=8 then f 8 + 1 else f 8) * b 8 + (if k=9 then f 9 + 1 else f 9) * b 9 +
       (if k=10 then f 10 + 1 else f 10) * b 10 =
       b k + (f 0 * b 0 + f 1 * b 1 + f 2 * b 2 + f 3 * b 3 + f 4 * b 4 + f 5 * b 5 +
       f 6 * b 6 + f 7 * b 7 + f 8 * b 8 + f 9 * b 9 + f 10 * b 10):=by
     intro b
     have hcases : k=0∨k=1∨k=2∨k=3∨k=4∨k=5 ∨
         k=6∨k=7∨k=8∨k=9∨k=10:=by omega
     rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
       · simp only [Nat.reduceEqDiff,ite_true,ite_false,Nat.add_mul,Nat.one_mul]
         omega
   exact hgen powB
 induction ws with
 | nil =>
   simp [Pack]
 | cons w ws ih =>
   have hw : w.getD d 0 ≤ 10:=hbd w List.mem_cons_self
   have hws : ∀ u ∈ ws,u.getD d 0 ≤ 10:=fun u hu=>hbd u (List.mem_cons_of_mem _ hu)
   rw [List.map_cons,List.sum_cons,ih hws,← hpack_add _ (w.getD d 0) hw]
   congr 1; funext v
   rw [List.filter_cons]
   by_cases heq : w.getD d 0=v
   · rw [if_pos heq,decide_eq_true heq]; rfl
   · rw [if_neg heq,decide_eq_false heq]; rfl
def hist1DCount (g : Fin 2) (d v : Nat) : Nat :=
 unpack (litHist1D g d) v
theorem hist1DCount_eq_filter (g : Fin 2) (d : Nat) (hd : d=3∨d=4∨d=5)
  (v : Nat) (hv : v ≤ 10) :
  hist1DCount g d v =
   ((List.finRange 3264).filter fun r=>decide (Row17.books.roots g r d=v)).length:=by
 unfold hist1DCount
 rw [← hist1DPack_bookList_eq g d hd]
 have hbd : ∀ w ∈ bookList g,w.getD d 0 ≤ 10:=by
  intro w hw
  exact (bookList_mem_spec hw).2.2 d (by omega)
 rw [hist1DPack_eq_pack (bookList g) d hbd]
 have hlt : ∀ u ≤ 10,((bookList g).filter fun w=>decide (w.getD d 0=u)).length < B:=by
  intro u _
  have h1 : ((bookList g).filter fun w=>decide (w.getD d 0=u)).length ≤ (bookList g).length :=
   List.length_filter_le _ _
  rw [bookList_length] at h1
  unfold B; omega
 rw [unpack_pack _ hlt hv,bookList_eq g,list_filter_map,List.length_map]
 rfl
theorem cdf_row17_eq (g : Fin 2) (d : Nat) (hd : d=3∨d=4∨d=5) (x : Fin 3264) :
   Window.cdf Row17.books d g x =
     (pref11 (hist1DCount g d) (Row17.books.roots g x d) : Rat) / (3264 : Rat):=by
 unfold Window.cdf roots
 rw [uniform_prob_eq_count (by decide)]
 congr 1
 have hx_le : Row17.books.roots g x d ≤ 10:=by
   have hmem : rootWord g.val x.val ∈ bookList g:=by
     rw [bookList_eq g]
     exact List.mem_map.mpr ⟨x,List.mem_finRange x,rfl⟩
   exact (bookList_mem_spec hmem).2.2 d (by omega)
 have hfilter_eq :
     ((List.finRange 3264).filter fun y =>
       decide (Row17.books.roots g y d < Row17.books.roots g x d)).length =
     pref11 (hist1DCount g d) (Row17.books.roots g x d):=by
   rw [pref11_eq_sum (hist1DCount g d) hx_le]
   have hpart : ∀ (xs : List (Fin 3264)),
       (∀ y ∈ xs,Row17.books.roots g y d ≤ 10)→
       (xs.filter fun y=>decide (Row17.books.roots g y d < Row17.books.roots g x d)).length =
       ((List.range 11).map fun v =>
         if v < Row17.books.roots g x d then
           (xs.filter fun y=>decide (Row17.books.roots g y d=v)).length
         else 0).sum:=by
     intro xs hxs
     induction xs with
     | nil =>
       simp only [List.filter_nil,List.length_nil]
       have hz : ∀ ks : List Nat,(ks.map fun v=>if v < Row17.books.roots g x d then 0 else 0).sum=0:=by
         intro ks; induction ks with
         | nil=>rfl
         | cons k ks ihk=>rw [List.map_cons,List.sum_cons,ite_self,Nat.zero_add]; exact ihk
       exact (hz (List.range 11)).symm
     | cons y ys ih =>
       have hy : Row17.books.roots g y d ≤ 10:=hxs y List.mem_cons_self
       have hys : ∀ u ∈ ys,Row17.books.roots g u d ≤ 10:=fun u hu=>hxs u (List.mem_cons_of_mem _ hu)
       rw [List.filter_cons]
       have hsum_add : ∀ (ks : List Nat) (f1 f2 : Nat→ Nat),
           (ks.map fun v=>f1 v + f2 v).sum=(ks.map f1).sum + (ks.map f2).sum:=by
         intro ks f1 f2; induction ks with | nil=>rfl | cons k ks ihk=>simp only [List.map_cons,List.sum_cons,ihk]; omega
       have hstep :
           ((List.range 11).map fun v =>
             if v < Row17.books.roots g x d then
               ((y :: ys).filter fun u=>decide (Row17.books.roots g u d=v)).length
             else 0).sum =
           ((List.range 11).map fun v =>
             if v < Row17.books.roots g x d∧Row17.books.roots g y d=v then 1 else 0).sum +
           ((List.range 11).map fun v =>
             if v < Row17.books.roots g x d then
               (ys.filter fun u=>decide (Row17.books.roots g u d=v)).length
             else 0).sum:=by
         rw [← hsum_add]
         congr 1; apply List.map_congr_left; intro v _
         rw [List.filter_cons]
         by_cases hv : v < Row17.books.roots g x d <;> by_cases heq : Row17.books.roots g y d=v <;>
           simp [hv,heq,Nat.add_comm]
       rw [hstep,← ih hys]
       have hpick : ∀ (m a b : Nat),a < m→
           ((List.range m).map fun v=>if v < b∧a=v then 1 else 0).sum =
           if a < b then 1 else 0:=by
         intro m a b ham
         induction m with
         | zero=>omega
         | succ m ihm =>
           rw [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
           by_cases hlt : a < m
           · have hne : a ≠ m := by omega
             have h0 : (if m < b∧a=m then 1 else 0)=0:=if_neg (fun h=>hne h.2)
             rw [ihm hlt,h0,Nat.add_zero]
           · have heq : a = m := by omega
             subst heq
             have hz : ((List.range a).map fun v=>if v < b∧a=v then 1 else 0).sum=0:=by
               have aux : ∀ k ≤ a,((List.range k).map fun v=>if v < b∧a=v then 1 else 0).sum=0:=by
                 intro k hk; induction k with
                 | zero=>rfl
                 | succ k ihk =>
                   rw [List.range_succ,List.map_append,List.map_singleton,List.sum_append,
                       List.sum_singleton,ihk (by omega),if_neg (by omega)]
               exact aux a (Nat.le_refl a)
             rw [hz,Nat.zero_add]
             by_cases hab : a < b <;> simp [hab]
       rw [hpick 11 (Row17.books.roots g y d) (Row17.books.roots g x d) (by omega)]
       by_cases hlt : Row17.books.roots g y d < Row17.books.roots g x d <;>
         simp [hlt,Nat.add_comm]
   have hall : ∀ y ∈ List.finRange 3264,Row17.books.roots g y d ≤ 10:=by
     intro y _
     have hmem : rootWord g.val y.val ∈ bookList g:=by
       rw [bookList_eq g]; exact List.mem_map.mpr ⟨y,List.mem_finRange y,rfl⟩
     exact (bookList_mem_spec hmem).2.2 d (by omega)
   rw [hpart (List.finRange 3264) hall]
   congr 1; apply List.map_congr_left; intro v hv
   have hv10 : v ≤ 10:=by have:=List.mem_range.mp hv; omega
   by_cases hlt : v < Row17.books.roots g x d
   · rw [if_pos hlt,if_pos hlt,hist1DCount_eq_filter g d hd v hv10]
   · rw [if_neg hlt,if_neg hlt]
 congr 1
 rw [← hfilter_eq]
 congr 1
 apply List.filter_congr
 intro y _
 apply Bool.eq_iff_iff.mpr
 simp
def exactRateNum (g : Fin 2) (d n : Nat) : Nat :=
 sum11 (fun v=>hist1DCount g d v * (pref11 (hist1DCount g d) v) ^ n)
private theorem ratSum_map_natCast {α : Type} (xs : List α) (f : α → Nat) :
    ratSum (xs.map fun x=>(f x : Rat))=((xs.map f).sum : Rat):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.map_cons,ratSum,List.sum_cons,ih,Rat.natCast_add]
theorem rate_row17_eq_exact (g : Fin 2) (d n : Nat) (hd : d=3∨d=4∨d=5) :
   Window.rate Row17.books d n g =
     (exactRateNum g d n : Rat) / ((3264 ^ (n + 1) : Nat) : Rat):=by
 unfold Window.rate
 have hcong : ∀ x : Fin 3264,
     Window.cdf Row17.books d g x ^ n =
     ((pref11 (hist1DCount g d) (Row17.books.roots g x d) ^ n : Nat) : Rat) /
       ((3264 ^ n : Nat) : Rat):=by
   intro x
   rw [cdf_row17_eq g d hd x]
   have hpow_div : ∀ (a b : Nat) (k : Nat),((a : Rat) / (b : Rat)) ^ k =
       ((a ^ k : Nat) : Rat) / ((b ^ k : Nat) : Rat):=by
     intro a b k
     induction k with
     | zero=>simp [Rat.pow_zero]; grind
     | succ k ih =>
       rw [Rat.pow_succ,ih,Nat.pow_succ,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_mul]
       rw [Rat.div_def,Rat.div_def,Rat.div_def]
       by_cases hb : (b : Rat)=0
       · simp [hb]
       · by_cases hbk : ((b ^ k : Nat) : Rat)=0
         · simp [hbk]
         · rw [rat_inv_mul hbk hb]; grind
   exact hpow_div _ 3264 n
 rw [roots.cong hcong]
 change (3264 : Rat)⁻¹ * ratSum ((List.finRange 3264).map fun x =>
     ((pref11 (hist1DCount g d) (Row17.books.roots g x d) ^ n : Nat) : Rat) *
       ((3264 ^ n : Nat) : Rat)⁻¹)=_
 have hpull : ratSum ((List.finRange 3264).map fun x =>
     ((pref11 (hist1DCount g d) (Row17.books.roots g x d) ^ n : Nat) : Rat) *
       ((3264 ^ n : Nat) : Rat)⁻¹) =
     ratSum ((List.finRange 3264).map fun x =>
       ((pref11 (hist1DCount g d) (Row17.books.roots g x d) ^ n : Nat) : Rat)) *
       ((3264 ^ n : Nat) : Rat)⁻¹ := by
   have aux : ∀ (xs : List (Fin 3264)) (f : Fin 3264→ Rat) (c : Rat),
       ratSum (xs.map fun x=>f x * c)=ratSum (xs.map f) * c:=by
     intro xs f c; induction xs with | nil=>simp [ratSum] | cons x xs ih=>simp [ratSum,ih,Rat.add_mul]
   exact aux _ _ _
 rw [hpull,ratSum_map_natCast]
 have hgroup : ((List.finRange 3264).map fun x =>
     pref11 (hist1DCount g d) (Row17.books.roots g x d) ^ n).sum=exactRateNum g d n:=by
   unfold exactRateNum
   rw [sum11_eq_range]
   have haux : ∀ (xs : List (Fin 3264)) (F : Nat→ Nat),
       (∀ y ∈ xs,Row17.books.roots g y d ≤ 10)→
       (xs.map fun y=>F (Row17.books.roots g y d)).sum =
       ((List.range 11).map fun v =>
         (xs.filter fun y=>decide (Row17.books.roots g y d=v)).length * F v).sum:=by
     intro xs F hxs
     induction xs with
     | nil =>
       simp only [List.map_nil,List.sum_nil,List.filter_nil,List.length_nil,Nat.zero_mul]
       have hz : ∀ ks : List Nat,(ks.map fun _=>(0 : Nat)).sum=0:=by
         intro ks; induction ks with | nil=>rfl | cons k ks ihk=>simp [ihk]
       exact (hz (List.range 11)).symm
     | cons y ys ih =>
       have hy:=hxs y List.mem_cons_self
       have hys : ∀ u ∈ ys,Row17.books.roots g u d ≤ 10:=fun u hu=>hxs u (List.mem_cons_of_mem _ hu)
       rw [List.map_cons,List.sum_cons,ih hys]
       have hsum_add : ∀ (ks : List Nat) (f1 f2 : Nat→ Nat),
           (ks.map fun v=>f1 v + f2 v).sum=(ks.map f1).sum + (ks.map f2).sum:=by
         intro ks f1 f2; induction ks with | nil=>rfl | cons k ks ihk=>simp only [List.map_cons,List.sum_cons,ihk]; omega
       have hstep :
           ((List.range 11).map fun v =>
             ((y :: ys).filter fun u=>decide (Row17.books.roots g u d=v)).length * F v).sum =
           ((List.range 11).map fun v =>
             if Row17.books.roots g y d=v then F v else 0).sum +
           ((List.range 11).map fun v =>
             (ys.filter fun u=>decide (Row17.books.roots g u d=v)).length * F v).sum:=by
         rw [← hsum_add]
         congr 1; apply List.map_congr_left; intro v _
         rw [List.filter_cons]
         by_cases heq : Row17.books.roots g y d=v
         · simp [heq,Nat.add_mul,Nat.add_comm]
         · simp [heq]
       rw [hstep]
       have hpick : ∀ (m a : Nat),a < m→
           ((List.range m).map fun v=>if a=v then F v else 0).sum=F a:=by
         intro m a ham
         induction m with
         | zero=>omega
         | succ m ihm =>
           rw [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton]
           by_cases hlt : a < m
           · rw [ihm hlt,if_neg (by omega),Nat.add_zero]
           · have heq : a = m := by omega
             subst heq
             have hz : ((List.range a).map fun v=>if a=v then F v else 0).sum=0:=by
               have aux : ∀ k ≤ a,((List.range k).map fun v=>if a=v then F v else 0).sum=0:=by
                 intro k hk; induction k with
                 | zero=>rfl
                 | succ k ihk =>
                   rw [List.range_succ,List.map_append,List.map_singleton,List.sum_append,
                       List.sum_singleton,ihk (by omega),if_neg (by omega)]
               exact aux a (Nat.le_refl a)
             rw [hz,Nat.zero_add,if_pos rfl]
       rw [hpick 11 (Row17.books.roots g y d) (by omega)]
   have hall : ∀ y ∈ List.finRange 3264,Row17.books.roots g y d ≤ 10:=by
     intro y _
     have hmem : rootWord g.val y.val ∈ bookList g:=by
       rw [bookList_eq g]; exact List.mem_map.mpr ⟨y,List.mem_finRange y,rfl⟩
     exact (bookList_mem_spec hmem).2.2 d (by omega)
   rw [haux (List.finRange 3264) (fun v=>pref11 (hist1DCount g d) v ^ n) hall]
   congr 1; apply List.map_congr_left; intro v hv
   have hv10 : v ≤ 10:=by have:=List.mem_range.mp hv; omega
   rw [hist1DCount_eq_filter g d hd v hv10]
 rw [hgroup]
 rw [Nat.pow_succ,Rat.natCast_mul,Rat.div_def]
 have h1 : ((3264 ^ n : Nat) : Rat) ≠ 0:=rat_nat_ne_zero (Nat.pow_pos (by decide))
 have h2 : ((3264 : Nat) : Rat) ≠ 0:=by decide
 rw [rat_inv_mul h1 h2]
 grind
theorem cap_row17_le_of_nat (d n num den : Nat) (hd : d=3∨d=4∨d=5) (hden : 0 < den)
   (h0 : exactRateNum 0 d n * den ≤ num * 3264 ^ (n + 1))
   (h1 : exactRateNum 1 d n * den ≤ num * 3264 ^ (n + 1)) :
   Window.cap Row17.books d n ≤ (num : Rat) / (den : Rat):=by
 unfold Window.cap
 have hr0 : Window.rate Row17.books d n 0 ≤ (num : Rat) / (den : Rat):=by
   rw [rate_row17_eq_exact 0 d n hd]
   exact rat_div_le_div_of_mul_le (Nat.pow_pos (by decide)) hden h0
 have hr1 : Window.rate Row17.books d n 1 ≤ (num : Rat) / (den : Rat):=by
   rw [rate_row17_eq_exact 1 d n hd]
   exact rat_div_le_div_of_mul_le (Nat.pow_pos (by decide)) hden h1
 split
 · exact hr1
 · exact hr0
theorem cap_row17_ge6_le (d n : Nat) (hd : d=3∨d=4∨d=5) (hn : 6 ≤ n) :
   Window.cap Row17.books d n ≤ (11686 : Rat) / (100000 : Rat):=by
 refine Rat.le_trans (cap_antitone Row17.books d hn) ?_
 apply cap_row17_le_of_nat d 6 11686 100000 hd (by decide)
 · rcases hd with rfl | rfl | rfl <;> decide +kernel
 · rcases hd with rfl | rfl | rfl <;> decide +kernel
def nonWinCount (d : Nat) : Nat:=63 - 2 ^ (5 - d)
def nonWinBuckets (d : Nat) : List (Fin 63) :=
 (List.finRange 63).filter fun b=>decide ((bucketDiv b).val ≠ d)
theorem nonWinBuckets_length (d : Nat) (hd : d=3∨d=4∨d=5) :
  (nonWinBuckets d).length=nonWinCount d:=by
 rcases hd with rfl | rfl | rfl <;> decide +kernel
theorem nonWinCount_pos (d : Nat) (hd : d=3∨d=4∨d=5) :
  0 < nonWinCount d:=by
 rcases hd with rfl | rfl | rfl <;> decide
def uniformNonWin (d : Nat) (hd : d=3∨d=4∨d=5) : Mean (Fin 63) where
 run f:=((nonWinCount d : Rat)⁻¹) * ratSum ((nonWinBuckets d).map f)
 const c:=by
   have hlen:=nonWinBuckets_length d hd
   have hpos:=nonWinCount_pos d hd
   have hne : (nonWinCount d : Rat) ≠ 0:=rat_nat_ne_zero hpos
   have hconst : ∀ (xs : List (Fin 63)),ratSum (xs.map fun _=>c)=(xs.length : Rat) * c:=by
     intro xs; induction xs with
     | nil=>simp [ratSum]
     | cons _ xs ih=>simp only [List.map_cons,ratSum,List.length_cons,ih,Rat.natCast_add]; grind
   rw [hconst,hlen]
   calc (nonWinCount d : Rat)⁻¹ * ((nonWinCount d : Rat) * c)
     _=((nonWinCount d : Rat)⁻¹ * (nonWinCount d : Rat)) * c:=by grind
     _=1 * c:=by rw [Rat.inv_mul_cancel _ hne]
     _=c:=Rat.one_mul c
 add f g:=by
   have hadd : ∀ (xs : List (Fin 63)),
       ratSum (xs.map fun x=>f x + g x)=ratSum (xs.map f) + ratSum (xs.map g):=by
     intro xs; induction xs with
     | nil=>exact (Rat.add_zero 0).symm
     | cons x xs ih=>simp only [List.map_cons,ratSum,ih]; grind
   rw [hadd,Rat.mul_add]
 scale c f:=by
   rw [ratSum_scale_left]; grind
 mono {f g} h:=by
   have hinv : (0 : Rat) ≤ (nonWinCount d : Rat)⁻¹ :=
     rat_inv_nonneg_of_nonneg Rat.natCast_nonneg
   refine Rat.mul_le_mul_of_nonneg_left ?_ hinv
   have hle : ∀ (xs : List (Fin 63)),ratSum (xs.map f) ≤ ratSum (xs.map g):=by
     intro xs; induction xs with
     | nil=>exact Rat.le_refl
     | cons x xs ih =>
       simp only [List.map_cons,ratSum]
       have hx:=h x
       grind
   exact hle (nonWinBuckets d)
def countBMiss (β : Books) (g : Fin 2) (x : Fin 3264) (d mask : Nat) : Nat :=
 ((List.finRange 6).map fun i =>
  if i.val=d∨hasBit mask i.val=true then 0
  else
   wSame i.val * countStrict β g g x (maskBelow mask i.val) +
   wOpp i.val * countStrict β g (oppositeColor g) x (maskBelow mask i.val)).sum
def missIeDen (d n t : Nat) : Nat :=
 2 * 3264 ^ (n + 1) * (nonWinCount d * 3264) ^ t
theorem missIeDen_pos (d n t : Nat) (hd : d=3∨d=4∨d=5) :
  0 < missIeDen d n t:=by
 unfold missIeDen
 exact Nat.mul_pos
  (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  (Nat.pow_pos (Nat.mul_pos (nonWinCount_pos d hd) (by decide)))
def missGoodAt (β : Books) (g : Fin 2) (x : Fin 3264) (d : Nat) {n t : Nat}
    (ys : Fin n→ Fin 3264) (zs : Fin t→ Fin 63 × Fin 3264) : Prop :=
  (∀ i < d,digitHit β g x ys zs i) ∧
  (∀ k : Fin n,β.roots g (ys k) d < β.roots g x d)
def balancedMissProb (β : Books) (d n t : Nat) (hd : d=3∨d=4∨d=5) : Rat :=
 uniform2.run fun g =>
  roots.run fun x =>
   (roots.iid n).run fun ys =>
    ((Tail.joint (uniformNonWin d hd) roots).iid t).run fun zs =>
     ind (missGoodAt β g x d ys zs)
theorem balancedMissProb_le_one (β : Books) (d n t : Nat) (hd : d=3∨d=4∨d=5) :
  balancedMissProb β d n t hd ≤ 1:=by
 unfold balancedMissProb
 apply Mean.upper; intro g
 apply Mean.upper; intro x
 apply Mean.upper; intro ys
 apply Mean.upper; intro zs
 unfold ind; split <;> decide +kernel
private theorem nonWin_same_count (d : Nat) (hd : d=3∨d=4∨d=5) (i : Fin 6) :
  ((nonWinBuckets d).filter fun b=>bucketDiv b == i && !bucketFlip b).length =
   if i.val=d then 0 else wSame i.val:=by
 rcases hd with rfl | rfl | rfl <;> (revert i; decide +kernel)
private theorem nonWin_opp_count (d : Nat) (hd : d=3∨d=4∨d=5) (i : Fin 6) :
  ((nonWinBuckets d).filter fun b=>bucketDiv b == i && bucketFlip b).length =
   if i.val=d then 0 else wOpp i.val:=by
 rcases hd with rfl | rfl | rfl <;> (revert i; decide +kernel)
theorem otherMiss_nonWin_prob (β : Books) (g : Fin 2) (x : Fin 3264) (d : Nat)
   (hd : d=3∨d=4∨d=5) (mask : Nat) :
   (Tail.joint (uniformNonWin d hd) roots).prob (otherMiss β g x mask) =
     (countBMiss β g x d mask : Rat) / ((nonWinCount d * 3264 : Nat) : Rat):=by
 simp only [Mean.prob,Tail.joint,Mean.bind,Mean.point]
 have hinner : ∀ b : Fin 63,
     roots.run (fun y=>ind (otherMiss β g x mask (b,y))) =
       if hasBit mask (bucketDiv b).val then 0
       else (countStrict β g (bucketGuard g b) x (maskBelow mask (bucketDiv b).val) : Rat) / (3264 : Rat):=by
   intro b
   by_cases hb : hasBit mask (bucketDiv b).val=true
   · simp only [hb,ite_true]
     have h0 : ∀ y,ind (otherMiss β g x mask (b,y))=0:=by
       intro y; simp [ind,otherMiss,hb]
     rw [roots.cong h0,roots.const 0]
   · have hbf : hasBit mask (bucketDiv b).val=false:=by
       cases h : hasBit mask (bucketDiv b).val <;> simp_all
     simp only [hbf,Bool.false_eq_true,ite_false]
     have heq : ∀ y,ind (otherMiss β g x mask (b,y)) =
         ind (strictBelow β g (bucketGuard g b) x y (maskBelow mask (bucketDiv b).val)):=by
       intro y; simp [otherMiss,hbf]
     rw [roots.cong heq]
     exact uniform_prob_eq_count (by decide) _
 rw [(uniformNonWin d hd).cong hinner]
 change (nonWinCount d : Rat)⁻¹ * ratSum ((nonWinBuckets d).map fun b =>
   if hasBit mask (bucketDiv b).val then 0
   else (countStrict β g (bucketGuard g b) x (maskBelow mask (bucketDiv b).val) : Rat) / (3264 : Rat))=_
 let F : Fin 6 → Bool → Rat := fun i fl =>
   if hasBit mask i.val then 0
   else (countStrict β g (if fl then oppositeColor g else g) x (maskBelow mask i.val) : Rat) / (3264 : Rat)
 have hgroup : ∀ (xs : List (Fin 63)),
     ratSum (xs.map fun b=>F (bucketDiv b) (bucketFlip b)) =
     ratSum ((List.finRange 6).map fun i =>
       (((xs.filter fun b=>bucketDiv b == i && !bucketFlip b).length : Nat) : Rat) * F i false +
       (((xs.filter fun b=>bucketDiv b == i && bucketFlip b).length : Nat) : Rat) * F i true):=by
   intro xs
   induction xs with
   | nil =>
     simp only [List.map_nil,ratSum,List.filter_nil,List.length_nil]
     have hz : ∀ (ds : List (Fin 6)),
         ratSum (ds.map fun i=>((0 : Nat) : Rat) * F i false + ((0 : Nat) : Rat) * F i true)=0:=by
       intro ds; induction ds with
       | nil=>rfl
       | cons i ds ihd =>
         rw [List.map_cons,ratSum,show ((0 : Nat) : Rat)=0 from rfl,
             Rat.zero_mul,Rat.zero_mul,Rat.zero_add,Rat.zero_add]
         exact ihd
     exact (hz (List.finRange 6)).symm
   | cons b bs ih =>
     simp only [List.map_cons,ratSum,ih]
     have hstep : ∀ (ds : List (Fin 6)),
         ratSum (ds.map fun i =>
           ((((b :: bs).filter fun c=>bucketDiv c == i && !bucketFlip c).length : Nat) : Rat) * F i false +
           ((((b :: bs).filter fun c=>bucketDiv c == i && bucketFlip c).length : Nat) : Rat) * F i true) =
         ratSum (ds.map fun i =>
           (if bucketDiv b == i && !bucketFlip b then F i false else 0) +
           (if bucketDiv b == i && bucketFlip b then F i true else 0)) +
         ratSum (ds.map fun i =>
           (((bs.filter fun c=>bucketDiv c == i && !bucketFlip c).length : Nat) : Rat) * F i false +
           (((bs.filter fun c=>bucketDiv c == i && bucketFlip c).length : Nat) : Rat) * F i true):=by
       intro ds
       induction ds with
       | nil=>exact (Rat.add_zero 0).symm
       | cons i ds ihd =>
         rw [List.map_cons,List.map_cons,List.map_cons,ratSum,ratSum,ratSum,ihd,
             List.filter_cons,List.filter_cons]
         cases h1 : (bucketDiv b == i && !bucketFlip b) <;>
           cases h2 : (bucketDiv b == i && bucketFlip b) <;>
           simp only [ite_true,ite_false,Bool.false_eq_true,List.length_cons,Rat.natCast_add] <;> grind
     rw [hstep]
     have hpick : ratSum ((List.finRange 6).map fun i =>
         (if bucketDiv b == i && !bucketFlip b then F i false else 0) +
         (if bucketDiv b == i && bucketFlip b then F i true else 0)) =
         F (bucketDiv b) (bucketFlip b):=by
       have hpick_gen : ∀ (G : Fin 6→ Bool→ Rat) (k : Fin 6) (fl : Bool),
           ratSum ((List.finRange 6).map fun i =>
             (if k == i && !fl then G i false else 0) +
             (if k == i && fl then G i true else 0))=G k fl:=by
         intro G k fl
         have h6 : List.finRange 6 = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩,
             ⟨3,by decide⟩,⟨4,by decide⟩,⟨5,by decide⟩]:=by decide
         rw [h6]
         rcases k with ⟨k,hk⟩
         have hcases : k=0∨k=1∨k=2∨k=3∨k=4∨k=5:=by omega
         rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> cases fl <;>
           simp [ratSum,Rat.add_zero,Rat.zero_add]
       exact hpick_gen F (bucketDiv b) (bucketFlip b)
     rw [hpick]
 have hF_eq : ratSum ((nonWinBuckets d).map fun b =>
     if hasBit mask (bucketDiv b).val then 0
     else (countStrict β g (bucketGuard g b) x (maskBelow mask (bucketDiv b).val) : Rat) / (3264 : Rat)) =
     ratSum ((nonWinBuckets d).map fun b=>F (bucketDiv b) (bucketFlip b)):=rfl
 rw [hF_eq,hgroup (nonWinBuckets d)]
 have hsum_eq : ratSum ((List.finRange 6).map fun i =>
     (((nonWinBuckets d).filter fun b=>bucketDiv b == i && !bucketFlip b).length : Rat) * F i false +
     (((nonWinBuckets d).filter fun b=>bucketDiv b == i && bucketFlip b).length : Rat) * F i true) =
     (countBMiss β g x d mask : Rat) * (3264 : Rat)⁻¹ := by
   unfold countBMiss
   rw [← ratSum_map_natCast]
   have hpull : ratSum ((List.finRange 6).map fun i =>
       ((if i.val=d∨hasBit mask i.val=true then 0
         else wSame i.val * countStrict β g g x (maskBelow mask i.val) +
              wOpp i.val * countStrict β g (oppositeColor g) x (maskBelow mask i.val) : Nat) : Rat)) * (3264 : Rat)⁻¹ =
     ratSum ((List.finRange 6).map fun i =>
       ((if i.val=d∨hasBit mask i.val=true then 0
         else wSame i.val * countStrict β g g x (maskBelow mask i.val) +
              wOpp i.val * countStrict β g (oppositeColor g) x (maskBelow mask i.val) : Nat) : Rat) * (3264 : Rat)⁻¹):=by
     have aux : ∀ (xs : List (Fin 6)) (f : Fin 6→ Rat) (c : Rat),
         ratSum (xs.map f) * c=ratSum (xs.map fun i=>f i * c):=by
       intro xs f c; induction xs with | nil=>simp [ratSum] | cons i xs ih=>simp [ratSum,ih,Rat.add_mul]
     exact aux _ _ _
   rw [hpull]
   congr 1; apply List.map_congr_left; intro i _
   rw [nonWin_same_count d hd i,nonWin_opp_count d hd i]
   by_cases hid : i.val=d
   · rw [if_pos hid,if_pos hid,if_pos (Or.inl hid),show ((0 : Nat) : Rat)=0 from rfl,
         Rat.zero_mul,Rat.zero_mul,Rat.zero_add,Rat.zero_mul]
   · by_cases hbit : hasBit mask i.val=true
     · rw [if_neg hid,if_neg hid,if_pos (Or.inr hbit),show ((0 : Nat) : Rat)=0 from rfl]
       simp only [F,hbit,ite_true,Rat.mul_zero,Rat.zero_mul,Rat.zero_add]
     · simp only [F,hid,hbit,or_self,ite_false,Bool.false_eq_true,Rat.natCast_add,
         Rat.natCast_mul,Rat.div_def]
       grind
 rw [hsum_eq,Rat.natCast_mul,Rat.div_def]
 have h1 : (nonWinCount d : Rat) ≠ 0:=rat_nat_ne_zero (nonWinCount_pos d hd)
 have h2 : ((3264 : Nat) : Rat) ≠ 0:=by decide
 rw [rat_inv_mul h1 h2]
 grind
private def missZipAdd (den a : Nat) : List Nat→ List Nat→ List Nat
 | x :: xs,y :: ys=>Nat.add (Nat.mul (Nat.sub den a) x) (Nat.mul a y) :: missZipAdd den a xs ys
 | _,_=>[]
def missMixStep (a : Nat) (ws : List Nat) : List Nat :=
 missZipAdd 1024000 a (ws ++ [0]) (0 :: ws)
def missMixWeightsAux (a : Nat) : Nat→ List Nat→ List Nat
 | 0,ws=>ws
 | rem + 1,ws=>missMixWeightsAux a rem (missMixStep a ws)
def missMixWeights (d len : Nat) : List Nat :=
 missMixWeightsAux (nonWinCount d * 2134) len [1]
def missMixDot (missTab : Nat→ Nat→ Nat→ Nat) (d n : Nat) : Nat→ List Nat→ Nat
 | _,[]=>0
 | idx,w :: ws =>
  let cell:=if idx < 15 then missTab d n idx else Nat.pow 2 192
  Nat.add (Nat.mul w cell) (missMixDot missTab d n (idx + 1) ws)
def rootMissFormula (missTab : Nat→ Nat→ Nat→ Nat) (d n : Nat) : Rat :=
 if 6 ≤ n then Window.cap Row17.books d n
 else
   let len:=Nat.sub 17 n
   let ws:=missMixWeights d len
   let vNum:=missMixDot missTab d n 0 ws
   let vDen:=Nat.mul (Nat.pow 2 192) (Nat.pow 1024000 len)
   let v : Rat:=(vNum : Rat) / (vDen : Rat)
   let corr : Rat :=
     ((Nat.mul (Nat.mul len 2134) A156.Bill17.guardEps : Nat) : Rat) /
     ((1024000 * 2 * 3264 : Nat) : Rat)
   min (Window.cap Row17.books d n) (v + corr)
theorem rootMissFormula_nonneg (missTab : Nat→ Nat→ Nat→ Nat) (d n : Nat) :
   0 ≤ rootMissFormula missTab d n:=by
 unfold rootMissFormula
 split
 · exact Window.cap_nonneg Row17.books d n
 · dsimp only
   change 0 ≤ if Window.cap Row17.books d n ≤ _ then Window.cap Row17.books d n else _
   split
   · exact Window.cap_nonneg Row17.books d n
   · exact rat_add_nonneg (rat_natCast_div_nonneg _ _) (rat_natCast_div_nonneg _ _)
end A156.Root17.RootMiss
end
end

