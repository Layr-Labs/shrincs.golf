-- SPDX-License-Identifier: Apache-2.0
import Std
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SheetReserve
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RepricingCoverage
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningBernstein
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 22000
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
section
namespace A156.Trace
variable {Q V R : Type}
inductive Plan (Q V R : Type) where
 | done (value : R)
 | ask (q : Q) (next : V→ Plan Q V R)
def play (h : Q→ V) : Plan Q V R→ List (Q × V) × R
 | .done r=>([],r)
 | .ask q k =>
  let tail:=play h (k (h q))
  ((q,h q) :: tail.1,tail.2)
theorem play_eq_iff (p : Plan Q V R) (h g : Q→ V) :
   play g p=play h p ↔ ∀ q ∈ (play h p).1.map Prod.fst,g q=h q:=by
 induction p with
 | done _=>simp [play]
 | ask x k ih =>
   by_cases he : g x=h x
   · simpa [play,he,Prod.ext_iff] using ih (h x)
   · simp [play,he]
def Fresh (p : Plan Q V R) (h : Q→ V) (x : Q) : Prop :=
 x ∉ (play h p).1.map Prod.fst
theorem repeated (p : Plan Q V R) {h g : Q→ V} (x : Q)
    (prefixEq : play g p=play h p) (mem : x ∈ (play h p).1.map Prod.fst) :
    g x=h x:=(play_eq_iff p h g).mp prefixEq x mem
variable [DecidableEq Q]
def put (h : Q→ V) (x : Q) (a : V) : Q→ V :=
 fun y ↦ if y=x then a else h y
theorem put_self (h : Q→ V) (x : Q) (a : V) :
  put h x a x=a:=by simp [put]
theorem put_cancel (h : Q→ V) (x : Q) (a : V) :
  put (put h x a) x (h x)=h:=by
 funext y
 by_cases hy : y=x <;> simp [put,hy]
theorem put_preserves (p : Plan Q V R) {h g : Q→ V} {x : Q} (a : V)
    (same : play g p=play h p) (free : Fresh p h x) :
    play (put g x a) p=play h p:=by
  apply (play_eq_iff p h _).mpr
  intro y hy
  have ne : y ≠ x:=fun e ↦ free (e ▸ hy)
  simpa [put,ne] using repeated p y same hy
def Rest (p : Plan Q V R) (h : Q→ V) (x : Q) :=
 {g : Q→ V // play g p=play h p∧g x=h x}
variable {p : Plan Q V R} {h : Q→ V} {x : Q} {n : Nat}
def plant (e : Fin n→ V) (w : Rest p h x × Fin n) : Q→ V :=
 put w.1.val x (e w.2)
theorem restore (e : Fin n→ V) (w : Rest p h x × Fin n) :
  put (plant e w) x (h x)=w.1.val:=by
 unfold plant
 simpa only [w.1.property.2] using put_cancel w.1.val x (e w.2)
theorem plant_injective (e : Fin n→ V) (inj : ∀ i j,e i=e j→ i=j)
   (a b : Rest p h x × Fin n) (eq : plant e a=plant e b) : a=b:=by
 apply Prod.ext
 · apply Subtype.ext
   rw [← restore e a,eq,restore]
 · apply inj
   simpa only [plant,put_self] using congrFun eq x
theorem plant_iff (e : Fin n→ V) (free : Fresh p h x) (g : Q→ V) :
   (play g p=play h p ∧ ∃ i,e i=g x) ↔
     ∃ w : Rest p h x × Fin n,plant e w=g:=by
 constructor
 · rintro ⟨same,i,he⟩
   let out : Rest p h x :=
     ⟨put g x (h x),put_preserves p _ same free,put_self _ _ _⟩
   refine ⟨(out,i),?_⟩
   change put (put g x (h x)) x (e i)=g
   rw [he,put_cancel]
 · rintro ⟨w,rfl⟩
   refine ⟨put_preserves p _ w.1.property.1 free,w.2,?_⟩
   exact (put_self _ _ _).symm
theorem lift_event (choose : List (Q × V) × R→ Q)
   (event : List (Q × V) × R→ V→ Prop)
   (free : Fresh p h (choose (play h p))) (selected : Prop) (e : Fin n→ V)
   (row : (∀ i j,e i=e j→ i=j) ∧
     (∀ a,event (play h p) a ↔ selected ∧ ∃ i,e i=a)) :
   (∀ u v : Rest p h (choose (play h p)) × Fin n,plant e u=plant e v→ u=v) ∧
   (∀ g,(play g p=play h p∧event (play g p) (g (choose (play g p)))) ↔
     selected ∧ ∃ w : Rest p h (choose (play h p)) × Fin n,plant e w=g):=by
 refine ⟨plant_injective e row.1,?_⟩
 intro g
 constructor
 · rintro ⟨same,ok⟩
   rw [same,row.2] at ok
   exact ⟨ok.1,(plant_iff e free g).mp ⟨same,ok.2⟩⟩
 · rintro ⟨sel,witness⟩
   obtain ⟨same,img⟩:=(plant_iff e free g).mpr witness
   refine ⟨same,?_⟩
   rw [same,row.2]
   exact ⟨sel,img⟩
end A156.Trace
end
section
noncomputable section
namespace A156.Frequency
open A156.Trace
open scoped Classical
variable {A Q V R : Type} {n : Nat}
def mass (xs : List A) (pred : A→ Prop) : Nat :=
 xs.countP fun x ↦ decide (pred x)
theorem mass_congr (xs : List A) (u v : A→ Prop) (same : ∀ a,u a ↔ v a) :
  mass xs u=mass xs v:=by
 rw [show u=v from funext fun a ↦ propext (same a)]
theorem mass_sum (xs : List A) (u v : A→ Prop) (dis : ∀ a,u a→ v a→ False) :
   mass xs (fun a ↦ u a∨v a)=mass xs u + mass xs v:=by
 induction xs with
 | nil=>simp [mass]
 | cons a xs ih =>
   simp only [mass,List.countP_cons] at *
   rw [ih]
   by_cases hu : u a
   · have hv : ¬ v a:=dis a hu
     simp [hu,hv]
     omega
   · simp [hu,Nat.add_assoc]
theorem count_fibers (xs : List A) (c : A→ Prop) (val : A→ V) (e : Fin n→ V)
  (inj : ∀ i j,e i=e j→ i=j)
  (k : Nat) (single : ∀ a,mass xs (fun t ↦ c t∧val t=a)=k) :
  mass xs (fun t ↦ c t ∧ ∃ i,e i=val t)=n*k:=by
 have count (l : List (Fin n)) (nodup : l.Nodup) :
   mass xs (fun t ↦ c t ∧ ∃ i ∈ l,e i=val t)=l.length*k:=by
  induction l with
  | nil=>simp [mass]
  | cons i l ih =>
   obtain ⟨ne,nd⟩:=List.nodup_cons.mp nodup
   let u:=fun t ↦ c t∧val t=e i
   let v:=fun t ↦ c t ∧ ∃ j ∈ l,e j=val t
   have dis : ∀ a,u a→ v a→ False:=by
    rintro a ⟨_,ha⟩ ⟨_,j,hj,he⟩
    exact ne (inj j i (he.trans ha) ▸ hj)
   calc
    _=mass xs (fun t ↦ u t∨v t):=by
     apply mass_congr
     intro t
     simp [u,v,and_or_left,eq_comm]
    _=_:=by
     rw [mass_sum xs u v dis]
     dsimp only [u,v]
     rw [single,ih nd,List.length_cons,Nat.succ_mul,Nat.add_comm]
 simpa using count (List.finRange n) (List.nodup_finRange n)
variable [DecidableEq Q] [DecidableEq V]
def flip (a b z : V) : V :=
 if z=a then b else if z=b then a else z
def swap (x : Q) (a b : V) (g : Q→ V) : Q→ V :=
 put g x (flip a b (g x))
theorem swap_involution (x : Q) (a b : V) (g : Q→ V) :
  swap x a b (swap x a b g)=g:=by
 have f : ∀ z,flip a b (flip a b z)=z:=by intro z; unfold flip; split <;> split <;> grind
 unfold swap
 rw [put_self,f,put_cancel]
def Balanced (xs : List (Q→ V)) (x : Q) : Prop :=
 ∀ a b,(xs.map (swap x a b)).Perm xs
theorem balanced_of_closed (xs : List (Q→ V)) (x : Q) (nd : xs.Nodup)
   (closed : ∀ g ∈ xs,∀ a,put g x a ∈ xs) : Balanced xs x:=by
 intro a b
 have back:=swap_involution x a b
 have nodup : (xs.map (swap x a b)).Nodup:=by
   apply List.Pairwise.map _ _ nd
   intro g z h e
   exact h (by rw [← back g,e,back])
 apply (List.perm_ext_iff_of_nodup nodup nd).mpr
 intro g
 rw [List.mem_map]
 constructor
 · rintro ⟨t,ht,rfl⟩
   exact closed t ht _
 · intro hg
   exact ⟨swap x a b g,closed g hg _,back g⟩
variable {p : Plan Q V R} {h : Q→ V} {x : Q} {xs : List (Q→ V)}
theorem fresh_balance (free : Fresh p h x) (unif : Balanced xs x) (a b : V) :
   mass xs (fun g ↦ play g p=play h p∧g x=a) =
   mass xs (fun g ↦ play g p=play h p∧g x=b):=by
 let c:=fun g ↦ play g p=play h p∧g x=a
 have e : mass (xs.map (swap x a b)) c=mass xs c :=
   List.Perm.countP_eq _ (unif a b)
 change mass xs c=_
 rw [← e,mass,List.countP_map]
 apply List.countP_congr
 intro g _
 simp only [Function.comp_apply,decide_eq_true_eq,c]
 have same : play (swap x a b g) p=play h p ↔ play g p=play h p:=by
   constructor
   · intro eq
     have undo : play (swap x a b (swap x a b g)) p=play h p :=
       put_preserves p _ eq free
     rwa [swap_involution] at undo
   · intro eq
     exact put_preserves p _ eq free
 rw [same]
 have ab : swap x a b g x=a ↔ g x=b:=by
   rw [swap,put_self]
   unfold flip
   split <;> grind
 exact and_congr_right (fun _ ↦ ab)
theorem fresh_event (choose : List (Q × V) × R→ Q)
   (event : List (Q × V) × R→ V→ Prop)
   (free : Fresh p h (choose (play h p))) (unif : Balanced xs (choose (play h p)))
   (selected : Prop) [Decidable selected] (e : Fin n→ V)
   (row : (∀ i j,e i=e j→ i=j) ∧
     (∀ a,event (play h p) a ↔ selected ∧ ∃ i,e i=a)) (v : V) :
   mass xs (fun g ↦ play g p=play h p∧event (play g p) (g (choose (play g p)))) =
     if selected then n * mass xs (fun g ↦ play g p=play h p∧g (choose (play h p))=v)
     else 0:=by
 have pre (g : Q→ V) :
     (play g p=play h p∧event (play g p) (g (choose (play g p)))) ↔
     (play g p=play h p∧(selected ∧ ∃ i,e i=g (choose (play h p)))):=by
   apply and_congr_right
   intro hg
   rw [hg,row.2]
 rw [mass_congr xs _ _ pre]
 by_cases sel : selected
 · simp only [sel,true_and,if_true]
   exact count_fibers xs _ (fun g ↦ g (choose (play h p))) e row.1 _
     (fun a ↦ fresh_balance free unif a v)
 · simp [sel,mass]
end A156.Frequency
end
end
section
noncomputable section
namespace A156.Factorial
open A156.Frequency
open scoped Classical
def fall (n : Nat) : Nat→ Nat
 | 0=>1
 | k+1=>(n-k)*fall n k
variable {A B : Type}
def words (us : List B) : Nat→ List (List B)
 | 0=>[[]]
 | k+1=>(words us k).flatMap fun D=>us.map (fun w=>w :: D)
theorem word_shape {us : List B} {D : List B} {k : Nat} (mem : D ∈ words us k) :
    D ⊆ us∧D.length=k:=by
  induction k generalizing D with
  | zero =>
    simp [words] at mem
    simp [mem]
  | succ k ih =>
    rw [words] at mem
    obtain ⟨tail,inTail,h⟩:=List.mem_flatMap.mp mem
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp h
    obtain ⟨sub,len⟩:=ih inTail
    exact ⟨List.cons_subset.mpr ⟨hw,sub⟩,by simp [len]⟩
private theorem constant_sum (xs : List A) (n : Nat) :
  (xs.map fun _=>n).sum=xs.length*n:=by
 induction xs with
 | nil=>simp
 | cons x xs ih =>
  rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
theorem words_length (us : List B) (k : Nat) : (words us k).length=us.length^k:=by
 induction k with
 | zero=>simp [words]
 | succ k ih =>
  simp only [words,List.length_flatMap,List.length_map,constant_sum,ih,Nat.pow_succ]
theorem member_mass {us D : List B} (nd : us.Nodup) (d : D.Nodup) (sub : D ⊆ us) :
    mass us (fun w=>w ∈ D)=D.length:=by
  rw [mass,List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ nd) d).mpr
  intro w
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h=>⟨sub h,h⟩⟩
theorem choices {us D : List B} (p : B→ Prop) (nd : us.Nodup) (d : D.Nodup)
    (sub : D ⊆ us) (yes : ∀ w ∈ D,p w) :
    mass us (fun w=>p w∧w ∉ D)=mass us p - D.length:=by
  have eq : mass us p=mass us (fun w=>(p w∧w ∉ D)∨w ∈ D):=by
    apply mass_congr
    intro w
    by_cases h : w ∈ D
    · simp [h,yes w h]
    simp [h]
  rw [eq,mass_sum _ _ _ (fun _ h e=>h.2 e),member_mass nd d sub,Nat.add_sub_cancel]
def All (p : B→ Prop) (D : List B) : Prop:=D.Nodup ∧ ∀ w ∈ D,p w
private theorem mass_map (us : List B) (f : B→ A) (p : A→ Prop) :
  mass (us.map f) p=mass us (fun w=>p (f w)):=by
 simp only [mass,List.countP_map,Function.comp_def]
private theorem next_word {us D : List B} (p : B→ Prop) (nd : us.Nodup) (sub : D ⊆ us) :
    mass (us.map fun w=>w::D) (All p)=if All p D then mass us p - D.length else 0:=by
  rw [mass_map]
  split
  · rename_i good
    rw [← choices p nd good.1 sub good.2]
    apply mass_congr
    intro w
    exact ⟨fun h=>⟨h.2 _ List.mem_cons_self,(List.nodup_cons.mp h.1).1⟩,
      fun h=>⟨List.nodup_cons.mpr ⟨h.2,good.1⟩,List.forall_mem_cons.mpr ⟨h.1,good.2⟩⟩⟩
  · rename_i bad
    have no (w : B) : ¬All p (w::D) :=
      fun yes=>bad ⟨(List.nodup_cons.mp yes.1).2,fun _ h=>yes.2 _ (List.mem_cons_of_mem _ h)⟩
    simp [mass,no]
private theorem count_step (us : List B) (k : Nat) (p : B→ Prop) (nd : us.Nodup)
  (ds : List (List B)) (ok : ∀ D ∈ ds,D ⊆ us∧D.length=k) :
  mass (ds.flatMap fun D=>us.map fun w=>w::D) (All p) =
   (mass us p - k)*mass ds (All p):=by
 induction ds with
 | nil=>simp [mass]
 | cons D ds ih =>
  obtain ⟨⟨sub,len⟩,tail⟩:=List.forall_mem_cons.mp ok
  have one:=next_word p nd sub
  rw [len] at one
  have many:=ih tail
  rw [List.flatMap_cons]
  simp only [mass,List.countP_append,List.countP_cons] at one many ⊢
  by_cases yes : All p D <;> simp [one,many,yes,Nat.mul_add,Nat.add_comm]
theorem exact_count (us : List B) (p : B→ Prop) (k : Nat) (nd : us.Nodup) :
  mass (words us k) (All p)=fall (mass us p) k:=by
 induction k with
 | zero=>simp [words,mass,All,fall]
 | succ k ih =>
  rw [fall,words,count_step us k p nd _ (fun _ h=>word_shape h),ih]
private theorem swap_one (x : A) (xs : List A) (ys : List B) (p : A→ B→ Prop) :
  (ys.map fun y=>mass (x::xs) (fun a=>p a y)).sum =
   mass ys (p x) + (ys.map fun y=>mass xs (fun a=>p a y)).sum:=by
 induction ys with
 | nil=>simp [mass]
 | cons y ys ih =>
  simp only [List.map_cons,List.sum_cons,ih]
  simp only [mass,List.countP_cons]
  omega
theorem swap (xs : List A) (ys : List B) (p : A→ B→ Prop) :
  (xs.map fun x=>mass ys (p x)).sum =
   (ys.map fun y=>mass xs (fun a=>p a y)).sum:=by
 induction xs with
 | nil=>simp [mass,constant_sum]
 | cons x xs ih =>
  rw [List.map_cons,List.sum_cons,ih,swap_one]
private theorem summed (ys : List B) (f : B→ Nat) (w b : Nat)
  (cap : ∀ y ∈ ys,w * f y ≤ b) :
  w * (ys.map f).sum ≤ b * ys.length:=by
 induction ys with
 | nil=>simp
 | cons y ys ih =>
  obtain ⟨one,tail⟩:=List.forall_mem_cons.mp cap
  rw [List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.mul_succ,Nat.add_comm]
  exact Nat.add_le_add (ih tail) one
theorem moment {A B : Type} (xs : List A) (us : List B) (p : A→ B→ Prop)
    (k r s : Nat) (nd : us.Nodup)
    (h : ∀ D : List B,D.Nodup→ D ⊆ us→ D.length=k→
      s^k * mass xs (fun x ↦ ∀ w ∈ D,p x w) ≤ r^k * xs.length) :
    s^k * (xs.map (fun x ↦ fall (mass us (p x)) k)).sum ≤
      (r*us.length)^k * xs.length:=by
  have eq : (xs.map fun x=>fall (mass us (p x)) k) =
      xs.map fun x=>mass (words us k) (All (p x)) :=
    List.map_congr_left fun x _=>(exact_count us (p x) k nd).symm
  rw [eq,swap xs (words us k) (fun x=>All (p x))]
  have bound (D) (mem : D ∈ words us k) :
      s^k * mass xs (fun x=>All (p x) D) ≤ r^k * xs.length:=by
    obtain ⟨sub,len⟩:=word_shape mem
    by_cases d : D.Nodup
    · simpa only [All,d,true_and] using h D d sub len
    simp [All,d,mass]
  refine Nat.le_trans (summed _ _ _ _ bound) ?_
  rw [words_length,Nat.mul_pow,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm xs.length]
  exact Nat.le_refl _
end A156.Factorial
end
end
section
namespace A156.Partition
variable {q : Nat} (H : Tape q) (t : Mark)
def Has (b a : Nat) : Prop :=
 ∃ j,(H j).owner=t.owner∧(H j).leaf.val / 2^b=a
def Tree : Nat→ Nat→ Prop
 | 0,a=>R H 38 0 ((64*t.owner+a)%2053)
 | b+1,a=>Has H t (b+1) a∨Tree b (2*a)∧Tree b (2*a+1)
def AllLeaves (b a : Nat) : Prop :=
 ∀ l : Nat,l / 2^b=a→ R H 38 0 ((64*t.owner+l)%2053)
theorem block_children (l b a : Nat) :
  l / 2^(b+1)=a ↔ l / 2^b=2*a∨l / 2^b=2*a+1:=by
 rw [Nat.pow_succ,← Nat.div_div_eq_div_mul]
 omega
theorem tree_empty (b a : Nat) (no : ¬Has H t b a) :
   Tree H t b a ↔ AllLeaves H t b a:=by
 induction b generalizing a with
 | zero=>simp [Tree,AllLeaves]
 | succ b ih =>
   have left : ¬Has H t b (2*a) :=
     fun ⟨j,jv,e⟩ ↦ no ⟨j,jv,(block_children ..).mpr (.inl e)⟩
   have right : ¬Has H t b (2*a+1) :=
     fun ⟨j,jv,e⟩ ↦ no ⟨j,jv,(block_children ..).mpr (.inr e)⟩
   rw [Tree,or_iff_right no,ih _ left,ih _ right]
   constructor
   · rintro ⟨f,g⟩ l e
     exact ((block_children ..).mp e).elim (f l) (g l)
   · intro f
     exact ⟨fun l e ↦ f l ((block_children ..).mpr (.inl e)),
       fun l e ↦ f l ((block_children ..).mpr (.inr e))⟩
def other (l : Fin 64) (d : Nat) : Nat :=
 if branch l d % 2=0 then branch l d + 1 else branch l d - 1
theorem window_iff {d : Nat} (hd : d < 6) (l a : Fin 64) :
    window l d a ↔ branch a d=other l d:=by
  have he : 6-d=5-d+1:=by omega
  unfold window other branch
  rw [he,Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  generalize l.val / 2^(5-d)=i
  generalize a.val / 2^(5-d)=j
  split <;> omega
theorem small_index {l d : Nat} (hd : d < 6)
    (h : l / 2^(5-d)=other t.leaf d) : l < 64:=by
  have he : 6-d=5-d+1:=by omega
  have eq : l / 2^(6-d)=t.leaf.val / 2^(6-d):=by
    rw [he,Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,h]
    unfold other branch
    generalize t.leaf.val / 2^(5-d)=i
    split <;> omega
  have hd' : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  rcases hd' with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at eq <;> omega
def LiteralRoot (d : Nat) : Prop :=
 RootD H t d∨Tree H t (5-d) (other t.leaf d)
theorem logical_window {d : Nat} (hd : d < 6) : LiteralRoot H t d ↔ RootT H t d:=by
  by_cases hit : RootD H t d
  · exact iff_of_true (.inl hit) (.inl hit)
  have no : ¬Has H t (5-d) (other t.leaf d) :=
    fun ⟨j,e,w⟩ ↦ hit (.inl ⟨j,e,(window_iff hd ..).mpr w⟩)
  rw [LiteralRoot,RootT,or_iff_right hit,or_iff_right hit,tree_empty H t _ _ no]
  constructor
  · exact fun f l e ↦ f l.val ((window_iff hd ..).mp e)
  · exact fun f l e ↦ f ⟨l,small_index t hd e⟩ ((window_iff hd ..).mpr e)
def Literal : Prop:=Private H t∧(∀ d,d < 6→ LiteralRoot H t d)∧RingOK H t
theorem literal_full : Literal H t ↔ Full H t:=by
 constructor
 · rintro ⟨p,f,g⟩
   exact ⟨p,fun d h ↦ (logical_window H t h).mp (f d h),g⟩
 · rintro ⟨p,f,g⟩
   exact ⟨p,fun d h ↦ (logical_window H t h).mpr (f d h),g⟩
end A156.Partition
end
section
namespace A156.Partition
open scoped Classical
variable {q : Nat} (H : Tape q) (t : Mark)
def Start (h : Mark) (i : Nat) : Prop :=
 h.site i ≠ t.site i ∧
  (h.site (i+1)=t.site (i+1)∨h.site (i+1)=sib t i ∨
   sib h i=sib t i∧t.rank i ≤ h.rank i)
noncomputable def Width (s len : Nat) : Nat :=
 ((List.finRange q).filter fun j ↦ (H j).site s == t.site s).length +
 ((List.range len).map fun k ↦
  ((List.finRange q).filter fun j ↦ decide (Start t (H j) (s+k))).length).sum
def Spill : Prop := ∃ j,j < 13∧6 < Width H t (3*j) (if j=12 then 2 else 3)
def Hole (e : Nat) : Prop:=e < 38 ∧ ¬RingD H t e
def Slow (e : Nat) : Prop:=Hole H t e ∧ ¬Repair H t e 1
def Many (e : Nat) : Prop := ∃ f,Hole H t f∧f ≠ e
def First (d : Nat) : Prop :=
 d < 6 ∧ ¬RootD H t d∧(∀ i,i < d→ RootD H t i) ∧
  ¬Occupied H t d∧Whole H t d
def selected : List Nat:=[4,5,12,19,22,27,28,29,30,31,32]
inductive Case : Nat→ Prop where
 | root (d : Nat) (h : First H t d) : Case (27+d)
 | spill (r : RootOK H t) (f : ∃ e,Hole H t e) (o : Spill H t) : Case 12
 | fast (r : RootOK H t) (no : ¬Spill H t) (f : ∃ e,Hole H t e)
   (a : ∀ i,Hole H t i→ Repair H t i 1) : Case 19
 | mixed (r : RootOK H t) (no : ¬Spill H t) (e : Nat)
   (d : Slow H t e) (m : Many H t e) : Case 4
 | two (r : RootOK H t) (no : ¬Spill H t) (e : Nat)
   (d : Slow H t e) (m : ¬Many H t e) (a : Repair H t e 2) : Case 22
 | deep (r : RootOK H t) (no : ¬Spill H t) (e : Nat)
   (d : Slow H t e) (m : ¬Many H t e) (a : ¬Repair H t e 2) : Case 5
def Assigned (j : Nat) : Prop:=Private H t∧RingOK H t∧Case H t j
theorem first_bad (P : Nat→ Prop) (n : Nat) :
   (∀ d,d < n→ P d) ∨ ∃ d,d < n ∧ ¬P d ∧ ∀ i,i < d→ P i:=by
 induction n with
 | zero=>exact .inl (by omega)
 | succ n ih =>
   rcases ih with f | ⟨d,hd,bad,a⟩
   · by_cases ok : P n
     · left
       intro i hi
       by_cases he : i=n
       · rwa [he]
       · exact f i (by omega)
     · exact .inr ⟨n,by omega,ok,f⟩
   · exact .inr ⟨d,by omega,bad,a⟩
theorem covered (h : Extra H t) : ∃ j,Assigned H t j:=by
 obtain ⟨⟨p,r,k⟩,nd⟩:=h
 suffices ∃ j,Case H t j by
   obtain ⟨j,hj⟩:=this
   exact ⟨j,p,k,hj⟩
 rcases first_bad (RootD H t) 6 with ok | ⟨d,hd,bad,prev⟩
 · have any : ∃ e,Hole H t e:=by
     rcases first_bad (RingD H t) 38 with good | ⟨e,he,no,_⟩
     · exact False.elim (nd ⟨p,ok,good⟩)
     · exact ⟨e,he,no⟩
   by_cases over : Spill H t
   · exact ⟨12,.spill ok any over⟩
   by_cases delayed : ∃ e,Slow H t e
   · obtain ⟨e,de⟩:=delayed
     by_cases mult : Many H t e
     · exact ⟨4,.mixed ok over e de mult⟩
     by_cases depth : Repair H t e 2
     · exact ⟨22,.two ok over e de mult depth⟩
     · exact ⟨5,.deep ok over e de mult depth⟩
   · exact ⟨19,.fast ok over any fun i bad ↦
       Classical.byContradiction fun no ↦ delayed ⟨i,bad,no⟩⟩
 · exact ⟨27+d,.root d ⟨hd,bad,prev,fun g ↦ bad (.inl g),
     (r d hd).resolve_left bad⟩⟩
theorem case_selected {j : Nat} (h : Case H t j) : j ∈ selected:=by
  cases h with
  | root d hd =>
    have:=hd.1
    simp only [selected,List.mem_cons,List.not_mem_nil]
    omega
  | _=>decide
theorem one_index {e f : Nat} (h : ¬Many H t e) (hf : Hole H t f) : e=f :=
  Classical.byContradiction fun ne ↦ h ⟨f,hf,Ne.symm ne⟩
theorem first_index {e f : Nat} (h : First H t e) (g : First H t f) : e=f:=by
  have n₁ : ¬e < f:=fun lt ↦ h.2.1 (g.2.2.1 e lt)
  have n₂ : ¬f < e:=fun lt ↦ g.2.1 (h.2.2.1 f lt)
  omega
theorem first_not_ok {e : Nat} (h : First H t e) (r : RootOK H t) : False :=
  h.2.1 (r e h.1)
theorem fast_not_slow {e : Nat} (h : Slow H t e)
    (a : ∀ i,Hole H t i→ Repair H t i 1) : False:=h.2 (a e h.1)
theorem case_unique {j k : Nat} (a : Case H t j) (b : Case H t k) : j=k:=by
  cases a <;> cases b <;> first
  | rfl
  | exact congrArg (27 + ·) (first_index H t ‹_› ‹_›)
  | exact False.elim (first_not_ok H t ‹_› ‹_›)
  | exact False.elim ((show ¬Spill H t from ‹_›) ‹_›)
  | exact False.elim (fast_not_slow H t ‹_› ‹_›)
  | rename_i e h _ _ _ _ f g _ _
    have eq : e=f:=one_index H t (by assumption) g.1
    subst f
    contradiction
  | grind [Slow,Many]
theorem fault_repaired {e : Nat} (ok : RingOK H t) (h : Hole H t e) :
    Repair H t e (37-e):=(ok e h.1).resolve_left h.2
theorem hole_bound {e : Nat} (ok : RingOK H t) (h : Hole H t e) : e ≤ 36:=by
  have z:=fault_repaired H t ok h
  by_cases a : 37-e=0
  · rw [a] at z
    exact False.elim (h.2 (.inl z))
  · omega
theorem slow_bound {e : Nat} (ok : RingOK H t) (h : Slow H t e) : e ≤ 35:=by
  have z:=fault_repaired H t ok h.1
  by_cases a : 37-e ≤ 1
  · exact False.elim (h.2 (raw_mono H a z))
  · omega
theorem last_direct (k : RingOK H t) : RingD H t 37:=by
 exact (k 37 (by decide)).elim id fun r ↦ .inl r
theorem tail_witness (h : Full H t) :
   ∃ j,(H j).site 38=t.site 38 ∧
     ((t.rank 37 ≤ (H j).rank 37 ∧ ∀ k,t.bottom k ≤ (H j).bottom k) ∨
      ∃ l,l ≠ j∧((H l).site 38=t.site 38∨(H l).site 38=sib t 37 ∨
                    sib (H l) 37=sib t 37)):=by
 obtain ⟨j,atX,_⟩:=h.1 0
 refine ⟨j,atX,?_⟩
 by_cases other : ∃ l,l ≠ j∧((H l).site 38=t.site 38∨(H l).site 38=sib t 37 ∨
                    sib (H l) 37=sib t 37)
 · exact .inr other
 left
 constructor
 · rcases last_direct H t h.2.2 with ⟨l,raw⟩ | ⟨l,sign,rank⟩
   · have distinct : t.site 38 ≠ sib t 37:=by
       rw [show 38=37 + 1 by rfl,t.follow 37]
       unfold sib A156.Geometry.normalized
       intro eq
       obtain ⟨a,b,eq⟩:=Nat.mod_eq_mod_iff.mp eq
       have:=(t.path 37).isLt
       omega
     have ne : l ≠ j:=fun e ↦ distinct (atX.symm.trans (e ▸ raw))
     exact False.elim (other ⟨l,ne,.inr (.inl raw)⟩)
   · by_cases e : l=j
     · exact e ▸ rank
     · exact False.elim (other ⟨l,e,.inr (.inr sign)⟩)
 · intro k
   obtain ⟨l,site,rank⟩:=h.1 k
   by_cases e : l=j
   · exact e ▸ rank
   · exact False.elim (other ⟨l,e,.inl site⟩)
end A156.Partition
end
section
namespace A156.Partition
open A156.Geometry
variable {q : Nat} (H : Tape q)
def lo (x : Nat) : Nat:=(2*x)%2053
def hi (x : Nat) : Nat:=(2*x+1)%2053
def left (x : Nat) : Nat:=(x+1026)%2053
def right (x : Nat) : Nat:=(x+1027)%2053
theorem links (x : Nat) :
   hi (left x)=lo x∧lo (right x)=hi x∧right (lo x)=left (hi x):=by
 unfold left right lo hi
 constructor
 · rw [← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,
     show 2*(x+1026)+1=2*x+2053 by omega,Nat.add_mod_right]
 constructor
 · rw [Nat.mul_mod_mod,show 2*(x+1027)=2*x+1+2053 by omega,Nat.add_mod_right]
 · rw [Nat.mod_add_mod,Nat.mod_add_mod,Nat.add_assoc]
theorem hi_inj {x y : Nat} (hx : x < 2053) (hy : y < 2053) (h : hi x=hi y) : x=y:=by
  apply twice_unique hx hy
  obtain ⟨a,b,ab⟩:=Nat.mod_eq_mod_iff.mp h
  exact Nat.mod_eq_mod_iff.mpr ⟨a,b,by omega⟩
def pair (i y : Nat):=E H i y∨P H (i+1) y
theorem pair_iff (i y : Nat) :
   pair H i y ↔ ∃ j,lo ((H j).site i)=y∨hi ((H j).site i)=y:=by
 constructor
 · rintro (⟨j,e⟩ | ⟨j,e⟩)
   · exact ⟨j,one_children _ _ _ (.inl e)⟩
   · exact ⟨j,one_children _ _ _ (.inr e)⟩
 · rintro ⟨j,hj⟩
   have z : sib (H j) i=y∨(H j).site (i+1)=y:=by
     rw [(H j).follow i]
     unfold sib normalized
     have bit : ∀ b : Fin 2,b.val=0∨b.val=1:=by decide
     rcases bit ((H j).path i) with b | b
     · simp only [b,Nat.add_zero,Nat.sub_zero]
       exact hj.symm
     · simp only [b,Nat.sub_self,Nat.add_zero]
       exact hj
   exact z.elim (fun e ↦ .inl ⟨j,e⟩) (fun e ↦ .inr ⟨j,e⟩)
theorem alternatives (i x : Nat) (hx : x < 2053) :
   (pair H i (lo x) ↔ P H i x∨P H i (left x)) ∧
   (pair H i (hi x) ↔ P H i x∨P H i (right x)):=by
 have l:=(links x).1
 have r:=(links x).2.1
 rw [pair_iff,pair_iff]
 constructor
 · constructor
   · rintro ⟨j,a|b⟩
     · exact .inl ⟨j,twice_unique ((H j).bounded i) hx a⟩
     · exact .inr ⟨j,hi_inj ((H j).bounded i) (Nat.mod_lt _ (by decide)) (b.trans l.symm)⟩
   · rintro (⟨j,a⟩|⟨j,b⟩)
     · exact ⟨j,.inl (congrArg lo a)⟩
     · exact ⟨j,.inr ((congrArg hi b).trans l)⟩
 · constructor
   · rintro ⟨j,a|b⟩
     · exact .inr ⟨j, twice_unique ((H j).bounded i) (Nat.mod_lt _ (by decide))
         (a.trans r.symm)⟩
     · exact .inl ⟨j,hi_inj ((H j).bounded i) hx b⟩
   · rintro (⟨j,a⟩|⟨j,b⟩)
     · exact ⟨j,.inr (congrArg hi a)⟩
     · exact ⟨j,.inl ((congrArg lo b).trans r)⟩
theorem raw_step (n i x : Nat) :
   R H (n+1) i x ↔ P H i x ∨
     (E H i (lo x)∨R H n (i+1) (lo x))∧(E H i (hi x)∨R H n (i+1) (hi x)):=by
 constructor
 · rintro (a|b)
   · exact .inl a
   · exact .inr ⟨b 0,b 1⟩
 · rintro (a|⟨b,c⟩)
   · exact .inl a
   right
   intro bit
   have choices : ∀ x : Fin 2,x=0∨x=1:=by decide
   rcases choices bit with rfl|rfl
   · exact b
   · exact c
theorem raw_one (i x : Nat) (hx : x < 2053) :
  R H 1 i x ↔ P H i x∨P H i (left x)∧P H i (right x):=by
 rw [raw_step]
 change (P H i x∨pair H i (lo x)∧pair H i (hi x)) ↔ _
 rw [(alternatives H i x hx).1,(alternatives H i x hx).2]
 grind
theorem pair_next (i y : Nat) (hy : y < 2053) :
  (E H i y∨R H 1 (i+1) y) ↔ pair H i y ∨
   P H (i+1) (left y)∧P H (i+1) (right y):=by
 rw [raw_one H _ _ hy,pair,or_assoc]
theorem raw_two (i x : Nat) (hx : x < 2053) (miss : ¬P H i x) :
  R H 2 i x ↔
  let A:=P H i (left x)
  let B:=P H i (right x)
  let E₀ := P H (i+1) (left (lo x))
  let C:=P H (i+1) (right (lo x))
  let D:=P H (i+1) (right (hi x))
  (A∧B)∨(A∧C ∧ D)∨(B∧C ∧ E₀)∨(E₀ ∧ C∧D):=by
 have hl : lo x < 2053:=Nat.mod_lt _ (by decide)
 have hr : hi x < 2053:=Nat.mod_lt _ (by decide)
 rw [raw_step,pair_next H i _ hl,pair_next H i _ hr,
  (alternatives H i x hx).1,(alternatives H i x hx).2,← (links x).2.2]
 dsimp only
 grind
end A156.Partition
end
section
namespace A156.Partition
open A156.Geometry
variable {q r : Nat} (H : Tape q) (K : Tape r) (t : Mark)
def Closed (S : Nat→ Nat→ Prop) : Prop :=
 (∀ i x,i ≤ 38→ P H i x→ S i x) ∧
  ∀ i x,i < 38→ (∀ b,E H i (normalized i x b)∨S (i+1) (normalized i x b))→ S i x
def Complete (i x : Nat) : Prop:=R H (38-i) i x
theorem closed : Closed H (Complete H):=by
 constructor
 · intro i x _ h
   exact raw_mono H (Nat.zero_le (38-i)) h
 · intro i x hi h
   unfold Complete
   rw [show 38-i=38-(i+1)+1 by omega]
   exact .inr h
theorem least {S : Nat→ Nat→ Prop} (cl : Closed H S) (i x : Nat) (hi : i ≤ 38)
    (a : Complete H i x) : S i x:=by
  have aux (n i x : Nat) (h : n+i ≤ 38) (b : R H n i x) : S i x:=by
    induction n generalizing i x with
    | zero=>exact cl.1 i x (by omega) b
    | succ n ih =>
      rcases b with ready | step
      · exact cl.1 i x (by omega) ready
      · exact cl.2 i x (by omega) fun k ↦ (step k).imp_right (ih _ _ (by omega))
  exact aux (38-i) i x (by omega) a
def Included : Prop := ∀ j,∃ k,H j=K k
theorem lift_name (a : Included H K) {p : Mark→ Prop} (h : ∃ j,p (H j)) : ∃ j,p (K j):=by
  obtain ⟨j,e⟩:=h
  obtain ⟨k,f⟩:=a j
  exact ⟨k,f ▸ e⟩
theorem raw_included (a : Included H K) (n i x : Nat) (h : R H n i x) : R K n i x:=by
 have act (t y : Nat) : P H t y→ P K t y:=lift_name H K a (p:=fun z ↦ z.site t=y)
 have sign (t y : Nat) : E H t y→ E K t y:=lift_name H K a (p:=fun z ↦ sib z t=y)
 induction n generalizing i x with
 | zero=>exact act i x h
 | succ n ih =>
   rcases h with z | s
   · exact .inl (act _ _ z)
   · exact .inr fun b ↦ (s b).imp (sign _ _) (ih _ _)
theorem lift_root (a : Included H K) (d : Nat) (h : RootD H t d) : RootD K t d:=by
 rcases h with ⟨j,o,w⟩ | ⟨j,o,same,sign⟩
 · obtain ⟨k,f⟩:=a j
   exact .inl ⟨k,f ▸ o,f ▸ w⟩
 · obtain ⟨k,f⟩:=a j
   exact .inr ⟨k,f ▸ o,f ▸ same,f ▸ sign⟩
theorem lift_ring (a : Included H K) (e : Nat) (h : RingD H t e) : RingD K t e:=by
 rcases h with ⟨j,x⟩ | ⟨j,x,z⟩
 · obtain ⟨k,f⟩:=a j
   exact .inl ⟨k,f ▸ x⟩
 · obtain ⟨k,f⟩:=a j
   exact .inr ⟨k,f ▸ x,f ▸ z⟩
theorem lift_private (a : Included H K) (h : Private H t) : Private K t:=by
 intro b
 obtain ⟨j,x,z⟩:=h b
 obtain ⟨k,f⟩:=a j
 exact ⟨k,f ▸ x,f ▸ z⟩
theorem direct_included (a : Included H K) (h : Direct H t) : Direct K t :=
 ⟨lift_private H K t a h.1,fun d hd ↦ lift_root H K t a d (h.2.1 d hd),
  fun e he ↦ lift_ring H K t a e (h.2.2 e he)⟩
theorem full_included (a : Included H K) (h : Full H t) : Full K t:=by
 refine ⟨lift_private H K t a h.1,?_,?_⟩
 · intro d hd
   rcases h.2.1 d hd with good | w
   · exact .inl (lift_root H K t a d good)
   · exact .inr fun l e ↦ raw_included H K a 38 _ _ (w l e)
 · intro e he
   rcases h.2.2 e he with good | f
   · exact .inl (lift_ring H K t a e good)
   · exact .inr (raw_included H K a _ _ _ f)
theorem two_or_more (h : Extra H t) : 2 ≤ q:=by
 have z : q=0∨q=1∨2 ≤ q:=by omega
 rcases z with rfl | rfl | ok
 · obtain ⟨j,_⟩:=h.1.1 0
   exact Fin.elim0 j
 · exact False.elim (h.2 (one_full t H h.1))
 · exact ok
theorem pointwise (h : Literal H t) (nd : ¬Direct H t) :
  2 ≤ q ∧ ∃ j,j ∈ selected∧Assigned H t j ∧ ∀ k,Assigned H t k→ k=j:=by
 have extra : Extra H t:=⟨(literal_full H t).mp h,nd⟩
 obtain ⟨j,a⟩:=covered H t extra
 exact ⟨two_or_more H t extra,j,case_selected H t a.2.2,a,
  fun _ b ↦ case_unique H t b.2.2 a.2.2⟩
theorem immediate {e : Nat} (h : Hole H t e) :
    Repair H t e 1 ↔ P H (e+1) (left (sib t e))∧P H (e+1) (right (sib t e)):=by
  have miss : ¬P H (e+1) (sib t e):=fun f ↦ h.2 (.inl f)
  exact (raw_one H (e+1) (sib t e) (Nat.mod_lt _ (by decide))).trans (or_iff_right miss)
end A156.Partition
end
section
namespace A156.Two
open A156.Partition A156.Geometry
variable {q : Nat} (H : Tape q)
def Thin (i : Nat) : Prop :=
 ∀ x y z,P H i x→ P H i y→ P H i z→ x=y∨x=z∨y=z
def Sparse (i n : Nat) := ∀ d,i ≤ d→ d < i+n→ Thin H d
theorem thin_two (hq : q ≤ 2) (i : Nat) : Thin H i:=by
 rintro x y z ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩
 have e : a=b∨a=c∨b=c:=by omega
 rcases e with rfl|rfl|rfl <;> simp
theorem sparse_two (hq : q ≤ 2) (i n : Nat) : Sparse H i n :=
 fun d _ _ ↦ thin_two H hq d
theorem moves (i x : Nat) (h : P H i x) : ∃ b : Fin 2,P H (i+1) (normalized i x b):=by
 obtain ⟨j,rfl⟩:=h
 exact ⟨(H j).path i,j,(H j).follow i⟩
theorem no_ACD (i x : Nat) (few : Thin H (i+1)) (a : P H i (left x))
  (c : P H (i+1) (right (lo x))) (d : P H (i+1) (right (hi x))) : False:=by
 obtain ⟨b,m⟩:=moves H i _ a
 have u:=few _ _ _ m c d
 simp only [normalized,left,right,lo,hi,Nat.mod_add_mod] at u
 omega
theorem no_BCE (i x : Nat) (few : Thin H (i+1)) (b : P H i (right x))
  (c : P H (i+1) (right (lo x))) (e : P H (i+1) (left (lo x))) : False:=by
 obtain ⟨bit,m⟩:=moves H i _ b
 have u:=few _ _ _ m c e
 simp only [normalized,left,right,lo,Nat.mod_add_mod] at u
 omega
theorem no_ECD (i x : Nat) (few : Thin H (i+1)) (e : P H (i+1) (left (lo x)))
  (c : P H (i+1) (right (lo x))) (d : P H (i+1) (right (hi x))) : False:=by
 have u:=few _ _ _ e c d
 simp only [left,right,lo,hi,Nat.mod_add_mod] at u
 omega
theorem depth2 (i x : Nat) (hx : x<2053) (few : Thin H (i+1))
   (raw : R H 2 i x) : R H 1 i x:=by
 rw [raw_one H i x hx]
 by_cases p : P H i x
 · exact .inl p
 rcases (raw_two H i x hx p).mp raw with ab|⟨a,c,d⟩|⟨b,c,e⟩|⟨e,c,d⟩
 · exact .inr ab
 · exact False.elim (no_ACD H i x few a c d)
 · exact False.elim (no_BCE H i x few b c e)
 · exact False.elim (no_ECD H i x few e c d)
theorem collapse (i x n : Nat) (hx : x<2053) (few : Sparse H (i+1) (n-1))
   (h : R H n i x) : R H 1 i x:=by
 induction n generalizing i x with
 | zero=>exact raw_mono H (by decide) h
 | succ n ih =>
   cases n with
   | zero=>exact h
   | succ n =>
     apply depth2 H i x hx (few _ (Nat.le_refl _) (by omega))
     rcases h with here|later
     · exact .inl here
     · exact .inr fun bit ↦ (later bit).imp_right
         (ih _ _ (Nat.mod_lt _ (by decide)) (fun d l r ↦ few d (by omega) (by omega)))
theorem at_two (hq : q ≤ 2) (i x n : Nat) (hx : x<2053) (hn : 1 ≤ n) :
  R H n i x ↔ P H i x∨P H i (left x)∧P H i (right x):=by
 rw [← raw_one H i x hx]
 exact ⟨collapse H i x n hx (sparse_two H hq _ _),raw_mono H hn⟩
end A156.Two
end
section
namespace A156.Two
open A156.Partition A156.Geometry
variable {q : Nat} (H : Tape q)
def Adj (x y : Nat) : Prop:=(x+1)%2053=y∨(y+1)%2053=x
theorem adj_symm {x y : Nat} (h : Adj x y) : Adj y x:=Or.symm h
theorem adj_ne {x y : Nat} (h : Adj x y) : x ≠ y:=by
  unfold Adj at h
  omega
theorem one_side (i x y : Nat) (ax : x<2053) (ay : y<2053)
   (adj : Adj x y) (few : Thin H i) (r : R H 1 i x) (s : R H 1 i y) : P H i x:=by
 rcases (raw_one H _ _ ax).mp r with p|⟨a,b⟩
 · exact p
 rcases (raw_one H _ _ ay).mp s with p|⟨c,d⟩
 · have f:=few _ _ _ a b p
   unfold left right at f
   unfold Adj at adj
   omega
 · have g:=few _ _ _ a b c
   have h:=few _ _ _ a b d
   unfold left right at g h
   unfold Adj at adj
   omega
theorem both (i x y n : Nat) (hx : x<2053) (hy : y<2053)
  (adj : Adj x y) (few : Sparse H i n) (a : R H n i x) (b : R H n i y) :
  P H i x∧P H i y:=by
 cases n with
 | zero=>exact ⟨a,b⟩
 | succ n =>
  have t:=few i (Nat.le_refl _) (by omega)
  have later : Sparse H (i+1) (n+1-1):=fun d l r ↦ few d (by omega) (by omega)
  have r:=collapse H _ _ _ hx later a
  have s:=collapse H _ _ _ hy later b
  exact ⟨one_side H _ _ _ hx hy adj t r s,one_side H _ _ _ hy hx (adj_symm adj) t s r⟩
theorem edge_pair (h : Mark) (e : Nat) : Adj (h.site (e+1)) (sib h e):=by
 rw [h.follow]
 have bit : (h.path e).val=0∨(h.path e).val=1:=by omega
 rcases bit with a|a <;> simp [normalized,Adj,sib,a,Nat.mod_add_mod]
end A156.Two
end
section
namespace A156.Chronology
open A156.Partition
def child (x b : Nat):=(2*x+b)%2053
def rot (x y : Nat):=(y+2053-x)%2053
def center (t : Mark) (e : Nat) : Nat→ Nat
 | 0=>t.site e
 | r+1=>child (center t e r) (t.path e).val
def toFrame (t : Mark) (e r x : Nat) :=
 if (t.path e).val=0 then rot (center t e r) x else rot x (center t e r)
def frame (t h : Mark) (e r : Nat):=toFrame t e r (h.site (e+r))
theorem center_lt (t : Mark) (e r : Nat) : center t e r < 2053:=by
 cases r with
 | zero=>exact t.bounded _
 | succ=>exact Nat.mod_lt _ (by decide)
def directed (t : Mark) (e : Nat) (b : Fin 2) : Nat :=
 if (t.path e).val=0 then b.val else 1-b.val
theorem twice_mod (x b : Nat) : (2*(x%2053)+b)%2053=(2*x+b)%2053:=by
 rw [← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod]
end A156.Chronology
end
section
namespace A156.Two
open A156.Partition A156.Geometry
variable {q : Nat} (H : Tape q) (t : Mark)
theorem sibling (ok : RingOK H t) (i : Nat) (hi : i < 38) :
   E H i (sib t i)∨Complete H (i+1) (sib t i):=by
 rcases ok i hi with (raw|⟨j,s,_⟩)|repair
 · exact .inr ((closed H).1 _ _ (by omega) raw)
 · exact .inl ⟨j,s⟩
 · unfold Complete
   rw [show 38-(i+1)=37-i by omega]
   exact .inr repair
theorem parent (ok : RingOK H t) (i : Nat) (hi : i < 38)
   (h : Complete H (i+1) (t.site (i+1))) : Complete H i (t.site i):=by
 apply (closed H).2 _ _ hi
 intro b
 by_cases same : b=t.path i
 · rw [same,← t.follow i]
   exact .inr h
 · have bit : b.val=1-(t.path i).val := by omega
   rw [normalized,bit]
   exact sibling H t ok i hi
theorem main_raw (priv : Private H t) (ok : RingOK H t) (i : Nat) (hi : i ≤ 38) :
  Complete H i (t.site i):=by
 have aux (n d : Nat) (endAt : d+n=38) : Complete H d (t.site d):=by
  induction n generalizing d with
  | zero =>
   have : d=38:=by omega
   subst d
   obtain ⟨j,hit,_⟩:=priv 0
   exact (show P H 38 (t.site 38) from ⟨j,hit⟩)
  | succ n ih=>exact parent H t ok d (by omega) (ih _ (by omega))
 exact aux (38-i) i (by omega)
theorem direct_suffix (priv : Private H t) (ok : RingOK H t) (e : Nat) (he : e<38)
   (few : Sparse H (e+1) (37-e)) : RingD H t e:=by
 rcases ok e he with d|r
 · exact d
 have raw:=main_raw H t priv ok (e+1) (by omega)
 unfold Complete at raw
 rw [show 38-(e+1)=37-e by omega] at raw
 exact .inl (both H _ _ _ _ (t.bounded _) (Nat.mod_lt _ (by decide))
   (edge_pair t e) few raw r).2
theorem direct_ring (hq : q ≤ 2) (h : Full H t) (e : Nat) (he : e < 38) : RingD H t e :=
 direct_suffix H t h.1 h.2.2 e he (sparse_two H hq _ _)
end A156.Two
end
section
namespace A156.Accepted
open A156.Sampling A156.Chronology A156.Partition
structure Books where
 roots : Fin 2→ Fin 8112→ Nat→ Nat
 triples : Fin 52→ Fin 3→ Nat
 terminal : Fin 178→ Fin 4→ Nat
def color (d : Draw) : Fin 2:=⟨guard d,Nat.mod_lt _ (by decide)⟩
def digits (β : Books) (d : Draw) (i : Nat) : Nat :=
 if hi : i < 36 then
  β.triples (digit (by decide) d.ordinary ⟨i/3,by omega⟩) ⟨i%3,by omega⟩
 else β.terminal d.terminal ⟨(i-36)%2,by omega⟩
def routeBit (d : Draw) (i : Nat) : Fin 2 :=
 if h : i < 44 then digit (by decide) d.route ⟨i,h⟩ else 0
def walk (d : Draw) : Nat→ Nat
 | 0=>d.owner.val
 | i+1=>2*walk d i + (routeBit d i).val
theorem at_root (d : Draw) : walk d 6=64*d.owner.val + leaf d:=by
 simp only [walk,routeBit,digit,leaf,bit]
 simp
 omega
def mark (β : Books) (d : Draw) : Mark where
 owner:=d.owner.val
 leaf:=⟨leaf d,(guard_rule d).1⟩
 site i:=walk d (6+i)%2053
 path i:=routeBit d (6+i)
 rootRank := β.roots (color d) d.root
 rank:=digits β d
 bottom k := β.terminal d.terminal ⟨2+k.val,by omega⟩
 bounded _:=Nat.mod_lt _ (by decide)
 start:=congrArg (· % 2053) (at_root d)
 follow i:=by
   rw [← Nat.add_assoc,walk]
   exact (twice_mod _ _).symm
structure Held where
 pos : Position
 root : Fin 8112
 ordinary : Fin (52^12)
 terminal : Fin 178
 bits : Fin 44→ Fin 2
def fixed (w : Held) (n : Nat) (d : Draw) : Prop :=
 d.pos=w.pos∧d.root=w.root∧d.ordinary=w.ordinary∧d.terminal=w.terminal ∧
 ∀ i : Fin 44,n ≤ i.val→ routeBit d i.val=w.bits i
end A156.Accepted
end
section
namespace A156.Two
open A156.Partition
variable {q : Nat} (H : Tape q) (t : Mark)
theorem near_active (hq : q ≤ 2) (a b : Fin 64) (ne : a ≠ b)
   (x : R H 38 0 (AtLeaf t a)) (y : R H 38 0 (AtLeaf t b)) : P H 0 (AtLeaf t a):=by
 have r:=(at_two H hq 0 (AtLeaf t a) 38 (Nat.mod_lt _ (by decide)) (by decide)).mp x
 have s:=(at_two H hq 0 (AtLeaf t b) 38 (Nat.mod_lt _ (by decide)) (by decide)).mp y
 rcases r with p|⟨l,m⟩
 · exact p
 have few:=thin_two H hq 0
 rcases s with p|⟨u,v⟩
 · have h:=few _ _ _ l m p
   simp only [AtLeaf,left,right,Nat.mod_add_mod] at h
   omega
 · have h:=few _ _ _ l m u
   have g:=few _ _ _ l m v
   simp only [AtLeaf,left,right,Nat.mod_add_mod] at h g
   omega
theorem window_ne {d : Nat} {a : Fin 64} (w : window t.leaf d a) : t.leaf ≠ a :=
  fun e ↦ w.2 (congrArg (fun z ↦ branch z d) e.symm)
theorem window_pair (hq : q ≤ 2) (h : Full H t) {d : Nat} (all : Whole H t d)
    (a : Fin 64) (w : window t.leaf d a) :
    P H 0 (AtLeaf t t.leaf)∧P H 0 (AtLeaf t a):=by
  have m:=main_raw H t h.1 h.2.2 0 (by decide)
  rw [t.start] at m
  have ne:=window_ne t w
  exact ⟨near_active H t hq _ _ ne m (all a w),near_active H t hq _ _ ne.symm (all a w) m⟩
theorem wide (d : Nat) (hd : d<5) : ∃ a b,a≠b∧window t.leaf d a∧window t.leaf d b:=by
 let a:=flipLeaf d t.leaf
 let b:=flipLeaf 5 a
 have w : window t.leaf d a:=has_leaf d (by omega) _
 have wb : window a 5 b:=has_leaf 5 (by decide) _
 have n : a ≠ b:=fun e ↦ wb.2 (by rw [e])
 refine ⟨a,b,n,w,?_⟩
 have cases : d=0∨d=1∨d=2∨d=3∨d=4:=by omega
 rcases cases with rfl|rfl|rfl|rfl|rfl <;>
  simp only [window,branch] at w wb ⊢ <;> omega
theorem no_wide (hq : q ≤ 2) (h : Full H t) {d : Nat} (hd : d<5) (all : Whole H t d) :
    False:=by
  obtain ⟨a,b,ne,x,y⟩:=wide t d hd
  obtain ⟨p,r⟩:=window_pair H t hq h all a x
  have s:=(window_pair H t hq h all b y).2
  rcases thin_two H hq 0 _ _ _ p r s with u|u|u
  · exact window_ne t x (same_owner_injective t _ _ u)
  · exact window_ne t y (same_owner_injective t _ _ u)
  · exact ne (same_owner_injective t _ _ u)
end A156.Two
end
section
namespace A156.Two
open A156.Partition
variable {q : Nat} (H : Tape q) (t : Mark)
theorem earlier (hq : q≤2) (h : Full H t) (d : Nat) (hd : d<5) : RootD H t d:=by
 rcases h.2.1 d (by omega) with ok|all
 · exact ok
 · exact False.elim (no_wide H t hq h hd all)
theorem last_root (hq : q≤2) (h : Extra H t) : First H t 5:=by
 have prev:=earlier H t hq h.1
 have no : ¬RootD H t 5:=by
   intro last
   apply h.2
   refine ⟨h.1.1,?_,direct_ring H t hq h.1⟩
   intro d hd
   by_cases a : d=5
   · exact a ▸ last
   · exact prev _ (by omega)
 exact ⟨by decide,no,prev,fun e ↦ no (.inl e),(h.1.2.1 5 (by decide)).resolve_left no⟩
theorem assignment (hq : q≤2) (h : Extra H t) : Assigned H t 32 :=
 ⟨h.1.1,h.1.2.2,.root 5 (last_root H t hq h)⟩
theorem only_32 (hq : q≤2) (h : Extra H t) {c : Nat} (a : Assigned H t c) : c=32 :=
  case_unique H t a.2.2 (assignment H t hq h).2.2
def mate:=flipLeaf 5 t.leaf
theorem other_leaf : window t.leaf 5 (mate t):=has_leaf 5 (by decide) t.leaf
theorem mate_unique (a : Fin 64) (w : window t.leaf 5 a) : a=mate t:=by
 have k:=other_leaf t
 simp only [window,branch] at w k
 omega
theorem foreign (no : ¬Occupied H t 5) {j : Fin q}
    (atMate : (H j).site 0=AtLeaf t (mate t)) : (H j).owner ≠ t.owner:=by
  intro e
  rw [(H j).start,e] at atMate
  have l:=same_owner_injective t (H j).leaf (mate t) atMate
  exact no ⟨j,e,l.symm ▸ other_leaf t⟩
theorem initial_pair (hq : q≤2) (h : Extra H t) :
  ∃ i j,i≠j∧(H i).site 0=AtLeaf t t.leaf∧(H j).site 0=AtLeaf t (mate t) ∧
   (H j).owner ≠ t.owner:=by
 have bad:=last_root H t hq h
 obtain ⟨⟨i,c⟩,⟨j,d⟩⟩:=window_pair H t hq h.1 bad.2.2.2.2 _ (other_leaf t)
 refine ⟨i,j,?_,c,d,foreign H t bad.2.2.2.1 d⟩
 intro eq
 subst j
 exact window_ne t (other_leaf t) (same_owner_injective t _ _ (c.symm.trans d))
theorem same_index (hq : q≤2) {i j : Fin q} (ne : i≠j) (out : (H j).owner≠t.owner)
    {k : Fin q} (same : (H k).owner=t.owner) : k=i:=by
  have n : k≠j:=fun e ↦ out (e ▸ same)
  omega
def Alias : Prop :=
 ∃ i j,i≠j∧(H i).owner=t.owner∧(H i).leaf=t.leaf ∧
  (H j).owner≠t.owner∧(H j).site 0=AtLeaf t (mate t) ∧
  (∀ d,d < 5→ t.rootRank d ≤ (H i).rootRank d)∧(H i).rootRank 5 < t.rootRank 5
theorem needed (hq : q≤2) (h : Extra H t) : Alias H t:=by
 obtain ⟨i,j,ne,center,atMate,out⟩:=initial_pair H t hq h
 have who {k : Fin q} (o : (H k).owner=t.owner):=same_index H t hq ne out o
 have same : (H i).owner=t.owner:=by
   rcases earlier H t hq h.1 0 (by decide) with ⟨k,o,_⟩|⟨k,o,_⟩ <;> rwa [who o] at o
 rw [(H i).start,same] at center
 have leaf:=same_owner_injective t (H i).leaf t.leaf center
 refine ⟨i,j,ne,same,leaf,out,atMate,?_,?_⟩
 · intro d hd
   rcases earlier H t hq h.1 d hd with ⟨k,o,w⟩|⟨k,o,_,c⟩
   · rw [who o,leaf] at w
     exact False.elim (w.2 rfl)
   · rwa [who o] at c
 · exact Nat.lt_of_not_le fun le ↦ (last_root H t hq h).2.1
     (.inr ⟨i,same,by rw [leaf],le⟩)
theorem enough (hq : q≤2) (a : Alias H t) (priv : Private H t)
   (ring : ∀ e,e<38→ RingD H t e) : Extra H t:=by
 obtain ⟨i,j,ne,same,leaf,out,atMate,high,low⟩:=a
 have who {k : Fin q} (o : (H k).owner=t.owner):=same_index H t hq ne out o
 refine ⟨⟨priv,?_,fun e he ↦ .inl (ring e he)⟩,?_⟩
 · intro d hd
   by_cases lt : d<5
   · exact .inl (.inr ⟨i,same,by rw [leaf],high d lt⟩)
   have : d=5:=by omega
   subst d
   right
   intro l w
   rw [mate_unique t _ w]
   exact raw_mono H (by decide : 0 ≤ 38) (show P H 0 _ from ⟨j,atMate⟩)
 · intro direct
   rcases direct.2.1 5 (by decide) with ⟨k,o,w⟩|⟨k,o,_,r⟩
   · rw [who o,leaf] at w
     exact w.2 rfl
   · rw [who o] at r
     omega
end A156.Two
end
section
namespace A156.Two
open A156.Partition A156.Geometry
variable {q : Nat} (H : Tape q) (t : Mark)
theorem live_step (hq : q≤2) (h : Full H t) (e : Nat) (he : e<38)
   (p : P H e (t.site e)) : P H (e+1) (t.site (e+1)):=by
 have next:=main_raw H t h.1 h.2.2 (e+1) (by omega)
 obtain ⟨i,hi⟩:=p
 have step : (H i).site (e+1)=t.site (e+1)∨(H i).site (e+1)=sib t e:=by
   rw [(H i).follow,t.follow,hi]
   by_cases eq : (H i).path e=t.path e
   · exact .inl (by rw [eq])
   · have bit : ((H i).path e).val=1-(t.path e).val := by omega
     exact .inr (by rw [normalized,bit]; rfl)
 rcases step with hit|raw
 · exact ⟨i,hit⟩
 · have ready := (closed H).1 _ _ (show e+1 ≤ 38 by omega)
     (show P H (e+1) (sib t e) from ⟨i,raw⟩)
   exact (both H _ _ _ _ (t.bounded _) (Nat.mod_lt _ (by decide))
     (edge_pair t e) (sparse_two H hq _ _) next ready).1
theorem always_live (hq : q≤2) (h : Extra H t) (e : Nat) (he : e≤38) :
  P H e (t.site e):=by
 induction e with
 | zero =>
  obtain ⟨i,_,_,hit,_⟩:=initial_pair H t hq h
  rw [t.start]
  exact ⟨i,hit⟩
 | succ e ih=>exact live_step H t hq h.1 e he (ih (by omega))
theorem foreign_far (hq : q≤2) (h : Extra H t) (bound : t.owner<64)
   (names : ∀ i,(H i).owner<64) :
   ∃ j, let x := 64*t.owner + (mate t).val
        let y:=64*(H j).owner + (H j).leaf.val
        x+2053=y∨y+2053=x:=by
 obtain ⟨_,j,_,_,hit,out⟩:=initial_pair H t hq h
 rw [(H j).start,AtLeaf] at hit
 have:=names j
 exact ⟨j,by dsimp; omega⟩
theorem no_small (hq : q≤2) (target : t.owner<32) (names : ∀ i,(H i).owner<32) :
  ¬Extra H t:=by
 intro h
 have large (i) : (H i).owner<64:=Nat.lt_trans (names i) (by decide)
 obtain ⟨j,hj⟩:=foreign_far H t hq h (by omega) large
 have:=names j
 dsimp at hj
 omega
theorem reduced (hq : q≤2) : Extra H t ↔ Alias H t∧Private H t ∧
   ∀ e,e < 38→ P H (e+1) (t.site (e+1))∧RingD H t e:=by
 constructor
 · intro h
   exact ⟨needed H t hq h,h.1.1,fun e he ↦
     ⟨always_live H t hq h _ he,direct_ring H t hq h.1 e he⟩⟩
 · exact fun ⟨a,p,r⟩ ↦ enough H t hq a p (fun e he ↦ (r e he).2)
end A156.Two
end
section
namespace A156.Accepted
open A156.Sampling
def back (n k i : Nat) : Fin 2:=⟨(k/2^(n-(i+1)))%2,Nat.mod_lt _ (by decide)⟩
def fill (w : Held) (n k : Nat) (i : Fin 44) : Fin 2 :=
 if i.val < n then back n k i.val else w.bits i
def make (w : Held) (n : Nat) (k : Fin (owners w.pos*2^n)) : Draw :=
 ⟨w.pos, ⟨k.val/2^n, (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).mpr k.isLt⟩,
  rank 44 (fill w n k.val),w.root,w.ordinary,w.terminal⟩
theorem fill_correct (w : Held) (n : Nat) (k : Fin (owners w.pos*2^n)) (i : Fin 44) :
  routeBit (make w n k) i.val=fill w n k.val i:=by
 rw [routeBit,dif_pos i.isLt]
 exact congrFun (digits_rank (by decide) 44 (fill w n k.val)) i
theorem fill_fixed (w : Held) (n : Nat) (k : Fin (owners w.pos*2^n)) :
  fixed w n (make w n k):=by
 refine ⟨rfl,rfl,rfl,rfl,fun i later ↦ ?_⟩
 rw [fill_correct,fill,if_neg (Nat.not_lt.mpr later)]
theorem walk_high (d : Draw) (n i : Nat) (hi : i ≤ n) :
   walk d n / 2^(n-i)=walk d i:=by
 induction n with
 | zero =>
   have : i=0:=by omega
   simp [this]
 | succ n ih =>
   by_cases eq : i=n+1
   · simp [eq]
   · rw [show n+1-i=n-i+1 by omega,Nat.pow_succ',← Nat.div_div_eq_div_mul,walk]
     have h : (2*walk d n+(routeBit d n).val)/2=walk d n:=by omega
     rw [h,ih (by omega)]
theorem recover (d : Draw) (n i : Nat) (hi : i < n) :
  back n (walk d n) i=routeBit d i:=by
 apply Fin.ext
 simp only [back,walk_high d n (i+1) hi,walk]
 omega
theorem made_walk (w : Held) (n : Nat) (k : Fin (owners w.pos*2^n)) (room : n ≤ 44) :
   walk (make w n k) n=k.val:=by
 have key (i : Nat) (hi : i ≤ n) : walk (make w n k) i=k.val/2^(n-i):=by
   induction i with
   | zero=>rfl
   | succ i ih =>
     have val:=fill_correct w n k ⟨i,by omega⟩
     change routeBit (make w n k) i=if i < n then back n k.val i else _ at val
     rw [if_pos (show i < n from hi)] at val
     rw [walk, ih (by omega), val, show n-i=n-(i+1)+1 by omega, Nat.pow_succ,
       ← Nat.div_div_eq_div_mul]
     simp only [back]
     omega
 simpa using key n (Nat.le_refl n)
theorem unique {w : Held} {d v : Draw} {n : Nat}
    (f : fixed w n d) (g : fixed w n v) (same : walk d n=walk v n) : d=v:=by
  have own : d.owner.val=v.owner.val:=by
    have left:=walk_high d n 0 (Nat.zero_le _)
    rw [same,walk_high v n 0 (Nat.zero_le _)] at left
    exact left.symm
  have bits : ∀ i : Fin 44,routeBit d i.val=routeBit v i.val:=by
    intro i
    by_cases early : i.val < n
    · rw [← recover d n _ early,← recover v n _ early,same]
    · exact (f.2.2.2.2 i (by omega)).trans (g.2.2.2.2 i (by omega)).symm
  have route : d.route=v.route:=by
    have eq : digit (by decide) d.route = digit (by decide) v.route := by
      funext i
      simpa only [routeBit,dif_pos i.isLt] using bits i
    exact (rank_digits (by decide) 44 d.route).symm.trans
      ((congrArg (rank 44) eq).trans (rank_digits (by decide) 44 v.route))
  apply observation_injective
  obtain ⟨a,b,c,k,_⟩:=f
  obtain ⟨s,t,u,y,_⟩:=g
  simp only [observation,(guard_rule _).2,own,route,a,b,c,k,s,t,u,y]
end A156.Accepted
end
section
namespace A156.Tail
open A156.Accepted A156.Sampling
def width (p : Position):=owners p * 2^33
def span (p : Position):=width p * (8112 * (52^12 * count p))
theorem shape (p : Position) :
  (owners p=16∨owners p=32∨owners p=64)∧0 < span p:=by
 unfold span width owners arity count copies residual
 split <;> split <;> decide +kernel
theorem rectangle (p : Position) : total p=span p * (2048 * 178):=by
 unfold total span width
 rw [show 2^44=2^33*2048 by decide]
 ac_rfl
theorem positive (p : Position) : 0 < total p:=by
 rw [rectangle]
 exact Nat.mul_pos (shape p).2 (by decide)
abbrev Head (p : Position) :=
 Fin (width p) × Fin 8112 × Fin (52^12) × Fin (count p)
def heads (p : Position) : Enumeration (Head p) (span p) :=
 together (base _) (together (base _) (together (base _) (base _)))
abbrev BitEnd:=Fin 2048
abbrev Word:=Fin 178
variable {p : Position}
def held (h : Head p) (u : Word) : Held :=
 ⟨p,h.2.1,h.2.2.1,u,fun _ ↦ 0⟩
def prefixIndex (h : Head p) (a : BitEnd) : Fin (owners p * 2^44) :=
 ⟨h.1.val*2048 + a.val,by
  have:=h.1.isLt
  unfold width at this
  omega⟩
def record (h : Head p) (a : BitEnd) (u : Word) : Draw :=
 A156.Accepted.make (held h u) 44 (prefixIndex h a)
theorem final_code (h : Head p) (a : BitEnd) (u : Word) :
  walk (record h a u) 44=h.1.val*2048 + a.val :=
 made_walk _ _ _ (by decide)
def bundle (h : Head p) (a : BitEnd) (u : Word) : Local p × Fin (count p) :=
 (((record h a u).owner,(record h a u).route,h.2.1,h.2.2.1,u),h.2.2.2)
theorem unpack (h : Head p) (a : BitEnd) (u : Word) :
  atPos p (bundle h a u).1=record h a u:=rfl
theorem bundle_inj (h k : Head p) (a b : BitEnd) (u v : Word)
  (eq : bundle h a u=bundle k b v) : h=k∧a=b∧u=v:=by
 have same:=congrArg (fun y ↦ walk (atPos p y.1) 44) eq
 simp only [unpack,final_code] at same
 have s : h.1=k.1:=Fin.ext (by omega)
 exact ⟨Prod.ext s (Prod.ext (congrArg (fun z ↦ z.1.2.2.1) eq)
  (Prod.ext (congrArg (fun z ↦ z.1.2.2.2.1) eq)
   (congrArg (fun z : Local p × Fin (count p) ↦ z.2) eq))),
  Fin.ext (by omega),congrArg (fun z ↦ z.1.2.2.2.2) eq⟩
theorem bundle_onto (x : Local p × Fin (count p)) :
  ∃ h : Head p,∃ a u,bundle h a u=x:=by
 let d:=atPos p x.1
 have t : walk d 44 / 2^44=d.owner.val:=walk_high d 44 0 (by decide)
 have room : walk d 44/2048 < width p:=by
  have : d.owner.val < owners p:=d.owner.isLt
  unfold width
  omega
 let h : Head p:=(⟨walk d 44/2048,room⟩,d.root,d.ordinary,x.2)
 let a : BitEnd:=⟨walk d 44%2048,Nat.mod_lt _ (by decide)⟩
 have w : walk (record h a d.terminal) 44=walk d 44:=by
  rw [final_code]
  simp only [h,a]
  omega
 have fixedD : fixed (held h d.terminal) 44 d :=
  ⟨rfl,rfl,rfl,rfl,fun i hi ↦ False.elim (Nat.not_le.mpr i.isLt hi)⟩
 have ed:=A156.Accepted.unique (fill_fixed _ _ _) fixedD w
 refine ⟨h,a,d.terminal,Prod.ext (atPos_inj _ _ ?_) rfl⟩
 exact ed
def label (y : Target) (h : Head p) (a : BitEnd) (u : Word) : Answer :=
 localAnswer y p (bundle h a u)
theorem read_label (y : Target) (h : Head p) (a : BitEnd) (u : Word) :
  readDraw (label y h a u)=record h a u:=read_nth _ _ _
end A156.Tail
end
section
noncomputable section
namespace A156.Tail
open A156.C4 A156.Sampling A156.Partition A156.Accepted
def joint {A B : Type} (a : Mean A) (b : Mean B) : Mean (A × B) :=
  a.bind fun x ↦ b.bind fun y ↦ Mean.point (x,y)
theorem joint_atom {A B : Type} (a : Mean A) (b : Mean B) (x : A) (y : B) :
    (joint a b).prob (fun t ↦ t=(x,y)) =
      a.prob (fun u ↦ u=x) * b.prob (fun v ↦ v=y):=by
  simp only [joint,Mean.bind,Mean.point,Mean.prob,Prod.mk.injEq,ind_and,Mean.scale,Mean.right]
abbrev Rect (p : Position):=Fin (span p) × BitEnd × Word
def tails:=uniform 2048 (by decide)
def words:=uniform 178 (by decide)
def starts (p : Position):=uniform (span p) (shape p).2
def points (p : Position):=joint (starts p) (joint tails words)
variable {p : Position}
theorem rect_atom (x : Rect p) : (points p).prob (fun y ↦ y=x)=(total p : Rat)⁻¹ := by
 rcases x with ⟨i,a,u⟩
 rw [points,joint_atom,joint_atom,starts,tails,words,atom,atom,atom,rectangle]
 simp only [Rat.natCast_mul,Rat.inv_mul_rev]
 grind
def address (p : Position) (x : Rect p) : Fin (total p) :=
 (allIndices p).write (bundle ((heads p).read x.1) x.2.1 x.2.2)
theorem address_inj (p : Position) (x y : Rect p) (eq : address p x=address p y) : x=y:=by
 have e:=congrArg (allIndices p).read eq
 simp only [address,Enumeration.read_write] at e
 obtain ⟨s,t,u⟩:=bundle_inj _ _ _ _ _ _ e
 have h:=congrArg (heads p).write s
 simp only [Enumeration.write_read] at h
 exact Prod.ext h (Prod.ext t u)
theorem address_onto (p : Position) (i : Fin (total p)) : ∃ x,address p x=i:=by
 obtain ⟨h,a,u,eq⟩:=bundle_onto ((allIndices p).read i)
 refine ⟨((heads p).write h,a,u),?_⟩
 simp only [address,Enumeration.read_write,eq,Enumeration.write_read]
theorem label_visit (y : Target) (x : Rect p) :
  visit y p (address p x)=label y ((heads p).read x.1) x.2.1 x.2.2:=by
 simp only [visit,address,Enumeration.read_write,label]
def emit (β : Books) (p : Position) (i : Fin (span p)) (a : BitEnd) (u : Word) :=
 mark β (record ((heads p).read i) a u)
def source (β : Books) (p : Position) : Mean Mark :=
 (starts p).bind fun i ↦ tails.bind fun a ↦ words.bind fun u ↦ Mean.point (emit β p i a u)
def visits (β : Books) (y : Target) (p : Position) : Mean Mark :=
 (uniform (total p) (positive p)).bind fun i ↦
  Mean.point (mark β (readDraw (visit y p i)))
theorem source_eq (β : Books) (y : Target) (p : Position) :
  visits β y p=source β p:=by
 have e : (visits β y p).run=(source β p).run:=by
  funext f
  have h:=reindex (points p) (positive p) (address p)
   (address_inj p) (address_onto p) rect_atom (fun i ↦ f (mark β (readDraw (visit y p i))))
  simp only [label_visit,read_label] at h
  exact h.symm
 generalize visits β y p=a at e ⊢
 generalize source β p=b at e ⊢
 cases a
 cases b
 simp_all
end A156.Tail
end
end
section
noncomputable section
namespace A156.OneVisit
open A156.Sampling A156.Tail
open scoped Classical
theorem left_uniform {m n : Nat} (hm : 0 < m) (hn : 0 < n) (f : Fin m→ Rat) :
    (uniform (m*n) (Nat.mul_pos hm hn)).run (fun i ↦ f (splitPair i).1) =
      (uniform m hm).run f:=by
  let s:=joint (uniform m hm) (uniform n hn)
  have inj (x y : Fin m × Fin n) (eq : packPair x=packPair y) : x=y :=
    (split_pack x).symm.trans ((congrArg splitPair eq).trans (split_pack y))
  have onto (i : Fin (m*n)) : ∃ x : Fin m × Fin n,packPair x=i :=
    ⟨splitPair i,pack_split i⟩
  have eq (x : Fin m × Fin n) : s.prob (fun y ↦ y=x)=((m*n : Nat) : Rat)⁻¹ := by
    rcases x with ⟨i,j⟩
    unfold s
    rw [joint_atom,atom,atom,
      Rat.natCast_mul,Rat.inv_mul_rev,Rat.mul_comm]
  refine (reindex s _ packPair inj onto eq (fun i ↦ f (splitPair i).1)).symm.trans ?_
  simp only [s,joint,Mean.bind,Mean.point,split_pack,Mean.const]
end A156.OneVisit
end
end
section
noncomputable section
namespace A156.LastBits
open A156.Tail A156.Sampling
open scoped Classical
variable {A B : Type}
def project {n : Nat} (π : Bool→ A→ B) (L : Fin n→ Bool) (x : Fin n→ A) :=
  fun i ↦ π (L i) (x i)
theorem cons_eq {n : Nat} (π : Bool→ A→ B) (L : Fin (n+1)→ Bool) (w : Fin (n+1)→ A)
    (y : A) (v : Fin n→ A) :
    project π L (Fin.cases y v)=project π L w ↔
    π (L 0) y = π (L 0) (w 0) ∧
      project π (L ∘ Fin.succ) v=project π (L ∘ Fin.succ) (w ∘ Fin.succ):=by
  constructor
  · intro e
    exact ⟨congrFun e 0,funext fun i ↦ congrFun e i.succ⟩
  · rintro ⟨h,t⟩
    funext i
    cases i using Fin.cases with
    | zero=>exact h
    | succ i=>exact congrFun t i
theorem mask_mass (a : Mean A) (π : Bool→ A→ B) (s r : Rat)
  (uniformly : ∀ b x,a.prob (fun y ↦ π b y = π b x)=if b then s else r)
  {n : Nat} (L : Fin n→ Bool) (w : Fin n→ A) :
  (a.iid n).prob (fun v ↦ project π L v=project π L w) =
   s ^ tally L * r ^ (n - tally L):=by
 induction n with
 | zero =>
  have h (v : Fin 0→ A) : project π L v=project π L w:=by
   funext i
   exact Fin.elim0 i
  have t:=tally_le L
  simp only [Mean.iid,Mean.prob,Mean.point,ind,h,if_true,
   show tally L=0 by omega,Rat.pow_zero,Nat.sub_zero,Rat.one_mul]
 | succ n ih =>
  have pair :
    (a.iid (n+1)).prob (fun x ↦ project π L x=project π L w) =
     a.prob (fun x ↦ π (L 0) x = π (L 0) (w 0)) *
     (a.iid n).prob (fun v ↦ project π (L ∘ Fin.succ) v =
      project π (L ∘ Fin.succ) (w ∘ Fin.succ)):=by
   simp only [Mean.iid,Mean.prob,Mean.point,Mean.bind,cons_eq,ind_and,Mean.scale,Mean.right]
  rw [pair,uniformly,ih,tally_cons]
  have h:=tally_le (L ∘ Fin.succ)
  cases e : L 0 with
  | false =>
   simp only [Bool.false_eq_true,if_false]
   change r * _=s ^ tally (L ∘ Fin.succ) * r ^ (n+1 - tally (L ∘ Fin.succ))
   rw [Nat.succ_sub h,Rat.pow_succ]
   grind
  | true =>
   simp only [if_true,Nat.succ_sub_succ,Rat.pow_succ,Function.comp_def]
   grind
theorem right_coordinate {m n : Nat} (hm : 0 < m) (hn : 0 < n) (f : Fin n→ Rat) :
    (uniform (m*n) (Nat.mul_pos hm hn)).run (fun i ↦ f (splitPair i).2) =
      (uniform n hn).run f:=by
  let s:=joint (uniform m hm) (uniform n hn)
  have inj (x y : Fin m × Fin n) (eq : packPair x=packPair y) : x=y :=
    (split_pack x).symm.trans ((congrArg splitPair eq).trans (split_pack y))
  have onto (i : Fin (m*n)) : ∃ x : Fin m × Fin n,packPair x=i :=
    ⟨splitPair i,pack_split i⟩
  have eq (x : Fin m × Fin n) : s.prob (fun y ↦ y=x)=((m*n : Nat) : Rat)⁻¹ := by
    rcases x with ⟨i,j⟩
    unfold s
    rw [joint_atom,atom,atom,Rat.natCast_mul,Rat.inv_mul_rev,Rat.mul_comm]
  refine (reindex s _ packPair inj onto eq (fun i ↦ f (splitPair i).2)).symm.trans ?_
  simp only [s,joint,Mean.bind,Mean.point,split_pack,Mean.const]
theorem image_mass (a : Mean A) (f : A→ B) (b : Rat) (xs : List B) (nd : xs.Nodup)
   (atoms : ∀ y ∈ xs,a.prob (fun x ↦ f x=y)=b) :
   a.prob (fun x ↦ f x ∈ xs)=b * (xs.length : Rat):=by
 induction xs with
 | nil=>simp [Mean.prob,ind,Mean.const]
 | cons y ys ih =>
   obtain ⟨ne,nd'⟩:=List.nodup_cons.mp nd
   have split : a.prob (fun x ↦ f x ∈ y :: ys) =
       a.prob (fun x ↦ f x=y) + a.prob (fun x ↦ f x ∈ ys):=by
     unfold Mean.prob
     rw [← a.add]
     apply a.cong
     intro x
     by_cases h : f x=y
     · simp [ind,h,ne,Rat.add_zero]
     · simp [ind,h,Rat.zero_add]
   rw [split,atoms y List.mem_cons_self,ih nd' (fun z h ↦ atoms z (List.mem_cons_of_mem _ h)),
     List.length_cons,Rat.natCast_add,show ((1 : Nat) : Rat)=1 by rfl]
   grind
end A156.LastBits
end
end
section
namespace A156.Tail
open A156.Sampling A156.C4
def stratum (p : Position) : Owner :=
 if p.f1.val < 960 then
  if p.f3.val < 312 then .u16 else .u32
 else if p.f3.val < 312 then .u32 else .u64
theorem shape_slot (p : Position) :
  (stratum p).slot=slots p ∧
  owners p=(match stratum p with | .u16=>16 | .u32=>32 | .u64=>64):=by
 unfold slots owners arity weight stratum
 split <;> split <;> exact ⟨rfl,rfl⟩
def index (p : Position) :=
 let i:=p.f1.val
 let j:=p.f3.val
 let k := if i < 960 then
   if j < 312 then i*312+j else i*100+(j-312)
 else if j < 312 then 96000+(i-960)*312+j else (i-960)*100+(j-312)
 k*262144+p.f0.val*512+p.f2.val
theorem index_bound (p : Position) : index p < (stratum p).fullPos:=by
 simp only [index,stratum]
 split <;> split <;> simp only [Owner.fullPos] <;> omega
theorem index_inj (p r : Position) (c : stratum p=stratum r) (h : index p=index r) : p=r:=by
 rcases p with ⟨x,i,y,j⟩
 rcases r with ⟨a,s,b,t⟩
 have e : x.val=a.val∧i.val=s.val∧y.val=b.val∧j.val=t.val:=by
  by_cases h1 : i.val<960 <;> by_cases h2 : j.val<312 <;>
   by_cases h3 : s.val<960 <;> by_cases h4 : t.val<312 <;>
   simp [stratum,index,h1,h2,h3,h4] at c h <;> omega
 rw [Fin.ext e.1,Fin.ext e.2.1,Fin.ext e.2.2.1,Fin.ext e.2.2.2]
theorem class_bound (E : List Position) (nd : E.Nodup) (u : Owner) :
  (E.filter fun p ↦ stratum p == u).length ≤ u.fullPos:=by
 let L:=E.filter fun p ↦ stratum p == u
 have mem (p) (h : p ∈ L) : stratum p=u:=eq_of_beq (List.mem_filter.mp h).2
 have n : L.Nodup:=List.Pairwise.filter _ nd
 have inj : (L.map index).Nodup:=by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ n
  intro p r hp hr ne eq
  exact ne (index_inj p r ((mem p hp).trans (mem r hr).symm) eq)
 have ss : (L.map index) ⊆ List.range u.fullPos:=by
  intro x h
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h
  apply List.mem_range.mpr
  rw [← mem p hp]
  exact index_bound p
 simpa [L] using inj.length_le_of_subset ss
end A156.Tail
namespace A156.Tail
open A156.Sampling A156.C4
def retained (E : List Position):=(E.map slots).sum
def population (E : List Position) (u : Owner):=(E.filter fun p ↦ stratum p == u).length
theorem retained_eq (E : List Position) :
  retained E=25*population E .u16 + 30*population E .u32 + 36*population E .u64:=by
 unfold retained population
 induction E with
 | nil=>rfl
 | cons p E ih =>
  simp only [List.map_cons,List.sum_cons,ih,List.filter_cons,← (shape_slot p).1]
  cases stratum p <;> simp [Owner.slot] <;> omega
theorem retained_cap (E : List Position) (nd : E.Nodup) : retained E ≤ Y0:=by
 have h (u : Owner) : population E u ≤ u.fullPos:=class_bound E nd u
 have a:=h .u16
 have b:=h .u32
 have c:=h .u64
 rw [retained_eq,Y0]
 simp only [Owner.fullPos] at a b c
 omega
theorem retained_answers (E : List Position) : (E.map total).sum=retained E * unitMass :=
 sum_position E
end A156.Tail
end
section
namespace A156.Tail
abbrev Quad:=Nat × Nat × Nat × Nat
def table : List Quad:=[
 (0,0,4,5),(0,0,5,4),(0,1,3,5),(0,1,4,4),(0,1,5,3),
 (0,2,2,5),(0,2,3,4),(0,2,4,3),(0,2,5,2),(0,3,1,5),
 (0,3,2,4),(0,3,3,3),(0,3,4,2),(0,3,5,1),(0,4,0,5),
 (0,4,1,4),(0,4,2,3),(0,4,3,2),(0,4,4,1),(0,4,5,0),
 (0,5,0,4),(0,5,1,3),(0,5,2,2),(0,5,3,1),(0,5,4,0),
 (0,6,0,3),(0,6,1,2),(0,6,2,1),(0,6,3,0),(0,7,0,2),
 (0,7,1,1),(0,7,2,0),(0,8,0,1),(0,8,1,0),(1,0,3,5),
 (1,0,4,4),(1,0,5,3),(1,1,2,5),(1,1,3,4),(1,1,4,3),
 (1,1,5,2),(1,2,1,5),(1,2,2,4),(1,2,3,3),(1,2,4,2),
 (1,2,5,1),(1,3,0,5),(1,3,1,4),(1,3,2,3),(1,3,3,2),
 (1,3,4,1),(1,3,5,0),(1,4,0,4),(1,4,1,3),(1,4,2,2),
 (1,4,3,1),(1,4,4,0),(1,5,0,3),(1,5,1,2),(1,5,2,1),
 (1,5,3,0),(1,6,0,2),(1,6,1,1),(1,6,2,0),(1,7,0,1),
 (1,7,1,0),(1,8,0,0),(2,0,2,5),(2,0,3,4),(2,0,4,3),
 (2,0,5,2),(2,1,1,5),(2,1,2,4),(2,1,3,3),(2,1,4,2),
 (2,1,5,1),(2,2,0,5),(2,2,1,4),(2,2,2,3),(2,2,3,2),
 (2,2,4,1),(2,2,5,0),(2,3,0,4),(2,3,1,3),(2,3,2,2),
 (2,3,3,1),(2,3,4,0),(2,4,0,3),(2,4,1,2),(2,4,2,1),
 (2,4,3,0),(2,5,0,2),(2,5,1,1),(2,5,2,0),(2,6,0,1),
 (2,6,1,0),(2,7,0,0),(3,0,1,5),(3,0,2,4),(3,0,3,3),
 (3,0,4,2),(3,0,5,1),(3,1,0,5),(3,1,1,4),(3,1,2,3),
 (3,1,3,2),(3,1,4,1),(3,1,5,0),(3,2,0,4),(3,2,1,3),
 (3,2,2,2),(3,2,3,1),(3,2,4,0),(3,3,0,3),(3,3,1,2),
 (3,3,2,1),(3,3,3,0),(3,4,0,2),(3,4,1,1),(3,4,2,0),
 (3,5,0,1),(3,5,1,0),(3,6,0,0),(4,0,0,5),(4,0,1,4),
 (4,0,2,3),(4,0,3,2),(4,0,4,1),(4,0,5,0),(4,1,0,4),
 (4,1,1,3),(4,1,2,2),(4,1,3,1),(4,1,4,0),(4,2,0,3),
 (4,2,1,2),(4,2,2,1),(4,2,3,0),(4,3,0,2),(4,3,1,1),
 (4,3,2,0),(4,4,0,1),(4,4,1,0),(4,5,0,0),(5,0,0,4),
 (5,0,1,3),(5,0,2,2),(5,0,3,1),(5,0,4,0),(5,1,0,3),
 (5,1,1,2),(5,1,2,1),(5,1,3,0),(5,2,0,2),(5,2,1,1),
 (5,2,2,0),(5,3,0,1),(5,3,1,0),(5,4,0,0),(6,0,0,3),
 (6,0,1,2),(6,0,2,1),(6,0,3,0),(6,1,0,2),(6,1,1,1),
 (6,1,2,0),(6,2,0,1),(6,2,1,0),(6,3,0,0),(7,0,0,2),
 (7,0,1,1),(7,0,2,0),(7,1,0,1),(7,1,1,0),(7,2,0,0),
 (8,0,0,1),(8,0,1,0),(8,1,0,0)
]
theorem table_card : table.length=178:=by decide +kernel
def row (i : Word):=table[i.val]'(table_card.symm ▸ i.isLt)
def readWord (i : Word) (k : Fin 4) :=
 match k.val with
 | 0=>(row i).1
 | 1=>(row i).2.1
 | 2=>(row i).2.2.1
 | _=>(row i).2.2.2
theorem table_ranks : (List.finRange 178).map row=table:=by decide +kernel
def good (x y : Quad) :=
 decide (x.2.1 ≤ y.2.1∧x.2.2.1 ≤ y.2.2.1∧x.2.2.2 ≤ y.2.2.2)
def wins (x : Quad):=(table.map fun y ↦ if good x y then 1 else 0).sum
theorem total_wins : (table.map wins).sum=3976:=by decide +kernel
end A156.Tail
end
section
namespace Vector156
open R1R2.Wire Route156
def little : List UInt8→ Nat
 | []=>0
 | x :: xs=>x.toNat + 256 * little xs
theorem little_bound (xs : List UInt8) : little xs < 256^xs.length:=by
 induction xs with
 | nil=>decide
 | cons x xs ih =>
  have h : x.toNat < 256:=x.toNat_lt
  rw [little,List.length_cons,Nat.pow_succ']
  omega
theorem little_drop (xs : List UInt8) (i : Nat) :
  little xs / 256^i=little (xs.drop i):=by
 induction i generalizing xs with
 | zero=>simp
 | succ i ih =>
  cases xs with
  | nil=>simp [little]
  | cons x xs =>
   have h : x.toNat < 256:=x.toNat_lt
   rw [little,Nat.pow_succ',← Nat.div_div_eq_div_mul,List.drop_succ_cons,
    Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt h,Nat.zero_add,ih]
def limb (n i : Nat):=n / base^i % base
theorem shifted (n j : Nat) :
  limb (n / 2^20690) j =
   limb n (646+j) / 2^18 + 16384 * (limb n (647+j) % 2^18):=by
 have eq : 2^20690 * base^j=base^(646+j) * 2^18:=by
  rw [Nat.pow_add,Nat.mul_right_comm (base^646),← show 2^20690=base^646 * 2^18 by
   decide +kernel]
 have eq2 : 647+j=(646+j)+1:=by omega
 unfold limb
 rw [Nat.div_div_eq_div_mul,eq,← Nat.div_div_eq_div_mul,eq2,Nat.pow_succ base (646+j),
  ← Nat.div_div_eq_div_mul]
 generalize n / base^(646+j)=t
 unfold base
 omega
theorem guard_word {n : Nat} (h : n < 2^width) : limb n 687=0:=by
  have bound : n < base^687 := Nat.lt_of_lt_of_le h (by decide +kernel)
  rw [limb,Nat.div_eq_of_lt bound,Nat.zero_mod]
end Vector156
end
section
namespace A156.Codec
open R1R2.Wire
structure View (rs : List Nat) (A : Type) where
 get : Digits rs→ A
 put : A→ Digits rs
 get_put : ∀ a,get (put a)=a
 put_get : ∀ d,put (get d)=d
namespace View
def nil : View [] Unit:=⟨id,id,fun _=>rfl,fun _=>rfl⟩
def one (r : Nat) {rs : List Nat} {A : Type} (v : View rs A) :
    View (r :: rs) (Fin r × A) where
  get d:=(d.1,v.get d.2)
  put a:=(a.1,v.put a.2)
  get_put a:=by simp [v.get_put]
  put_get d:=by simp [v.put_get]; rfl
def prepend {n : Nat} {A : Type} (x : A) (xs : Fin n→ A) : Fin (n+1)→ A
  | ⟨0,_⟩=>x
  | ⟨i+1,h⟩=>xs ⟨i,Nat.lt_of_succ_lt_succ h⟩
theorem prepend_zero {n : Nat} {A : Type} (x : A) (xs : Fin n→ A) :
    prepend x xs 0=x:=rfl
theorem prepend_succ {n : Nat} {A : Type} (x : A) (xs : Fin n→ A) (i : Fin n) :
    prepend x xs i.succ=xs i:=rfl
def more (r n : Nat) {rs : List Nat} {A : Type}
    (v : View rs ((Fin n→ Fin r) × A)) : View (r::rs) ((Fin (n+1)→ Fin r) × A) where
  get d :=
    let rest:=v.get d.2
    (prepend d.1 rest.1,rest.2)
  put a:=(a.1 0,v.put (fun i=>a.1 i.succ,a.2))
  get_put a:=by
    simp only [v.get_put]
    refine Prod.ext ?_ rfl
    funext i
    cases i using Fin.cases <;> rfl
  put_get d:=by
    simp only [prepend_zero,prepend_succ,v.put_get]
    rfl
def many (n r : Nat) {rs : List Nat} {A : Type} (v : View rs A) :
    View (List.replicate n r ++ rs) ((Fin n→ Fin r) × A) :=
  match n with
  | 0=>{
      get d:=(fun i=>Fin.elim0 i,v.get d)
      put a:=v.put a.2
      get_put a:=by
        apply Prod.ext _ (v.get_put _)
        funext i
        exact Fin.elim0 i
      put_get d:=v.put_get d
    }
  | k+1=>more r k (many k r v)
def change {rs ss : List Nat} {A : Type} (h : rs=ss) (v : View rs A) : View ss A :=
  h ▸ v
end View
end A156.Codec
end
section
namespace A156.Codec
open R1R2.Wire
inductive Slot where
 | top | layer0 | layer1 | layer2 | layer3
 deriving DecidableEq,Repr
def lowBits : Slot→ Nat
 | .top=>84
 | .layer0=>104
 | .layer1=>104
 | .layer2=>104
 | .layer3=>104
def highRad : Slot→ Nat
 | .top=>163
 | .layer0=>206
 | .layer1=>161
 | .layer2=>206
 | .layer3=>161
def carryRad : Slot→ Nat
 | .top=>121248
 | .layer0=>47742
 | .layer1=>61265
 | .layer2=>47742
 | .layer3=>61265
def cap : Slot→ Nat
 | .top=>150 * 2^101
 | _=>150 * 2^120
structure Split (bits radix : Nat) where
 lo : Fin (2^bits)
 hi : Fin radix
def Split.value {bits radix : Nat} (x : Split bits radix) : Nat :=
  2^bits * x.hi.val + x.lo.val
structure Nonces where
 n0 : Fin 9
 n1 : Fin 9
 n2 : Fin 9
 n3 : Fin 12
 n4 : Fin 33
structure CodecValue where
 salt : Fin (2^97)
 chain : Fin 132→ Split 121 150
 stream : BitVec 4121
 matched : Fin 36→ Fin 150
 nonces : Nonces
 quot : (s : Slot)→ Split (lowBits s) (highRad s)
abbrev Carries:=(s : Slot)→ Fin (carryRad s)
def Pass (v : CodecValue) (c : Carries) : Prop :=
 ∀ s,(v.quot s).value * carryRad s + (c s).val < cap s
private def layout : List Nat :=
 (2^97) ::
 List.replicate 132 (2^121) ++
 (2^4121) ::
 (2^84) ::
 (2^104) ::
 (2^104) ::
 (2^104) ::
 (2^104) ::
 List.replicate 132 (150) ++
 List.replicate 36 (150) ++
 (9) ::
 (9) ::
 (9) ::
 (12) ::
 (33) ::
 (163) ::
 (206) ::
 (161) ::
 (206) ::
 (161) ::
 []
private theorem layout_exact : layout=fields:=by decide +kernel
private abbrev Blocks :=
 Fin (2^97) ×
 (Fin 132→ Fin (2^121)) ×
 Fin (2^4121) ×
 Fin (2^84) ×
 Fin (2^104) ×
 Fin (2^104) ×
 Fin (2^104) ×
 Fin (2^104) ×
 (Fin 132→ Fin (150)) ×
 (Fin 36→ Fin (150)) ×
 Fin (9) ×
 Fin (9) ×
 Fin (9) ×
 Fin (12) ×
 Fin (33) ×
 Fin (163) ×
 Fin (206) ×
 Fin (161) ×
 Fin (206) ×
 Fin (161) ×
 Unit
private def grouping : View layout Blocks :=
 View.one (2^97) <|
 View.many 132 (2^121) <|
 View.one (2^4121) <|
 View.one (2^84) <|
 View.one (2^104) <|
 View.one (2^104) <|
 View.one (2^104) <|
 View.one (2^104) <|
 View.many 132 (150) <|
 View.many 36 (150) <|
 View.one (9) <|
 View.one (9) <|
 View.one (9) <|
 View.one (12) <|
 View.one (33) <|
 View.one (163) <|
 View.one (206) <|
 View.one (161) <|
 View.one (206) <|
 View.one (161) <|
 View.nil
private def ofBlocks (b : Blocks) : CodecValue :=
 let (salt,lows,stream,topLow,layer0Low,layer1Low,layer2Low,layer3Low,highs,matched,nonce0,nonce1,nonce2,nonce3,nonce4,topHigh,layer0High,layer1High,layer2High,layer3High,_):=b
 { salt := salt
   chain:=fun i=>⟨lows i,highs i⟩
   stream:=BitVec.ofFin stream
   matched:=matched
   nonces:=⟨nonce0,nonce1,nonce2,nonce3,nonce4⟩
   quot := fun s => match s with
     | .top=>⟨topLow,topHigh⟩
     | .layer0=>⟨layer0Low,layer0High⟩
     | .layer1=>⟨layer1Low,layer1High⟩
     | .layer2=>⟨layer2Low,layer2High⟩
     | .layer3=>⟨layer3Low,layer3High⟩
 }
private def toBlocks (v : CodecValue) : Blocks :=
 (v.salt,
  (fun i=>(v.chain i).lo),
  v.stream.toFin,
  (v.quot .top).lo,
  (v.quot .layer0).lo,
  (v.quot .layer1).lo,
  (v.quot .layer2).lo,
  (v.quot .layer3).lo,
  (fun i=>(v.chain i).hi),
  v.matched,
  v.nonces.n0,
  v.nonces.n1,
  v.nonces.n2,
  v.nonces.n3,
  v.nonces.n4,
  (v.quot .top).hi,
  (v.quot .layer0).hi,
  (v.quot .layer1).hi,
  (v.quot .layer2).hi,
  (v.quot .layer3).hi,())
private theorem unpack_pack (v : CodecValue) : ofBlocks (toBlocks v)=v:=by
 cases v
 simp only [ofBlocks,toBlocks]
 congr 1
 funext i
 cases i <;> rfl
private theorem pack_unpack (b : Blocks) : toBlocks (ofBlocks b)=b:=by rfl
private def blockView : View fields Blocks:=View.change layout_exact grouping
def wireView : View fields CodecValue where
 get d:=ofBlocks (blockView.get d)
 put v:=blockView.put (toBlocks v)
 get_put v:=by rw [blockView.get_put,unpack_pack]
 put_get d:=by rw [pack_unpack,blockView.put_get]
end A156.Codec
end
section
namespace A156.Codec
open R1R2.Wire Vector156
def encode (v : CodecValue) : BitVec (8*2745):=write width fields (wireView.put v)
def decode (b : BitVec (8*2745)) : Option CodecValue:=(read fields b).map wireView.get
theorem decode_encode (v : CodecValue) : decode (encode v)=some v:=by
 have h : read fields (encode v)=some (wireView.put v):=parse_after_write _
 rw [decode,h,Option.map_some,wireView.get_put]
theorem encode_decode {b : BitVec (8*2745)} {v : CodecValue}
    (h : decode b=some v) : encode v=b:=by
  obtain ⟨d,hd,rfl⟩:=Option.map_eq_some_iff.mp h
  rw [encode,wireView.put_get,canonical _ _ hd]
theorem trailer_failure (b : BitVec (8*2745)) :
  decode b=none ↔ side ≤ stage b 42:=by
 rw [decode,Option.map_eq_none_iff]
 exact trailer_cut b
def octets : Nat→ Nat→ List UInt8
 | 0,_=>[]
 | k+1,x=>UInt8.ofNat x :: octets k (x / 256)
theorem octets_length (k x : Nat) : (octets k x).length=k:=by
 induction k generalizing x <;> simp_all [octets]
theorem little_octets (k x : Nat) (hx : x < 256^k) : little (octets k x)=x:=by
 induction k generalizing x with
 | zero=>simp at hx; simp [octets,little,hx]
 | succ k ih =>
  rw [Nat.pow_succ'] at hx
  rw [octets,little,UInt8.toNat_ofNat',ih _ (Nat.div_lt_of_lt_mul hx)]
  exact Nat.mod_add_div x 256
theorem octets_little (xs : List UInt8) : octets xs.length (little xs)=xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih =>
   have hx : x.toNat < 256:=x.toNat_lt
   have e : UInt8.ofNat (x.toNat + 256 * little xs)=x:=by
     have h:=UInt8.ofNat_toNat (x:=UInt8.ofNat (x.toNat + 256 * little xs))
     rw [UInt8.toNat_ofNat', show 2^8 = (256:Nat) by decide, Nat.add_mul_mod_self_left,
       Nat.mod_eq_of_lt hx,UInt8.ofNat_toNat] at h
     exact h.symm
   rw [List.length_cons, octets, little, e, Nat.add_mul_div_left _ _ (by decide),
     Nat.div_eq_of_lt hx,Nat.zero_add,ih]
def emit (b : BitVec (8*2745)):=octets 2745 b.toNat
def load (xs : List UInt8):=BitVec.ofNat (8*2745) (little xs)
theorem load_value (xs : List UInt8) (h : xs.length=2745) :
  (load xs).toNat=little xs:=by
 have hb:=little_bound xs
 rw [h,show 256^2745=(2:Nat)^(8*2745) by decide +kernel] at hb
 exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hb)
theorem emit_load (xs : List UInt8) (h : xs.length=2745) :
  emit (load xs)=xs:=by
 rw [emit,load_value _ h,← h]
 exact octets_little xs
theorem load_emit (b : BitVec (8*2745)) : load (emit b)=b:=by
 apply BitVec.eq_of_toNat_eq
 rw [emit,load_value _ (octets_length _ _),little_octets]
 rw [show 256^2745=(2:Nat)^(8*2745) by decide +kernel]
 exact b.isLt
def encodeBytes (v : CodecValue):=emit (encode v)
def decodeBytes (xs : List UInt8) : Option CodecValue :=
 if xs.length=2745 then decode (load xs) else none
theorem length_encodeBytes (v : CodecValue) : (encodeBytes v).length=2745 :=
 octets_length _ _
theorem decode_encode_bytes (v : CodecValue) :
  decodeBytes (encodeBytes v)=some v:=by
 rw [decodeBytes,if_pos (length_encodeBytes v),encodeBytes,load_emit,decode_encode]
theorem encode_decode_bytes {xs : List UInt8} {v : CodecValue}
    (h : decodeBytes xs=some v) : encodeBytes v=xs:=by
  unfold decodeBytes at h
  split at h
  · rw [encodeBytes,encode_decode h,emit_load _ (by assumption)]
  · contradiction
theorem accepted_bytes {xs : List UInt8} {v : CodecValue} :
    decodeBytes xs=some v ↔ encodeBytes v=xs :=
  ⟨encode_decode_bytes,fun e=>e ▸ decode_encode_bytes v⟩
end A156.Codec
end
section
namespace A156.Codec
open R1R2.Wire Route156
theorem Split.bound {w r : Nat} (z : Split w r) : z.value < 2^w * r:=by
  have h:=Nat.mul_le_mul_left (2^w) (Nat.succ_le_of_lt z.hi.isLt)
  rw [Nat.mul_succ] at h
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left z.lo.isLt _) h
theorem Split.injective {w r : Nat} : Function.Injective (@Split.value w r):=by
  intro a b e
  obtain ⟨hh,hl⟩:=join_unique a.lo.isLt b.lo.isLt e
  cases a
  cases b
  congr 1
  · exact Fin.ext hl
  · exact Fin.ext hh
def Split.fromFin {w r : Nat} (v : Fin (2^w*r)) : Split w r :=
  ⟨⟨v.val % 2^w, Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 2))⟩,
   ⟨v.val / 2^w,Nat.div_lt_of_lt_mul v.isLt⟩⟩
theorem Split.fromFin_value {w r : Nat} (v : Fin (2^w*r)) :
    (Split.fromFin v).value=v.val:=Nat.div_add_mod _ _
theorem capacity_join (s : Slot) :
  0 < carryRad s∧cap s ≤ carryRad s * (2^(lowBits s) * highRad s) ∧
  (highRad s - 1) * 2^(lowBits s) * carryRad s < cap s:=by
 cases s <;> decide +kernel
abbrev Part (s : Slot):=Split (lowBits s) (highRad s)
abbrev Cr (s : Slot):=Fin (carryRad s)
def join (s : Slot) (q : Part s) (c : Cr s):=q.value * carryRad s + c.val
def strip (s : Slot) (v : Fin (cap s)) : Part s × Cr s :=
 (Split.fromFin ⟨v.val / carryRad s,
   Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le v.isLt (capacity_join s).2.1)⟩,
  ⟨v.val % carryRad s,Nat.mod_lt _ (capacity_join s).1⟩)
theorem join_strip_all (s : Slot) (v : Fin (cap s)) :
  join s (strip s v).1 (strip s v).2=v.val:=by
 simp only [join,strip,Split.fromFin_value]
 rw [Nat.mul_comm,Nat.div_add_mod]
def joinsOK (v : CodecValue) (c : Carries) : Bool :=
 let test (s : Slot):=decide (join s (v.quot s) (c s) < cap s)
 test .top && test .layer0 && test .layer1 && test .layer2 && test .layer3
theorem joinsOK_iff (v : CodecValue) (c : Carries) : joinsOK v c=true ↔ Pass v c:=by
 simp only [joinsOK,Bool.and_eq_true,decide_eq_true_eq]
 constructor
 · rintro ⟨⟨⟨⟨h,a⟩,b⟩,d⟩,e⟩ s
   cases s
   · exact h
   · exact a
   · exact b
   · exact d
   · exact e
 · intro h
   exact ⟨⟨⟨⟨h .top,h .layer0⟩,h .layer1⟩,h .layer2⟩,h .layer3⟩
def checked (c : Carries) (xs : List UInt8) : Option CodecValue :=
 (decodeBytes xs).bind fun v=>if joinsOK v c then some v else none
theorem checked_iff {c : Carries} {xs : List UInt8} {v : CodecValue} :
    checked c xs=some v ↔ encodeBytes v=xs∧Pass v c:=by
  rw [checked,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨u,hu,h⟩
    split at h
    · cases Option.some.inj h
      exact ⟨encode_decode_bytes hu,(joinsOK_iff _ _).mp (by assumption)⟩
    · contradiction
  · rintro ⟨rfl,h⟩
    exact ⟨v,decode_encode_bytes v,if_pos ((joinsOK_iff _ _).mpr h)⟩
def Valid (semantic : CodecValue→ Prop) (c : Carries) (xs : List UInt8) :=
 ∃ v,checked c xs=some v∧semantic v
end A156.Codec
end
section
noncomputable section
namespace A156.Early.Weighted
open A156.Trace A156.Frequency
open scoped Classical
variable {A B K Q V : Type}
def wsum (xs : List A) (w : A→ Nat) : Nat :=
 (xs.map w).sum
@[simp] theorem wsum_nil (w : A→ Nat) : wsum [] w=0:=rfl
@[simp] theorem wsum_cons (a : A) (xs : List A) (w : A→ Nat) :
  wsum (a :: xs) w=w a + wsum xs w:=rfl
theorem wsum_congr (xs : List A) {u v : A→ Nat} (h : ∀ a ∈ xs,u a=v a) :
    wsum xs u=wsum xs v:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih =>
    simp only [wsum_cons]
    rw [h a List.mem_cons_self,ih (fun b hb=>h b (List.mem_cons_of_mem a hb))]
theorem wsum_le (xs : List A) {u v : A→ Nat} (h : ∀ a ∈ xs,u a ≤ v a) :
    wsum xs u ≤ wsum xs v:=by
  induction xs with
  | nil=>exact Nat.zero_le _
  | cons a xs ih =>
    simp only [wsum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self)
      (ih (fun b hb=>h b (List.mem_cons_of_mem a hb)))
theorem wsum_add (xs : List A) (u v : A→ Nat) :
  wsum xs (fun a=>u a + v a)=wsum xs u + wsum xs v:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih =>
  simp only [wsum_cons,ih]
  omega
theorem wsum_mul_left (xs : List A) (c : Nat) (u : A→ Nat) :
  wsum xs (fun a=>c * u a)=c * wsum xs u:=by
 induction xs with
 | nil=>simp
 | cons a xs ih =>
  simp only [wsum_cons,ih,Nat.mul_add]
theorem wsum_const (xs : List A) (c : Nat) :
  wsum xs (fun _=>c)=xs.length * c:=by
 induction xs with
 | nil=>simp
 | cons _ xs ih =>
  simp only [wsum_cons,ih,List.length_cons,Nat.succ_mul]
  omega
theorem wsum_zero (xs : List A) : wsum xs (fun _=>0)=0:=by
 simpa using wsum_const xs 0
private theorem perm_sum_nat {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.sum=l₂.sum:=by
  induction h with
  | nil=>rfl
  | cons x _ ih=>simp only [List.sum_cons,ih]
  | swap x y l=>simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2=>exact ih1.trans ih2
theorem wsum_perm {xs ys : List A} (h : xs.Perm ys) (w : A→ Nat) :
    wsum xs w=wsum ys w :=
  perm_sum_nat (h.map w)
theorem wsum_map (xs : List A) (f : A→ B) (w : B→ Nat) :
  wsum (xs.map f) w=wsum xs (fun a=>w (f a)):=by
 simp [wsum,List.map_map,Function.comp_def]
theorem wsum_ind_eq_mass (xs : List A) (p : A→ Prop) :
  wsum xs (fun a=>if p a then 1 else 0)=mass xs p:=by
 induction xs with
 | nil=>simp [mass]
 | cons a xs ih =>
  simp only [wsum_cons,ih,mass,List.countP_cons]
  by_cases hp : p a <;> simp [hp] <;> omega
theorem wsum_sum_list (xs : List A) (bs : List B) (f : B→ A→ Nat) :
  (bs.map fun b=>wsum xs (f b)).sum=wsum xs (fun a=>(bs.map fun b=>f b a).sum):=by
 induction bs with
 | nil=>simp [wsum_zero]
 | cons b bs ih =>
  simp only [List.map_cons,List.sum_cons,ih,wsum_add]
private theorem sum_ite_eq_zero_of_not_mem [DecidableEq K] (ks : List K) (k0 : K)
  (hnot : k0 ∉ ks) (v : Nat) :
  (ks.map fun k=>if k0=k then v else 0).sum=0:=by
 induction ks with
 | nil=>rfl
 | cons k ks ih =>
  have hne : k0 ≠ k:=fun he=>hnot (he ▸ List.mem_cons_self)
  have hnot' : k0 ∉ ks := fun hm => hnot (List.mem_cons_of_mem k hm)
  simp only [List.map_cons,List.sum_cons,if_neg hne,Nat.zero_add]
  exact ih hnot'
theorem sum_ite_eq_of_nodup [DecidableEq K] (ks : List K) (nd : ks.Nodup)
   (k0 : K) (mem : k0 ∈ ks) (v : Nat) :
   (ks.map fun k=>if k0=k then v else 0).sum=v:=by
 induction ks with
 | nil=>cases mem
 | cons k ks ih =>
   obtain ⟨hnot,nd'⟩:=List.nodup_cons.mp nd
   simp only [List.map_cons,List.sum_cons]
   by_cases he : k0=k
   · subst he
     rw [if_pos rfl,sum_ite_eq_zero_of_not_mem ks k0 hnot v,Nat.add_zero]
   · rw [if_neg he,Nat.zero_add]
     have hm : k0 ∈ ks:=(List.mem_cons.mp mem).resolve_left he
     exact ih nd' hm
def dedup [DecidableEq K] : List K→ List K
 | []=>[]
 | a :: l=>if a ∈ l then dedup l else a :: dedup l
theorem mem_dedup [DecidableEq K] (l : List K) (x : K) : x ∈ dedup l ↔ x ∈ l:=by
 induction l with
 | nil=>simp [dedup]
 | cons a l ih =>
   unfold dedup
   split
   · rename_i ha
     rw [ih,List.mem_cons]
     exact ⟨Or.inr,fun h=>h.elim (fun e=>e ▸ ha) id⟩
   · simp [List.mem_cons,ih]
theorem nodup_dedup [DecidableEq K] (l : List K) : (dedup l).Nodup:=by
 induction l with
 | nil=>exact List.nodup_nil
 | cons a l ih =>
   unfold dedup
   split
   · exact ih
   · rename_i ha
     exact List.nodup_cons.mpr ⟨fun hm=>ha ((mem_dedup l a).mp hm),ih⟩
theorem wsum_partition [DecidableEq K] (xs : List A) (key : A→ K) (f : A→ Nat) :
  wsum xs f =
   ((dedup (xs.map key)).map fun k=>wsum xs (fun a=>if key a=k then f a else 0)).sum:=by
 rw [wsum_sum_list]
 apply wsum_congr
 intro a ha
 have hmem : key a ∈ dedup (xs.map key) :=
  (mem_dedup _ _).mpr (List.mem_map_of_mem ha)
 exact (sum_ite_eq_of_nodup _ (nodup_dedup _) (key a) hmem (f a)).symm
def InvarAt [DecidableEq Q] (x : Q) (f : (Q→ V)→ B) : Prop :=
 ∀ g v,f (put g x v)=f g
theorem invarAt_const [DecidableEq Q] (x : Q) (b : B) :
  InvarAt (V:=V) x (fun _=>b) :=
 fun _ _=>rfl
theorem wsum_balanced_eq [DecidableEq Q] [DecidableEq V] {xs : List (Q→ V)} {x : Q}
    (unif : Balanced xs x) {w : (Q→ V)→ Nat} (inv : InvarAt x w) (a b : V) :
    wsum xs (fun g=>if g x=a then w g else 0) =
    wsum xs (fun g=>if g x=b then w g else 0):=by
  have he : wsum (xs.map (swap x a b)) (fun g=>if g x=a then w g else 0) =
      wsum xs (fun g=>if g x=a then w g else 0) :=
    wsum_perm (unif a b) _
  rw [← he,wsum_map]
  apply wsum_congr
  intro g _
  have hw : w (swap x a b g)=w g:=inv g (Frequency.flip a b (g x))
  have hgx : swap x a b g x=a ↔ g x=b:=by
    rw [swap,put_self]
    unfold Frequency.flip
    split <;> grind
  rw [hw]
  by_cases h : g x=b
  · rw [if_pos (hgx.mpr h),if_pos h]
  · rw [if_neg (fun h' => h (hgx.mp h')), if_neg h]
theorem wsum_count_fibers [DecidableEq Q] [DecidableEq V] {xs : List (Q→ V)} {x : Q}
    (unif : Balanced xs x) {w : (Q→ V)→ Nat} (inv : InvarAt x w)
    {n : Nat} (e : Fin n→ V) (inj : ∀ i j,e i=e j→ i=j) (v0 : V) :
    wsum xs (fun g=>if ∃ i,e i=g x then w g else 0) =
      n * wsum xs (fun g=>if g x=v0 then w g else 0):=by
  have go (l : List (Fin n)) (nd : l.Nodup) :
      wsum xs (fun g=>if ∃ i ∈ l,e i=g x then w g else 0) =
        l.length * wsum xs (fun g=>if g x=v0 then w g else 0):=by
    induction l with
    | nil=>simp [wsum_zero]
    | cons i l ih =>
      obtain ⟨hnot,nd'⟩:=List.nodup_cons.mp nd
      have hsplit : ∀ g ∈ xs,
          (if ∃ j ∈ i :: l,e j=g x then w g else 0) =
          (if g x=e i then w g else 0) + (if ∃ j ∈ l,e j=g x then w g else 0):=by
        intro g _
        by_cases hi : g x=e i
        · have hno : ¬ ∃ j ∈ l,e j=g x:=by
            rintro ⟨j,hj,he⟩
            exact hnot (inj j i (he.trans hi) ▸ hj)
          have hyes : ∃ j ∈ i :: l,e j=g x:=⟨i,List.mem_cons_self,hi.symm⟩
          rw [if_pos hyes,if_pos hi,if_neg hno,Nat.add_zero]
        · have heq : (∃ j ∈ i :: l,e j=g x) ↔ (∃ j ∈ l,e j=g x):=by
            constructor
            · rintro ⟨j,hj,hje⟩
              rcases List.mem_cons.mp hj with rfl | hj'
              · exact absurd hje.symm hi
              · exact ⟨j,hj',hje⟩
            · rintro ⟨j,hj,hje⟩
              exact ⟨j,List.mem_cons_of_mem i hj,hje⟩
          by_cases hl : ∃ j ∈ l,e j=g x
          · rw [if_pos (heq.mpr hl),if_neg hi,if_pos hl,Nat.zero_add]
          · rw [if_neg (fun h' => hl (heq.mp h')), if_neg hi, if_neg hl, Nat.zero_add]
      rw [wsum_congr xs hsplit,wsum_add,wsum_balanced_eq unif inv (e i) v0,ih nd',
          List.length_cons,Nat.succ_mul,Nat.add_comm]
  have hfin:=go (List.finRange n) (List.nodup_finRange n)
  rw [List.length_finRange] at hfin
  rw [← hfin]
  apply wsum_congr
  intro g _
  have heq : (∃ i : Fin n,e i=g x) ↔ (∃ i ∈ List.finRange n,e i=g x):=by
    simp [List.mem_finRange]
  by_cases h : ∃ i : Fin n,e i=g x
  · rw [if_pos h,if_pos (heq.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (heq.mpr h'))]
theorem wsum_full_fiber [DecidableEq Q] [DecidableEq V] {xs : List (Q→ V)} {x : Q}
    (unif : Balanced xs x) {w : (Q→ V)→ Nat} (inv : InvarAt x w)
    {D : Nat} (eAll : Fin D→ V) (inj : ∀ i j,eAll i=eAll j→ i=j)
    (surj : ∀ a : V,∃ i,eAll i=a) (v0 : V) :
    wsum xs w=D * wsum xs (fun g=>if g x=v0 then w g else 0):=by
  have h:=wsum_count_fibers unif inv eAll inj v0
  rw [← h]
  apply wsum_congr
  intro g _
  rw [if_pos (surj (g x))]
structure UniformExtract (V G : Type) (G_card F : Nat) where
 startOf : V→ G
 v0 : V
 eAll : Fin (G_card * F)→ V
 injAll : ∀ i j,eAll i=eAll j→ i=j
 surjAll : ∀ a : V,∃ i,eAll i=a
 fiber : G→ Fin F→ V
 fiber_inj : ∀ r i j,fiber r i=fiber r j→ i=j
 fiber_iff : ∀ r a,startOf a=r ↔ ∃ i,fiber r i=a
theorem wsum_uniform_target [DecidableEq Q] [DecidableEq V] {G : Type} [DecidableEq G]
    {G_card F : Nat} (ext : UniformExtract V G G_card F)
    {xs : List (Q→ V)} {q : Q} (unif : Balanced xs q)
    {w : (Q→ V)→ Nat} (invW : InvarAt q w)
    {f : (Q→ V)→ Option G} (invF : InvarAt q f) :
    G_card * wsum xs (fun g=>if f g=some (ext.startOf (g q)) then w g else 0) =
      wsum xs (fun g=>if (f g).isSome then w g else 0):=by
  rw [wsum_partition xs f (fun g=>if f g=some (ext.startOf (g q)) then w g else 0),
      wsum_partition xs f (fun g=>if (f g).isSome then w g else 0)]
  have hmul : ∀ l : List (Option G),∀ (h : Option G→ Nat),
      G_card * (l.map h).sum=(l.map fun o=>G_card * h o).sum:=by
    intro l h
    induction l with
    | nil=>simp
    | cons o l ih=>simp [Nat.mul_add,ih]
  rw [hmul]
  congr 1
  apply List.map_congr_left
  intro o _
  cases o with
  | none =>
    have hL : wsum xs (fun g=>if f g=none then
        if f g=some (ext.startOf (g q)) then w g else 0 else 0)=0 :=
      (wsum_congr xs (fun g _=>by by_cases hf : f g=none <;> simp [hf])).trans (wsum_zero xs)
    have hR : wsum xs (fun g=>if f g=none then
        if (f g).isSome then w g else 0 else 0)=0 :=
      (wsum_congr xs (fun g _=>by by_cases hf : f g=none <;> simp [hf])).trans (wsum_zero xs)
    rw [hL,hR,Nat.mul_zero]
  | some r =>
    let wr : (Q→ V)→ Nat:=fun g=>if f g=some r then w g else 0
    have invWr : InvarAt q wr:=by
      intro g v
      simp only [wr,invF g v,invW g v]
    have hL : wsum xs (fun g=>if f g=some r then
        if f g=some (ext.startOf (g q)) then w g else 0 else 0) =
        wsum xs (fun g=>if ∃ i,ext.fiber r i=g q then wr g else 0):=by
      apply wsum_congr
      intro g _
      by_cases hf : f g=some r
      · simp only [wr,hf,if_true,Option.some.injEq]
        by_cases hr : r=ext.startOf (g q)
        · rw [if_pos hr,if_pos ((ext.fiber_iff r (g q)).mp hr.symm)]
        · rw [if_neg hr, if_neg (fun h' => hr ((ext.fiber_iff r (g q)).mpr h').symm)]
      · simp [wr,hf]
    have hR : wsum xs (fun g=>if f g=some r then
        if (f g).isSome then w g else 0 else 0)=wsum xs wr:=by
      apply wsum_congr
      intro g _
      by_cases hf : f g=some r <;> simp [wr,hf]
    rw [hL,hR,
        wsum_count_fibers unif invWr (ext.fiber r) (ext.fiber_inj r) ext.v0,
        wsum_full_fiber unif invWr ext.eAll ext.injAll ext.surjAll ext.v0,
        Nat.mul_assoc]
end A156.Early.Weighted
end
end

