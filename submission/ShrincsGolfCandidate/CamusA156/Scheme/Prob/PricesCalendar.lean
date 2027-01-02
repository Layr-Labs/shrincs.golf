-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4GatesFiniteRows
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
section
namespace A156.Prices
open A156.Partition A156.Three A156.Two A156.Chronology A156.Geometry
variable (a t : Mark) (e : Nat)
def live:=a.site e=t.site e
def keep:=a.path e=t.path e
def joiner:=a.site e=if t.path e=0 then left (t.site e) else right (t.site e)
def side:=a.site e=if t.path e=0 then right (t.site e) else left (t.site e)
theorem outlets :
  (a.site (e+1)=t.site (e+1) ↔
   live a t e∧keep a t e∨joiner a t e ∧ ¬keep a t e) ∧
  (a.site (e+1)=sib t e ↔
   live a t e ∧ ¬keep a t e∨side a t e∧keep a t e) ∧
  (sib a e=sib t e ↔
   live a t e∧keep a t e∨side a t e ∧ ¬keep a t e):=by
 have ha:=a.bounded e
 have ht:=t.bounded e
 let A:=a.site e
 let T:=t.site e
 have u : lo A=lo T ↔ A=T:=⟨twice_unique ha ht,congrArg lo⟩
 have v : hi A=hi T ↔ A=T:=⟨hi_inj ha ht,congrArg hi⟩
 have l : hi A=lo T ↔ A=left T:=by
  rw [← (links T).1]
  exact ⟨hi_inj ha (Nat.mod_lt _ (by decide)),congrArg hi⟩
 have r : lo A=hi T ↔ A=right T:=by
  rw [← (links T).2.1]
  exact ⟨twice_unique ha (Nat.mod_lt _ (by decide)),congrArg lo⟩
 simp only [lo,hi,A,T] at u v l r
 rw [a.follow,t.follow]
 have bit : ∀ b : Fin 2,b=0∨b=1:=by decide
 rcases bit (a.path e) with ba|ba <;> rcases bit (t.path e) with bt|bt <;>
  simp [normalized,live,keep,joiner,side,sib,ba,bt,u,v,l,r]
theorem member : contact (t.site e) (a.site e) ↔ live a t e∨joiner a t e∨side a t e:=by
 unfold contact live joiner side
 split <;> grind
theorem exclusive :
  (live a t e→ ¬joiner a t e ∧ ¬side a t e) ∧
   (joiner a t e→ ¬side a t e):=by
 have ha:=a.bounded e
 have ht:=t.bounded e
 unfold live joiner side left right
 split <;> omega
variable (H : Trace)
theorem next_main : P H (e+1) (t.site (e+1)) ↔
  ∃ j,live (H j) t e∧keep (H j) t e∨joiner (H j) t e ∧ ¬keep (H j) t e:=by
 unfold P
 exact exists_congr (fun j ↦ (outlets (H j) t e).1)
def signs (n t : Mark) (i : Nat):=t.rank i ≤ n.rank i
theorem next_side : RingD H t e ↔
   (∃ j,live (H j) t e ∧ ¬keep (H j) t e) ∨
   (∃ j,live (H j) t e∧keep (H j) t e∧signs (H j) t e) ∨
   (∃ j,side (H j) t e∧keep (H j) t e) ∨
   (∃ j,side (H j) t e ∧ ¬keep (H j) t e∧signs (H j) t e):=by
 constructor
 · rintro (⟨j,s⟩|⟨j,s,r⟩)
   · rcases (outlets (H j) t e).2.1.mp s with x|x
     · exact .inl ⟨j,x⟩
     · exact .inr (.inr (.inl ⟨j,x⟩))
   · rcases (outlets (H j) t e).2.2.mp s with ⟨x,y⟩|⟨x,y⟩
     · exact .inr (.inl ⟨j,x,y,r⟩)
     · exact .inr (.inr (.inr ⟨j,x,y,r⟩))
 · rintro (⟨j,x⟩|⟨j,x,y,r⟩|⟨j,x⟩|⟨j,x,y,r⟩)
   · exact .inl ⟨j,(outlets (H j) t e).2.1.mpr (.inl x)⟩
   · exact .inr ⟨j,(outlets (H j) t e).2.2.mpr (.inl ⟨x,y⟩),r⟩
   · exact .inl ⟨j,(outlets (H j) t e).2.1.mpr (.inr x)⟩
   · exact .inr ⟨j,(outlets (H j) t e).2.2.mpr (.inr ⟨x,y⟩),r⟩
def only (j : Fin 3):=live (H j) t e ∧
 ∀ k,contact (t.site e) ((H k).site e)→ k=j
theorem modes (h : Full H t) (he : e<38) (d : shock H t e) :
   e<37 ∧ ∃ j,only t e H j ∧
     ((¬keep (H j) t e∧RingD H t e ∧ ¬P H (e+1) (t.site (e+1)) ∧
       P H (e+1) (left (t.site (e+1)))∧P H (e+1) (right (t.site (e+1)))) ∨
      (keep (H j) t e ∧ ¬RingD H t e∧P H (e+1) (t.site (e+1)) ∧
       P H (e+1) (left (sib t e))∧P H (e+1) (right (sib t e)))):=by
 obtain ⟨j,x,u⟩:=single H t h e he d
 refine ⟨(pins H t h e he d).1,j,⟨x,u⟩,?_⟩
 rcases d with miss|hole
 · have move : ¬keep (H j) t e:=fun k ↦
     miss ((next_main t e H).mpr ⟨j,.inl ⟨x,k⟩⟩)
   exact .inl ⟨move,(next_side t e H).mpr (.inl ⟨j,x,move⟩),miss,
     (main_now H t h (by omega : e+1≤38)).resolve_left miss⟩
 · have stay : keep (H j) t e:=Classical.byContradiction fun k ↦
     hole ((next_side t e H).mpr (.inl ⟨j,x,k⟩))
   refine .inr ⟨stay,hole,(next_main t e H).mpr ⟨j,.inl ⟨x,stay⟩⟩,?_⟩
   rcases needed_edge H t (by decide) h.1 h.2.2 e he with (p|⟨_,_,b⟩)|s
   · exact False.elim (hole (.inl p))
   · exact b
   · exact False.elim (hole (.inr s))
end A156.Prices
end
section
namespace A156.Prices
open A156.Partition A156.Three A156.Two A156.Chronology A156.Geometry
variable (a t : Mark) (e : Nat)
def bound (r d : Nat):=d ≤ r∨2053 ≤ r+d
def young (r : Nat):=bound r (rel t a e)
def released (r : Nat) := ¬live a t e∧young a t e r
theorem offsets :
  (live a t e ↔ rel t a e=0) ∧
  (a.site e=left (t.site e) ↔ rel t a e=1026) ∧
  (a.site e=right (t.site e) ↔ rel t a e=1027):=by
 have b:=t.bounded e
 have c:=a.bounded e
 refine ⟨(zero_iff t a e).symm,?_,?_⟩ <;> simp only [rel,left,right] <;> omega
theorem expand {r} (h : young a t e r) : young a t (e+1) (2*r+1):=by
  have d : rel t a e <2053:=Nat.mod_lt _ (by decide)
  unfold young bound at h ⊢
  rw [update,active,advance]
  omega
theorem drift {r} (h : young a t e r) (g : Nat) :
    young a t (e+g) ((r+1)*2^g-1):=by
  induction g with
  | zero=>simpa using h
  | succ g ih =>
    have pos : 0<(r+1)*2^g:=Nat.mul_pos (Nat.succ_pos r) (Nat.pow_pos (by decide : 0<2) (n:=g))
    rw [Nat.pow_succ,← Nat.mul_assoc,show (r+1)*2^g*2-1=2*((r+1)*2^g-1)+1 by omega]
    exact expand a t _ ih
theorem blackout {r g : Nat} (h : young a t e r) (hg : (r+1)*2^g≤1025) :
    ¬farPin (t.site (e+g)) (a.site (e+g)):=by
  intro p
  change 1025 ≤ rel t a (e+g)∧rel t a (e+g) ≤ 1028 at p
  have d:=drift a t e h g
  unfold young bound at d
  omega
theorem quiet {r g : Nat} (h : young a t e r) (hg : (r+1)*2^g≤1025) :
    ¬ joiner a t (e+g) ∧ ¬ side a t (e+g):=by
  have b:=blackout a t e h hg
  change ¬(1025 ≤ rel t a (e+g)∧rel t a (e+g) ≤ 1028) at b
  obtain ⟨_,l,r⟩:=offsets a t (e+g)
  unfold joiner side
  split <;> grind
theorem launch :
  (live a t e→ ¬keep a t e→ released a t (e+1) 1) ∧
  (joiner a t e→ keep a t e→ released a t (e+1) 1) ∧
  (side a t e→ keep a t e→ released a t (e+1) 1) ∧
  (side a t e→ ¬keep a t e→ released a t (e+1) 2) ∧
  ((rel t a e=1025∨rel t a e=1028)→ released a t (e+1) 4):=by
 obtain ⟨s,l,r⟩:=offsets a t e
 unfold released young bound joiner side keep
 rw [(offsets a t (e+1)).1,update,active,advance]
 split <;> simp only [s,l,r] <;> omega
theorem age_rule {g : Nat} :
    (g<10→ (1+1)*2^g≤1025)∧(g<9→ (2+1)*2^g≤1025) ∧
    (g<8→ (4+1)*2^g≤1025):=by
  refine ⟨fun h ↦ ?_,fun h ↦ ?_,fun h ↦ ?_⟩
  · have v:=Nat.pow_le_pow_right (by decide : 0<2) (by omega : g≤9); omega
  · have v:=Nat.pow_le_pow_right (by decide : 0<2) (by omega : g≤8); omega
  · have v:=Nat.pow_le_pow_right (by decide : 0<2) (by omega : g≤7); omega
end A156.Prices
end
section
namespace A156.Prices
open A156.Partition A156.Tail A156.C4 A156.Accepted A156.Sampling A156.Three
variable {p : Position}
abbrev Pair (p : Position):=Fin (owners p) × Fin (2^44)
def route (v : Entry p) : Pair p:=(v.1,v.2.1)
def fill (x : Pair p) (r : Fin 9306) (o : Fin (52^12)) (b : Fin 78) : Draw :=
 ⟨p,x.1,x.2,r,o,b⟩
def tape (x : Pair p):=fill x 0 0 0
def serial (k : Nat) (x : Pair p) (i : Nat) :=
 if i<k then x.1.val / 2^(k-i) else walk (tape x) (i-k)
def wire (k : Nat) (x : Pair p) (i : Nat):=serial k x (i+1)%2
variable (k : Nat) (x : Pair p)
theorem owner_start (i : Nat) (h : i≤k) :
   serial k x i=x.1.val / 2^(k-i):=by
 rcases Nat.eq_or_lt_of_le h with rfl|u
 · simp [serial,walk,tape,fill]
 · simp [serial,u]
theorem route_serial (j : Nat) : serial k x (k+j)=walk (tape x) j:=by
 simp [serial,show ¬k+j<k by omega]
theorem serial_zero (shape : owners p=2^k) : serial k x 0=0:=by
 rw [owner_start k x _ (Nat.zero_le _),Nat.sub_zero,←shape]
 exact Nat.div_eq_of_lt x.1.isLt
theorem serial_step (i : Nat) :
   serial k x (i+1)=2*serial k x i+wire k x i:=by
 unfold wire
 by_cases hi : i<k
 · rw [owner_start k x _ (by omega),owner_start k x i (by omega)]
   have eq : x.1.val / 2^(k-i)=x.1.val/2^(k-(i+1))/2:=by
     rw [Nat.div_div_eq_div_mul,←Nat.pow_succ,show (k-(i+1)).succ=k-i by omega]
   rw [eq]
   omega
 · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
   rw [Nat.add_assoc,route_serial,route_serial,walk]
   have u:=(routeBit (tape x) j).isLt
   omega
theorem wire_route (i : Fin 44) :
  wire k x (k+i.val)=(digit (by decide : 0<2) x.2 i).val:=by
 have h:=serial_step k x (k+i.val)
 rw [Nat.add_assoc,route_serial,route_serial,walk] at h
 have v : wire k x (k+i.val)=(routeBit (tape x) i.val).val:=by omega
 rw [v,routeBit,dif_pos i.isLt]
 rfl
theorem fill_walk (r : Fin 9306) (o : Fin (52^12)) (b : Fin 78) (i : Nat) :
  walk (fill x r o b) i=walk (tape x) i:=by
 induction i with
 | zero=>rfl
 | succ i ih=>rw [walk,walk,ih]; rfl
theorem site_serial (β : Books) (r : Fin 9306) (o : Fin (52^12)) (b : Fin 78) (e : Nat) :
  (mark β (fill x r o b)).site e=serial k x (k+6+e)%2053:=by
 rw [Nat.add_assoc,route_serial,← fill_walk x r o b]
 rfl
theorem serial_bound (i : Nat) : wire k x i < 2:=Nat.mod_lt _ (by decide)
theorem serial_injective {x y : Pair p}
    (hw : ∀ i,i<k+44→ wire k x i=wire k y i)
    (h0 : serial k x k=serial k y k) : x=y:=by
  have r : digit (by decide : 0<2) x.2=digit (by decide : 0<2) y.2 := by
    funext i
    apply Fin.ext
    rw [←wire_route k x i,←wire_route k y i]
    exact hw _ (by omega)
  have s : x.2=y.2:=by
    rw [←rank_digits (by decide : 0<2) 44 x.2,←rank_digits (by decide : 0<2) 44 y.2,r]
  rw [owner_start k x _ (Nat.le_refl k),owner_start k y _ (Nat.le_refl k)] at h0
  simp at h0
  exact Prod.ext (Fin.ext h0) s
end A156.Prices
end
section
namespace A156.Prices
open A156.Partition A156.Tail A156.C4 A156.Accepted A156.Sampling A156.Three
variable {p : Position} (k : Nat)
theorem growth (x : Pair p) (i g : Nat) :
  serial k x i*2^g ≤ serial k x (i+g) ∧
  serial k x (i+g) < serial k x i*2^g + 2^g:=by
 induction g with
 | zero=>simp
 | succ g ih =>
  have h:=serial_bound k x (i+g)
  rw [←Nat.add_assoc,serial_step,Nat.pow_succ,←Nat.mul_assoc]
  omega
theorem peel {x y : Pair p} {i n : Nat} (h : i<n) (e : serial k x n=serial k y n) :
    wire k x i=wire k y i:=by
  induction n with
  | zero=>omega
  | succ n ih =>
    rw [serial_step,serial_step] at e
    have b:=serial_bound k x n
    have c:=serial_bound k y n
    by_cases eq : i=n
    · rw [eq]; omega
    · exact ih (by omega) (by omega)
theorem same_pin {x y : Pair p} {i n : Nat} (earlier : serial k x i=serial k y i)
    (h : i<n) (gap : n≤i+11) (pin : serial k x n%2053=serial k y n%2053) :
    wire k x i=wire k y i:=by
  obtain ⟨g,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_lt h)
  have a:=growth k x i g
  have b:=growth k y i g
  rw [earlier] at a
  have cap:=Nat.pow_le_pow_right (by decide : 0<2) (by omega : g≤11)
  apply peel k h
  omega
abbrev Hide:=Nat→ Bool
def shown (s : Hide) : Nat→ Nat
 | 0=>0
 | i+1=>if s i then shown s i else shown s i+1
def erase (x : Pair p) (s : Hide) : Nat→ Nat
 | 0=>0
 | i+1=>if s i then erase x s i else 2*erase x s i+wire k x i
theorem erase_lt (x : Pair p) (s : Hide) (n) : erase k x s n < 2^shown s n:=by
 induction n with
 | zero=>exact Nat.zero_lt_one
 | succ n ih =>
   rw [erase,shown]
   split
   · exact ih
   · rw [Nat.pow_succ]
     have:=serial_bound k x n
     omega
theorem reveal {x y : Pair p} {s : Hide} {i n} (h : i<n)
    (v : erase k x s n=erase k y s n) (showing : s i=false) :
    wire k x i=wire k y i:=by
  induction n with
  | zero=>omega
  | succ n ih =>
    rw [erase,erase] at v
    have b:=serial_bound k x n
    have c:=serial_bound k y n
    by_cases eq : i=n
    · subst i
      rw [if_neg (by simp [showing]),if_neg (by simp [showing])] at v
      omega
    · apply ih (by omega)
      split at v <;> omega
def forced (s : Hide) (P : Pair p→ Prop) :=
 ∀ x y,P x→ P y→ ∀ i,i<k+44→ s i=true→ serial k x i=serial k y i→
  wire k x i=wire k y i ∨
   ∃ e,e≤38∧i<k+6+e∧k+6+e≤i+11 ∧
    serial k x (k+6+e)%2053=serial k y (k+6+e)%2053
theorem recover (shape : owners p=2^k) {s : Hide} {P : Pair p→ Prop}
    (force : forced k s P) {x y} (hx : P x) (hy : P y)
    (eq : erase k x s (k+44)=erase k y s (k+44)) : x=y:=by
  have all : ∀ n,n≤k+44→ serial k x n=serial k y n:=by
    intro n
    induction n with
    | zero=>intro; rw [serial_zero k x shape,serial_zero k y shape]
    | succ i ih =>
      intro le
      have a:=ih (by omega)
      have w : wire k x i=wire k y i:=by
        cases h : s i with
        | false=>exact reveal k le eq h
        | true =>
          rcases force x y hx hy i le h a with fixed|⟨e,_,h,g,z⟩
          · exact fixed
          · exact same_pin k a h g z
      rw [serial_step,serial_step,a,w]
  exact serial_injective k (fun i l ↦ peel k l (all _ (Nat.le_refl _))) (all k (by omega))
end A156.Prices
end
section
noncomputable section
namespace A156.Prices
open A156.Partition A156.Tail A156.C4 A156.Accepted A156.Sampling A156.Three
open scoped Classical
theorem inject_cap {X : Type} (a : Mean X) {r : Rat}
    (hr : 0≤r) (mass : ∀ x,a.prob (· = x)=r)
    {n : Nat} (hn : 0<n) (f : X→ Fin n) (P : X→ Prop)
    (inj : ∀ x y,P x→ P y→ f x=f y→ x=y) :
    a.prob P ≤ r*(n:Rat):=by
  let b:=uniform n hn
  let A:=fun (i : Fin n) (x : X) ↦ P x∧i=f x
  have left : b.run (fun i ↦ a.prob (A i)) ≤ r:=by
    apply Mean.upper
    intro i
    by_cases good : ∃ x,A i x
    · obtain ⟨x,h,j⟩:=good
      exact Rat.le_trans (a.weak (Q:=fun z ↦ z=x)
        (fun z g ↦ inj _ _ g.1 h (g.2.symm.trans j))) (by rw [mass]; exact Rat.le_refl)
    · rw [a.empty _ (fun z h ↦ good ⟨z,h⟩)]
      exact hr
  have right : b.run (fun i ↦ a.prob (A i))=a.prob P*(n:Rat)⁻¹ := by
    unfold Mean.prob
    rw [fin_exchange hn X a (fun i x ↦ ind (A i x))]
    rw [←a.right]
    apply Mean.cong
    intro x
    simp only [A,ind_and,Mean.scale]
    exact congrArg (ind (P x)*·) (atom hn (f x))
  rw [right] at left
  have pos : 0<(n:Rat):=Rat.natCast_pos.mpr hn
  have z:=Rat.mul_le_mul_of_nonneg_right left (Rat.le_of_lt pos)
  rwa [Rat.mul_assoc,Rat.inv_mul_cancel _ (rat_ne_zero_of_pos pos),Rat.mul_one] at z
variable {p : Position}
def pairs (p : Position):=A156.Tail.joint
 (uniform _ (owners_pos p)) (uniform (2^44) (by decide))
theorem erased_law (P : Pair p→ Prop) :
  (entries p).prob (fun x ↦ P (route x))=(pairs p).prob P:=by
 simp only [pairs,entries,Mean.prob,A156.Tail.joint,Mean.bind,Mean.point,route,Mean.const]
theorem pair_atom (k : Nat) (shape : owners p=2^k) (x : Pair p) :
   (pairs p).prob (· = x)=((2^(k+44) : Nat) : Rat)⁻¹ := by
 rcases x with ⟨a,b⟩
 rw [pairs,joint_atom,atom,atom,Nat.pow_add,←shape,Rat.natCast_mul,
   Rat.inv_mul_rev,Rat.mul_comm]
theorem shown_le (s : Hide) (n : Nat) : shown s n≤n:=by
 induction n with
 | zero=>exact Nat.le_refl _
 | succ i ih=>rw [shown]; split <;> omega
def cost (k : Nat) (s : Hide):=(((2^(k+44-shown s (k+44)) : Nat) : Rat))⁻¹
theorem fixed_price (k : Nat) (shape : owners p=2^k) (P : Pair p→ Prop)
  (s : Hide) (h : forced k s P) :
  (entries p).prob (fun x ↦ P (route x)) ≤ cost k s:=by
 rw [erased_law]
 let N:=k+44
 let n:=shown s N
 let f:=fun x : Pair p ↦ (⟨erase k x s N,erase_lt k x s N⟩ : Fin (2^n))
 have r:=rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr (Nat.two_pow_pos N))
 have z:=inject_cap (pairs p) r (pair_atom k shape) (Nat.two_pow_pos n) f P
  (fun _ _ x y eq ↦ recover k shape h x y (congrArg Fin.val eq))
 have split : 2^N=2^n*2^(N-n):=by
  rw [← Nat.pow_add,Nat.add_sub_of_le (shown_le s N)]
 have pos:=Rat.natCast_pos.mpr (Nat.two_pow_pos n)
 change _ ≤ (((2^N : Nat) : Rat))⁻¹ * ((2^n : Nat) : Rat) at z
 rw [split,Rat.natCast_mul,Rat.inv_mul_rev,Rat.mul_assoc,
  Rat.inv_mul_cancel _ (rat_ne_zero_of_pos pos),Rat.mul_one] at z
 exact z
theorem times_mono (n : Nat) (f g : Fin n→ Rat)
  (h : ∀ i,0≤f i∧f i≤g i) :
  0≤times n f∧times n f ≤ times n g:=by
 induction n with
 | zero=>simp only [times]; exact ⟨by decide,Rat.le_refl⟩
 | succ n ih =>
  obtain ⟨lo,le⟩:=ih (fun i ↦ f i.succ) (fun i ↦ g i.succ) (fun i ↦ h i.succ)
  simp only [times]
  exact ⟨Rat.mul_nonneg (h 0).1 lo,Rat.le_trans
   (Rat.mul_le_mul_of_nonneg_right (h 0).2 lo)
   (Rat.mul_le_mul_of_nonneg_left le (Rat.le_trans (h 0).1 (h 0).2))⟩
theorem joint_price (k : Nat) (shape : owners p=2^k) (n : Nat)
  (P : Fin n→ Pair p→ Prop) (s : Fin n→ Hide) (h : ∀ i,forced k (s i) (P i)) :
  ((entries p).iid n).prob (fun x ↦ ∀ i,P i (route (x i))) ≤
   times n (fun i ↦ cost k (s i)):=by
 rw [independent_rows (entries p) n (fun i x ↦ P i (route x))]
 exact (times_mono _ _ _ (fun i ↦ ⟨Mean.nonneg _ _,fixed_price k shape _ _ (h i)⟩)).2
end A156.Prices
end
end
section
noncomputable section
namespace A156.Prices
open A156.Partition A156.Tail A156.C4 A156.Accepted A156.Sampling A156.Three
open scoped Classical
theorem conditioned {X Y : Type} (a : Mean X) (b : Mean Y)
    (P : X→ Prop) (Q : X→ Y→ Prop) {u : Rat}
    (bound : ∀ x,P x→ b.prob (Q x) ≤ u) :
    (A156.Tail.joint a b).prob (fun z ↦ P z.1∧Q z.1 z.2) ≤ a.prob P*u:=by
  simp only [A156.Tail.joint,Mean.bind,Mean.point,Mean.prob,ind_and,Mean.scale]
  rw [← a.right]
  apply a.mono
  intro x
  by_cases h : P x
  · simp only [ind,if_pos h,Rat.one_mul]
    exact bound x h
  · simp [ind,h]
theorem times_positive (n : Nat) (f : Fin n→ Rat)
  (h : ∀ i,0≤f i) : 0≤times n f :=
 (times_mono n f f (fun i ↦ ⟨h i,Rat.le_refl⟩)).1
theorem nonneg_cost (k : Nat) (s : Hide) : 0≤cost k s :=
 rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr (Nat.two_pow_pos _))
structure Bill (p : Position) where
 focus : Pair p→ Prop
 names : Pair p→ Fin 3→ Pair p→ Prop
 eraseTarget : Hide
 eraseNames : Fin 3→ Hide
 guard : Group (Entry p) 4→ GroupRoot 4→ Prop
 guardCost : Rat
 ordinary : Fin 12→ Demand 3 3
 final : Demand 3 4
namespace Bill
variable {p : Position} (b : Bill p) (k : Nat) (β : Books)
def routesOK (v : Group (Entry p) 4):=b.focus (route (v 0)) ∧
 ∀ i : Fin 3,b.names (route (v 0)) i (route (v i.succ))
def word (j : Fin 12) (v : GroupWord 4) :=
 accepts (b.ordinary j) β.triples (v 0) (fun i ↦ v i.succ)
def endWord (v : GroupEnd 4) :=
 accepts b.final β.terminal (v 0) (fun i ↦ v i.succ)
def event (x : Layout p 4) :=
 b.routesOK x.1∧b.guard x.1 x.2.1 ∧
 (∀ j,b.word β j (x.2.2.1 j))∧b.endWord β x.2.2.2
def valid :=
 forced k b.eraseTarget b.focus ∧
 (∀ t,b.focus t→ ∀ i,forced k (b.eraseNames i) (b.names t i)) ∧
 0≤b.guardCost ∧ ∀ v,b.routesOK v→ (roots.iid 4).prob (b.guard v) ≤ b.guardCost
def routeFee :=
 cost k b.eraseTarget * times 3 (fun i ↦ cost k (b.eraseNames i))
def wordFee :=
 times 12 (fun j ↦ (c52.iid 4).prob (b.word β j)) * (words.iid 4).prob (b.endWord β)
def fee:=b.routeFee k * (b.guardCost * b.wordFee β)
theorem routes_pay (shape : owners p=2^k) (ok : b.valid k) :
   ((entries p).iid 4).prob b.routesOK ≤ b.routeFee k:=by
 let P:=fun t : Entry p ↦ b.focus (route t)
 let Q := fun (t : Entry p) (z : Group (Entry p) 3) ↦
   ∀ i,b.names (route t) i (route (z i))
 have c:=conditioned (entries p) ((entries p).iid 3) P Q
   (fun t h ↦ joint_price k shape 3 _ _ (ok.2.1 (route t) h))
 have e : ((entries p).iid 4).prob b.routesOK =
     (A156.Tail.joint (entries p) ((entries p).iid 3)).prob
       (fun z ↦ P z.1∧Q z.1 z.2):=by
   change ((entries p).iid (3+1)).prob _=_
   simp only [routesOK,P,Q,Mean.prob,A156.Tail.joint,Mean.iid,Mean.bind,Mean.point,
     Fin.cases_zero,Fin.cases_succ]
 rw [e]
 exact Rat.le_trans c (Rat.mul_le_mul_of_nonneg_right
   (fixed_price k shape _ _ ok.1)
   (times_positive 3 _ (fun _ ↦ nonneg_cost _ _)))
theorem event_pay (shape : owners p=2^k) (ok : b.valid k) :
   (layouts p 4).prob (b.event β) ≤ b.fee k β := by
 have pos : 0≤ b.wordFee β := Rat.mul_nonneg
   (times_positive 12 _ (fun _ ↦ Mean.nonneg _ _)) (Mean.nonneg _ _)
 let Y := A156.Tail.joint (roots.iid 4)
   (A156.Tail.joint ((c52.iid 4).iid 12) (words.iid 4))
 let Q := fun (v : Group (Entry p) 4) (z : GroupRoot 4 × (Fin 12 → GroupWord 4) × GroupEnd 4) ↦
   b.guard v z.1∧(∀ j,b.word β j (z.2.1 j))∧b.endWord β z.2.2
 have upper (v) (hv : b.routesOK v) : Y.prob (Q v) ≤ b.guardCost * b.wordFee β := by
   have w:=joint_all (roots.iid 4) ((c52.iid 4).iid 12) (words.iid 4)
     (b.guard v) (fun a ↦ ∀ j,b.word β j (a j)) (b.endWord β)
   rw [independent_rows] at w
   have w' : Y.prob (Q v)=(roots.iid 4).prob (b.guard v)*b.wordFee β := w
   rw [w']
   exact Rat.mul_le_mul_of_nonneg_right (ok.2.2.2 v hv) pos
 exact Rat.le_trans (conditioned ((entries p).iid 4) Y b.routesOK Q upper)
   (Rat.mul_le_mul_of_nonneg_right (b.routes_pay k shape ok) (Rat.mul_nonneg ok.2.2.1 pos))
end Bill
end A156.Prices
end
end
section
noncomputable section
namespace A156.Prices
open A156.Partition A156.Tail A156.C4 A156.Accepted A156.Sampling A156.Three
theorem union_fee {X I : Type} (a : Mean X) (tests : I→ X→ Prop)
    (f : I→ Rat) (is : List I) (ok : ∀ i ∈ is,a.prob (tests i) ≤ f i) :
    a.prob (fun x ↦ ∃ i ∈ is,tests i x) ≤ ratSum (is.map f):=by
  induction is with
  | nil =>
    rw [a.empty _ (by simp)]
    exact Rat.le_refl
  | cons i is ih =>
    have first:=ok i List.mem_cons_self
    have rest:=ih (fun j hj ↦ ok j (List.mem_cons_of_mem _ hj))
    have u:=a.union (tests i) (fun x ↦ ∃ j ∈ is,tests j x)
    simp only [List.map_cons,ratSum,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    grind
variable (β : Books) (p : Position) (c : Nat)
def hit (x : Layout p 4):=wordCase (pinned β) (rest x) (target x) c
end A156.Prices
end
end
section
noncomputable section
namespace A156.Prices
open A156.Partition A156.Tail A156.C4 A156.Accepted A156.Sampling A156.Three
def path4 (i : Fin 4) : Entry slot16 :=
 ((if i.val<2 then ⟨0,by decide⟩ else ⟨8,by decide⟩),
  (if i=0 then 2199023255552 else if i=1 then 1917702897728 else
   if i=2 then 2199023255712 else 3283502497888),⟨0,count_pos slot16⟩)
def witness : Layout slot16 4 :=
 (path4,fun _ ↦ 0,fun w i ↦ if w=11∧i=2 then 1 else 0,fun _ ↦ 0)
def protagonist:=mark (pinned A156.Close.books) (target witness)
def donors : Trace:=marks (pinned A156.Close.books) (rest witness)
def repeats (H : Trace) (t : Mark) :=
 (H 1).site 1=left (t.site 1)∧(H 2).site 1=right (t.site 1) ∧
 (H 0).site 36=left (sib t 35)∧(H 2).site 36=right (sib t 35)
end A156.Prices
end
end
section
namespace A156.Prices
open A156.Partition A156.Three A156.Two A156.Chronology A156.Geometry
variable (H : Trace) (t : Mark)
theorem at_most_one {i j : Fin 3} (ne : i≠j)
    (a : (H i).owner≠t.owner) (b : (H j).owner≠t.owner) {k l}
    (c : (H k).owner=t.owner) (d : (H l).owner=t.owner) : k=l:=by
  apply choose_three i j _ _ ne
  · rintro rfl; exact a c
  · rintro rfl; exact b c
  · rintro rfl; exact a d
  · rintro rfl; exact b d
theorem pair_foreign (u : Fin 64) (h : P H 0 (left (AtLeaf t u))∧P H 0 (right (AtLeaf t u))) :
  ∀ k l,(H k).owner=t.owner→ (H l).owner=t.owner→ k=l:=by
 obtain ⟨⟨i,x⟩,⟨j,y⟩⟩:=h
 have ij : i≠j:=by rintro rfl; exact distinct _ (x.symm.trans y)
 have a : (H i).owner≠t.owner:=by
  intro s
  rw [(H i).start,s,left,AtLeaf,Nat.mod_add_mod] at x
  omega
 have b : (H j).owner≠t.owner:=by
  intro s
  rw [(H j).start,s,right,AtLeaf,Nat.mod_add_mod] at y
  omega
 exact fun _ _ ↦ at_most_one H t ij a b
theorem leaf_of_name {k} (s : (H k).owner=t.owner) :
    R H 1 0 (AtLeaf t (H k).leaf):=by
  exact .inl ⟨k,by rw [(H k).start,s]; rfl⟩
theorem target_start (f : Full H t) {d} (a : First H t d) :
    P H 0 (AtLeaf t t.leaf):=by
  obtain ⟨k,s⟩:=has_owner H t f
  by_cases same : (H k).leaf=t.leaf
  · exact ⟨k,by rw [(H k).start,s,same]; rfl⟩
  let z:=flipLeaf d t.leaf
  have wz : window t.leaf d z:=has_leaf d a.1 t.leaf
  have outside : (H k).leaf≠z:=fun e ↦ a.2.2.2.1 ⟨k,s,e.symm ▸ wz⟩
  obtain ⟨x,y⟩:=window_one H t (by decide) f.1 f.2.2 a.2.2.2.2 wz
  exact three_leaves H t (by decide) (window_ne t wz) (Ne.symm same) outside.symm
    x y (leaf_of_name H t s)
theorem missing_mate (f : Full H t) (a : First H t 5) (m : ¬P H 0 (AtLeaf t (mate t))) :
   P H 0 (left (AtLeaf t (mate t)))∧P H 0 (right (AtLeaf t (mate t))) ∧
   ∃ k,(H k).owner=t.owner∧(H k).leaf=t.leaf ∧
     (∀ j,(H j).owner=t.owner→ j=k) ∧
     (∀ d,d<5→ t.rootRank d ≤ (H k).rootRank d):=by
 have w:=other_leaf t
 obtain ⟨x,y⟩:=window_one H t (by decide) f.1 f.2.2 a.2.2.2.2 w
 have pins:=((raw_one H 0 _ (Nat.mod_lt _ (by decide))).mp y).resolve_left m
 obtain ⟨k,s⟩:=has_owner H t f
 have out : (H k).leaf≠mate t:=fun e ↦ a.2.2.2.1 ⟨k,s,e.symm ▸ w⟩
 have same : (H k).leaf=t.leaf:=by
   apply Classical.byContradiction
   intro ne
   exact m (three_leaves H t (by decide) (window_ne t w).symm out.symm (Ne.symm ne)
     y x (leaf_of_name H t s))
 have one : ∀ j,(H j).owner=t.owner→ j=k:=fun j u ↦ pair_foreign H t _ pins j k u s
 refine ⟨pins.1,pins.2,k,s,same,one,?_⟩
 intro d hd
 rcases a.2.2.1 d hd with ⟨j,h,b⟩|⟨j,h,_,r⟩
 · rw [one j h,same] at b
   exact False.elim (b.2 rfl)
 · rwa [one j h] at r
theorem window_pair_start (f : Full H t) (a : First H t 4) :
  ∃ u v,u≠v∧window t.leaf 4 u∧window t.leaf 4 v ∧
   ∃ i j k,(H i).owner=t.owner∧(H i).leaf=t.leaf ∧
    (H j).site 0=AtLeaf t u∧(H j).owner≠t.owner ∧
    (H k).site 0=AtLeaf t v∧(H k).owner≠t.owner:=by
 obtain ⟨u,v,ne,wu,wv,i,j,k,ij,ik,jk,hi,hj,sj,hk,sk⟩ :=
  pair_installed H t (by decide) f.1 f.2.2 a (by decide)
 obtain ⟨l,sl⟩:=has_owner H t f
 have eq : l=i:=choose_three j k l i jk (fun e ↦ sj (e ▸ sl))
  (fun e ↦ sk (e ▸ sl)) ij ik
 subst l
 rw [(H i).start,sl] at hi
 exact ⟨u,v,ne,wu,wv,i,j,k,sl,same_owner_injective t _ _ hi,hj,sj,hk,sk⟩
theorem root_break (f : Full H t) (d : RootOK H t) (b : ¬P H 0 (t.site 0)) :
   P H 0 (left (t.site 0))∧P H 0 (right (t.site 0)) ∧
     ∃ j,(H j).owner=t.owner∧(H j).leaf=mate t:=by
 have p:=(main_now H t f (by decide : 0≤38)).resolve_left b
 refine ⟨p.1,p.2,?_⟩
 rcases d 5 (by decide) with ⟨j,s,h⟩|⟨j,s,h,_⟩
 · exact ⟨j,s,mate_unique t _ h⟩
 · have eq : (H j).leaf=t.leaf := by simp only [branch] at h; omega
   exact False.elim (b ⟨j,by rw [(H j).start,s,eq,t.start]⟩)
theorem no_alts (f : Full H t) {e} (he : e<38) (s : shock H t e) :
    ¬P H e (left (t.site e)) ∧ ¬P H e (right (t.site e)):=by
  obtain ⟨j,hj,u⟩:=single H t f e he s
  have b:=t.bounded e
  constructor
  · rintro ⟨i,p⟩
    rw [u i (.inr (.inl p)),hj,left] at p
    omega
  · rintro ⟨i,p⟩
    rw [u i (.inr (.inr p)),hj,right] at p
    omega
end A156.Prices
end
section
namespace A156.Prices
open A156.Partition A156.Three A156.Two A156.Chronology A156.Geometry
variable (H : Trace) (t : Mark)
theorem inherit_block {x y a b : Nat} (h : a≤b) (e : x/2^a=y/2^a) :
    x/2^b=y/2^b:=by
  obtain ⟨c,rfl⟩:=Nat.exists_eq_add_of_le h
  rw [Nat.pow_add,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,e]
theorem earlier {x y : Fin 64} {d i : Nat} (h : d<i) (a : window x d y)
    (eq : window x i y∨branch y i=branch x i) : False:=by
  apply a.2
  rcases eq with w|same
  · exact inherit_block (by omega : 6-i≤5-d) w.1
  · exact inherit_block (by omega : 5-i≤5-d) same
theorem late (i : Nat) (d : RootD H t i)
   (b : ∀ j,(H j).owner=t.owner→ (H j).leaf=t.leaf ∨
     ∃ r,r<i∧window t.leaf r (H j).leaf) :
   ∃ j,(H j).owner=t.owner∧(H j).leaf=t.leaf∧t.rootRank i≤(H j).rootRank i:=by
 rcases d with ⟨j,s,w⟩|⟨j,s,same,r⟩
 · rcases b j s with eq|⟨_,lt,z⟩
   · exact False.elim (window_ne t w eq.symm)
   · exact False.elim (earlier lt z (.inl w))
 · rcases b j s with eq|⟨_,lt,z⟩
   · exact ⟨j,s,eq,r⟩
   · exact False.elim (earlier lt z (.inr same))
theorem last_seed (h : RootOK H t) :
   ∃ j,(H j).owner=t.owner∧((H j).leaf=t.leaf∨(H j).leaf=mate t):=by
 rcases h 5 (by decide) with ⟨j,s,w⟩|⟨j,s,q,_⟩
 · exact ⟨j,s,.inr (mate_unique t _ w)⟩
 · exact ⟨j,s,.inl (by simp only [branch] at q; omega)⟩
theorem range_start (a : Mark) {d} (hd : d<6) (ho : a.owner=t.owner)
    (h : window t.leaf d a.leaf) : young a t 0 (2^(6-d)-1):=by
  unfold young bound rel
  rw [t.start,a.start,ho]
  have v:=h.1
  have cases : d=0∨d=1∨d=2∨d=3∨d=4∨d=5:=by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
theorem start_quiet (a : Mark) {d} (hd : d<6) (ho : a.owner=t.owner)
    (h : window t.leaf d a.leaf) {i : Nat} (hi : i<5+d) :
    ¬farPin (t.site i) (a.site i):=by
  have pos:=Nat.two_pow_pos (6-d)
  have e : (2^(6-d)-1+1)*2^i≤1025:=by
    rw [Nat.sub_add_cancel pos,←Nat.pow_add]
    have limit:=Nat.pow_le_pow_right (by decide : 0<2) (by omega : 6-d+i≤10)
    omega
  simpa only [Nat.zero_add] using blackout a t _ (range_start t a hd ho h) e
theorem block_high {x y t : Fin 64} {d} (hd : d<6) (u : window t d x)
    (v : window t d y) : branch x d=branch y d:=by
  have a : 6-d=5-d+1:=by omega
  unfold window branch at u v
  rw [a,Nat.pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul] at u v
  unfold branch
  omega
end A156.Prices
end
section
namespace A156.Calendar
inductive Memory where
 | live
 | initial (w : Nat)
 | released (r g : Nat)
 | mixed
 deriving Repr,DecidableEq,Inhabited
namespace Memory
def next : Memory→ Memory
 | .live => .live
 | .initial w => .initial w
 | .released r g=>if 10≤g then .mixed else .released r (g+1)
 | .mixed => .mixed
def bits (date : Nat) : Memory→ Nat
 | .live=>0
 | .initial w=>min 11 (w+date)
 | .released _ g=>min 11 g
 | .mixed=>11
def threshold (r : Nat):=if r=1 then 10 else if r=2 then 9 else 8
def available (date skip : Nat) : Memory→ Bool
 | .live=>false
 | .initial w=>decide (10≤w+date+skip)
 | .released r g=>decide (threshold r≤g+skip)
 | .mixed=>true
def exponent (date skip : Nat) (v : Memory):=min 11 (v.bits date + skip)
end Memory
inductive Phase where
 | plain
 | brk (left : Fin 3)
 | skew (near : Fin 3)
 deriving Repr,DecidableEq,Inhabited
abbrev Names (X : Type):=X × X × X
def make {X : Type} (f : Fin 3→ X) : Names X:=(f 0,f 1,f 2)
def read {X : Type} (v : Names X) (i : Fin 3) :=
  if i=0 then v.1 else if i=1 then v.2.1 else v.2.2
theorem read_make {X : Type} (f : Fin 3→ X) (i : Fin 3) : read (make f) i=f i:=by
  have c : i=0∨i=1∨i=2:=by omega
  rcases c with rfl|rfl|rfl <;> rfl
abbrev Flags:=Names Bool
def code (v : Flags) : Nat :=
 v.1.toNat + 2*v.2.1.toNat + 4*v.2.2.toNat
def pop (v : Flags) : Nat:=v.1.toNat + v.2.1.toNat + v.2.2.toNat
def flags (n : Nat) : Flags:=(n.testBit 0,n.testBit 1,n.testBit 2)
structure Stage where
 mem : Names Memory
 phase : Phase
 deriving Repr,DecidableEq,Inhabited
def Stage.live (v : Stage) : Flags:=make (fun i ↦ read v.mem i == .live)
inductive Role where
 | join | miss | raw | sign
 deriving Repr,DecidableEq,Inhabited
inductive Move where
 | normal (keep join : Flags) (side : Option (Fin 3 × Bool))
 | launchB (left : Fin 3)
 | launchH (near : Fin 3)
 | afterB (join : Fin 3) (raw : Bool)
 | afterH (keep : Bool) (role : Role)
 deriving Repr,DecidableEq,Inhabited
structure Edge where
 dest : Stage
 power : Nat
 mask : Nat
 hole : Bool
 deriving Repr,DecidableEq,Inhabited
end A156.Calendar
end
section
namespace A156.Calendar
open A156.Sampling A156.Prices A156.Three
structure Seed (p : Position) (k : Nat) where
 stage : Stage
 paid : Fin 3→ Nat
 test : Pair p→ Fin 3→ Pair p→ Prop
 room : ∀ j,paid j + (read stage.mem j).bits 0 ≤ k+6
 fixed : ∀ t j x y,test t j x→ test t j y→ serial k x (paid j)=serial k y (paid j)
def Seed.starts {p k} (s : Seed p k) (v : Group (Entry p) 4) :=
  ∀ j : Fin 3,s.test (route (v 0)) j (route (v j.succ))
def Seed.total {p k} (s : Seed p k):=s.paid 0+s.paid 1+s.paid 2
end A156.Calendar
end
section
namespace A156.Calendar
inductive Guide where
 | any
 | fixed (bit : Bool)
 | change (different : Bool)
 deriving Repr,DecidableEq,Inhabited
inductive Ticket where
 | pass
 | bit (same : Bool)
 | gate (join same : Bool)
 | pin (hole first : Bool)
 deriving Repr,DecidableEq,Inhabited
def Guide.power : Guide→ Nat
 | .any=>0
 | _=>1
def Ticket.power (e : Nat) (v : Memory) : Ticket→ Nat
 | .pass=>0
 | .bit _=>1
 | .gate .. => v.exponent e 0 + 1
 | .pin .. => v.exponent e 1
def Ticket.accept (e : Nat) (v : Memory) : Ticket→ Bool
 | .gate .. => v.available e 0
 | .pin .. => v.available e 1
 | _=>true
def Role.change : Role→ Bool
 | .join | .miss=>true
 | _=>false
def Role.same : Role→ Bool
 | .raw | .miss=>true
 | _=>false
def guide (v : Stage) (m : Move) : Guide :=
 match v.phase,m with
 | .brk left,.afterB j _ => .fixed (j != left)
 | .skew _,.afterH _ role => .change role.change
 | _,_ => .any
def isSide (s : Option (Fin 3 × Bool)) (i : Fin 3) : Bool :=
 match s with
 | none=>false
 | some (j,_)=>i == j
def isRaw (s : Option (Fin 3 × Bool)) : Bool :=
 match s with
 | none=>false
 | some (_,raw)=>raw
def ticket (v : Stage) (m : Move) (i : Fin 3) : Ticket :=
 let l:=read v.live i
 match m with
 | .normal keep join side =>
  if l then .bit (read keep i)
  else if read join i then .gate true false
  else if isSide side i then .gate false (isRaw side)
  else .pass
 | .launchB j=>if l then .bit false else .pin false (i==j)
 | .launchH j=>if l then .bit true else .pin true (i==j)
 | .afterB j raw=>if l then .pass else .bit (i != j && raw)
 | .afterH keep role =>
  match v.phase with
  | .skew j=>if l then .bit keep else if i==j then .bit role.same else .pass
  | _ => .pass
def all3 (f : Fin 3→ Bool):=f 0 && f 1 && f 2
def nonempty (s : Flags):=s.1 || s.2.1 || s.2.2
def structural (e : Nat) (v : Stage) (m : Move) : Bool :=
 match v.phase,m with
 | .plain,.normal k j s =>
  nonempty v.live && (nonempty k || nonempty j) &&
  (s.isNone || k == v.live) &&
  all3 (fun i ↦ (!read k i || read v.live i) &&
   (!read j i || !read v.live i) &&
   (!isSide s i || (!read v.live i && !read j i)))
 | .plain,.launchB i | .plain,.launchH i =>
  decide (e<37) && pop v.live == 1 && !read v.live i
 | .brk _,.afterB i _ => !read v.live i
 | .skew _,.afterH k r=>k || r == .join
 | _,_=>false
def legal (e : Nat) (v : Stage) (m : Move) :=
 structural e v m && all3 (fun i ↦ (ticket v m i).accept e (read v.mem i))
def movePower (e : Nat) (v : Stage) (m : Move) :=
 let pay:=fun i ↦ (ticket v m i).power e (read v.mem i)
 (guide v m).power + pay 0 + pay 1 + pay 2
def release (raw : Bool) : Memory := .released (if raw then 1 else 2) 0
def updated (v : Stage) (m : Move) (i : Fin 3) : Memory :=
 let l:=read v.live i
 match m with
 | .normal k j s =>
  if read k i || read j i then .live
  else if l then .released 1 0
  else if isSide s i then release (isRaw s)
  else (read v.mem i).next
 | .launchB _ | .launchH _=>if l then .live else .released 2 0
 | .afterB j raw=>if l then .released 1 1 else if i==j then .live else release raw
 | .afterH k r =>
  match v.phase with
  | .skew j =>
    if l then (if k then .live else .released 1 0)
    else if i==j then (if r==.join then .live else release (r != .sign))
    else .released 4 0
  | _ => .mixed
def destination (v : Stage) (m : Move) : Stage :=
 ⟨make (updated v m),match m with
   | .launchB j => .brk j
   | .launchH j => .skew j
   | _ => .plain⟩
def signedMask (v : Stage) (m : Move) : Flags :=
 make fun i ↦
 match m with
 | .normal k _ s=>(k==v.live && !isRaw s) && (read v.live i || isSide s i)
 | .launchB _ | .launchH _=>false
 | .afterB j raw => !raw && !read v.live i && i != j
 | .afterH k r =>
  match v.phase with
  | .skew j=>k && r != .raw && (read v.live i || (r==.sign && i==j))
  | _=>false
def newHole : Move→ Bool
 | .launchH _=>true
 | _=>false
def transition (e : Nat) (v : Stage) (m : Move) : Edge :=
 ⟨destination v m,movePower e v m,code (signedMask v m),newHole m⟩
def step (e : Nat) (v : Stage) (m : Move) : Option Edge :=
 if legal e v m then some (transition e v m) else none
def flagList : List Flags:=(List.range 8).map flags
def choices : List (Option (Fin 3 × Bool)) :=
 [none,some (0,true),some (0,false),some (1,true),some (1,false),some (2,true),some (2,false)]
def keeps (v : Stage) (f : Flags):=make fun i ↦ read f i && read v.live i
def joins (v : Stage) (f : Flags):=make fun i ↦ read f i && !read v.live i
def moves (v : Stage) : List Move :=
 match v.phase with
 | .plain =>
     (flagList.flatMap fun f ↦ choices.map (Move.normal (keeps v f) (joins v f))) ++
       [.launchB 0,.launchB 1,.launchB 2,.launchH 0,.launchH 1,.launchH 2]
 | .brk _=>[.afterB 0 false,.afterB 0 true,.afterB 1 false,.afterB 1 true,
              .afterB 2 false,.afterB 2 true]
 | .skew _=>[.afterH false .join,.afterH true .join,.afterH true .miss,
               .afterH true .raw,.afterH true .sign]
def edges (e : Nat) (v : Stage) : List Edge:=(moves v).filterMap (step e v)
end A156.Calendar
end
section
namespace A156.Calendar
open A156.Prices A156.Sampling
def paint (s : Hide) (a b : Nat) : Hide :=
 fun i ↦ s i || decide (a≤i∧i<b)
theorem shown_equal {s t : Hide} {n : Nat} (h : ∀ i,i<n→ s i=t i) :
    shown s n=shown t n:=by
  induction n with
  | zero=>rfl
  | succ n ih =>
    rw [shown,shown,h n (by omega),ih (fun i l ↦ h i (by omega))]
theorem ramp (s : Hide) (b : Bool) (a n : Nat) (order : a≤n)
   (h : ∀ i,a≤i→ i<n→ s i=b) :
   shown s n=shown s a + if b then 0 else n-a:=by
 induction n with
 | zero =>
   have:=Nat.eq_zero_of_le_zero order
   subst a
   cases b <;> rfl
 | succ n ih =>
   by_cases same : a=n+1
   · rw [same]; cases b <;> simp
   rw [shown,h n (by omega) (by omega),ih (by omega) (fun i x y ↦ h i x (by omega))]
   cases b <;> simp <;> omega
structure Sheet (p : Position) (k : Nat) (X : Type) where
 clock : Nat
 paid : Nat
 mask : Hide
 test : X→ Pair p→ Prop
 quiet : ∀ i,clock≤i→ mask i=false
 ledger : shown mask clock + paid=clock
 force : ∀ t,forced k mask (test t)
namespace Sheet
variable {p : Position} {k : Nat} {X : Type}
def blank : Sheet p k X where
 clock:=0
 paid:=0
 mask:=fun _ ↦ false
 test:=fun _ _ ↦ True
 quiet:=fun _ _ ↦ rfl
 ledger:=rfl
 force:=by intro _ _ _ _ _ _ _ h; contradiction
def Stop (k a b : Nat) (P : X→ Pair p→ Prop) :=
 ∀ t x y,P t x→ P t y→ ∀ i,a≤i→ i<b→
  serial k x i=serial k y i→ wire k x i=wire k y i
theorem count_at (s : Sheet p k X) {n : Nat} (hn : s.clock≤n) :
    shown s.mask n + s.paid=n:=by
  have r:=ramp s.mask false s.clock n hn (fun i h _ ↦ s.quiet i h)
  have l:=s.ledger
  simp at r
  omega
theorem cost_at (s : Sheet p k X) (hn : s.clock≤k+44) :
  cost k s.mask=(((2^s.paid : Nat) : Rat))⁻¹ := by
 have h:=s.count_at hn
 unfold cost
 rw [show k+44-shown s.mask (k+44)=s.paid by omega]
def add (s : Sheet p k X) (a b : Nat) (ha : s.clock≤a) (hb : a≤b)
   (P : X→ Pair p→ Prop) (ok : Stop k a b P) : Sheet p k X where
 clock:=b
 paid:=s.paid+(b-a)
 mask:=paint s.mask a b
 test:=fun t x ↦ s.test t x∧P t x
 quiet:=by
   intro i h
   simp [paint,s.quiet i (by omega),Nat.not_lt_of_le h]
 ledger:=by
   have l:=s.count_at ha
   have h : shown (paint s.mask a b) a=shown s.mask a:=by
     apply shown_equal
     intro i hi
     simp [paint,Nat.not_le_of_lt hi]
   have r:=ramp (paint s.mask a b) true a b hb (fun i u v ↦ by simp [paint,u,v])
   simp only [h,if_true,Nat.add_zero] at r
   omega
 force:=by
   intro t x y hx hy i hi h equal
   simp only [paint,Bool.or_eq_true,decide_eq_true_eq] at h
   rcases h with original|⟨la,lb⟩
   · exact s.force t x y hx.1 hy.1 i hi original equal
   · exact .inl (ok t x y hx.2 hy.2 i la lb equal)
def start (a : Nat) (P : X→ Pair p→ Prop)
  (h : ∀ t x y,P t x→ P t y→ serial k x a=serial k y a) : Sheet p k X :=
 blank.add 0 a (Nat.le_refl _) (Nat.zero_le _)
  P (fun t x y hx hy _ _ up _ ↦ peel k up (h t x y hx hy))
def single (s : Sheet p k X) (i : Nat) (lo : s.clock≤i)
  (val : X→ Nat→ Nat) : Sheet p k X :=
 s.add i (i+1) lo (Nat.le_succ _) (fun t x ↦ wire k x i=val t (serial k x i)) (by
  intro t x y hx hy j a b prev
  have eq : j=i:=by omega
  subst j
  rw [hx,hy,prev])
def pin (s : Sheet p k X) (e w : Nat) (lo : s.clock+w≤k+6+e) (size : w≤11)
   (val : X→ Nat) : Sheet p k X :=
 s.add (k+6+e-w) (k+6+e) (by omega) (by omega)
   (fun t x ↦ serial k x (k+6+e)%2053=val t) (by
     intro t x y hx hy j a b prev
     exact same_pin k prev b (by omega) (hx.trans hy.symm))
theorem pin_paid (s : Sheet p k X) (e w : Nat) (lo : s.clock+w≤k+6+e)
  (size : w≤11) (val : X→ Nat) :
  (s.pin e w lo size val).paid=s.paid+w:=by
 change s.paid+(k+6+e-(k+6+e-w))=_
 omega
theorem single_paid (s : Sheet p k X) (i : Nat) (lo : s.clock≤i)
  (val : X→ Nat→ Nat) :
  (s.single i lo val).paid=s.paid+1:=by
 change s.paid+(i+1-i)=_
 omega
end Sheet
end A156.Calendar
end
section
namespace A156.Calendar
open A156.Partition A156.Prices A156.Sampling A156.Three
variable {p : Position} {k : Nat}
def here (k : Nat) (t : Pair p) (e : Nat):=serial k t (k+6+e)%2053
def current (k : Nat) (t : Pair p) (e : Nat):=wire k t (k+6+e)
def prior (k : Nat) (t : Pair p) (e : Nat):=serial k t (k+6+e)%2
def other (k : Nat) (t : Pair p) (e : Nat):=(2*here k t e+(1-current k t e))%2053
def gateSite (k e : Nat) (join : Bool) (t : Pair p) :=
 if (current k t e==0)==join then left (here k t e) else right (here k t e)
def pinSite (k e : Nat) (hole first : Bool) (t : Pair p) :=
 if hole then
  if (current k t e==0)==first then left (other k t e) else right (other k t e)
 else
  if first then left (here k t (e+1)) else right (here k t (e+1))
def bitAt (k e : Nat) (same : Bool) (t : Pair p) (_ : Nat) :=
 if same then current k t e else 1-current k t e
def changed (diff : Bool) (_ : Unit) (w : Nat):=if diff then 1-w%2 else w%2
def Guide.fits (k e : Nat) (t : Pair p) : Guide→ Prop
 | .any=>True
 | .fixed bit=>current k t e=bit.toNat
 | .change diff=>current k t e=(if diff then 1-prior k t e else prior k t e)
def Ticket.fits (k e : Nat) (t x : Pair p) : Ticket→ Prop
 | .pass=>True
 | .bit same=>current k x e=bitAt k e same t 0
 | .gate join same=>here k x e=gateSite k e join t∧current k x e=bitAt k e same t 0
 | .pin h a=>here k x (e+1)=pinSite k e h a t
abbrev TargetSheet (p : Position) (k : Nat):=Sheet p k Unit
abbrev NameSheet (p : Position) (k : Nat):=Sheet p k (Pair p)
def instruct (a : TargetSheet p k) (e : Nat) (ready : a.clock≤k+6+e) :
  Guide→ TargetSheet p k
 | .any=>a
 | .fixed b=>a.single (k+6+e) ready (fun _ _ ↦ b.toNat)
 | .change d=>a.single (k+6+e) ready (changed d)
theorem instruct_spec (a : TargetSheet p k) (e : Nat) (ready : a.clock≤k+6+e) (g : Guide) :
   (instruct a e ready g).clock ≤ k+6+(e+1) ∧
   (instruct a e ready g).paid=a.paid+g.power ∧
   ∀ t,(instruct a e ready g).test () t ↔ a.test () t∧g.fits k e t:=by
 cases g
 · exact ⟨by simp only [instruct];omega,rfl,fun _ ↦ (iff_of_eq (and_true _)).symm⟩
 · exact ⟨Nat.le_refl _,Sheet.single_paid ..,fun _ ↦ Iff.rfl⟩
 · exact ⟨Nat.le_refl _,Sheet.single_paid ..,fun _ ↦ Iff.rfl⟩
def assignTicket (a : NameSheet p k) (e : Nat) (v : Memory)
   (ready : a.clock+v.bits e≤k+6+e) : Ticket→ NameSheet p k
 | .pass=>a
 | .bit b=>a.single (k+6+e) (by omega) (bitAt k e b)
 | .gate join same =>
   let b := a.pin e (v.exponent e 0)
     (by unfold Memory.exponent; omega) (Nat.min_le_left _ _) (gateSite k e join)
   b.single (k+6+e) (Nat.le_refl _) (bitAt k e same)
 | .pin h first =>
   a.pin (e+1) (v.exponent e 1)
     (by unfold Memory.exponent; omega) (Nat.min_le_left _ _) (pinSite k e h first)
theorem assigned_count (a : NameSheet p k) (e : Nat) (v : Memory)
  (ready : a.clock+v.bits e≤k+6+e) (m : Ticket) :
  (assignTicket a e v ready m).paid=a.paid+m.power e v:=by
 cases m with
 | pass=>rfl
 | bit=>exact Sheet.single_paid ..
 | pin =>
  change a.paid+(k+6+(e+1)-(k+6+(e+1)-v.exponent e 1))=a.paid+v.exponent e 1
  unfold Memory.exponent
  omega
 | gate =>
  change a.paid+(k+6+e-(k+6+e-v.exponent e 0))+(k+6+e+1-(k+6+e)) =
   a.paid+(v.exponent e 0+1)
  unfold Memory.exponent
  omega
theorem assigned_clock (a : NameSheet p k) (e : Nat) (v : Memory)
  (ready : a.clock+v.bits e≤k+6+e) (m : Ticket) :
  (assignTicket a e v ready m).clock=if m=.pass then a.clock else k+6+(e+1):=by
 cases m <;> rfl
theorem assigned_test (a : NameSheet p k) (e : Nat) (v : Memory)
  (ready : a.clock+v.bits e≤k+6+e) (m : Ticket) (t x) :
  (assignTicket a e v ready m).test t x ↔ a.test t x∧m.fits k e t x:=by
 cases m with
 | pass=>exact (iff_of_eq (and_true _)).symm
 | bit=>rfl
 | pin=>rfl
 | gate=>exact and_assoc
end A156.Calendar
end
section
namespace A156.Calendar
open A156.Prices A156.Three A156.Sampling
theorem age_next (m : Memory) (e : Nat) :
  m.next.bits (e+1) ≤ m.bits e + 1:=by
 cases m with
 | released r g=>rw [Memory.next]; split <;> simp only [Memory.bits] <;> omega
 | _=>simp only [Memory.next,Memory.bits]; omega
theorem headroom (v : Stage) (e : Nat) (m : Move) (i : Fin 3)
   (ok : legal e v m=true) :
   (updated v m i).bits (e+1) ≤
     if ticket v m i=.pass then (read v.mem i).bits e + 1 else 0:=by
 cases m with
 | normal k j s =>
   by_cases l : read v.live i=true
   · simp only [updated,ticket,l,if_true]
     split <;> simp [Memory.bits]
   have f : read v.live i=false:=by simp_all
   by_cases join : read j i=true
   · simp [updated,join,Memory.bits]
   have z : read j i=false:=by simp_all
   by_cases follower : read k i=true
   · simp [updated,follower,Memory.bits]
   have u : read k i=false:=by simp_all
   simp only [ticket,updated,f,u,z,Bool.false_or,Bool.false_eq_true,if_false]
   split
   · simp [release,Memory.bits]
   · simpa using age_next (read v.mem i) e
 | launchB j | launchH j =>
   simp only [updated]
   split <;> simp [Memory.bits]
 | afterB j raw =>
   simp only [updated,ticket]
   split
   · simp [Memory.bits]
   · split <;> simp [Memory.bits,release]
 | afterH keep role =>
   cases h : v.phase with
   | plain | brk=>simp [legal,structural,h] at ok
   | skew j =>
     simp only [updated,h]
     split
     · split <;> simp [Memory.bits]
     · split
       · split <;> simp [Memory.bits,release]
       · simp [Memory.bits]
variable {p : Position} {k : Nat}
structure Ledger (p : Position) (k : Nat) where
 target : TargetSheet p k
 donors : Fin 3→ NameSheet p k
namespace Ledger
def opens (d : Ledger p k) (e : Nat) (v : Stage) :=
 d.target.clock ≤ k+6+e ∧
  ∀ i,(d.donors i).clock + (read v.mem i).bits e ≤ k+6+e
def total (d : Ledger p k) :=
 d.target.paid + (d.donors 0).paid + (d.donors 1).paid + (d.donors 2).paid
def test (d : Ledger p k) (x : Group (Entry p) 4) :=
 d.target.test () (route (x 0)) ∧
  ∀ i : Fin 3,(d.donors i).test (route (x 0)) (route (x i.succ))
def beginAt (s : Seed p k) : Ledger p k :=
 ⟨Sheet.blank,fun i ↦ Sheet.start (s.paid i) (fun t ↦ s.test t i) (fun t ↦ s.fixed t i)⟩
theorem origin (s : Seed p k) :
   (beginAt s).opens 0 s.stage∧(beginAt s).total=s.total ∧
     ∀ v,(beginAt s).test v ↔ s.starts v:=by
 refine ⟨⟨Nat.zero_le _,s.room⟩,?_,?_⟩
 · simp [beginAt,total,Sheet.start,Sheet.add,Sheet.blank,Seed.total]
 · intro v
   simp [beginAt,test,Sheet.start,Sheet.add,Sheet.blank,Seed.starts]
def post (d : Ledger p k) (e : Nat) (v : Stage) (m : Move)
  (ready : d.opens e v) : Ledger p k :=
 ⟨instruct d.target e ready.1 (guide v m),
  fun i ↦ assignTicket (d.donors i) e (read v.mem i) (ready.2 i) (ticket v m i)⟩
theorem opens_post (d : Ledger p k) (e : Nat) (v : Stage) (m : Move)
   (ready : d.opens e v) (ok : legal e v m=true) :
   (d.post e v m ready).opens (e+1) (destination v m):=by
 refine ⟨(instruct_spec _ _ ready.1 (guide v m)).1,?_⟩
 intro i
 simp only [post,destination,read_make,assigned_clock]
 have bound:=headroom v e m i ok
 have prev:=ready.2 i
 by_cases act : ticket v m i=.pass
 · simp only [if_pos act] at bound ⊢; omega
 · simp only [if_neg act] at bound ⊢; omega
theorem total_post (d : Ledger p k) (e : Nat) (v : Stage) (m : Move)
  (ready : d.opens e v) :
  (d.post e v m ready).total=d.total + movePower e v m:=by
 have g:=(instruct_spec _ _ ready.1 (guide v m)).2.1
 simp only [post,total,movePower,g,assigned_count]
 omega
def fits (k e : Nat) (v : Stage) (m : Move) (x : Group (Entry p) 4) :=
 (guide v m).fits k e (route (x 0)) ∧
  ∀ i : Fin 3,(ticket v m i).fits k e (route (x 0)) (route (x i.succ))
theorem test_post (d : Ledger p k) (e : Nat) (v : Stage) (m : Move)
  (ready : d.opens e v) (x : Group (Entry p) 4) :
  (d.post e v m ready).test x ↔ d.test x∧fits k e v m x:=by
 simp only [post,test,fits,(instruct_spec _ _ ready.1 (guide v m)).2.2,assigned_test]
 exact ⟨fun a ↦ ⟨⟨a.1.1,fun j ↦ (a.2 j).1⟩,a.1.2,fun j ↦ (a.2 j).2⟩,
  fun a ↦ ⟨⟨a.1.1,a.2.1⟩,fun j ↦ ⟨a.1.2 j,a.2.2 j⟩⟩⟩
end Ledger
end A156.Calendar
end
section
namespace A156.Calendar
open A156.Prices A156.Three A156.Sampling
variable {p : Position} {k : Nat}
inductive Trail : Nat→ Stage→ Nat→ Type where
 | stop {e v} : Trail e v 0
 | take {e v n} (m : Move) (ok : legal e v m=true)
     (tail : Trail (e+1) (destination v m) n) : Trail e v (n+1)
namespace Trail
variable {e : Nat} {v : Stage} {n : Nat}
def final {e : Nat} {v : Stage} {n : Nat} : Trail e v n→ Stage
  | .stop=>v
  | .take _ _ u=>u.final
def power {e : Nat} {v : Stage} {n : Nat} : Trail e v n→ Nat
  | .stop=>0
  | .take m _ u=>movePower e v m + u.power
def masks {e : Nat} {v : Stage} {n : Nat} : Trail e v n→ List Flags
  | .stop=>[]
  | .take m _ u=>signedMask v m :: u.masks
def holed {e : Nat} {v : Stage} {n : Nat} : Trail e v n→ Bool
  | .stop=>false
  | .take m _ u=>newHole m || u.holed
def fits {e : Nat} {v : Stage} {n : Nat} (k : Nat) (x : Group (Entry p) 4) : Trail e v n→ Prop
  | .stop=>True
  | .take m _ u=>Ledger.fits k e v m x∧u.fits k x
def run {e : Nat} {v : Stage} {n : Nat} (u : Trail e v n) (d : Ledger p k) (openAt : d.opens e v) : Ledger p k :=
  match u with
  | .stop=>d
  | .take m ok w=>w.run (d.post e v m openAt) (d.opens_post e v m openAt ok)
theorem progress (u : Trail e v n) (d : Ledger p k) (openAt : d.opens e v) :
   (u.run d openAt).opens (e+n) u.final ∧
   (u.run d openAt).total=d.total+u.power ∧
   (∀ x,(u.run d openAt).test x ↔ d.test x∧u.fits k x):=by
 induction u generalizing d with
 | stop =>
   exact ⟨openAt,rfl,fun _ ↦ (iff_of_eq (and_true _)).symm⟩
 | @take e v n m ok tail ih =>
   obtain ⟨ready,fare,t⟩:=ih (d.post e v m openAt) (d.opens_post e v m openAt ok)
   simp only [run,final,power,fits]
   refine ⟨by rw [show e+(n+1)=e+1+n by omega]; exact ready,?_,?_⟩
   · rw [fare,d.total_post,Nat.add_assoc]
   · intro x
     rw [t,Ledger.test_post,and_assoc]
theorem length_masks (u : Trail e v n) : u.masks.length=n:=by
 induction u with
 | stop=>rfl
 | take _ _ _ ih=>simp only [masks,List.length_cons,ih]
end Trail
def turns (e : Nat) (v : Stage) : List {m : Move // legal e v m=true} :=
  (moves v).filterMap (fun m ↦ if h : legal e v m=true then some ⟨m,h⟩ else none)
def paths (e : Nat) (v : Stage) : (n : Nat)→ List (Trail e v n)
 | 0=>[.stop]
 | n+1=>(turns e v).flatMap fun a ↦
  (paths (e+1) (destination v a.val) n).map (Trail.take a.val a.property)
theorem turns_edges (e : Nat) (v : Stage) :
  (turns e v).map (fun a ↦ transition e v a.val)=edges e v:=by
 unfold turns edges
 generalize moves v=xs
 induction xs with
 | nil=>rfl
 | cons m xs ih =>
  simp only [List.filterMap_cons,step]
  by_cases valid : legal e v m=true <;> simp [valid,ih]
end A156.Calendar
end
section
namespace A156.Calendar
theorem all3_iff (f : Fin 3→ Bool) :
   all3 f=true ↔ ∀ i,f i=true:=by
 simp only [all3,Bool.and_eq_true]
 constructor
 · intro h i
   have eq : i=0∨i=1∨i=2:=by omega
   rcases eq with rfl|rfl|rfl
   · exact h.1.1
   · exact h.1.2
   · exact h.2
 · intro h
   exact ⟨⟨h _,h _⟩,h _⟩
theorem names_ext {X : Type} {x y : Names X} (h : ∀ i,read x i=read y i) : x=y :=
  Prod.ext (h 0) (Prod.ext (h 1) (h 2))
theorem flag_mem (u : Flags) : u ∈ flagList:=by
 obtain ⟨a,b,c⟩:=u
 exact (by decide +kernel : ∀ a b c,(a,b,c)∈flagList) a b c
theorem choice_mem (s : Option (Fin 3 × Bool)) : s ∈ choices:=by
 cases s with
 | none=>decide +kernel
 | some pair =>
  obtain ⟨i,b⟩:=pair
  exact (by decide +kernel : ∀ i b,some (i,b)∈choices) i b
theorem normal_mem (e : Nat) (v : Stage) (phase : v.phase=.plain)
  (k j : Flags) (s : Option (Fin 3 × Bool)) (ok : structural e v (.normal k j s)=true) :
  .normal k j s ∈ moves v:=by
 simp only [structural,phase,Bool.and_eq_true,all3_iff] at ok
 have localOk:=ok.2
 let f:=make fun i ↦ read k i || read j i
 have a : keeps v f=k:=by
  apply names_ext
  intro i
  have hi:=localOk i
  simp only [keeps,f,read_make]
  cases c : read v.live i <;> cases x : read k i <;> cases y : read j i <;>
   simp [c,x,y] at hi ⊢
 have b : joins v f=j:=by
  apply names_ext
  intro i
  have hi:=localOk i
  simp only [joins,f,read_make]
  cases c : read v.live i <;> cases x : read k i <;> cases y : read j i <;>
   simp [c,x,y] at hi ⊢
 simp only [moves,phase,List.mem_append,List.mem_flatMap,List.mem_map]
 exact .inl ⟨f,flag_mem f,s,choice_mem s,by rw [a,b]⟩
theorem move_mem (e : Nat) (v : Stage) (m : Move) (ok : legal e v m=true) : m∈moves v:=by
 have s:=(Bool.and_eq_true_iff.mp ok).1
 cases h : v.phase <;> cases m <;> try simp [structural,h] at s
 · exact normal_mem _ _ h _ _ _ (Bool.and_eq_true_iff.mp ok).1
 · rename_i i
   rw [moves,h]; exact List.mem_append_right _
     ((by decide +kernel : ∀ i : Fin 3, Move.launchB i ∈ [.launchB 0,.launchB 1,.launchB 2,
       .launchH 0,.launchH 1,.launchH 2]) i)
 · rename_i i
   rw [moves,h]; exact List.mem_append_right _
     ((by decide +kernel : ∀ i : Fin 3, Move.launchH i ∈ [.launchB 0,.launchB 1,.launchB 2,
       .launchH 0,.launchH 1,.launchH 2]) i)
 · rename_i _ i r
   rw [moves,h]
   exact (by decide +kernel : ∀ i r, Move.afterB i r ∈ [.afterB 0 false,.afterB 0 true,
     .afterB 1 false,.afterB 1 true,.afterB 2 false,.afterB 2 true]) i r
 · rename_i _ k r
   cases k <;> cases r <;> simp [moves,h] at s ⊢
theorem turn_mem (e : Nat) (v : Stage) (m : Move) (ok : legal e v m=true) :
  (⟨m,ok⟩ : {x : Move // legal e v x=true}) ∈ turns e v:=by
 exact List.mem_filterMap.mpr ⟨m,move_mem e v m ok,by simp [ok]⟩
theorem path_mem {e v n} (u : Trail e v n) : u∈paths e v n:=by
  induction u with
  | stop=>exact List.mem_cons_self
  | @take e v n m ok tail ih =>
    rw [paths]
    exact List.mem_flatMap.mpr ⟨⟨m,ok⟩,turn_mem _ _ _ ok,List.mem_map.mpr ⟨tail,ih,rfl⟩⟩
end A156.Calendar
end
section
noncomputable section
namespace A156.Calendar
open A156.Partition A156.Tail A156.C4 A156.Accepted A156.Sampling A156.Three A156.Prices
structure Funded (p : Position) (k : Nat) where
 seed : Seed p k
 guard : Group (Entry p) 4→ GroupRoot 4→ Prop
 estimate : Rat
 pos : 0≤estimate
 bound : ∀ v,seed.starts v→ (roots.iid 4).prob (guard v) ≤ estimate
def dyadic (n : Nat) : Rat:=(((2^n : Nat) : Rat))⁻¹
theorem dyadic_add (m n : Nat) : dyadic (m+n)=dyadic m * dyadic n:=by
 simp only [dyadic,Nat.pow_add,Rat.natCast_mul,Rat.inv_mul_rev]
 exact Rat.mul_comm _ _
def demand {r} (f : Fin r→ Flags) : Demand 3 r :=
  ⟨fun d ↦ nonempty (f d)=false,fun d i ↦ read (f d) i=true⟩
def triple (xs : List Flags) (j : Fin 12) : Demand 3 3 :=
 demand fun d ↦ xs.getD (3*j.val+d.val) (false,false,false)
def lastDigits (xs : List Flags) (live : Flags) : Demand 3 4 :=
 demand fun d ↦ if d.val<2 then xs.getD (36+d.val) (false,false,false) else live
def weight (β : Books) {e v n} (u : Trail e v n) : Rat :=
  times 12 (fun j ↦ (c52.iid 4).prob (fun x ↦ accepts (triple u.masks j)
      β.triples (x 0) (fun i ↦ x i.succ))) *
  (words.iid 4).prob (fun x ↦ accepts (lastDigits u.masks u.final.live)
      β.terminal (x 0) (fun i ↦ x i.succ))
namespace Funded
variable {p : Position} {k : Nat} (s : Funded p k) (u : Trail 0 s.seed.stage 38)
def book : Ledger p k:=u.run (Ledger.beginAt s.seed) (Ledger.origin s.seed).1
theorem account : (s.book u).opens 38 u.final ∧
   (s.book u).total=s.seed.total+u.power ∧
   ∀ x,(s.book u).test x ↔ s.seed.starts x∧u.fits k x:=by
 obtain ⟨r,t,w⟩:=u.progress (Ledger.beginAt s.seed) (Ledger.origin s.seed).1
 refine ⟨r,t.trans (congrArg (·+u.power) (Ledger.origin s.seed).2.1),?_⟩
 intro x
 exact (w x).trans (and_congr ((Ledger.origin s.seed).2.2 x) Iff.rfl)
def invoice : Bill p where
 focus:=(s.book u).target.test ()
 names:=fun t i ↦ ((s.book u).donors i).test t
 eraseTarget:=(s.book u).target.mask
 eraseNames:=fun i ↦ ((s.book u).donors i).mask
 guard:=s.guard
 guardCost:=s.estimate
 ordinary:=triple u.masks
 final:=lastDigits u.masks u.final.live
theorem validity : (s.invoice u).valid k:=by
 refine ⟨(s.book u).target.force (),fun t _ i ↦ ((s.book u).donors i).force t,
  s.pos,fun v h ↦ s.bound v ?_⟩
 exact (((s.account u).2.2 v).mp h).1
theorem charge_route : (s.invoice u).routeFee k=dyadic (s.seed.total+u.power):=by
 obtain ⟨r,t,_⟩:=s.account u
 rw [←t]
 have donor (i : Fin 3) :
     cost k ((s.book u).donors i).mask=dyadic ((s.book u).donors i).paid:=by
   apply Sheet.cost_at
   have h:=r.2 i
   omega
 have focus : cost k (s.book u).target.mask=dyadic (s.book u).target.paid :=
   (s.book u).target.cost_at r.1
 change cost k (s.book u).target.mask *
   (cost k ((s.book u).donors 0).mask * (cost k ((s.book u).donors 1).mask *
      (cost k ((s.book u).donors 2).mask * 1)))=dyadic (s.book u).total
 simp only [focus,donor,Ledger.total,dyadic_add,Rat.mul_assoc,Rat.mul_one]
theorem charge_bill (β : Books) :
  (s.invoice u).fee k β = dyadic s.seed.total *
   (s.estimate * (dyadic u.power * weight β u)):=by
 unfold Bill.fee
 rw [s.charge_route,dyadic_add,Rat.mul_assoc,←Rat.mul_assoc (dyadic u.power),
  Rat.mul_comm (dyadic u.power),Rat.mul_assoc]
 rfl
end Funded
end A156.Calendar
end
end
section
namespace A156.Calendar
open A156.Partition A156.Prices A156.Three A156.Two A156.Chronology A156.Geometry
def previous (t : Mark) : Nat→ Nat
 | 0=>t.leaf.val%2
 | e+1=>(t.path e).val
theorem previous_lt (t : Mark) (e : Nat) : previous t e < 2:=by
 cases e with
 | zero=>exact Nat.mod_lt _ (by decide)
 | succ e=>exact (t.path e).isLt
def OpenName (a t : Mark) (e : Nat) (m : Memory) : Prop :=
 (m=.live ↔ live a t e) ∧
 (m≠.live→ ∀ d,farPin (t.site (e+d)) (a.site (e+d))→ m.available e d=true)
def Plain (H : Trace) (t : Mark) (e : Nat) (v : Stage) :=
 P H e (t.site e) ∧ ∀ i,OpenName (H i) t e (read v.mem i)
def ThreeNames (i j k : Fin 3):=i≠j∧i≠k∧j≠k
def Pattern (v : Stage) (i : Fin 3) :=
 ∀ j,read v.mem j=(if j=i then .live else .released 2 0)
def BreakAt (H : Trace) (t : Mark) (e : Nat) (v : Stage) (j : Fin 3) :=
 ∃ i k,ThreeNames i j k∧Pattern v i∧released (H i) t e 1 ∧
  (H j).site e=left (t.site e)∧(H k).site e=right (t.site e)
def SkewAt (H : Trace) (t : Mark) (e : Nat) (v : Stage) (j : Fin 3) :=
 ∃ i k,ThreeNames i j k∧Pattern v i∧live (H i) t e ∧
  (H j).site e=(if previous t e=0 then right (t.site e) else left (t.site e)) ∧
  (rel t (H k) e=1025∨rel t (H k) e=1028)
def ValidAt (H : Trace) (t : Mark) (e : Nat) (v : Stage) :=
 match v.phase with
 | .plain=>Plain H t e v
 | .brk j=>BreakAt H t e v j
 | .skew j=>SkewAt H t e v j
theorem ThreeNames.all {i j k : Fin 3} (u : ThreeNames i j k) (x : Fin 3) :
    x=i∨x=j∨x=k:=by
  unfold ThreeNames at u
  omega
theorem Pattern.live_eq {v i} (p : Pattern v i) (j : Fin 3) :
    read v.live j=(j==i):=by
  rw [Stage.live,read_make,p]
  by_cases h : j=i
  · simp [h]
  · rw [if_neg h,beq_eq_false_iff_ne.mpr h]
    rfl
namespace OpenName
variable {a t : Mark} {e : Nat}
theorem actual (h : live a t e) : OpenName a t e .live :=
 ⟨iff_of_true rfl h,fun bad ↦ False.elim (bad rfl)⟩
theorem foreign (n : ¬live a t 0) {w} (h : 10≤w) : OpenName a t 0 (.initial w):=by
  refine ⟨iff_of_false (by simp) n,?_⟩
  intro _ d _
  simp only [Memory.available,decide_eq_true_eq]
  omega
theorem start (n : ¬live a t 0) {d} (hd : d<6)
    (f : ∀ i,i<5+d→ ¬farPin (t.site i) (a.site i)) :
    OpenName a t 0 (.initial (5-d)):=by
  refine ⟨iff_of_false (by simp) n,?_⟩
  intro _ i p
  simp only [Nat.zero_add] at p
  simp only [Memory.available,decide_eq_true_eq]
  have ht : ¬i<5+d:=fun h ↦ f i h p
  omega
theorem released_zero {r : Nat} (h : released a t e r) (rads : r=1∨r=2∨r=4) :
    OpenName a t e (.released r 0):=by
  refine ⟨iff_of_false (by simp) h.1,?_⟩
  intro _ d p
  have lim : ¬(r+1)*2^d≤1025:=fun z ↦ blackout a t e h.2 z p
  have rule:=age_rule (g:=d)
  rcases rads with rfl|rfl|rfl <;> simp [Memory.available,Memory.threshold] <;> omega
theorem advance {m} (s : OpenName a t e m) (n : m≠.live) (n' : ¬live a t (e+1)) :
    OpenName a t (e+1) m.next:=by
  refine ⟨iff_of_false ?_ n',?_⟩
  · cases m <;> simp [Memory.next] at n ⊢
    split <;> simp
  · intro _ d p
    rw [Nat.add_assoc] at p
    have h:=s.2 n (1+d) p
    cases m <;> simp [Memory.next,Memory.available] at n h ⊢
    · omega
    · rename_i r g _
      by_cases c : 10≤g <;> simp [c] <;> omega
end OpenName
end A156.Calendar
end
section
namespace A156.Cone
open A156.Partition A156.Geometry
abbrev Sites:=Nat→ Nat→ Prop
def tree (Q : Sites) : Nat→ Nat→ Nat→ Prop
 | 0,_,_=>False
 | n+1,e,x =>
  (Q e (left x)∨tree Q n (e+1) (lo x))∧(Q e (right x)∨tree Q n (e+1) (hi x))
theorem raw_tree {q : Nat} (H : Tape q) (n e x : Nat) (bound : x<2053) :
    R H n e x ↔ P H e x∨tree (P H) n e x:=by
  induction n generalizing e x with
  | zero=>rw [tree,or_false]; rfl
  | succ n ih =>
    rw [raw_step,ih _ (lo x) (Nat.mod_lt _ (by decide)),ih _ (hi x) (Nat.mod_lt _ (by decide)),tree]
    have a:=alternatives H e x bound
    unfold pair at a
    grind
theorem monotone {Q T : Sites} (inc : ∀ e x,Q e x→ T e x) {n e x}
    (p : tree Q n e x) : tree T n e x:=by
  induction n generalizing e x with
  | zero=>contradiction
  | succ n ih =>
    exact ⟨p.1.imp (inc _ _) ih,p.2.imp (inc _ _) ih⟩
def probe (Q : Sites) : Nat→ Nat→ Nat→ (Nat→ Bool)→ Prop
 | 0,_,_,_=>False
 | n+1,e,x,b=>if b 0 then
   Q e (right x)∨probe Q n (e+1) (hi x) (fun j ↦ b (j+1))
  else Q e (left x)∨probe Q n (e+1) (lo x) (fun j ↦ b (j+1))
theorem probes (Q : Sites) (n e x) :
   tree Q n e x ↔ ∀ b,probe Q n e x b:=by
 induction n generalizing e x with
 | zero=>exact ⟨fun h _ ↦ h,fun h ↦ h (fun _ ↦ false)⟩
 | succ n ih =>
   constructor
   · intro a b
     rw [probe]
     split
     · exact a.2.imp_right (fun w ↦ (ih _ _).mp w _)
     · exact a.1.imp_right (fun w ↦ (ih _ _).mp w _)
   · intro a
     have prepend (u : Bool) (b : Nat→ Bool):=a (fun i ↦ Nat.casesOn i u b)
     constructor
     · by_cases z : Q e (left x)
       · exact .inl z
       · apply Or.inr
         apply (ih _ _).mpr
         intro b
         have h : Q e (left x)∨probe Q n (e+1) (lo x) b:=prepend false b
         exact h.resolve_left z
     · by_cases z : Q e (right x)
       · exact .inl z
       · apply Or.inr
         apply (ih _ _).mpr
         intro b
         have h : Q e (right x)∨probe Q n (e+1) (hi x) b:=prepend true b
         exact h.resolve_left z
theorem probe_move {Q T : Sites} {n e x} (b : Nat→ Bool) (yes : probe Q n e x b)
    (no : ¬probe T n e x b) :
    ∃ i y,e≤i∧i<e+n∧Q i y ∧ ¬T i y:=by
  induction n generalizing e x b with
  | zero=>contradiction
  | succ n ih =>
    rw [probe] at yes no
    split at yes <;> rename_i c
    · rw [if_pos c] at no
      rcases yes with p|q
      · exact ⟨e,_,Nat.le_refl _,by omega,p,fun t ↦ no (.inl t)⟩
      · obtain ⟨i,y,l,h,u,v⟩:=ih _ q (fun w ↦ no (.inr w))
        exact ⟨i,y,by omega,by omega,u,v⟩
    · rw [if_neg c] at no
      rcases yes with p|q
      · exact ⟨e,_,Nat.le_refl _,by omega,p,fun t ↦ no (.inl t)⟩
      · obtain ⟨i,y,l,h,u,v⟩:=ih _ q (fun w ↦ no (.inr w))
        exact ⟨i,y,by omega,by omega,u,v⟩
variable {q : Nat} {H : Tape q} {t : Mark} {e n : Nat}
theorem hole_tree (h : Hole H t e) :
   Repair H t e n ↔ tree (P H) n (e+1) (sib t e) :=
 (raw_tree H n (e+1) (sib t e) (Nat.mod_lt _ (by decide))).trans
   (or_iff_right (fun z ↦ h.2 (.inl z)))
end A156.Cone
end
section
namespace A156.Cone
open A156.Partition
structure Job where
 first : Nat
 depth : Nat
 site : Nat
 activeOK : Bool
def ring (t : Mark) (e n : Nat) : Job:=⟨e+1,n,sib t e,false⟩
def root (t : Mark) (l : Fin 64) : Job:=⟨0,38,AtLeaf t l,true⟩
variable {q : Nat} (H : Tape q) (t : Mark)
def required (z : Job) :=
 (∃ e n,Hole H t e∧n≤37-e∧(n=37-e∨Repair H t e n)∧z=ring t e n) ∨
  (∃ d l,d<6 ∧ ¬RootD H t d∧window t.leaf d l∧z=root t l)
def serves (Q : Sites) (z : Job) (b : Nat→ Bool) :=
 z.activeOK=true∧Q z.first z.site∨probe Q z.depth z.first z.site b
theorem service (Q : Sites) (z : Job) :
   (∀ b,serves Q z b) ↔ (z.activeOK=true∧Q z.first z.site∨tree Q z.depth z.first z.site):=by
 rw [probes]
 unfold serves
 by_cases h : z.activeOK=true∧Q z.first z.site
 · simp [h]
 · simp only [or_iff_right h]
theorem service_change {Q T : Sites} {z : Job} {b} (yes : serves Q z b) (no : ¬serves T z b)
    (positive : z.activeOK=true→ 0<z.depth) :
    ∃ i y,z.first≤i∧i<z.first+z.depth∧Q i y ∧ ¬T i y:=by
  rcases yes with ⟨a,h⟩|h
  · have p:=positive a
    exact ⟨z.first,z.site,Nat.le_refl _,by omega,h,fun r ↦ no (.inl ⟨a,r⟩)⟩
  · exact probe_move b h (fun r ↦ no (.inr r))
theorem limits {z} (h : required H t z) :
    z.first+z.depth≤38∧(z.activeOK=true→ 0<z.depth):=by
  rcases h with ⟨e,n,he,hl,_,rfl⟩|⟨_,_,_,_,_,rfl⟩
  · have:=he.1
    simp only [ring]
    exact ⟨by omega,fun w ↦ False.elim (Bool.false_ne_true w)⟩
  · exact ⟨Nat.le_refl _,fun _ ↦ Nat.succ_pos 37⟩
abbrev Point (q : Nat):=Fin q × Nat
abbrev Pool (q : Nat):=Point q→ Prop
def occupied (S : Pool q) (e x : Nat) := ∃ i,S (i,e)∧(H i).site e=x
def Complete (S : Pool q) := ∀ z,required H t z→ ∀ b,serves (occupied H S) z b
theorem all_services (z : Job) (h : required H t z) (f : Full H t) :
   ∀ b,serves (P H) z b:=by
 rw [service]
 rcases h with ⟨e,n,he,_,hr,rfl⟩|⟨d,l,hd,miss,w,rfl⟩
 · right
   have repaired : Repair H t e n:=hr.elim (fun a ↦ a.symm ▸
     (f.2.2 e he.1).resolve_left he.2) id
   exact (hole_tree he).mp repaired
 · have m:=(f.2.1 d hd).resolve_left miss l w
   rcases (raw_tree H 38 0 (AtLeaf t l) (Nat.mod_lt _ (by decide))).mp m with u|u
   · exact .inl ⟨rfl,u⟩
   · exact .inr u
theorem enlarge {S T : Pool q} (h : Complete H t S) (more : ∀ a,S a→ T a) :
    Complete H t T:=by
  intro z r
  rw [service]
  have inc : ∀ e x,occupied H S e x→ occupied H T e x:=by
    rintro e x ⟨i,a,w⟩
    exact ⟨i,more _ a,w⟩
  exact ((service _ _).mp (h z r)).imp (fun a ↦ ⟨a.1,inc _ _ a.2⟩) (monotone inc)
theorem complete_from_full (f : Full H t) : Complete H t (fun a ↦ a.2<38):=by
 intro z r b
 have yes:=all_services H t z r f b
 apply Classical.byContradiction
 intro no
 obtain ⟨i,y,_,u,⟨j,a⟩,bad⟩:=service_change yes no (limits H t r).2
 exact bad ⟨j,Nat.lt_of_lt_of_le u (limits H t r).1,a⟩
end A156.Cone
end
section
namespace A156.Cone
open A156.Partition
def remove {X : Type} (S : X→ Prop) (a : X) (i : X):=S i∧i≠a
theorem thin {X : Type} (F : (X→ Prop)→ Prop)
    (mono : ∀ {A B},F A→ (∀ i,A i→ B i)→ F B) (xs : List X)
    {S} (ok : F S) :
    ∃ T,F T∧(∀ i,T i→ S i) ∧ ∀ i ∈ xs,T i→ ¬F (remove T i):=by
  induction xs generalizing S with
  | nil=>exact ⟨S,ok,fun _ ↦ id,by simp⟩
  | cons j js ih =>
    by_cases can : F (remove S j)
    · obtain ⟨T,h,a,d⟩:=ih can
      refine ⟨T,h,fun i b ↦ (a i b).1,?_⟩
      intro i m u
      rcases List.mem_cons.mp m with eq|inTail
      · exact False.elim ((a i u).2 eq)
      · exact d i inTail u
    · obtain ⟨T,h,a,d⟩:=ih ok
      refine ⟨T,h,a,?_⟩
      intro i m u
      rcases List.mem_cons.mp m with rfl|inTail
      · exact fun bad ↦ can (mono bad (fun x h ↦ ⟨a x h.1,h.2⟩))
      · exact d i inTail u
variable {q : Nat} (H : Tape q) (t : Mark)
def grid (q : Nat):=(List.finRange q).flatMap fun j ↦
 (List.range 38).map fun i ↦ (j,i)
def Essential (S : Pool q) := ∀ a,S a→
 ∃ z b,required H t z∧serves (occupied H S) z b ∧ ¬serves (occupied H (remove S a)) z b
structure Basis (S : Pool q) : Prop where
 valid : Complete H t S
 early : ∀ a,S a→ a.2<38
 essential : Essential H t S
theorem basis_exists (f : Full H t) : ∃ S,Basis H t S:=by
 obtain ⟨S,v,sub,m⟩:=thin (Complete H t) (enlarge H t) (grid q) (complete_from_full H t f)
 refine ⟨S,v,sub,?_⟩
 intro a u
 have inGrid : a ∈ grid q:=List.mem_flatMap.mpr ⟨a.1,List.mem_finRange _,
  List.mem_map.mpr ⟨a.2,List.mem_range.mpr (sub a u),rfl⟩⟩
 apply Classical.byContradiction
 intro fail
 exact m a inGrid u (fun z r b ↦ Classical.byContradiction
  (fun no ↦ fail ⟨z,b,r,v z r b,no⟩))
variable {H : Tape q} {t : Mark} {S : Pool q}
theorem Basis.witness (m : Basis H t S) {a : Point q} (u : S a) :
    ∃ z b,required H t z∧z.first≤a.2∧a.2<z.first+z.depth ∧
      serves (occupied H S) z b ∧ ¬serves (occupied H (remove S a)) z b ∧
      ¬occupied H (remove S a) a.2 ((H a.1).site a.2):=by
  obtain ⟨z,b,r,yes,no⟩:=m.essential a u
  obtain ⟨e,y,l,p,⟨j,s,w⟩,bad⟩:=service_change yes no (limits H t r).2
  have ea : (j,e)=a:=Classical.byContradiction (fun ne ↦ bad ⟨j,⟨s,ne⟩,w⟩)
  subst a
  exact ⟨z,b,r,l,p,yes,no,by change ¬occupied H _ e ((H j).site e);rwa [w]⟩
theorem Basis.no_double (m : Basis H t S) {i j e} (p : S (i,e)) (r : S (j,e))
    (site : (H i).site e=(H j).site e) : i=j:=by
  obtain ⟨_,_,_,_,_,_,_,one⟩:=m.witness p
  exact Classical.byContradiction fun ne ↦ one
    ⟨j,⟨r,fun h ↦ ne (congrArg Prod.fst h.symm)⟩,site.symm⟩
theorem Basis.preserves (m : Basis H t S) {e n} (a : Hole H t e) (h : n≤37-e) :
    Repair H t e n ↔ tree (occupied H S) n (e+1) (sib t e):=by
  constructor
  · intro r
    have p:=m.valid (ring t e n) (.inl ⟨e,n,a,h,.inr r,rfl⟩)
    exact ((service _ _).mp p).resolve_left (fun z ↦ Bool.false_ne_true z.1)
  · intro r
    apply (hole_tree a).mpr
    exact monotone (fun _ _ ⟨i,_,w⟩ ↦ ⟨i,w⟩) r
end A156.Cone
end
section
namespace A156.Episodes
open A156.Partition A156.Prices A156.Three
open scoped Classical
inductive Act where
 | idle | hold | leave | enter | raw | sign
 deriving DecidableEq,Repr,Inhabited
def Act.live : Act→ Bool
 | .hold | .leave=>true
 | _=>false
def Act.start : Act→ Bool
 | .enter | .raw | .sign=>true
 | _=>false
def Act.forward : Act→ Bool
 | .hold | .enter=>true
 | _=>false
def Act.plain : Act→ Bool
 | .leave | .raw=>true
 | _=>false
def Act.signed : Act→ Bool
 | .hold | .sign=>true
 | _=>false
def Act.same : Act→ Bool
 | .hold | .raw=>true
 | _=>false
def At (h t : Mark) (e : Nat) : Act→ Prop
 | .idle => ¬live h t e ∧ ¬Start t h e
 | .hold=>live h t e∧keep h t e
 | .leave=>live h t e ∧ ¬keep h t e
 | .enter=>joiner h t e ∧ ¬keep h t e
 | .raw=>Prices.side h t e∧keep h t e
 | .sign=>Prices.side h t e ∧ ¬keep h t e∧Prices.signs h t e
variable {h t : Mark} {e : Nat} {a : Act}
theorem isolated (h t : Mark) (e : Nat) :
  Start t h e ↔ joiner h t e ∧ ¬keep h t e∨Prices.side h t e∧keep h t e ∨
   Prices.side h t e ∧ ¬keep h t e∧Prices.signs h t e:=by
 obtain ⟨x,y,z⟩:=outlets h t e
 obtain ⟨d,_⟩:=exclusive h t e
 unfold Start
 rw [x,y,z]
 change (¬live h t e∧_) ↔ _
 unfold Prices.signs
 grind
theorem roles_complete (h t : Mark) (e : Nat) : ∃ a,At h t e a:=by
 by_cases l : live h t e
 · by_cases k : keep h t e
   · exact ⟨.hold,l,k⟩
   · exact ⟨.leave,l,k⟩
 · by_cases s : Start t h e
   · rcases (isolated h t e).mp s with j|r|b
     · exact ⟨.enter,j⟩
     · exact ⟨.raw,r⟩
     · exact ⟨.sign,b⟩
   · exact ⟨.idle,l,s⟩
theorem At.facts (z : At h t e a) :
  (a.live=true ↔ live h t e) ∧
  (a.start=true ↔ Start t h e) ∧
  (a.forward=true ↔ live h t (e+1)) ∧
  (a.plain=true ↔ h.site (e+1)=sib t e) ∧
  (a.signed=true∧Prices.signs h t e ↔ sib h e=sib t e∧Prices.signs h t e) ∧
  (a=.sign→ Prices.signs h t e) ∧
  (a≠.idle→ (a.same=true ↔ keep h t e)):=by
 have sep:=exclusive h t e
 have f:=outlets h t e
 have s:=isolated h t e
 have next : live h t (e+1) ↔ live h t e∧keep h t e∨joiner h t e ∧ ¬keep h t e:=f.1
 cases a <;> simp [At,Act.live,Act.start,Act.forward,Act.plain,Act.signed,Act.same] at z ⊢ <;> grind
theorem roles_unique (x : At h t e a) {b} (y : At h t e b) : a=b:=by
  have s:=isolated h t e
  have z:=exclusive h t e
  cases a <;> cases b <;> simp only [At] at x y <;> grind
noncomputable def observe (h t : Mark) (e : Nat):=Classical.choose (roles_complete h t e)
theorem at_observe (h t : Mark) (e : Nat) : At h t e (observe h t e) :=
 Classical.choose_spec (roles_complete h t e)
end A156.Episodes
end
section
namespace A156.Calendar
open A156.Partition A156.Prices A156.Three A156.Two A156.Chronology A156.Geometry
open A156.Accepted A156.Sampling
def Guide.actual (t : Mark) (e : Nat) : Guide→ Prop
 | .any=>True
 | .fixed b=>(t.path e).val=b.toNat
 | .change d=>(d=true ↔ (t.path e).val≠previous t e)
def tracks (a t : Mark) (e : Nat) (b : Bool):=b=true ↔ keep a t e
def Ticket.actual (a t : Mark) (e : Nat) : Ticket→ Prop
 | .pass=>True
 | .bit b=>tracks a t e b
 | .gate j b=>(if j then joiner a t e else side a t e)∧tracks a t e b
 | .pin h f =>
  (a.site (e+1))=(if h then
   (if ((t.path e).val==0)==f then left (sib t e) else right (sib t e))
   else if f then left (t.site (e+1)) else right (t.site (e+1)))
def Actions (H : Trace) (t : Mark) (e : Nat) (v : Stage) (m : Move) :=
 (guide v m).actual t e ∧ ∀ i,(ticket v m i).actual (H i) t e
def Suffices (H : Trace) (t : Mark) (e : Nat) (mask : Flags) :=
 nonempty mask=false ∨ ∃ i,read mask i=true∧signs (H i) t e
structure Takes (H : Trace) (t : Mark) (e : Nat) (v : Stage) (m : Move) : Prop where
 ok : legal e v m=true
 acts : Actions H t e v m
 pays : Suffices H t e (signedMask v m)
 gap : newHole m=true ↔ ¬RingD H t e
 ready : ValidAt H t (e+1) (destination v m)
theorem tracks.bit {a t e b} (h : tracks a t e b) :
    (a.path e).val=if b then (t.path e).val else 1-(t.path e).val:=by
  unfold tracks keep at h
  cases b <;> simp at h ⊢ <;> omega
variable {p : Position} (β : Books) (x : Layout p 4) (k e : Nat)
theorem here_read (i : Fin 4) :
  here k (route (x.1 i)) e=(mark β (readAt x i)).site e :=
 (site_serial k _ β (x.2.1 i) (rank 12 (fun w ↦ x.2.2.1 w i)) (x.2.2.2 i) e).symm
theorem current_read (i : Fin 4) :
  current k (route (x.1 i)) e=(mark β (readAt x i) |>.path e).val:=by
 unfold current wire
 rw [serial_step k _ (k+6+e)]
 have h:=serial_step k (route (x.1 i)) (k+6+e)
 rw [Nat.add_assoc k 6 e,Nat.add_assoc k (6+e) 1,route_serial,route_serial,walk] at h
 rw [show wire k (route (x.1 i)) (k+6+e)=(routeBit (tape (route (x.1 i))) (6+e)).val by
   rw [Nat.add_assoc];omega]
 change _=(routeBit (tape (route (x.1 i))) (6+e)).val
 omega
theorem prior_read (i : Fin 4) :
  prior k (route (x.1 i)) e=previous (mark β (readAt x i)) e:=by
 cases e with
 | zero =>
  simp only [prior,previous,Nat.add_zero,route_serial,at_root]
  change (64*_ + leaf (tape (route (x.1 i))))%2=leaf (tape (route (x.1 i)))%2
  omega
 | succ j =>
  simp only [prior,previous,←Nat.add_assoc]
  exact current_read β x k j i
theorem guide_fits {g : Guide} (h : g.actual (mark β (target x)) e) :
    g.fits k e (route (x.1 0)):=by
  cases g with
  | any=>trivial
  | fixed b=>rw [Guide.fits,current_read β]; exact h
  | change d =>
    rw [Guide.fits,current_read β,prior_read β]
    have b:=previous_lt (mark β (readAt x 0)) e
    unfold Guide.actual target at h
    cases d <;> simp at h ⊢ <;> omega
theorem ticket_fits (i : Fin 3) {q : Ticket}
    (h : q.actual (mark β (readAt x i.succ)) (mark β (readAt x 0)) e) :
    q.fits k e (route (x.1 0)) (route (x.1 i.succ)):=by
  cases q with
  | pass=>trivial
  | bit b =>
    rw [Ticket.fits,bitAt,current_read β,current_read β]
    exact tracks.bit h
  | gate j b =>
    rw [Ticket.fits,bitAt,gateSite,here_read β,here_read β,current_read β,current_read β]
    refine ⟨?_,tracks.bit h.2⟩
    have a:=h.1
    have bit : ∀ a : Fin 2,a=0∨a=1:=by decide
    rcases bit ((mark β (readAt x 0)).path e) with z|z <;> cases j <;>
      simp [Prices.joiner,Prices.side,z] at a ⊢ <;> exact a
  | pin j b =>
    simp only [Ticket.fits,pinSite,other,here_read β,current_read β]
    exact h
theorem realize {v m} (h : Actions (marks β (rest x)) (mark β (target x)) e v m) :
    Ledger.fits k e v m x.1 :=
  ⟨guide_fits β x k e h.1,fun i ↦ ticket_fits β x k e i (h.2 i)⟩
end A156.Calendar
end
section
namespace A156.Calendar
open A156.Partition A156.Prices A156.Three A156.Two A156.Chronology A156.Geometry
theorem nonempty_iff (s : Flags) : nonempty s=true ↔ ∃ i,read s i=true:=by
 obtain ⟨a,b,c⟩:=s
 exact (by decide +kernel : ∀ a b c,nonempty (a,b,c)=true ↔ ∃ i,read (a,b,c) i=true) a b c
theorem free_of (s : Flags) (h : ∀ i,read s i=false) : nonempty s=false:=by
 simp only [Bool.eq_false_iff,ne_eq,nonempty_iff]
 rintro ⟨i,p⟩
 rw [h] at p
 contradiction
variable {H : Trace} {t a : Mark} {e : Nat} {v : Stage}
theorem far_at_gate (h : joiner a t e∨Prices.side a t e) :
   farPin (t.site e) (a.site e):=by
 obtain ⟨u,w⟩:=at_target (t.bounded e)
 unfold joiner Prices.side at h
 rcases h with b|b <;> rw [b] <;> split
 · exact u
 · exact w
 · exact w
 · exact u
theorem far_at_pin {h f} (r : (Ticket.pin h f).actual a t e) :
    farPin (t.site (e+1)) (a.site (e+1)):=by
  have target:=at_target (t.bounded (e+1))
  have alt:=at_sibling (t.bounded (e+1)) (Nat.mod_lt _ (by decide)) (edge_pair t e)
  unfold Ticket.actual at r
  rw [r]
  split <;> split
  · exact alt.1
  · exact alt.2
  · exact target.1
  · exact target.2
theorem read_live (v : Stage) (i) :
  read v.live i=true ↔ read v.mem i=.live:=by
 simp [Stage.live,read_make]
theorem Plain.matched (r : Plain H t e v) (i) : read v.live i=true ↔ live (H i) t e :=
 (read_live _ _).trans (r.2 i).1
theorem Plain.present (r : Plain H t e v) : nonempty v.live=true:=by
 obtain ⟨i,y⟩:=r.1
 exact (nonempty_iff _).mpr ⟨i,(r.matched i).mpr y⟩
theorem Plain.permit (r : Plain H t e v) {m : Move} (a : Actions H t e v m)
    (s : structural e v m=true) : legal e v m=true:=by
  rw [legal,s,Bool.true_and,all3_iff]
  intro i
  have b:=a.2 i
  by_cases l : read v.live i=true
  · cases m <;> simp [ticket,l,Ticket.accept]
    cases v.phase <;> rfl
  · have quiet:=(r.2 i).2 (fun bad ↦ l ((read_live _ _).mpr bad))
    cases c : ticket v m i <;> rw [c] at b
    · rfl
    · rfl
    · rename_i j _
      apply quiet 0
      apply far_at_gate
      cases j
      · exact .inr b.1
      · exact .inl b.1
    · exact quiet 1 (far_at_pin b)
theorem pinPattern {i j : Fin 3} (v : Stage)
    (h : ∀ x,read v.live x=true ↔ x=i)
    (m : Move) (z : m=.launchB j∨m=.launchH j) :
    Pattern (destination v m) i:=by
  intro x
  have h' := Bool.eq_iff_iff.mpr ((h x).trans (beq_iff_eq (a:=x) (b:=i)).symm)
  rcases z with rfl|rfl <;> simp [destination,updated,read_make,h']
theorem sole {i} (r : Plain H t e v) (o : only t e H i) :
    (∀ j,read v.live j=true ↔ j=i)∧pop v.live=1:=by
  have eq (j) : read v.live j=true ↔ j=i:=by
    rw [r.matched]
    exact ⟨fun a ↦ o.2 j (.inl a),fun x ↦ x.symm ▸ o.1⟩
  refine ⟨eq,?_⟩
  have m : v.live=make (fun j ↦ j==i):=by
    apply names_ext
    intro j
    rw [read_make,Bool.eq_iff_iff,eq,beq_iff_eq]
  rw [m]
  exact (by decide +kernel : ∀ i : Fin 3,pop (make (fun j ↦ j==i))=1) i
theorem no_shock_gate (h : Full H t) (he : e<38) {i}
    (eq : (H i).site e=left (t.site e)∨(H i).site e=right (t.site e)) :
    P H (e+1) (t.site (e+1))∧RingD H t e:=by
  have good : ¬shock H t e:=by
    intro d
    obtain ⟨a,b⟩:=no_alts H t h he d
    exact eq.elim (fun x ↦ a ⟨i,x⟩) (fun x ↦ b ⟨i,x⟩)
  exact ⟨Classical.byContradiction (fun w ↦ good (.inl w)),
    Classical.byContradiction (fun w ↦ good (.inr w))⟩
end A156.Calendar
end
section
namespace A156.Calendar
open A156.Partition A156.Prices A156.Three A156.Two A156.Chronology A156.Geometry
def aim (t : Mark) (e : Nat) (h first : Bool) :=
 if h then
  if ((t.path e).val==0)==first then left (sib t e) else right (sib t e)
 else if first then left (t.site (e+1)) else right (t.site (e+1))
theorem aim_pair {H t e h} (l : P H (e+1) (left (if h=true then sib t e else t.site (e+1))))
    (r : P H (e+1) (right (if h=true then sib t e else t.site (e+1))))
    {i} (x : live (H i) t e) :
    ∃ j k,ThreeNames i j k∧(H j).site (e+1)=aim t e h true ∧
      (H k).site (e+1)=aim t e h false:=by
  obtain ⟨j,jl⟩:=l
  obtain ⟨k,kr⟩:=r
  have far : farPin (t.site (e+1)) (left (if h then sib t e else t.site (e+1))) ∧
      farPin (t.site (e+1)) (right (if h then sib t e else t.site (e+1))):=by
    split
    · exact at_sibling (t.bounded _) (Nat.mod_lt _ (by decide)) (edge_pair t e)
    · exact at_target (t.bounded _)
  have off:=contact_next (H i) t e (.inl x)
  have a : i≠j:=by intro y; subst j; rw [jl] at off; exact off far.1
  have b : i≠k:=by intro y; subst k; rw [kr] at off; exact off far.2
  have ne : j≠k:=by intro y; subst k; exact distinct _ (jl.symm.trans kr)
  cases h with
  | false=>exact ⟨j,k,⟨a,b,ne⟩,jl,kr⟩
  | true =>
    cases c : (t.path e).val==0 with
    | false=>exact ⟨k,j,⟨b,a,Ne.symm ne⟩,by simp [aim,c]; exact kr,by simp [aim,c]; exact jl⟩
    | true=>exact ⟨j,k,⟨a,b,ne⟩,by simp [aim,c]; exact jl,by simp [aim,c]; exact kr⟩
theorem aim_position (t : Mark) (e : Nat) :
  aim t e true true=(if previous t (e+1)=0 then right (t.site (e+1)) else left (t.site (e+1))) ∧
  (shift (t.site (e+1)) (aim t e true false)=1025 ∨
   shift (t.site (e+1)) (aim t e true false)=1028):=by
 rw [t.follow]
 unfold aim previous sib normalized left right shift rot
 have values : ∀ b : Fin 2,b=0∨b=1:=by decide
 rcases values (t.path e) with z|z <;> simp [z] <;> omega
def fire (h : Bool) (j : Fin 3):=if h then Move.launchH j else Move.launchB j
variable {H : Trace} {t : Mark} {e : Nat} {v : Stage}
theorem fire_command {i j k} {h : Bool} (ids : ThreeNames i j k)
    (u : ∀ b,read v.live b=true ↔ b=i) (d : tracks (H i) t e h)
    (l : (H j).site (e+1)=aim t e h true) (r : (H k).site (e+1)=aim t e h false) :
    Actions H t e v (fire h j):=by
  constructor
  · cases h <;> cases eq : v.phase <;> simp [fire,guide,eq,Guide.actual]
  intro b
  have ml:=(u i).mpr rfl
  have mj:=Bool.eq_false_iff.mpr ((not_congr (u j)).mpr (Ne.symm ids.1))
  have mk:=Bool.eq_false_iff.mpr ((not_congr (u k)).mpr (Ne.symm ids.2.1))
  rcases ids.all b with rfl|rfl|rfl
  · cases h <;> simp only [fire,if_true,Bool.false_eq_true,if_false,ticket,ml] <;> exact d
  · cases h <;> simp only [fire,if_true,Bool.false_eq_true,if_false,ticket,mj,beq_self_eq_true] <;> exact l
  · have no : (b==j)=false:=beq_eq_false_iff_ne.mpr (Ne.symm ids.2.2)
    cases h <;> simp only [fire,if_true,Bool.false_eq_true,if_false,ticket,mk,no] <;> exact r
theorem fire_takes (phase : v.phase=.plain) (ready : Plain H t e v) (early : e<37)
   {i} (o : only t e H i) {h : Bool} (d : tracks (H i) t e h)
   (gap : h=true ↔ ¬RingD H t e)
   (l : P H (e+1) (left (if h then sib t e else t.site (e+1))))
   (r : P H (e+1) (right (if h then sib t e else t.site (e+1)))) :
   ∃ m,Takes H t e v m:=by
 obtain ⟨j,k,n,a,b⟩:=aim_pair (h:=h) l r o.1
 obtain ⟨u,p⟩:=sole ready o
 have f:=fire_command n u d a b
 have off:=Bool.eq_false_iff.mpr ((not_congr (u j)).mpr (Ne.symm n.1))
 refine ⟨fire h j,ready.permit f ?_,f,?_,?_,?_⟩
 · cases h <;> simp [fire,structural,phase,early,p,off]
 · cases h <;> exact .inl rfl
 · cases h <;> exact gap
 · cases h with
   | false =>
     have gone:=(launch _ _ _).1 o.1 (fun follow ↦ Bool.false_ne_true (d.mpr follow))
     exact ⟨i,k,n,pinPattern (j:=j) v u _ (.inl rfl),gone,a,b⟩
   | true =>
     have follows:=(outlets _ _ _).1.mpr (.inl ⟨o.1,d.mp rfl⟩)
     obtain ⟨p1,p2⟩:=aim_position t e
     refine ⟨i,k,n,pinPattern (j:=j) v u _ (.inr rfl),follows,a.trans p1,?_⟩
     change shift (t.site (e+1)) ((H k).site (e+1))=1025∨shift (t.site (e+1)) ((H k).site (e+1))=1028
     rwa [b]
theorem shock_step (phase : v.phase=.plain) (ready : Plain H t e v) (h : Full H t)
   (he : e<38) (s : shock H t e) : ∃ m,Takes H t e v m:=by
 obtain ⟨early,i,o,disj⟩:=modes t e H h he s
 rcases disj with ⟨d,a,_,l,r⟩|⟨d,a,_,l,r⟩
 · exact fire_takes phase ready early o (h:=false) (iff_of_false (by decide) d)
     (iff_of_false (by decide) (fun n ↦ n a)) l r
 · exact fire_takes phase ready early o (h:=true) (iff_of_true rfl d) (iff_of_true rfl a) l r
end A156.Calendar
end
section
namespace A156.Calendar
open A156.Partition A156.Prices A156.Three A156.Two A156.Chronology A156.Geometry
variable {H : Trace} {a t : Mark} {e : Nat} {v : Stage} {i j k : Fin 3}
theorem left_out (a : Mark) (z : joiner a t e∨Prices.side a t e) : ¬live a t e:=by
 intro x
 obtain ⟨j,r⟩:=(exclusive a t e).1 x
 exact z.elim j r
theorem out_gate (a : Mark) (x : Prices.side a t e) : ¬joiner a t e :=
 fun y ↦ (exclusive a t e).2 y x
theorem gate_in (h : joiner a t e) (b : ¬keep a t e) : live a t (e+1) :=
 (outlets a t e).1.mpr (.inr ⟨h,b⟩)
theorem OpenName.released_side {raw : Bool} (h : Prices.side a t e) (z : tracks a t e raw) :
    OpenName a t (e+1) (release raw):=by
  cases raw
  · exact released_zero ((launch a t e).2.2.2.1 h
      (fun b ↦ Bool.false_ne_true (z.mpr b))) (.inr (.inl rfl))
  · exact released_zero ((launch a t e).2.2.1 h (z.mp rfl)) (.inl rfl)
theorem recoverB_facts (names : ThreeNames i j k)
   (old : released (H i) t e 1) (join : joiner (H j) t e) (side : Prices.side (H k) t e)
   (present : P H (e+1) (t.site (e+1))) (direct : RingD H t e) :
   ¬keep (H j) t e∧(keep (H k) t e∨signs (H k) t e) ∧ ¬live (H i) t (e+1):=by
 obtain ⟨noJ,noS⟩:=quiet (H i) t e (g:=0) old.2 (by decide)
 have noL:=old.1
 have nj:=left_out _ (.inl join)
 have ns:=left_out _ (.inr side)
 have no : ∀ x,¬live (H x) t e:=by
   intro x
   rcases names.all x with rfl|rfl|rfl <;> assumption
 have oneJ : ∀ x,joiner (H x) t e→ x=j:=by
   intro x l
   rcases names.all x with h|h|h
   · exact False.elim (noJ (h ▸ l))
   · exact h
   · exact False.elim (out_gate _ side (h ▸ l))
 have oneS : ∀ x,Prices.side (H x) t e→ x=k:=by
   intro x l
   rcases names.all x with h|h|h
   · exact False.elim (noS (h ▸ l))
   · exact False.elim ((exclusive _ _ _).2 join (h ▸ l))
   · exact h
 refine ⟨?_,?_,?_⟩
 · obtain ⟨x,z⟩:=(next_main t e H).mp present
   obtain ⟨a,b⟩:=z.resolve_left (fun r ↦ no x r.1)
   exact oneJ x a ▸ b
 · rcases (next_side t e H).mp direct with ⟨x,r⟩|⟨x,r⟩|⟨x,a,b⟩|⟨x,a,_,b⟩
   · exact False.elim (no x r.1)
   · exact False.elim (no x r.1)
   · exact .inl (oneS x a ▸ b)
   · exact .inr (oneS x a ▸ b)
 · intro x
   exact ((outlets (H i) t e).1.mp x).elim (fun y ↦ noL y.1) (fun y ↦ noJ y.1)
theorem recoverB {leftName : Fin 3} (phase : v.phase=.brk leftName) (names : ThreeNames i j k)
    (pat : Pattern v i) (old : released (H i) t e 1) (join : joiner (H j) t e)
    (side : Prices.side (H k) t e) (bit : (t.path e).val=(j != leftName).toNat)
    (present : P H (e+1) (t.site (e+1))) (direct : RingD H t e) :
    ∃ m,Takes H t e v m:=by
  obtain ⟨gate,b,off⟩:=recoverB_facts names old join side present direct
  open Classical in
  let raw:=decide (keep (H k) t e)
  have tRaw : tracks (H k) t e raw:=by simp [raw,tracks]
  have ij:=beq_eq_false_iff_ne.mpr (Ne.symm names.1)
  have ki:=beq_eq_false_iff_ne.mpr (Ne.symm names.2.1)
  have kj:=bne_iff_ne.mpr (Ne.symm names.2.2)
  refine ⟨.afterB j raw,?_,⟨?_,?_⟩,?_,iff_of_false (by simp [newHole]) (fun y ↦ y direct),?_⟩
  · simp [legal,structural,phase,pat.live_eq,ij,all3_iff]
    intro x
    simp only [ticket]
    split <;> rfl
  · simp only [guide,phase]; exact bit
  · intro x
    rcases names.all x with rfl|rfl|rfl
    · simp [ticket,pat.live_eq,Ticket.actual]
    · simp [ticket,pat.live_eq,ij,Ticket.actual,tracks,gate]
    · simp only [ticket,pat.live_eq,ki,Bool.false_eq_true,if_false,kj,Bool.true_and]
      exact tRaw
  · by_cases r : raw=true
    · left
      exact free_of _ (fun x ↦ by simp [signedMask,read_make,r])
    · refine .inr ⟨k,?_,b.resolve_left (fun z ↦ r (tRaw.mpr z))⟩
      simp [signedMask,read_make,pat.live_eq,ki,kj,r]
  · change Plain H t (e+1) _
    refine ⟨present,?_⟩
    intro x
    rw [show (destination v (.afterB j raw)).mem=make (updated v (.afterB j raw)) from rfl,
      read_make]
    rcases names.all x with rfl|rfl|rfl
    · simp only [updated,pat.live_eq,beq_self_eq_true,if_true]
      exact (OpenName.released_zero old (.inl rfl)).advance (by simp) off
    · simp only [updated,pat.live_eq,ij,Bool.false_eq_true,if_false,beq_self_eq_true,if_true]
      exact OpenName.actual (gate_in join gate)
    · have kj' := beq_eq_false_iff_ne.mpr (Ne.symm names.2.2)
      simp only [updated,pat.live_eq,ki,kj',Bool.false_eq_true,if_false]
      exact OpenName.released_side side tRaw
theorem brk_step (f : Full H t) (he : e<38) (phase : v.phase=.brk j)
   (s : BreakAt H t e v j) : ∃ m,Takes H t e v m:=by
 obtain ⟨i,k,n,p,o,a,b⟩:=s
 obtain ⟨pr,d⟩:=no_shock_gate f he (i:=j) (.inl a)
 by_cases z : t.path e=0
 · exact recoverB phase n p o (by simp [joiner,z,a]) (by simp [Prices.side,z,b])
     (by simp [z]) pr d
 · have n' : ThreeNames i k j := ⟨n.2.1,n.1,Ne.symm n.2.2⟩
   exact recoverB phase n' p o (by simp [joiner,z,b]) (by simp [Prices.side,z,a])
     (by rw [bne_iff_ne.mpr (Ne.symm n.2.2)];change _=1;omega) pr d
end A156.Calendar
end

