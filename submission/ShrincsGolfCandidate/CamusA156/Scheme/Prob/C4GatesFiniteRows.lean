-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4GatesBridge
import Std
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SheetReserve
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4Tiers
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RepricingCoverage
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.TailFiniteSieve
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningBernstein
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.G2Adaptive
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningB1
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FtsFrozen
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
section
namespace A156.Three
open A156.Partition A156.Sampling A156.Accepted A156.Tail
def blank : Books:=⟨fun _ _ _ ↦ 0,fun _ _ ↦ 0,fun _ _ ↦ 0⟩
def shadow (d : Draw):=mark blank d
def indexOf (d : Draw) (w : Fin 12) : Fin 52:=digit (by decide) d.ordinary w
theorem shape_fixed (d : Draw) (a : Fin 9306) (b : Fin (52^12)) (c : Fin 78) :
   shadow {d with root:=a,ordinary:=b,terminal:=c}=shadow d:=by
 let v : Draw:={d with root:=a,ordinary:=b,terminal:=c}
 have path : ∀ i,walk v i=walk d i:=by
   intro i
   induction i with
   | zero=>rfl
   | succ i ih=>simp only [walk,ih]; rfl
 have ext (m n : Mark) (e₁ : m.owner=n.owner) (e₂ : m.leaf=n.leaf)
     (e₃ : m.site=n.site) (e₄ : m.path=n.path) (e₅ : m.rootRank=n.rootRank)
     (e₆ : m.rank=n.rank) (e₇ : m.bottom=n.bottom) : m=n:=by
   cases m
   cases n
   simp_all only
 refine ext _ _ rfl rfl (funext (fun i ↦ congrArg (· % 2053) (path (6+i)))) rfl rfl ?_ rfl
 funext i
 change digits blank v i=digits blank d i
 simp only [digits,blank]
theorem actual_triple (β : Books) (d : Draw) (w : Fin 12) (r : Fin 3) :
  (mark β d).rank (3*w.val+r.val) = β.triples (indexOf d w) r:=by
 change digits β d (3*w.val+r.val)=_
 rw [digits,dif_pos (show 3*w.val+r.val<36 by omega)]
 unfold indexOf
 congr 2 <;> first | omega | (apply Fin.ext; dsimp only; omega)
theorem actual_last (β : Books) (d : Draw) :
  readLast (mark β d) = β.terminal d.terminal:=by
 funext r
 have cases : ∀ i : Fin 4,i=0∨i=1∨i=2∨i=3:=by decide
 rcases cases r with e|e|e|e <;> rw [e] <;> rfl
variable {q : Nat} (β : Books) (H : Fin q→ Draw) (t : Draw) (f : Bool)
def marks : Tape q:=fun j ↦ mark β (H j)
def routes : Tape q:=fun j ↦ shadow (H j)
def wordTests :=
 meets (guardMask (routes H) (shadow t) f)
   (fun d ↦ β.roots (color t) t.root d.val)
   (fun j d ↦ β.roots (color (H j)) (H j).root d.val) ∧
 (∀ w,accepts (tripleMask (routes H) (shadow t) f w) β.triples
    (indexOf t w) (fun j ↦ indexOf (H j) w)) ∧
 accepts (lastMask (routes H) (shadow t) f) β.terminal t.terminal (fun j ↦ (H j).terminal)
theorem to_words : quick (marks β H) (mark β t) f ↔ wordTests β H t f:=by
 rw [masks]
 refine and_congr Iff.rfl (and_congr ?_ ?_)
 · unfold atTriples marks
   simp only [actual_triple]
   rfl
 · unfold atLast marks
   simp only [actual_last]
   rfl
def wordCase (c : Nat) :=
 wordTests β H t true ∧ ¬wordTests β H t false∧label (marks β H) (mark β t) c
theorem case_words (hq : q≤3) (c : Nat) :
  Extra (marks β H) (mark β t)∧Assigned (marks β H) (mark β t) c ↔ wordCase β H t c:=by
 rw [quick_column _ _ hq,to_words,to_words,wordCase]
end A156.Three
end
section
noncomputable section
namespace A156.Three
open A156.Tail A156.C4
variable {A B : Type}
def flat (a : Mean A) := ∃ r : Rat,0<r ∧ ∀ x,a.prob (· = x)=r
def exchanges (a : Mean A) := ∀ (B : Type) (b : Mean B) (f : A→ B→ Rat),
 a.run (fun x ↦ b.run (f x))=b.run (fun y ↦ a.run (fun x ↦ f x y))
theorem fin_flat {n} (h : 0<n) : flat (uniform n h) :=
  ⟨_,Rat.inv_pos.mpr (Rat.natCast_pos.mpr h),atom h⟩
theorem flat_joint {a : Mean A} {b : Mean B} (fa : flat a) (fb : flat b) :
    flat (A156.Tail.joint a b):=by
  obtain ⟨r,l,h⟩:=fa
  obtain ⟨s,k,g⟩:=fb
  refine ⟨r*s,Rat.mul_pos l k,?_⟩
  rintro ⟨x,y⟩
  rw [joint_atom,h,g]
theorem atom_power {A : Type} {a : Mean A} {r : Rat}
    (eq : ∀ x,a.prob (· = x)=r) (q : Nat) (x : Fin q→ A) :
    (a.iid q).prob (· = x)=r^q:=by
  induction q with
  | zero =>
    have h : (fun i : Fin 0 ↦ (Fin.elim0 i : A))=x:=by funext i; exact Fin.elim0 i
    simp only [Mean.iid,Mean.point,Mean.prob,ind,h,if_true,Rat.pow_zero]
  | succ n ih =>
    have h (u : A) (v : Fin n→ A) : Fin.cases u v=x ↔ u=x 0∧v=(fun i ↦ x i.succ):=by
      constructor
      · intro e
        subst x
        simp only [Fin.cases_zero,Fin.cases_succ,true_and]
      · rintro ⟨rfl,rfl⟩
        funext i
        cases i using Fin.cases <;> rfl
    simp only [Mean.iid,Mean.bind,Mean.point,Mean.prob,h,ind_and,Mean.scale,Mean.right]
    rw [Rat.pow_succ,Rat.mul_comm (r^n) r]
    exact congrArg (fun s ↦ s * (a.iid n).prob (· = fun i ↦ x i.succ)) (eq (x 0)) |>.trans
      (congrArg (r * ·) (ih (fun i ↦ x i.succ)))
theorem flat_iid {a : Mean A} (fa : flat a) (n) : flat (a.iid n):=by
  obtain ⟨r,p,e⟩:=fa
  refine ⟨r^n,?_,atom_power e n⟩
  induction n with
  | zero=>rw [Rat.pow_zero]; decide
  | succ n ih=>rw [Rat.pow_succ]; exact Rat.mul_pos ih p
theorem fin_exchange {n} (h : 0<n) : exchanges (uniform n h):=by
  intro B b f
  simp only [uniform,b.scale]
  rw [commute_sum b (List.finRange n) (fun y i ↦ f i y)]
theorem iid_exchange {a : Mean A} (ex : exchanges a) (n) : exchanges (a.iid n):=by
  induction n with
  | zero=>intro B b f; rfl
  | succ n ih =>
    intro B b f
    simp only [Mean.iid,Mean.bind,Mean.point]
    have s (x : A):=ih B b (fun xs y ↦ f (Fin.cases x xs) y)
    simp only [s]
    exact ex B b (fun x y ↦ (a.iid n).run fun xs ↦ f (Fin.cases x xs) y)
theorem flat_reindex {a : Mean A} {b : Mean B} (fa : flat a) (fb : flat b)
    (ex : exchanges b) (code : A→ B)
    (inj : ∀ x y,code x=code y→ x=y) (onto : ∀ y,∃ x,code x=y) (f : B→ Rat) :
    a.run (fun x ↦ f (code x))=b.run f:=by
  obtain ⟨r,_,h⟩:=fa
  obtain ⟨s,k,g⟩:=fb
  have key (y) : a.prob (fun x ↦ code x=y)=r:=by
    obtain ⟨z,rfl⟩:=onto y
    have e (x) : code x=code z ↔ x=z:=⟨inj x z,fun u ↦ u ▸ rfl⟩
    simp only [e]
    exact h _
  have same : r=s:=by
    have p:=ex A a (fun y x ↦ ind (code x=y))
    unfold Mean.prob at key g
    have e (x) : b.run (fun y ↦ ind (code x=y))=s:=by
      simpa only [eq_comm (a:=code x)] using g (code x)
    simpa only [key,e,Mean.const] using p
  have weighted:=ex A a (fun y x ↦ ind (code x=y)*f y)
  have left (y) : a.run (fun x ↦ ind (code x=y)*f y)=s*f y:=by
    rw [Mean.right]
    exact congrArg (·*f y) ((key y).trans same)
  have right (x) : b.run (fun y ↦ ind (code x=y)*f y)=s*f (code x):=by
    have e : (fun y ↦ ind (code x=y)*f y)=(fun y ↦ ind (y=code x)*f (code x)):=by
      funext y
      by_cases eq : code x=y
      · rw [eq]
      · simp [ind,eq,Ne.symm eq]
    rw [e,Mean.right]
    exact congrArg (·*f (code x)) (g _)
  simp only [left,right,Mean.scale] at weighted
  exact rat_mul_right_cancel (rat_ne_zero_of_pos k) (by rw [Rat.mul_comm,Rat.mul_comm _ s,weighted])
end A156.Three
end
end
section
noncomputable section
namespace A156.Three
open A156.Tail A156.Sampling A156.Accepted
abbrev Entry (p : Position):=Fin (owners p) × Fin (2^44) × Fin (count p)
abbrev Group (A : Type) (n : Nat):=Fin n→ A
abbrev GroupRoot (n : Nat):=Group (Fin 9306) n
abbrev GroupWord (n : Nat):=Group (Fin 52) n
abbrev GroupEnd (n : Nat):=Group (Fin 78) n
abbrev Layout (p : Position) (n : Nat) :=
 Group (Entry p) n × GroupRoot n × (Fin 12→ GroupWord n) × GroupEnd n
theorem owners_pos (p : Position) : 0 < owners p:=by
 have:=(A156.Tail.shape p).1
 omega
theorem count_pos (p : Position) : 0 < count p:=by
 have h:=positive p
 by_cases z : count p=0
 · simp only [total,z,Nat.mul_zero] at h
   omega
 omega
def entries (p : Position):=A156.Tail.joint (uniform _ (owners_pos p))
 (A156.Tail.joint (uniform (2^44) (by decide)) (uniform _ (count_pos p)))
def roots:=uniform 9306 (by decide)
def c52:=uniform 52 (by decide)
def layouts (p : Position) (n : Nat) : Mean (Layout p n) :=
 A156.Tail.joint ((entries p).iid n) (A156.Tail.joint (roots.iid n)
  (A156.Tail.joint ((c52.iid n).iid 12) (words.iid n)))
theorem flat_layouts (p n) : flat (layouts p n) :=
 flat_joint (flat_iid (flat_joint (fin_flat _) (flat_joint (fin_flat _) (fin_flat _))) n)
  (flat_joint (flat_iid (fin_flat _) n)
   (flat_joint (flat_iid (flat_iid (fin_flat _) n) 12) (flat_iid (fin_flat _) n)))
variable {p : Position} {n : Nat}
def sourceAt (x : Layout p n) (i : Fin n) : Local p × Fin (count p) :=
 (((x.1 i).1,(x.1 i).2.1,x.2.1 i,rank 12 (fun w ↦ x.2.2.1 w i),x.2.2.2 i),
  (x.1 i).2.2)
def assign (x : Layout p n):=fun i ↦ (allIndices p).write (sourceAt x i)
def transpose (s : Fin n→ Local p × Fin (count p)) : Layout p n :=
 (fun i ↦ ((s i).1.1,(s i).1.2.1,(s i).2),fun i ↦ (s i).1.2.2.1,
  fun w i ↦ digit (by decide) (s i).1.2.2.2.1 w,fun i ↦ (s i).1.2.2.2.2)
def unassign (p : Position) (y : Fin n→ Fin (total p)) :=
 transpose (p:=p) (fun i ↦ (allIndices p).read (y i))
theorem unassign_assign (x : Layout p n) : unassign p (assign x)=x:=by
 simp only [unassign,assign,Enumeration.read_write,transpose,sourceAt,digits_rank]
theorem assign_unassign (p : Position) (y : Fin n→ Fin (total p)) :
  assign (unassign p y)=y:=by
 funext i
 simp only [assign,unassign,sourceAt,transpose,rank_digits]
 exact (allIndices p).write_read (y i)
theorem layout_law (p : Position) (n : Nat) (f : (Fin n→ Fin (total p))→ Rat) :
   (layouts p n).run (fun x ↦ f (assign x)) =
     ((uniform (total p) (positive p)).iid n).run f:=by
 refine flat_reindex (flat_layouts p n) (flat_iid (fin_flat _) _)
   (iid_exchange (fin_exchange _) _) assign ?_ ?_ f
 · intro x y e
   rw [← unassign_assign x,← unassign_assign y,e]
 · exact fun y ↦ ⟨_,assign_unassign p y⟩
def readAt (x : Layout p n) (i : Fin n):=atPos p (sourceAt x i).1
theorem address_law (y : Target) (x : Layout p n) (i : Fin n) :
  readDraw (visit y p (assign x i))=readAt x i:=by
 rw [visit,assign,Enumeration.read_write,localAnswer]
 exact read_nth y (readAt x i) (sourceAt x i).2
end A156.Three
end
end
section
noncomputable section
namespace A156.Three
open A156.Tail A156.Sampling A156.Accepted A156.Partition
theorem iid_map {A B : Type} (a : Mean A) (g : A→ B) (n) (f : (Fin n→ B)→ Rat) :
    ((a.bind (fun x ↦ Mean.point (g x))).iid n).run f =
      (a.iid n).run (fun v ↦ f (fun i ↦ g (v i))):=by
  induction n with
  | zero =>
    apply congrArg f
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [Mean.iid,Mean.bind,Mean.point]
    apply Mean.cong
    intro x
    refine Eq.trans (ih (fun tail ↦ f (Fin.cases (motive:=fun _ ↦ B) (g x) tail))) ?_
    apply Mean.cong
    intro v
    apply congrArg f
    funext i
    cases i using Fin.cases <;> rfl
theorem route_layout (β : Books) (y : Target) (p : Position) (n : Nat) (f : Tape n→ Rat) :
  ((law β y p).iid n).run f =
   (layouts p n).run (fun x ↦ f (fun i ↦ mark (pinned β) (readAt x i))):=by
 rw [law,visits,iid_map,← layout_law]
 simp only [address_law]
variable {q : Nat} {p : Position}
def rest (x : Layout p (q+1)):=fun j : Fin q ↦ readAt x j.succ
def target (x : Layout p (q+1)):=readAt x 0
theorem event_layout (β : Books) (y : Target) (p : Position) (q : Nat)
   (event : Tape q→ Mark→ Prop) :
   (A156.Tail.sample (law β y p) q).prob (fun z ↦ event z.2 z.1) =
   (layouts p (q+1)).prob (fun x ↦ event (marks (pinned β) (rest x)) (mark (pinned β) (target x))):=by
 have e : (A156.Tail.sample (law β y p) q).prob (fun z ↦ event z.2 z.1) =
     ((law β y p).iid (q+1)).run (fun z ↦ ind (event (fun j : Fin q ↦ z j.succ) (z 0))) :=
   by simp only [A156.Tail.sample,A156.Tail.joint,Mean.iid,Mean.bind,Mean.point,Mean.prob,
     Fin.cases_zero,Fin.cases_succ]
 rw [e,route_layout]
 rfl
theorem column_layout (β : Books) (y : Target) (p : Position) (q c : Nat) (hq : q≤3) :
  column (law β y p) q c =
   (layouts p (q+1)).prob (fun x ↦ wordCase (pinned β) (rest x) (target x) c):=by
 unfold column
 rw [event_layout β y p q (fun H t ↦ Extra H t∧Assigned H t c)]
 apply Mean.cong
 intro x
 exact congrArg ind (propext (case_words (pinned β) (rest x) (target x) hq c))
end A156.Three
end
end
section
noncomputable section
namespace A156.C4Gates.FiniteRows
open A156.C4 A156.Partition A156.Sampling A156.Accepted A156.Three A156.Tail
open scoped Classical
def size (p : Position):=owners p * (2^44 * (9306 * (52^12 * 78)))
theorem size_pos (p : Position) : 0 < size p :=
 Nat.mul_pos (owners_pos p) (by decide)
def decode (p : Position) : Enumeration (Local p) (size p) :=
 together (Sampling.base _) (together (Sampling.base _) (together (Sampling.base _)
  (together (Sampling.base _) (Sampling.base _))))
def atom (β : Books) (p : Position) (i : Fin (size p)) :=
 mark (pinned β) (atPos p ((decode p).read i))
def indexLaw (β : Books) (p : Position) :=
 (uniform (size p) (size_pos p)).bind fun i=>Mean.point (atom β p i)
theorem split (p : Position) (f : Fin (total p)→ Rat) :
   (uniform (total p) (positive p)).run f =
     (uniform (size p) (size_pos p)).run fun i =>
       (uniform (count p) (count_pos p)).run fun j=>f (packPair (i,j)):=by
 let a:=uniform (size p) (size_pos p)
 let b:=uniform (count p) (count_pos p)
 let code : Fin (size p) × Fin (count p)→ Fin (total p):=packPair
 have inverse (x) : splitPair (code x)=x:=split_pack _
 refine (reindex (joint a b) (positive p) code ?_ ?_ ?_ f).symm
 · intro x y e
   rw [← inverse x,← inverse y,e]
 · exact fun i=>⟨splitPair i,pack_split i⟩
 · rintro ⟨i,j⟩
   dsimp only [a,b]
   rw [joint_atom,Tail.atom,Tail.atom]
   change _=(((size p * count p : Nat) : Rat))⁻¹
   rw [Rat.natCast_mul,Rat.inv_mul_rev,Rat.mul_comm]
theorem read_code (β : Books) (y : Target) (p : Position)
  (i : Fin (size p)) (j : Fin (count p)) :
  mark (pinned β) (readDraw (visit y p (packPair (i,j))))=atom β p i:=by
 have e : (allIndices p).read (packPair (i,j))=((decode p).read i,j):=by
  change ((decode p).read (splitPair (packPair (i,j))).1,(splitPair (packPair (i,j))).2)=_
  rw [split_pack]
 unfold visit
 rw [e]
 exact congrArg (mark (pinned β)) (read_nth y (atPos p ((decode p).read i)) j)
theorem law_run (β : Books) (y : Target) (p : Position) (f : Mark→ Rat) :
  (law β y p).run f=(indexLaw β p).run f:=by
 simp only [law,visits,Mean.bind,Mean.point,split p,read_code,Mean.const,indexLaw]
theorem law_eq (β : Books) (y : Target) (p : Position) :
  law β y p=indexLaw β p:=by
 have e:=funext (law_run β y p)
 generalize law β y p=a at e ⊢
 generalize indexLaw β p=b at e ⊢
 cases a
 cases b
 simp_all only
end A156.C4Gates.FiniteRows
end
end
section
noncomputable section
namespace A156.C4Gates.FiniteRows
open A156.C4 A156.Partition A156.Sampling A156.Accepted A156.Three A156.Tail
open scoped Classical
variable {p r : Position}
def move (h : owners p=owners r) (x : Local p) : Local r :=
 (Fin.cast h x.1,x.2)
def swapIndex (h : owners p=owners r) (i : Fin (size p)) :=
 (decode r).write (move h ((decode p).read i))
theorem back (h : owners p=owners r) (i : Fin (size p)) :
  swapIndex h.symm (swapIndex h i)=i:=by
 rw [swapIndex,swapIndex,Enumeration.read_write]
 have e (x : Local p) : move h.symm (move h x)=x:=by
  exact Prod.ext (Fin.ext rfl) rfl
 rw [e,Enumeration.write_read]
theorem same_reading (h : owners p=owners r) (β : Books) (x : Local p) :
   mark β (atPos r (move h x))=mark β (atPos p x):=by
 have paths (n : Nat) : walk (atPos r (move h x)) n=walk (atPos p x) n:=by
   induction n with
   | zero=>rfl
   | succ i ih=>rw [walk,walk,ih]; rfl
 have ext (a b : Mark) (e₀ : a.owner=b.owner) (e₁ : a.leaf=b.leaf)
     (e₂ : a.site=b.site) (e₃ : a.path=b.path) (e₄ : a.rootRank=b.rootRank)
     (e₅ : a.rank=b.rank) (e₆ : a.bottom=b.bottom) : a=b:=by
   cases a
   cases b
   simp_all only
 exact ext _ _ rfl rfl (funext fun i=>congrArg (· % 2053) (paths (6+i))) rfl rfl rfl rfl
theorem transported (h : owners p=owners r) (β : Books) (i : Fin (size p)) :
  atom β r (swapIndex h i)=atom β p i:=by
 rw [atom,swapIndex,Enumeration.read_write,same_reading]
 rfl
theorem invariant (h : owners p=owners r) (β : Books) :
  indexLaw β p=indexLaw β r:=by
 have e : (indexLaw β p).run=(indexLaw β r).run:=by
  funext f
  have inj (i j) (eq : swapIndex h i=swapIndex h j) : i=j:=by
   rw [← back h i,← back h j,eq]
  have surj (j) : ∃ i,swapIndex h i=j:=⟨swapIndex h.symm j,back h.symm j⟩
  have w:=flat_reindex (fin_flat (size_pos p)) (fin_flat (size_pos r))
   (fin_exchange _) (swapIndex h) inj surj (fun j=>f (atom β r j))
  simp only [transported] at w
  exact w
 generalize indexLaw β p=a at e ⊢
 generalize indexLaw β r=b at e ⊢
 cases a
 cases b
 simp_all only
def center : Owner→ Position
 | .u16=>⟨0,0,0,0⟩
 | .u32=>⟨0,960,0,0⟩
 | .u64=>⟨0,960,0,312⟩
theorem center_label (u : Owner) : stratum (center u)=u:=by
 cases u <;> rfl
theorem canonical (β : Books) (y : Target) (p : Position) :
  law β y p=indexLaw β (center (stratum p)):=by
 rw [law_eq]
 apply invariant
 rw [(shape_slot p).2,(shape_slot (center (stratum p))).2,center_label]
end A156.C4Gates.FiniteRows
end
end
section
noncomputable section
namespace A156.Three
open A156.Tail A156.Sampling A156.Accepted A156.Partition
variable {p : Position} {q n : Nat}
def seats (v : Group (Entry p) n) (a : GroupRoot n) : Layout p n :=
 (v,a,fun _ _ ↦ 0,fun _ ↦ 0)
def fixedRoutes (v : Group (Entry p) n):=seats v (fun _ ↦ 0)
theorem shadow_at (x : Layout p n) (i : Fin n) :
  shadow (readAt x i)=shadow (readAt (fixedRoutes x.1) i):=by
 exact shape_fixed (readAt (fixedRoutes x.1) i) (x.2.1 i)
  (rank 12 (fun w ↦ x.2.2.1 w i)) (x.2.2.2 i)
theorem shadow_rest (x : Layout p (q+1)) :
  routes (rest x)=routes (rest (fixedRoutes x.1)) :=
 funext fun j ↦ shadow_at x j.succ
theorem ordinary_at (x : Layout p n) (i : Fin n) (w : Fin 12) :
  indexOf (readAt x i) w=x.2.2.1 w i :=
 congrFun (digits_rank (by decide : 0<52) 12 (fun w ↦ x.2.2.1 w i)) w
variable (β : Books) (c : Nat) (f : Bool) (v : Group (Entry p) (q+1))
def rootPart (a : GroupRoot (q+1)) :=
 let s:=seats v a
 let r:=fixedRoutes v
 label (marks β (rest s)) (mark β (target s)) c ∧
 meets (guardMask (routes (rest r)) (shadow (target r)) f)
  (fun d ↦ β.roots (color (target r)) (a 0) d.val)
  (fun j d ↦ β.roots (color (rest r j)) (a j.succ) d.val)
def part52 (w : Fin 12) (b : GroupWord (q+1)) :=
 let r:=fixedRoutes v
 accepts (tripleMask (routes (rest r)) (shadow (target r)) f w)
  β.triples (b 0) (fun j ↦ b j.succ)
def part178 (u : GroupEnd (q+1)) :=
 let r:=fixedRoutes v
 accepts (lastMask (routes (rest r)) (shadow (target r)) f)
  β.terminal (u 0) (fun j ↦ u j.succ)
def conjunction (x : Layout p (q+1)) :=
 rootPart β c f x.1 x.2.1∧(∀ w,part52 β f x.1 w (x.2.2.1 w))∧part178 β f x.1 x.2.2.2
theorem conjunction_iff (x : Layout p (q+1)) :
   conjunction β c f x ↔
     label (marks β (rest x)) (mark β (target x)) c∧wordTests β (rest x) (target x) f:=by
 unfold wordTests
 rw [shadow_rest,show shadow (target x)=shadow (target (fixedRoutes x.1)) from shadow_at x 0]
 have hi (w) : indexOf (target x) w=x.2.2.1 w 0:=ordinary_at x 0 w
 have hj (j : Fin q) (w) : indexOf (rest x j) w=x.2.2.1 w j.succ:=ordinary_at x j.succ w
 simp only [hi,hj]
 rw [conjunction,rootPart,and_assoc]
 refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
 · simp only [label,RootOK,RootD,Occupied,marks,mark,target,rest,readAt,sourceAt,atPos,
     seats,color,A156.Sampling.guard,leaf,bit]
 · simp only [target,rest,readAt,sourceAt,atPos,fixedRoutes,seats,color,A156.Sampling.guard,leaf,bit]
 · rfl
 · rfl
theorem ordered_tests (x : Layout p (q+1)) :
  wordTests β (rest x) (target x) false→ wordTests β (rest x) (target x) true:=by
 rw [← to_words,← to_words,← direct_quick]
 exact direct_short _ _
theorem accounting (P D A : Prop) (h : D→ P) :
   ind (A∧P)=ind (P ∧ ¬D∧A) + ind (A∧D):=by
 simp only [ind_and]
 by_cases d : D
 · simp [ind,d,h d,Rat.zero_add,Rat.zero_mul,Rat.mul_zero]
 by_cases t : P <;> simp [ind,d,t,Rat.add_zero,Rat.mul_zero,Rat.zero_mul,Rat.mul_one,Rat.one_mul]
theorem balance (x : Layout p (q+1)) :
  ind (conjunction β c true x) =
   ind (wordCase β (rest x) (target x) c) + ind (conjunction β c false x):=by
 rw [conjunction_iff,conjunction_iff,wordCase]
 exact accounting _ _ _ (ordered_tests β x)
end A156.Three
end
end
section
noncomputable section
namespace A156.Three
open A156.Tail A156.C4
def times : (n : Nat)→ (Fin n→ Rat)→ Rat
 | 0,_=>1
 | n+1,f=>f 0 * times n (fun j ↦ f j.succ)
theorem independent_rows {A : Type} (a : Mean A) (n : Nat) (P : Fin n→ A→ Prop) :
    (a.iid n).prob (fun z ↦ ∀ j,P j (z j))=times n (fun j ↦ a.prob (P j)):=by
  induction n with
  | zero =>
    have vac (z : Fin 0→ A) : ∀ j,P j (z j):=fun j ↦ Fin.elim0 j
    simp only [Mean.prob,ind,vac,implies_true,if_true,Mean.const,times]
  | succ n ih =>
    have shape (x : A) (z : Fin n→ A) :
        (∀ j,P j (Fin.cases (motive:=fun _ ↦ A) x z j)) ↔
          P 0 x ∧ ∀ j,P j.succ (z j):=by
      constructor
      · exact fun h ↦ ⟨h 0,fun j ↦ h j.succ⟩
      · intro h j
        cases j using Fin.cases
        · exact h.1
        · exact h.2 _
    simp only [Mean.iid,Mean.prob,Mean.bind,Mean.point,shape,ind_and,Mean.scale,
      Mean.right,times]
    exact congrArg (a.prob (P 0) * ·) (ih (fun j ↦ P j.succ))
theorem joint_all {A B C : Type} (a : Mean A) (b : Mean B) (c : Mean C)
    (P : A→ Prop) (Q : B→ Prop) (R : C→ Prop) :
    (A156.Tail.joint a (A156.Tail.joint b c)).prob (fun x ↦ P x.1∧Q x.2.1∧R x.2.2) =
      a.prob P * (b.prob Q * c.prob R):=by
  simp only [A156.Tail.joint,Mean.prob,Mean.bind,Mean.point,ind_and,Mean.scale,Mean.right]
end A156.Three
end
end
section
noncomputable section
namespace A156.Three
open A156.Tail A156.Sampling A156.Accepted A156.Partition A156.C4
theorem short_iff {p : Position} {q : Nat} (β : Books) (x : Layout p (q+1)) (c) :
    wordCase β (rest x) (target x) c ↔
      let H:=marks β (rest x)
      let t:=mark β (target x)
      quick H t true ∧ ¬quick H t false∧label H t c:=by
  simp only [wordCase,to_words]
theorem measure_eq (β : Books) (y : Target) (p : Position) (q c : Nat) :
  column (law β y p) q c=(layouts p (q+1)).prob (fun x ↦
   let H:=marks (pinned β) (rest x)
   let t:=mark (pinned β) (target x)
   Extra H t∧Assigned H t c) :=
 event_layout β y p q (fun H t ↦ Extra H t∧Assigned H t c)
end A156.Three
end
end
section
noncomputable section
namespace A156.U16Q17
open A156.Partition A156.Tail A156.C4 A156.Accepted A156.Sampling A156.Three A156.Two A156.Geometry
def nodeSite (x₀ e m : Nat) : Nat:=(2 ^ e * x₀ + m) % 2053
theorem nodeSite_zero (x₀ m : Nat) : nodeSite x₀ 0 m=(x₀ + m) % 2053:=by
 simp [nodeSite]
theorem nodeSite_lo (x₀ e m : Nat) :
  lo (nodeSite x₀ e m)=nodeSite x₀ (e + 1) (2 * m):=by
 unfold lo nodeSite
 rw [Nat.mul_mod_mod,Nat.mul_add,← Nat.mul_assoc,← Nat.pow_succ']
theorem nodeSite_hi (x₀ e m : Nat) :
  hi (nodeSite x₀ e m)=nodeSite x₀ (e + 1) (2 * m + 1):=by
 unfold hi nodeSite
 rw [← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,Nat.mul_add,← Nat.mul_assoc,
   ← Nat.pow_succ',Nat.add_assoc]
theorem nodeSite_step (x₀ e m : Nat) (b : Fin 2) :
   normalized e (nodeSite x₀ e m) b=nodeSite x₀ (e + 1) (2 * m + b.val):=by
 have hb : b=0∨b=1:=by omega
 rcases hb with rfl | rfl
 · simpa [normalized,lo] using nodeSite_lo x₀ e m
 · simpa [normalized,hi] using nodeSite_hi x₀ e m
def PathHit {q : Nat} (H : Tape q) (x₀ e₀ L : Nat) : Prop :=
  (∃ r,e₀ ≤ r∧r < 38∧E H r (nodeSite x₀ (r + 1) (L / 2 ^ (38 - (r + 1))))) ∨
  P H 38 (nodeSite x₀ 38 L)
theorem PathHit.mono {q : Nat} {H : Tape q} {x₀ e₁ e₂ L : Nat} (hle : e₁ ≤ e₂)
    (h : PathHit H x₀ e₂ L) : PathHit H x₀ e₁ L:=by
  rcases h with ⟨r,hr1,hr2,he⟩ | hp
  · exact .inl ⟨r,Nat.le_trans hle hr1,hr2,he⟩
  · exact .inr hp
theorem pathHit_of_active {q : Nat} (H : Tape q) (x₀ : Nat) (j : Fin q) :
    ∀ (n e m w : Nat),e + n=38→ (H j).site e=nodeSite x₀ e m→ w < 2 ^ n→
      PathHit H x₀ e (m * 2 ^ n + w):=by
  intro n
  induction n with
  | zero =>
    intro e m w he hsite hw
    have he38 : e=38:=by omega
    subst he38
    have hw0 : w=0:=by omega
    subst hw0
    right
    refine ⟨j,?_⟩
    simpa only [Nat.pow_zero,Nat.mul_one,Nat.add_zero] using hsite
  | succ n ih =>
    intro e m w he hsite hw
    have hpow : 2 ^ (n + 1)=2 * 2 ^ n:=Nat.pow_succ'
    let bit:=w / 2 ^ n
    let w' := w % 2 ^ n
    have hpos : 0 < 2 ^ n:=Nat.two_pow_pos n
    have hbit : bit < 2:=by
      change w / 2 ^ n < 2
      rw [Nat.div_lt_iff_lt_mul hpos]
      omega
    have hw' : w' < 2 ^ n := Nat.mod_lt w hpos
    have hL : m * 2 ^ (n + 1) + w = (2 * m + bit) * 2 ^ n + w' := by
      have hdiv : w = bit * 2 ^ n + w' := by
        change w=(w / 2 ^ n) * 2 ^ n + w % 2 ^ n
        rw [Nat.mul_comm]; exact (Nat.div_add_mod w (2 ^ n)).symm
      rw [hpow,hdiv,Nat.add_mul,← Nat.mul_assoc,Nat.mul_comm m 2,Nat.add_assoc]
    rw [hL]
    by_cases hmatch : bit=((H j).path e).val
    · have hnext : (H j).site (e + 1)=nodeSite x₀ (e + 1) (2 * m + bit):=by
        rw [(H j).follow e,hsite,nodeSite_step x₀ e m ((H j).path e),← hmatch]
      exact (ih (e + 1) (2 * m + bit) w' (by omega) hnext hw').mono (Nat.le_succ e)
    · left
      refine ⟨e,Nat.le_refl e,by omega,j,?_⟩
      have hsub : 38 - (e + 1)=n:=by omega
      rw [hsub]
      have hdivL : ((2 * m + bit) * 2 ^ n + w') / 2 ^ n=2 * m + bit:=by
        rw [Nat.mul_comm (2 * m + bit) (2 ^ n),Nat.mul_add_div hpos,Nat.div_eq_of_lt hw',
            Nat.add_zero]
      rw [hdivL]
      have hcomp : bit=1 - ((H j).path e).val:=by
        have hb01 : bit=0∨bit=1:=by
          have h2 : bit < 2:=hbit
          generalize bit=q at h2 ⊢
          omega
        have hp01 : ((H j).path e).val=0∨((H j).path e).val=1:=by
          have:=((H j).path e).isLt; omega
        rcases hb01 with hb | hb <;> rcases hp01 with hp | hp
        · exact False.elim (hmatch (hb.trans hp.symm))
        · rw [hb,hp]
        · rw [hb,hp]
        · exact False.elim (hmatch (hb.trans hp.symm))
      have hsib : sib (H j) e=normalized e (nodeSite x₀ e m) ⟨bit,hbit⟩:=by
        rw [← hsite]; simp only [sib,normalized,hcomp]
      rw [hsib,nodeSite_step x₀ e m ⟨bit,hbit⟩]
theorem complete_implies_pathHit {q : Nat} (H : Tape q) (x₀ e m : Nat) (he : e ≤ 38)
    (hc : Complete H e (nodeSite x₀ e m)) :
    ∀ w < 2 ^ (38 - e),PathHit H x₀ e (m * 2 ^ (38 - e) + w):=by
  let S : Nat → Nat → Prop := fun i x =>
    ∀ k,nodeSite x₀ i k=x→ ∀ w < 2 ^ (38 - i),PathHit H x₀ i (k * 2 ^ (38 - i) + w)
  have hclosed : Closed H S:=by
    constructor
    · intro i x hi ⟨j,hj⟩ k hk w hw
      exact pathHit_of_active H x₀ j (38 - i) i k w (by omega) (hj.trans hk.symm) hw
    · intro i x hi hstep k hk w hw
      have hsub : 38 - i=(38 - (i + 1)) + 1:=by omega
      let n:=38 - (i + 1)
      have hpos : 0 < 2 ^ n:=Nat.two_pow_pos n
      have hpow : 2 ^ (38 - i)=2 * 2 ^ n:=by rw [hsub,Nat.pow_succ']
      let bit:=w / 2 ^ n
      let w' := w % 2 ^ n
      have hbit : bit < 2:=by
        change w / 2 ^ n < 2
        rw [Nat.div_lt_iff_lt_mul hpos]; omega
      have hw' : w' < 2 ^ n := Nat.mod_lt w hpos
      have hL : k * 2 ^ (38 - i) + w = (2 * k + bit) * 2 ^ n + w' := by
        have hdiv : w = bit * 2 ^ n + w' := by
          change w=(w / 2 ^ n) * 2 ^ n + w % 2 ^ n
          rw [Nat.mul_comm]; exact (Nat.div_add_mod w (2 ^ n)).symm
        rw [hpow,hdiv,Nat.add_mul,← Nat.mul_assoc,Nat.mul_comm k 2,Nat.add_assoc]
      rw [hL]
      have hnorm : normalized i x ⟨bit,hbit⟩=nodeSite x₀ (i + 1) (2 * k + bit):=by
        rw [← hk,nodeSite_step]
      rcases hstep ⟨bit,hbit⟩ with heHit | hrec
      · left
        refine ⟨i,Nat.le_refl i,hi,?_⟩
        have hdivL : ((2 * k + bit) * 2 ^ n + w') / 2 ^ n=2 * k + bit:=by
          rw [Nat.mul_comm (2 * k + bit) (2 ^ n),Nat.mul_add_div hpos,Nat.div_eq_of_lt hw',
              Nat.add_zero]
        change E H i (nodeSite x₀ (i + 1) (((2 * k + bit) * 2 ^ n + w') / 2 ^ n))
        rw [hdivL,← hnorm]
        exact heHit
      · exact (hrec (2 * k + bit) hnorm.symm w' hw').mono (Nat.le_succ i)
  exact least H hclosed e (nodeSite x₀ e m) he hc m rfl
theorem u16_no_date0_or_date1 {q : Nat} (H : Tape q) (t : Mark)
    (ht : t.owner < 16) (hh : ∀ j,(H j).owner < 16)
    {d : Nat} (hno : ¬ Occupied H t d) {l : Fin 64} (hw : window t.leaf d l) :
    ¬ P H 0 (AtLeaf t l) ∧
    ¬ E H 0 (lo (AtLeaf t l)) ∧ ¬ P H 1 (lo (AtLeaf t l)) ∧
    ¬ E H 0 (hi (AtLeaf t l)) ∧ ¬ P H 1 (hi (AtLeaf t l)):=by
  have hlt_at : 64 * t.owner + l.val < 1024:=by have:=l.isLt; omega
  have hat : AtLeaf t l=64 * t.owner + l.val:=by
    unfold AtLeaf; exact Nat.mod_eq_of_lt (by omega)
  have hnoP0 : ¬ P H 0 (AtLeaf t l):=by
    rintro ⟨j,hj⟩
    have hjlt:=hh j
    have hjlf:=(H j).leaf.isLt
    have hsj : (H j).site 0=64 * (H j).owner + (H j).leaf.val:=by
      rw [(H j).start]; exact Nat.mod_eq_of_lt (by omega)
    rw [hsj,hat] at hj
    have ho : (H j).owner=t.owner:=by omega
    have hl : (H j).leaf=l:=Fin.ext (by omega)
    exact hno ⟨j,ho,hl.symm ▸ hw⟩
  have hnoL : ¬ P H 0 (left (AtLeaf t l)):=by
    rintro ⟨j,hj⟩
    have hjlt:=hh j
    have hjlf:=(H j).leaf.isLt
    have hsj : (H j).site 0=64 * (H j).owner + (H j).leaf.val:=by
      rw [(H j).start]; exact Nat.mod_eq_of_lt (by omega)
    rw [hsj,left,hat,Nat.mod_eq_of_lt (by omega)] at hj
    omega
  have hnoR : ¬ P H 0 (right (AtLeaf t l)):=by
    rintro ⟨j,hj⟩
    have hjlt:=hh j
    have hjlf:=(H j).leaf.isLt
    have hsj : (H j).site 0=64 * (H j).owner + (H j).leaf.val:=by
      rw [(H j).start]; exact Nat.mod_eq_of_lt (by omega)
    rw [hsj,right,hat,Nat.mod_eq_of_lt (by omega)] at hj
    omega
  have halt:=alternatives H 0 (AtLeaf t l) (Nat.mod_lt _ (by decide))
  have hlo : ¬ pair H 0 (lo (AtLeaf t l)):=fun hp =>
    (halt.1.mp hp).elim hnoP0 hnoL
  have hhi : ¬ pair H 0 (hi (AtLeaf t l)):=fun hp =>
    (halt.2.mp hp).elim hnoP0 hnoR
  exact ⟨hnoP0,fun h=>hlo (.inl h),fun h=>hlo (.inr h),
    fun h=>hhi (.inl h),fun h=>hhi (.inr h)⟩
theorem u16_whole_pathHit_from_1 {q : Nat} (H : Tape q) (t : Mark)
    (ht : t.owner < 16) (hh : ∀ j,(H j).owner < 16)
    {d : Nat} (hd : d < 6) (hno : ¬ Occupied H t d) (hwh : Whole H t d) :
    let b:=5 - d
    let x₀ := 64 * t.owner + other t.leaf d * 2 ^ b
    ∀ L < 2 ^ (b + 38),PathHit H x₀ 1 L:=by
  intro b x₀ L hL
  have hpos38 : 0 < 2 ^ 38:=Nat.two_pow_pos 38
  let u:=L / 2 ^ 38
  let w:=L % 2 ^ 38
  have hu : u < 2 ^ b:=by
    change L / 2 ^ 38 < 2 ^ b
    rw [Nat.div_lt_iff_lt_mul hpos38,← Nat.pow_add]
    exact hL
  have hw : w < 2 ^ 38:=Nat.mod_lt L hpos38
  have hLu : L=u * 2 ^ 38 + w:=by
    change L=(L / 2 ^ 38) * 2 ^ 38 + L % 2 ^ 38
    rw [Nat.mul_comm]; exact (Nat.div_add_mod L (2 ^ 38)).symm
  have hdiv : (other t.leaf d * 2 ^ b + u) / 2 ^ b=other t.leaf d:=by
    rw [Nat.mul_comm (other t.leaf d) (2 ^ b),Nat.mul_add_div (Nat.two_pow_pos b),
        Nat.div_eq_of_lt hu,Nat.add_zero]
  have hl64 : other t.leaf d * 2 ^ b + u < 64:=small_index t hd hdiv
  let lf : Fin 64:=⟨other t.leaf d * 2 ^ b + u,hl64⟩
  have hwin : window t.leaf d lf:=(window_iff hd t.leaf lf).mpr hdiv
  have hcomp : Complete H 0 (nodeSite x₀ 0 u):=by
    have hns : nodeSite x₀ 0 u=AtLeaf t lf:=by
      unfold nodeSite AtLeaf lf x₀
      simp only [Nat.pow_zero,Nat.one_mul,Nat.add_assoc]
    rw [hns]
    exact hwh lf hwin
  have hhit0 : PathHit H x₀ 0 L:=by
    rw [hLu]
    exact complete_implies_pathHit H x₀ 0 u (Nat.zero_le 38) hcomp w hw
  rcases hhit0 with ⟨r,_,hr38,he⟩ | hp
  · by_cases hr0 : r=0
    · exfalso
      subst hr0
      have hpos37 : 0 < 2 ^ 37:=Nat.two_pow_pos 37
      have hbit : w / 2 ^ 37 < 2:=by
        rw [Nat.div_lt_iff_lt_mul hpos37]
        have : 2 * 2 ^ 37=2 ^ 38:=by decide
        omega
      have hL37 : L / 2 ^ 37=2 * u + w / 2 ^ 37:=by
        rw [hLu, show 2 ^ 38 = 2 * 2 ^ 37 by decide, ← Nat.mul_assoc, Nat.mul_comm (u * 2) (2 ^ 37),
            Nat.mul_add_div hpos37,Nat.mul_comm u 2]
      have hsub : 38 - (0 + 1)=37:=by decide
      rw [hsub,hL37] at he
      have hno01:=u16_no_date0_or_date1 H t ht hh hno hwin
      have hns0 : nodeSite x₀ 0 u=AtLeaf t lf:=by
        unfold nodeSite AtLeaf lf x₀
        simp only [Nat.pow_zero,Nat.one_mul,Nat.add_assoc]
      have hb : w / 2 ^ 37=0∨w / 2 ^ 37=1:=by omega
      rcases hb with h0 | h1
      · have hlo0 : nodeSite x₀ 1 (2 * u)=lo (nodeSite x₀ 0 u):=(nodeSite_lo x₀ 0 u).symm
        rw [h0] at he
        change E H 0 (nodeSite x₀ 1 (2 * u)) at he
        rw [hlo0,hns0] at he
        exact hno01.2.1 he
      · have hhi0 : nodeSite x₀ 1 (2 * u + 1)=hi (nodeSite x₀ 0 u):=(nodeSite_hi x₀ 0 u).symm
        rw [h1] at he
        rw [hhi0,hns0] at he
        exact hno01.2.2.2.1 he
    · exact .inl ⟨r,by omega,hr38,he⟩
  · exact .inr hp
section Counting
open scoped Classical
def natCount (P : Nat→ Prop) : Nat→ Nat
 | 0=>0
 | n + 1=>natCount P n + if P n then 1 else 0
theorem natCount_mono {P Q : Nat→ Prop} {N : Nat} (h : ∀ i < N,P i→ Q i) :
    natCount P N ≤ natCount Q N:=by
  induction N with
  | zero=>exact Nat.le_refl 0
  | succ n ih =>
    have h1:=ih (fun i hi=>h i (Nat.lt_succ_of_lt hi))
    have h2 : (if P n then 1 else 0) ≤ (if Q n then 1 else 0):=by
      by_cases hp : P n
      · rw [if_pos hp,if_pos (h n (Nat.lt_succ_self n) hp)]; exact Nat.le_refl 1
      · rw [if_neg hp]; exact Nat.zero_le _
    simp only [natCount]
    omega
theorem natCount_true (N : Nat) : natCount (fun _=>True) N=N:=by
 induction N with
 | zero=>rfl
 | succ n ih=>simp [natCount,ih]
theorem natCount_or_le (P Q : Nat→ Prop) (N : Nat) :
  natCount (fun i=>P i∨Q i) N ≤ natCount P N + natCount Q N:=by
 induction N with
 | zero=>exact Nat.le_refl 0
 | succ n ih =>
  simp only [natCount]
  by_cases hp : P n <;> by_cases hq : Q n <;> simp [hp,hq] <;> omega
def natSum (f : Nat→ Nat) : Nat→ Nat
 | 0=>0
 | k + 1=>natSum f k + f k
theorem natSum_le_mul {f : Nat→ Nat} {C k : Nat} (h : ∀ i < k,f i ≤ C) :
    natSum f k ≤ k * C:=by
  induction k with
  | zero=>simp [natSum]
  | succ k ih =>
    have h1:=ih (fun i hi=>h i (Nat.lt_succ_of_lt hi))
    have h2:=h k (Nat.lt_succ_self k)
    simp only [natSum,Nat.succ_mul]
    omega
theorem natCount_exists_lt_le (P : Nat→ Nat→ Prop) (k N : Nat) :
   natCount (fun i => ∃ r,r < k∧P r i) N ≤ natSum (fun r=>natCount (P r) N) k:=by
 induction k with
 | zero =>
   have hfalse : ∀ n,natCount (fun i => ∃ r,r < 0∧P r i) n=0:=by
     intro n
     induction n with
     | zero=>rfl
     | succ n ih =>
       simp only [natCount,ih,Nat.zero_add]
       rw [if_neg (by rintro ⟨_,h,_⟩; omega)]
   rw [hfalse N]; exact Nat.zero_le _
 | succ k ih =>
   have hsub : ∀ i < N,(∃ r,r < k + 1∧P r i)→
       (∃ r,r < k∧P r i)∨P k i:=by
     intro i _ ⟨r,hr,hp⟩
     by_cases heq : r=k
     · exact .inr (heq ▸ hp)
     · exact .inl ⟨r,by omega,hp⟩
   calc natCount (fun i => ∃ r, r < k + 1 ∧ P r i) N
     _ ≤ natCount (fun i=>(∃ r,r < k∧P r i)∨P k i) N:=natCount_mono hsub
     _ ≤ natCount (fun i => ∃ r,r < k∧P r i) N + natCount (P k) N:=natCount_or_le _ _ N
     _ ≤ natSum (fun r=>natCount (P r) N) k + natCount (P k) N:=Nat.add_le_add_right ih _
     _=natSum (fun r=>natCount (P r) N) (k + 1):=rfl
theorem natCount_exists_fin_le {q : Nat} (P : Fin q→ Nat→ Prop) (N : Nat) :
    natCount (fun i => ∃ j : Fin q,P j i) N ≤
      natSum (fun r=>if h : r < q then natCount (P ⟨r,h⟩) N else 0) q:=by
  have h1 : natCount (fun i => ∃ j : Fin q,P j i) N ≤
      natCount (fun i => ∃ r,r < q ∧ ∃ h : r < q,P ⟨r,h⟩ i) N :=
    natCount_mono (fun i _ ⟨j,hj⟩=>⟨j.val,j.isLt,j.isLt,hj⟩)
  have h2:=natCount_exists_lt_le (fun r i => ∃ h : r < q,P ⟨r,h⟩ i) q N
  have h3 : natSum (fun r=>natCount (fun i => ∃ h : r < q,P ⟨r,h⟩ i) N) q ≤
      natSum (fun r=>if h : r < q then natCount (P ⟨r,h⟩) N else 0) q:=by
    have aux : ∀ k,k ≤ q→
        natSum (fun r=>natCount (fun i => ∃ h : r < q,P ⟨r,h⟩ i) N) k ≤
        natSum (fun r=>if h : r < q then natCount (P ⟨r,h⟩) N else 0) k:=by
      intro k hk
      induction k with
      | zero=>exact Nat.le_refl 0
      | succ k ihk =>
        have hklt : k < q:=by omega
        simp only [natSum,dif_pos hklt]
        have hstep : natCount (fun i => ∃ h : k < q,P ⟨k,h⟩ i) N ≤ natCount (P ⟨k,hklt⟩) N :=
          natCount_mono (fun i _ ⟨_,hp⟩=>hp)
        exact Nat.add_le_add (ihk (by omega)) hstep
    exact aux q (Nat.le_refl q)
  exact Nat.le_trans h1 (Nat.le_trans h2 h3)
theorem natCount_add (P : Nat→ Prop) (a b : Nat) :
  natCount P (a + b)=natCount P a + natCount (fun i=>P (a + i)) b:=by
 induction b with
 | zero=>simp [natCount]
 | succ b ih =>
  rw [← Nat.add_assoc,natCount,ih,natCount,Nat.add_assoc]
theorem natCount_div_pow (P : Nat→ Prop) (M s : Nat) :
   natCount (fun L=>P (L / 2 ^ s)) (M * 2 ^ s)=natCount P M * 2 ^ s:=by
 induction M with
 | zero=>simp [natCount]
 | succ m ih =>
   rw [Nat.succ_mul,natCount_add,ih,natCount,Nat.add_mul]
   congr 1
   have hpos : 0 < 2 ^ s:=Nat.two_pow_pos s
   have hconst : ∀ i < 2 ^ s,(m * 2 ^ s + i) / 2 ^ s=m:=by
     intro i hi
     rw [Nat.mul_comm m (2 ^ s),Nat.mul_add_div hpos,Nat.div_eq_of_lt hi,Nat.add_zero]
   by_cases hpm : P m
   · rw [if_pos hpm,Nat.one_mul]
     have hge : natCount (fun _=>True) (2 ^ s) ≤
         natCount (fun i=>P ((m * 2 ^ s + i) / 2 ^ s)) (2 ^ s) :=
       natCount_mono (fun i hi _=>by rw [hconst i hi]; exact hpm)
     have hle : natCount (fun i=>P ((m * 2 ^ s + i) / 2 ^ s)) (2 ^ s) ≤
         natCount (fun _=>True) (2 ^ s) :=
       natCount_mono (fun _ _ _=>trivial)
     rw [natCount_true] at hge hle
     omega
   · rw [if_neg hpm,Nat.zero_mul]
     have hzero : ∀ k,k ≤ 2 ^ s→ natCount (fun i=>P ((m * 2 ^ s + i) / 2 ^ s)) k=0:=by
       intro k hk
       induction k with
       | zero=>rfl
       | succ k ihk =>
         simp only [natCount,ihk (by omega),Nat.zero_add]
         rw [if_neg (by rw [hconst k (by omega)]; exact hpm)]
     exact hzero (2 ^ s) (Nat.le_refl _)
theorem natCount_mod_le_one (A N z : Nat) (hN : N ≤ 2053) :
   natCount (fun m=>(A + m) % 2053=z) N ≤ 1:=by
 have haux : ∀ k,k ≤ N→
     (natCount (fun m=>(A + m) % 2053=z) k=0 ∧ ∀ m < k,(A + m) % 2053 ≠ z) ∨
     (natCount (fun m=>(A + m) % 2053=z) k=1 ∧ ∃ m < k,(A + m) % 2053=z):=by
   intro k hk
   induction k with
   | zero=>exact .inl ⟨rfl,fun m hm=>by omega⟩
   | succ k ihk =>
     rcases ihk (by omega) with ⟨hc0,hnone⟩ | ⟨hc1,m₀,hm₀,heq₀⟩
     · by_cases hit : (A + k) % 2053=z
       · exact .inr ⟨by simp [natCount,hc0,hit],k,Nat.lt_succ_self k,hit⟩
       · refine .inl ⟨by simp [natCount, hc0, hit], fun m hm => ?_⟩
         by_cases hmk : m=k
         · exact hmk ▸ hit
         · exact hnone m (by omega)
     · have hne : (A + k) % 2053 ≠ z:=by
         intro hit
         have hmod : (A + m₀) % 2053=(A + k) % 2053:=heq₀.trans hit.symm
         have hlt : k - m₀ < 2053:=by omega
         have hlt2 : m₀ < k:=hm₀
         omega
       exact .inr ⟨by simp [natCount,hc1,hne],m₀,Nat.lt_succ_of_lt hm₀,heq₀⟩
 rcases haux N (Nat.le_refl N) with ⟨h0,_⟩ | ⟨h1,_⟩ <;> omega
theorem natCount_mod_2053_le (A N z : Nat) :
   2053 * natCount (fun m=>(A + m) % 2053=z) N ≤ N + 2052:=by
 revert A
 refine Nat.strongRecOn (motive:=fun N => ∀ A,2053 * natCount (fun m=>(A + m) % 2053=z) N ≤ N + 2052) N ?_
 intro N ih A
 by_cases hle : N ≤ 2053
 · by_cases h0 : N=0
   · subst h0; simp [natCount]
   · have hc:=natCount_mod_le_one A N z hle
     omega
 · have hlt : N - 2053 < N := by omega
   have hsplit : N=(N - 2053) + 2053:=by omega
   rw [hsplit,natCount_add]
   have h1:=ih (N - 2053) hlt A
   have h2:=natCount_mod_le_one (A + (N - 2053)) 2053 z (Nat.le_refl 2053)
   have hcong : natCount (fun i=>(A + (N - 2053 + i)) % 2053=z) 2053 =
       natCount (fun i=>(A + (N - 2053) + i) % 2053=z) 2053 :=
     Nat.le_antisymm
       (natCount_mono (fun i _ h=>by rwa [Nat.add_assoc]))
       (natCount_mono (fun i _ h=>by rwa [← Nat.add_assoc]))
   rw [hcong]
   omega
def histCov {q : Nat} (H : Tape q) (x₀ : Nat) (j : Fin q) (L : Nat) : Prop :=
  (∃ r,1 ≤ r∧r < 38∧sib (H j) r=nodeSite x₀ (r + 1) (L / 2 ^ (38 - (r + 1)))) ∨
  (H j).site 38=nodeSite x₀ 38 L
theorem per_history_leaf_bound {q : Nat} (H : Tape q) (x₀ b cut h Nall : Nat)
    (hNall : Nall=2 ^ (b + 38))
    (hb : b + cut=9) (hch : cut + h=38) (hcut : 1 ≤ cut) (j : Fin q) :
    2053 * natCount (histCov H x₀ j) Nall ≤
    (2053 * (2 ^ (cut - 1) - 1) + (h + 1) * 512 + 2052) * 2 ^ h:=by
  let Pearly : Nat → Prop := fun L =>
    ∃ i,i < cut - 1∧sib (H j) (i + 1)=nodeSite x₀ (i + 2) (L / 2 ^ (38 - (i + 2)))
  let Plate : Nat → Prop := fun L =>
    ∃ a,a < h∧sib (H j) (cut + a)=nodeSite x₀ (cut + a + 1) (L / 2 ^ (38 - (cut + a + 1)))
  let Pbot : Nat→ Prop:=fun L=>(H j).site 38=nodeSite x₀ 38 L
  have hsplit_pred : ∀ L < Nall,histCov H x₀ j L→ (Pearly L∨Plate L)∨Pbot L:=by
    intro L _ hp
    rcases hp with ⟨r,hr1,hr38,he⟩ | hb38
    · by_cases hrc : r < cut
      · exact .inl (.inl ⟨r - 1, by omega, by
          have hr1' : r - 1 + 1 = r := by omega
          have hr2' : r - 1 + 2 = r + 1 := by omega
          rw [hr1',hr2']; exact he⟩)
      · exact .inl (.inr ⟨r - cut, by omega, by
          have hr1' : cut + (r - cut) = r := by omega
          rw [hr1']; exact he⟩)
    · exact .inr hb38
  have htot:=natCount_mono hsplit_pred
  have hor1:=natCount_or_le (fun L=>Pearly L∨Plate L) Pbot Nall
  have hor2:=natCount_or_le Pearly Plate Nall
  have hearly_term : ∀ i,i < cut - 1→
      natCount (fun L=>sib (H j) (i + 1)=nodeSite x₀ (i + 2) (L / 2 ^ (38 - (i + 2)))) Nall ≤
      2 ^ (38 - (i + 2)):=by
    intro i hi
    have hexp : b + 38=(b + (i + 2)) + (38 - (i + 2)):=by omega
    have hN : Nall=2 ^ (b + (i + 2)) * 2 ^ (38 - (i + 2)):=by
      rw [hNall,hexp,Nat.pow_add]
    rw [hN,natCount_div_pow (fun m=>sib (H j) (i + 1)=nodeSite x₀ (i + 2) m)]
    have hlt2053 : 2 ^ (b + (i + 2)) ≤ 2053:=by
      have hp : 2 ^ (b + (i + 2)) ≤ 2 ^ 9:=Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    have h1 : natCount (fun m=>sib (H j) (i + 1)=nodeSite x₀ (i + 2) m) (2 ^ (b + (i + 2))) ≤ 1:=by
      have heq : natCount (fun m=>sib (H j) (i + 1)=nodeSite x₀ (i + 2) m) (2 ^ (b + (i + 2))) ≤
          natCount (fun m=>(2 ^ (i + 2) * x₀ + m) % 2053=sib (H j) (i + 1)) (2 ^ (b + (i + 2))) :=
        natCount_mono (fun m _ hm=>hm.symm)
      exact Nat.le_trans heq (natCount_mod_le_one _ _ _ hlt2053)
    calc natCount (fun m => sib (H j) (i + 1) = nodeSite x₀ (i + 2) m) (2 ^ (b + (i + 2))) *
          2 ^ (38 - (i + 2))
      _ ≤ 1 * 2 ^ (38 - (i + 2)):=Nat.mul_le_mul_right _ h1
      _=2 ^ (38 - (i + 2)):=Nat.one_mul _
  have hearly_sum : natSum (fun i =>
      natCount (fun L=>sib (H j) (i + 1)=nodeSite x₀ (i + 2) (L / 2 ^ (38 - (i + 2)))) Nall)
      (cut - 1) ≤ (2 ^ (cut - 1) - 1) * 2 ^ h:=by
    have hgeo : ∀ k,k ≤ cut - 1→
        natSum (fun i =>
          natCount (fun L=>sib (H j) (i + 1)=nodeSite x₀ (i + 2) (L / 2 ^ (38 - (i + 2)))) Nall) k ≤
        (2 ^ k - 1) * 2 ^ (38 - (k + 1)):=by
      intro k hk
      induction k with
      | zero=>simp [natSum]
      | succ k ihk =>
        have hprev:=ihk (by omega)
        have hcur:=hearly_term k (by omega)
        have hstep : 38 - (k + 1)=(38 - (k + 2)) + 1:=by omega
        have hpow_step : 2 ^ (38 - (k + 1))=2 * 2 ^ (38 - (k + 2)):=by
          rw [hstep,Nat.pow_succ']
        have hposk : 1 ≤ 2 ^ k:=Nat.two_pow_pos k
        have h2k : 2 ^ (k + 1) - 1=(2 ^ k - 1) * 2 + 1:=by
          rw [Nat.pow_succ]; omega
        simp only [natSum]
        calc natSum _ k + natCount _ Nall
          _ ≤ (2 ^ k - 1) * 2 ^ (38 - (k + 1)) + 2 ^ (38 - (k + 2)):=Nat.add_le_add hprev hcur
          _=(2 ^ k - 1) * (2 * 2 ^ (38 - (k + 2))) + 1 * 2 ^ (38 - (k + 2)):=by
                rw [hpow_step,Nat.one_mul]
          _=((2 ^ k - 1) * 2 + 1) * 2 ^ (38 - (k + 2)):=by
                rw [← Nat.mul_assoc,← Nat.add_mul]
          _=(2 ^ (k + 1) - 1) * 2 ^ (38 - (k + 2)):=by rw [← h2k]
    have hdone:=hgeo (cut - 1) (Nat.le_refl _)
    have heqH : 38 - (cut - 1 + 1)=h:=by omega
    rw [heqH] at hdone
    exact hdone
  have hlate_term : ∀ a,a < h→
      2053 * natCount (fun L=>sib (H j) (cut + a) =
        nodeSite x₀ (cut + a + 1) (L / 2 ^ (38 - (cut + a + 1)))) Nall ≤
      512 * 2 ^ h + 2052 * 2 ^ (h - (a + 1)):=by
    intro a ha
    have hexp : b + 38=(b + (cut + a + 1)) + (h - (a + 1)):=by omega
    have hsub : 38 - (cut + a + 1)=h - (a + 1):=by omega
    have hN : Nall=2 ^ (b + (cut + a + 1)) * 2 ^ (h - (a + 1)):=by
      rw [hNall,hexp,Nat.pow_add]
    rw [hsub,hN,natCount_div_pow (fun m=>sib (H j) (cut + a)=nodeSite x₀ (cut + a + 1) m)]
    have hmod : 2053 * natCount (fun m=>sib (H j) (cut + a)=nodeSite x₀ (cut + a + 1) m)
        (2 ^ (b + (cut + a + 1))) ≤ 2 ^ (b + (cut + a + 1)) + 2052:=by
      have heq : natCount (fun m=>sib (H j) (cut + a)=nodeSite x₀ (cut + a + 1) m)
          (2 ^ (b + (cut + a + 1))) ≤
          natCount (fun m=>(2 ^ (cut + a + 1) * x₀ + m) % 2053=sib (H j) (cut + a))
          (2 ^ (b + (cut + a + 1))) :=
        natCount_mono (fun m _ hm=>hm.symm)
      exact Nat.le_trans (Nat.mul_le_mul_left 2053 heq) (natCount_mod_2053_le _ _ _)
    have hmul:=Nat.mul_le_mul_right (2 ^ (h - (a + 1))) hmod
    rw [Nat.mul_assoc] at hmul
    have h512 : 2 ^ (b + (cut + a + 1)) * 2 ^ (h - (a + 1))=512 * 2 ^ h:=by
      rw [← Nat.pow_add, show b + (cut + a + 1) + (h - (a + 1)) = 9 + h by omega,
          Nat.pow_add,show 2 ^ 9=512 by decide]
    rw [Nat.add_mul,h512] at hmul
    exact hmul
  have hlate_sum : 2053 * natSum (fun a =>
      natCount (fun L=>sib (H j) (cut + a) =
        nodeSite x₀ (cut + a + 1) (L / 2 ^ (38 - (cut + a + 1)))) Nall) h ≤
      h * 512 * 2 ^ h + 2052 * (2 ^ h - 1):=by
    have haux : ∀ k,k ≤ h→
        2053 * natSum (fun a =>
          natCount (fun L=>sib (H j) (cut + a) =
            nodeSite x₀ (cut + a + 1) (L / 2 ^ (38 - (cut + a + 1)))) Nall) k ≤
        k * 512 * 2 ^ h + 2052 * (2 ^ h - 2 ^ (h - k)):=by
      intro k hk
      induction k with
      | zero=>simp [natSum]
      | succ k ihk =>
        have hprev:=ihk (by omega)
        have hcur:=hlate_term k (by omega)
        have hstep : h - k=(h - (k + 1)) + 1:=by omega
        have hpow_step : 2 ^ (h - k)=2 * 2 ^ (h - (k + 1)):=by
          rw [hstep,Nat.pow_succ']
        have hpow_le : 2 ^ (h - k) ≤ 2 ^ h :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have hpow_le2 : 2 ^ (h - (k + 1)) ≤ 2 ^ h :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        simp only [natSum,Nat.mul_add]
        have h1 : (k + 1) * 512 * 2 ^ h=k * 512 * 2 ^ h + 512 * 2 ^ h:=by
          rw [Nat.succ_mul,Nat.add_mul]
        have h2 : 2052 * (2 ^ h - 2 ^ (h - k)) + 2052 * 2 ^ (h - (k + 1)) =
            2052 * (2 ^ h - 2 ^ (h - (k + 1))):=by
          rw [← Nat.mul_add]; congr 1; omega
        omega
    simpa only [Nat.sub_self,Nat.pow_zero] using haux h (Nat.le_refl h)
  have hbot : 2053 * natCount Pbot Nall ≤ 512 * 2 ^ h + 2052:=by
    have hN512 : Nall=512 * 2 ^ h:=by
      rw [hNall,show b + 38=9 + h by omega,Nat.pow_add,show 2 ^ 9=512 by decide]
    have heq : natCount Pbot Nall ≤
        natCount (fun L=>(2 ^ 38 * x₀ + L) % 2053=(H j).site 38) Nall :=
      natCount_mono (fun m _ hm=>hm.symm)
    have hmod:=Nat.le_trans (Nat.mul_le_mul_left 2053 heq) (natCount_mod_2053_le _ Nall _)
    exact Nat.le_trans hmod (by rw [hN512]; exact Nat.le_refl _)
  have he1 : natCount Pearly Nall ≤ (2 ^ (cut - 1) - 1) * 2 ^ h :=
    Nat.le_trans (natCount_exists_lt_le _ (cut - 1) Nall) hearly_sum
  have hl1 : 2053 * natCount Plate Nall ≤ h * 512 * 2 ^ h + 2052 * (2 ^ h - 1) :=
    Nat.le_trans (Nat.mul_le_mul_left 2053 (natCount_exists_lt_le _ h Nall)) hlate_sum
  have hposh : 1 ≤ 2 ^ h:=Nat.two_pow_pos h
  have hcomb : 2053 * natCount (histCov H x₀ j) Nall ≤
      2053 * ((2 ^ (cut - 1) - 1) * 2 ^ h) +
      (h * 512 * 2 ^ h + 2052 * (2 ^ h - 1)) + (512 * 2 ^ h + 2052):=by
    have hmul1:=Nat.mul_le_mul_left 2053 (Nat.le_trans htot (Nat.le_trans hor1
      (Nat.add_le_add_right hor2 _)))
    have hmul_e:=Nat.mul_le_mul_left 2053 he1
    omega
  have hrhs : 2053 * ((2 ^ (cut - 1) - 1) * 2 ^ h) +
      (h * 512 * 2 ^ h + 2052 * (2 ^ h - 1)) + (512 * 2 ^ h + 2052) =
      (2053 * (2 ^ (cut - 1) - 1) + (h + 1) * 512 + 2052) * 2 ^ h:=by
    have h2052 : 2052 * (2 ^ h - 1) + 2052=2052 * 2 ^ h:=by
      rw [Nat.mul_sub,Nat.mul_one]
      have : 2052 ≤ 2052 * 2 ^ h:=Nat.le_mul_of_pos_right 2052 hposh
      omega
    have h512s : h * 512 * 2 ^ h + 512 * 2 ^ h=(h + 1) * 512 * 2 ^ h:=by
      rw [Nat.succ_mul h,Nat.add_mul]
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2053]
    omega
  exact hrhs ▸ hcomb
end Counting
private theorem u16_first_impossible_core {q : Nat} (H : Tape q) (t : Mark)
    (ht : t.owner < 16) (hh : ∀ j,(H j).owner < 16)
    {d : Nat} (hd : d < 6) (hno : ¬ Occupied H t d) (hwh : Whole H t d)
    (cut h : Nat) (hb : (5 - d) + cut=9) (hch : cut + h=38) (hcut : 1 ≤ cut)
    (hcap : q * (2053 * (2 ^ (cut - 1) - 1) + (h + 1) * 512 + 2052) < 2053 * 512) :
    False:=by
  let b:=5 - d
  let x₀ := 64 * t.owner + other t.leaf d * 2 ^ b
  have hmain : ∀ Nall : Nat,Nall=2 ^ (b + 38)→ False:=by
    intro Nall hNall
    have hall:=u16_whole_pathHit_from_1 H t ht hh hd hno hwh
    have hfull : Nall=natCount (fun L => ∃ j : Fin q,histCov H x₀ j L) Nall:=by
      have hge : natCount (fun _=>True) Nall ≤
          natCount (fun L => ∃ j : Fin q,histCov H x₀ j L) Nall:=by
        apply natCount_mono
        intro L hL _
        rcases hall L (hNall ▸ hL) with ⟨r,hr1,hr38,⟨j,hj⟩⟩ | ⟨j,hj⟩
        · exact ⟨j,.inl ⟨r,hr1,hr38,hj⟩⟩
        · exact ⟨j,.inr hj⟩
      have hle : natCount (fun L => ∃ j : Fin q,histCov H x₀ j L) Nall ≤
          natCount (fun _=>True) Nall :=
        natCount_mono (fun _ _ _=>trivial)
      rw [natCount_true] at hge hle
      omega
    have hsum_le:=natCount_exists_fin_le (histCov H x₀) Nall
    rw [← hfull] at hsum_le
    have hmul_sum : ∀ k,k ≤ q→
        2053 * natSum (fun r=>if hr : r < q then natCount (histCov H x₀ ⟨r,hr⟩) Nall else 0) k ≤
        k * ((2053 * (2 ^ (cut - 1) - 1) + (h + 1) * 512 + 2052) * 2 ^ h):=by
      intro k hk
      induction k with
      | zero=>simp [natSum]
      | succ k ihk =>
        have hklt : k < q:=by omega
        rw [natSum,dif_pos hklt,Nat.mul_add,Nat.succ_mul k]
        exact Nat.add_le_add (ihk (by omega))
          (per_history_leaf_bound H x₀ b cut h Nall hNall hb hch hcut ⟨k,hklt⟩)
    have hbound:=Nat.le_trans (Nat.mul_le_mul_left 2053 hsum_le) (hmul_sum q (Nat.le_refl q))
    have hN512 : Nall=512 * 2 ^ h:=by
      rw [hNall,show b + 38=9 + h by omega,Nat.pow_add,show 2 ^ 9=512 by decide]
    rw [hN512,← Nat.mul_assoc,← Nat.mul_assoc] at hbound
    have hposh : 0 < 2 ^ h:=Nat.two_pow_pos h
    have hlt:=Nat.mul_lt_mul_of_pos_right hcap hposh
    omega
  exact hmain (2 ^ (b + 38)) rfl
theorem u16_first_d0_impossible {q : Nat} (hq : q ≤ 30) (H : Tape q) (t : Mark)
    (ht : t.owner < 16) (hh : ∀ j,(H j).owner < 16) (hf : First H t 0) : False :=
  u16_first_impossible_core H t ht hh (by decide) hf.2.2.2.1 hf.2.2.2.2 4 34
    (by decide) (by decide) (by decide) (by omega)
theorem u16_first_d1_impossible {q : Nat} (hq : q ≤ 20) (H : Tape q) (t : Mark)
    (ht : t.owner < 16) (hh : ∀ j,(H j).owner < 16) (hf : First H t 1) : False :=
  u16_first_impossible_core H t ht hh (by decide) hf.2.2.2.1 hf.2.2.2.2 5 33
    (by decide) (by decide) (by decide) (by omega)
theorem u16_col27_zero (β : Books) (y : Target) (p : Position) (hu : stratum p = .u16)
  (q : Nat) (hq : q ≤ 30) :
  column (law β y p) q 27=0:=by
 rw [column,event_layout β y p q (fun H t=>Extra H t∧Assigned H t 27)]
 apply Mean.empty
 intro x ⟨_,_,_,hcase⟩
 generalize hc : (27 : Nat) = c' at hcase
 cases hcase with
 | root d hd =>
  have hd0 : d=0:=by omega
  subst hd0
  have ho : owners p=16:=by have:=(shape_slot p).2; rw [hu] at this; exact this
  have ht : (mark (pinned β) (target x)).owner < 16:=by
   have:=(x.1 0).1.isLt; change (x.1 0).1.val < 16; omega
  have hh : ∀ j,(marks (pinned β) (rest x) j).owner < 16:=by
   intro j; have:=(x.1 j.succ).1.isLt; change (x.1 j.succ).1.val < 16; omega
  exact u16_first_d0_impossible hq _ _ ht hh hd
 | spill _ _ _=>omega
 | fast _ _ _ _=>omega
 | mixed _ _ _ _ _=>omega
 | two _ _ _ _ _ _=>omega
 | deep _ _ _ _ _ _=>omega
theorem u16_col28_zero (β : Books) (y : Target) (p : Position) (hu : stratum p = .u16)
  (q : Nat) (hq : q ≤ 20) :
  column (law β y p) q 28=0:=by
 rw [column,event_layout β y p q (fun H t=>Extra H t∧Assigned H t 28)]
 apply Mean.empty
 intro x ⟨_,_,_,hcase⟩
 generalize hc : (28 : Nat) = c' at hcase
 cases hcase with
 | root d hd =>
  have hd1 : d=1:=by omega
  subst hd1
  have ho : owners p=16:=by have:=(shape_slot p).2; rw [hu] at this; exact this
  have ht : (mark (pinned β) (target x)).owner < 16:=by
   have:=(x.1 0).1.isLt; change (x.1 0).1.val < 16; omega
  have hh : ∀ j,(marks (pinned β) (rest x) j).owner < 16:=by
   intro j; have:=(x.1 j.succ).1.isLt; change (x.1 j.succ).1.val < 16; omega
  exact u16_first_d1_impossible hq _ _ ht hh hd
 | spill _ _ _=>omega
 | fast _ _ _ _=>omega
 | mixed _ _ _ _ _=>omega
 | two _ _ _ _ _ _=>omega
 | deep _ _ _ _ _ _=>omega
theorem colUpper_u16_17_27 : colUpper .u16 17 27=0:=by
 unfold colUpper; decide +kernel
theorem colUpper_u16_17_28 : colUpper .u16 17 28=0:=by
 unfold colUpper; decide +kernel
theorem u16_q17_col27_le_colUpper (β : Books) (y : Target) (p : Position)
  (hu : stratum p = .u16) :
  column (law β y p) 17 27 ≤ colUpper .u16 17 27:=by
 rw [u16_col27_zero β y p hu 17 (by decide),colUpper_u16_17_27]
 exact Rat.le_refl
theorem u16_q17_col28_le_colUpper (β : Books) (y : Target) (p : Position)
  (hu : stratum p = .u16) :
  column (law β y p) 17 28 ≤ colUpper .u16 17 28:=by
 rw [u16_col28_zero β y p hu 17 (by decide),colUpper_u16_17_28]
 exact Rat.le_refl
end A156.U16Q17
end
end
section
namespace A156.U16Q17.Col29
open A156.Partition A156.Tail A156.C4 A156.Accepted A156.Sampling A156.Three
 A156.Two A156.Geometry A156.U16Q17
theorem mod_2053_add_cancel {A a b : Nat} (ha : a < 2053) (hb : b < 2053)
    (h : (A + a) % 2053=(A + b) % 2053) : a=b:=by
  have hA:=Nat.mod_lt A (by decide : 0 < 2053)
  rw [Nat.add_mod A a,Nat.add_mod A b,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h
  have h1 : (A % 2053 + a) % 2053 =
      if A % 2053 + a < 2053 then A % 2053 + a else A % 2053 + a - 2053:=by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  have h2 : (A % 2053 + b) % 2053 =
      if A % 2053 + b < 2053 then A % 2053 + b else A % 2053 + b - 2053:=by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [h1,h2] at h
  split at h <;> split at h <;> omega
theorem mod_2053_mul2_cancel {x y : Nat} (hx : x < 2053) (hy : y < 2053)
    (h : (2 * x) % 2053=(2 * y) % 2053) : x=y:=by
  have h1 : (1027 * ((2 * x) % 2053)) % 2053=(1027 * ((2 * y) % 2053)) % 2053 :=
    congrArg (fun u=>(1027 * u) % 2053) h
  rw [Nat.mul_mod_mod,Nat.mul_mod_mod,← Nat.mul_assoc,← Nat.mul_assoc,
    show 1027 * 2=2053 + 1 by decide,Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.one_mul,
    Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h1
  exact h1
theorem mark_site_shift (m : Mark) (e : Nat) :
   ∀ g : Nat,∃ p < 2 ^ g,m.site (e + g)=(2 ^ g * m.site e + p) % 2053
 | 0 => ⟨0, by decide, by
     simp only [Nat.add_zero,Nat.pow_zero,Nat.one_mul]
     exact (Nat.mod_eq_of_lt (m.bounded e)).symm⟩
 | g + 1=>by
     obtain ⟨p,hp,hsite⟩:=mark_site_shift m e g
     let b:=(m.path (e + g)).val
     have hb : b < 2:=(m.path (e + g)).isLt
     refine ⟨2 * p + b,?_,?_⟩
     · rw [Nat.pow_succ]; omega
     · rw [← Nat.add_assoc,m.follow (e + g)]
       unfold normalized
       rw [hsite,← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,
         Nat.mul_add,← Nat.mul_assoc,← Nat.pow_succ',Nat.add_assoc]
theorem mark_site_walk (m : Mark) (e : Nat) :
  ∃ p < 2 ^ e,m.site e=(2 ^ e * m.site 0 + p) % 2053:=by
 simpa only [Nat.zero_add] using mark_site_shift m 0 e
theorem mark_sib_walk (m : Mark) (r : Nat) :
   ∃ q < 2 ^ (r + 1),sib m r=(2 ^ (r + 1) * m.site 0 + q) % 2053:=by
 obtain ⟨p,hp,hsite⟩:=mark_site_walk m r
 let b:=1 - (m.path r).val
 have hb : b < 2:=by have:=(m.path r).isLt; omega
 refine ⟨2 * p + b,?_,?_⟩
 · rw [Nat.pow_succ]; omega
 · unfold sib
   rw [hsite,← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,
     Nat.mul_add,← Nat.mul_assoc,← Nat.pow_succ',Nat.add_assoc]
theorem mark_sib_shift (m : Mark) {r r' : Nat} (hlt : r < r') :
    ∃ z < 2 ^ (r' - r), sib m r' = (2 ^ (r' - r) * m.site (r + 1) + z) % 2053 := by
  have heq : r' = (r + 1) + (r' - r - 1) := by omega
  obtain ⟨p, hp, hsite⟩ := mark_site_shift m (r + 1) (r' - r - 1)
  rw [← heq] at hsite
  let b:=1 - (m.path r').val
  have hb : b < 2:=by have:=(m.path r').isLt; omega
  have hpow : 2 * 2 ^ (r' - r - 1) = 2 ^ (r' - r) := by
    rw [← Nat.pow_succ', show (r' - r - 1).succ = r' - r by omega]
  refine ⟨2 * p + b,?_,?_⟩
  · omega
  · unfold sib
    rw [hsite,← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,
      Nat.mul_add,← Nat.mul_assoc,hpow,Nat.add_assoc]
def winBase2 (t : Mark) : Nat :=
 64 * t.owner + A156.Partition.other t.leaf 2 * 8
theorem other2_lt_8 (l : Fin 64) : A156.Partition.other l 2 < 8:=by
 unfold A156.Partition.other branch
 have hl : l.val < 64:=l.isLt
 split <;> omega
theorem reserved_history_exists {q : Nat} (H : Tape q) (t : Mark) (hf : First H t 2) :
    ∃ a : Fin q,(H a).owner=t.owner:=by
  rcases hf.2.2.1 0 (by decide) with ⟨a,ha,_⟩ | ⟨a,ha,_,_⟩
  · exact ⟨a,ha⟩
  · exact ⟨a,ha⟩
theorem reserved_no_early_hit {q : Nat} (H : Tape q) (t : Mark)
    (ht : t.owner < 16) (hno : ¬ Occupied H t 2)
    (a : Fin q) (ha : (H a).owner=t.owner)
    {r k : Nat} (hr : r ≤ 4) (hk : k < 2 ^ (r + 4)) :
    sib (H a) r ≠ nodeSite (winBase2 t) (r + 1) k:=by
  intro heq
  obtain ⟨qa,hqa,hsib⟩:=mark_sib_walk (H a) r
  have ha_lt : 64 * t.owner + (H a).leaf.val < 2053:=by
    have:=(H a).leaf.isLt; omega
  have ha0 : (H a).site 0=64 * t.owner + (H a).leaf.val:=by
    rw [(H a).start,ha]
    exact Nat.mod_eq_of_lt ha_lt
  rw [hsib,ha0] at heq
  unfold nodeSite winBase2 at heq
  rw [Nat.mul_add,Nat.mul_add,Nat.add_assoc,Nat.add_assoc] at heq
  have hpow_le : 2 ^ (r + 1) ≤ 32:=by
    have : r=0∨r=1∨r=2∨r=3∨r=4:=by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  have hpow4 : 2 ^ (r + 4)=8 * 2 ^ (r + 1):=by
    rw [show r + 4=(r + 1) + 3 by omega,Nat.pow_add,show (2 ^ 3 : Nat)=8 by decide,Nat.mul_comm]
  have hA_lt : 2 ^ (r + 1) * (H a).leaf.val + qa < 2053:=by
    have hlf : (H a).leaf.val ≤ 63:=by have:=(H a).leaf.isLt; omega
    have hmul : 2 ^ (r + 1) * (H a).leaf.val ≤ 2 ^ (r + 1) * 63:=Nat.mul_le_mul_left _ hlf
    omega
  have hB_lt : 2 ^ (r + 1) * (A156.Partition.other t.leaf 2 * 8) + k < 2053:=by
    have hoth : A156.Partition.other t.leaf 2 ≤ 7:=by have:=other2_lt_8 t.leaf; omega
    have hmul : 2 ^ (r + 1) * (A156.Partition.other t.leaf 2 * 8) ≤ 2 ^ (r + 1) * 56 :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hAB : 2 ^ (r + 1) * (H a).leaf.val + qa =
      2 ^ (r + 1) * (A156.Partition.other t.leaf 2 * 8) + k :=
    mod_2053_add_cancel hA_lt hB_lt heq
  have hpos : 0 < 2 ^ (r + 4):=Nat.two_pow_pos _
  have hdiv_eq:=congrArg (· / 2 ^ (r + 4)) hAB
  have hdiv_lhs : (2 ^ (r + 1) * (H a).leaf.val + qa) / 2 ^ (r + 4)=(H a).leaf.val / 8:=by
    rw [hpow4,Nat.mul_comm 8 (2 ^ (r + 1)),← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt hqa,Nat.add_zero]
  have hdiv_rhs : (2 ^ (r + 1) * (A156.Partition.other t.leaf 2 * 8) + k) / 2 ^ (r + 4) =
      A156.Partition.other t.leaf 2:=by
    have hre : 2 ^ (r + 1) * (A156.Partition.other t.leaf 2 * 8) =
        2 ^ (r + 4) * A156.Partition.other t.leaf 2:=by
      rw [hpow4]; ac_rfl
    rw [hre,Nat.mul_add_div hpos,Nat.div_eq_of_lt hk,Nat.add_zero]
  rw [hdiv_lhs,hdiv_rhs] at hdiv_eq
  have hw : window t.leaf 2 (H a).leaf :=
    (window_iff (by decide : 2 < 6) t.leaf (H a).leaf).mpr hdiv_eq
  exact hno ⟨a,ha,hw⟩
def cellCovFrom {q : Nat} (H : Tape q) (x₀ m s : Nat) (j : Fin q) (w : Nat) : Prop :=
  (∃ r,s ≤ r∧r < 38 ∧
    sib (H j) r=nodeSite x₀ (r + 1) (m * 2 ^ (r - 1) + w / 2 ^ (37 - r))) ∨
  (H j).site 38=nodeSite x₀ 38 (m * 2 ^ 36 + w)
private theorem cell_single_date_bound {q : Nat} (H : Tape q) (x₀ m r Ncell : Nat)
    (hN : Ncell=2 ^ 36) (hr1 : 2 ≤ r) (hr2 : r < 38) (j : Fin q) :
    2053 * natCount (fun w =>
      sib (H j) r=nodeSite x₀ (r + 1) (m * 2 ^ (r - 1) + w / 2 ^ (37 - r))) Ncell ≤
    2053 * 2 ^ (37 - r) + Ncell:=by
  have hsplit : Ncell=2 ^ (r - 1) * 2 ^ (37 - r):=by
    rw [hN,← Nat.pow_add,show r - 1 + (37 - r)=36 by omega]
  have hpred : (fun w=>sib (H j) r=nodeSite x₀ (r + 1) (m * 2 ^ (r - 1) + w / 2 ^ (37 - r))) =
      fun w=>((2 ^ (r + 1) * x₀ + m * 2 ^ (r - 1)) + w / 2 ^ (37 - r)) % 2053=sib (H j) r:=by
    funext w; unfold nodeSite; rw [Nat.add_assoc]; exact propext eq_comm
  rw [hpred,hsplit,
    natCount_div_pow (fun u=>((2 ^ (r + 1) * x₀ + m * 2 ^ (r - 1)) + u) % 2053=sib (H j) r)
      (2 ^ (r - 1)) (37 - r)]
  have hmod:=natCount_mod_2053_le (2 ^ (r + 1) * x₀ + m * 2 ^ (r - 1)) (2 ^ (r - 1)) (sib (H j) r)
  have hmul:=Nat.mul_le_mul_right (2 ^ (37 - r)) hmod
  rw [Nat.mul_assoc,Nat.add_mul] at hmul
  have h2052 : 2052 * 2 ^ (37 - r) ≤ 2053 * 2 ^ (37 - r):=Nat.mul_le_mul_right _ (by decide)
  omega
private theorem cell_bottom_bound {q : Nat} (H : Tape q) (x₀ m Ncell : Nat) (j : Fin q) :
    2053 * natCount (fun w=>(H j).site 38=nodeSite x₀ 38 (m * 2 ^ 36 + w)) Ncell ≤
    2053 + Ncell:=by
  have hpred : (fun w=>(H j).site 38=nodeSite x₀ 38 (m * 2 ^ 36 + w)) =
      fun w=>((2 ^ 38 * x₀ + m * 2 ^ 36) + w) % 2053=(H j).site 38:=by
    funext w; unfold nodeSite; rw [Nat.add_assoc]; exact propext eq_comm
  rw [hpred]
  have hmod:=natCount_mod_2053_le (2 ^ 38 * x₀ + m * 2 ^ 36) Ncell ((H j).site 38)
  omega
theorem per_history_cell_bound {q : Nat} (H : Tape q) (x₀ m Ncell : Nat)
    (hN : Ncell=2 ^ 36) (j : Fin q) :
    ∀ k s,2 ≤ s→ s + k=38→
      2053 * natCount (cellCovFrom H x₀ m s j) Ncell ≤
        2053 * 2 ^ k + (k + 1) * Ncell
  | 0,s,_,hsk=>by
      have hs : s=38:=by omega
      subst hs
      have hmono : natCount (cellCovFrom H x₀ m 38 j) Ncell ≤
          natCount (fun w=>(H j).site 38=nodeSite x₀ 38 (m * 2 ^ 36 + w)) Ncell:=by
        apply natCount_mono
        intro w _ hw
        rcases hw with ⟨r,hr1,hr2,_⟩ | hbot
        · omega
        · exact hbot
      have hbot:=cell_bottom_bound H x₀ m Ncell j
      have h1:=Nat.mul_le_mul_left 2053 hmono
      simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_add,Nat.one_mul]
      omega
  | k + 1,s,hs,hsk=>by
      have hcov : ∀ w < Ncell,cellCovFrom H x₀ m s j w→
          (sib (H j) s=nodeSite x₀ (s + 1) (m * 2 ^ (s - 1) + w / 2 ^ (37 - s))) ∨
          cellCovFrom H x₀ m (s + 1) j w:=by
        intro w _ hw
        rcases hw with ⟨r,hr1,hr2,he⟩ | hbot
        · by_cases hrs : r=s
          · subst hrs; exact .inl he
          · exact .inr (.inl ⟨r,by omega,hr2,he⟩)
        · exact .inr (.inr hbot)
      have h1:=natCount_mono hcov
      have h2:=natCount_or_le
        (fun w=>sib (H j) s=nodeSite x₀ (s + 1) (m * 2 ^ (s - 1) + w / 2 ^ (37 - s)))
        (cellCovFrom H x₀ m (s + 1) j) Ncell
      have hstep:=cell_single_date_bound H x₀ m s Ncell hN hs (by omega) j
      have hih:=per_history_cell_bound H x₀ m Ncell hN j k (s + 1) (by omega) (by omega)
      have hstep' : 2053 * natCount (fun w =>
          sib (H j) s=nodeSite x₀ (s + 1) (m * 2 ^ (s - 1) + w / 2 ^ (37 - s))) Ncell ≤
          2053 * 2 ^ k + Ncell:=by
        have hpeq : 2 ^ (37 - s)=2 ^ k:=congrArg (2 ^ ·) (by omega)
        exact Nat.le_trans hstep (Nat.add_le_add_right (Nat.mul_le_mul_left 2053 (Nat.le_of_eq hpeq)) Ncell)
      have hle:=Nat.mul_le_mul_left 2053 (Nat.le_trans h1 h2)
      rw [Nat.mul_add] at hle
      have hpow2 : 2 ^ (k + 1)=2 ^ k + 2 ^ k:=by rw [Nat.pow_succ]; omega
      have hmul_k : (k + 1 + 1) * Ncell=Ncell + (k + 1) * Ncell:=by
        rw [Nat.add_comm (k + 1) 1,Nat.add_mul,Nat.one_mul]
      rw [hpow2,Nat.mul_add,hmul_k]
      omega
def earlyCellHit {q : Nat} (H : Tape q) (x₀ m : Nat) (j : Fin q) : Prop :=
  ∃ r,1 ≤ r∧r ≤ 6 ∧ ∃ k,k < 2 ^ (r + 4)∧k / 2 ^ (r - 1)=m ∧
    sib (H j) r=nodeSite x₀ (r + 1) k
theorem cell_has_unreserved_early_hit {q : Nat} (hq : q ≤ 17) (H : Tape q) (t : Mark)
    (ht : t.owner < 16) (hh : ∀ j,(H j).owner < 16)
    (hf : First H t 2) (a : Fin q) (ha : (H a).owner=t.owner)
    {m : Nat} (hm : m < 32) :
    ∃ j : Fin q,j ≠ a∧earlyCellHit H (winBase2 t) m j:=by
  classical
  apply Classical.byContradiction
  intro hnone
  have hno_unres : ∀ j : Fin q,j ≠ a→ ¬ earlyCellHit H (winBase2 t) m j :=
    fun j hj hit=>hnone ⟨j,hj,hit⟩
  have hmain : ∀ Ncell : Nat,Ncell=2 ^ 36→ False:=by
    intro Ncell hN
    have hcover : ∀ w < Ncell,
        ∃ j : Fin q,
          if j=a then cellCovFrom H (winBase2 t) m 5 a w
          else cellCovFrom H (winBase2 t) m 7 j w:=by
      intro w hw
      have hL_lt : m * 2 ^ 36 + w < 2 ^ ((5 - 2) + 38):=by
        have h41 : 2 ^ ((5 - 2) + 38)=32 * 2 ^ 36:=by
          rw [show (5 - 2) + 38=5 + 36 by decide,Nat.pow_add,show (2 ^ 5 : Nat)=32 by decide]
        rw [h41]; omega
      have hph := u16_whole_pathHit_from_1 H t ht hh (by decide) hf.2.2.2.1 hf.2.2.2.2
        (m * 2 ^ 36 + w) hL_lt
      rcases hph with ⟨r,hr1,hr2,⟨j,hj⟩⟩ | ⟨j,hj⟩
      · have hdiv_L : (m * 2 ^ 36 + w) / 2 ^ (38 - (r + 1)) =
            m * 2 ^ (r - 1) + w / 2 ^ (37 - r):=by
          have hsub : 38 - (r + 1)=37 - r:=by omega
          have h36 : 2 ^ 36=2 ^ (37 - r) * 2 ^ (r - 1):=by
            rw [← Nat.pow_add,show 37 - r + (r - 1)=36 by omega]
          rw [hsub,h36,← Nat.mul_assoc,Nat.mul_comm m (2 ^ (37 - r)),Nat.mul_assoc,
            Nat.mul_add_div (Nat.two_pow_pos _)]
        have hk_lt : m * 2 ^ (r - 1) + w / 2 ^ (37 - r) < 2 ^ (r + 4):=by
          have hdiv_w : w / 2 ^ (37 - r) < 2 ^ (r - 1):=by
            refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ?_
            rw [← Nat.pow_add,show r - 1 + (37 - r)=36 by omega]; omega
          have hpow : 2 ^ (r + 4)=32 * 2 ^ (r - 1):=by
            rw [show r + 4=5 + (r - 1) by omega,Nat.pow_add,show (2 ^ 5 : Nat)=32 by decide]
          rw [hpow]
          have hmul : m * 2 ^ (r - 1) + 2 ^ (r - 1) ≤ 32 * 2 ^ (r - 1):=by
            rw [show m * 2 ^ (r - 1) + 2 ^ (r - 1)=(m + 1) * 2 ^ (r - 1) by
              rw [Nat.add_mul,Nat.one_mul]]
            exact Nat.mul_le_mul_right _ (by omega)
          omega
        have hk_div : (m * 2 ^ (r - 1) + w / 2 ^ (37 - r)) / 2 ^ (r - 1)=m:=by
          have hdiv_w : w / 2 ^ (37 - r) < 2 ^ (r - 1):=by
            refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ?_
            rw [← Nat.pow_add,show r - 1 + (37 - r)=36 by omega]; omega
          rw [Nat.mul_comm m (2 ^ (r - 1)),Nat.mul_add_div (Nat.two_pow_pos _),
            Nat.div_eq_of_lt hdiv_w,Nat.add_zero]
        have hsib_eq : sib (H j) r=nodeSite (winBase2 t) (r + 1)
            (m * 2 ^ (r - 1) + w / 2 ^ (37 - r)):=by
          simpa only [winBase2,hdiv_L] using hj
        refine ⟨j,?_⟩
        by_cases hja : j=a
        · rw [if_pos hja]
          have hsib_a : sib (H a) r=nodeSite (winBase2 t) (r + 1)
              (m * 2 ^ (r - 1) + w / 2 ^ (37 - r)):=hja ▸ hsib_eq
          have hge5 : 5 ≤ r:=by
            apply Classical.byContradiction
            intro hlt5
            exact reserved_no_early_hit H t ht hf.2.2.2.1 a ha (by omega) hk_lt hsib_a
          exact .inl ⟨r,hge5,hr2,hsib_a⟩
        · rw [if_neg hja]
          have hge7 : 7 ≤ r:=by
            apply Classical.byContradiction
            intro hlt7
            exact hno_unres j hja ⟨r,hr1,by omega,_,hk_lt,hk_div,hsib_eq⟩
          exact .inl ⟨r,hge7,hr2,hsib_eq⟩
      · refine ⟨j,?_⟩
        by_cases hja : j=a
        · subst hja; rw [if_pos rfl]; exact .inr (by simpa only [winBase2] using hj)
        · rw [if_neg hja]; exact .inr (by simpa only [winBase2] using hj)
    have hfull : natCount (fun _=>True) Ncell=Ncell:=natCount_true Ncell
    have hcov_le:=natCount_mono (P:=fun _=>True) (fun w hw _=>hcover w hw)
    rw [hfull] at hcov_le
    let f : Fin q → Nat → Prop := fun j w =>
      if j=a then cellCovFrom H (winBase2 t) m 5 a w
      else cellCovFrom H (winBase2 t) m 7 j w
    have hsum_le : Ncell ≤ natSum (fun r=>if hr : r < q then natCount (f ⟨r,hr⟩) Ncell else 0) q :=
      Nat.le_trans hcov_le (natCount_exists_fin_le f Ncell)
    have hmul_sum : ∀ k,k ≤ q→
        2053 * natSum (fun r=>if hr : r < q then natCount (f ⟨r,hr⟩) Ncell else 0) k ≤
        (if a.val < k then
          (2053 * 2 ^ 33 + 34 * Ncell) + (k - 1) * (2053 * 2 ^ 31 + 32 * Ncell)
        else k * (2053 * 2 ^ 31 + 32 * Ncell)):=by
      intro k hk
      induction k with
      | zero=>simp [natSum]
      | succ k ihk =>
        have hklt : k < q:=by omega
        rw [natSum,dif_pos hklt,Nat.mul_add]
        have hih:=ihk (by omega)
        by_cases hka : k=a.val
        · have heq_fin : (⟨k,hklt⟩ : Fin q)=a:=Fin.ext hka
          have hfa : f ⟨k,hklt⟩=cellCovFrom H (winBase2 t) m 5 a:=by
            simp only [f,heq_fin,ite_true]
          have hcell5:=per_history_cell_bound H (winBase2 t) m Ncell hN a 33 5 (by decide) (by decide)
          rw [hfa]
          rw [if_neg (by omega : ¬ a.val < k)] at hih
          rw [if_pos (by omega : a.val < k + 1),show k + 1 - 1=k by omega]
          omega
        · have hne_fin : (⟨k,hklt⟩ : Fin q) ≠ a:=fun h=>hka (congrArg Fin.val h)
          have hfj : f ⟨k,hklt⟩=cellCovFrom H (winBase2 t) m 7 ⟨k,hklt⟩:=by
            simp only [f,if_neg hne_fin]
          have hcell7:=per_history_cell_bound H (winBase2 t) m Ncell hN ⟨k,hklt⟩ 31 7
            (by decide) (by decide)
          rw [hfj]
          by_cases hlt : a.val < k
          · rw [if_pos hlt] at hih
            rw [if_pos (by omega : a.val < k + 1)]
            have hstep : (k + 1 - 1) * (2053 * 2 ^ 31 + 32 * Ncell) =
                (k - 1) * (2053 * 2 ^ 31 + 32 * Ncell) + (2053 * 2 ^ 31 + 32 * Ncell):=by
              rw [show k + 1 - 1=(k - 1) + 1 by omega,Nat.add_mul,Nat.one_mul]
            rw [hstep]
            omega
          · rw [if_neg hlt] at hih
            rw [if_neg (by omega : ¬ a.val < k + 1),Nat.succ_mul k]
            omega
    have hq_bound:=Nat.le_trans (Nat.mul_le_mul_left 2053 hsum_le) (hmul_sum q (Nat.le_refl q))
    rw [if_pos a.isLt] at hq_bound
    have hq16 : q - 1 ≤ 16:=by omega
    have hmono16:=Nat.mul_le_mul_right (2053 * 2 ^ 31 + 32 * Ncell) hq16
    have hfinal : 2053 * Ncell ≤
        (2053 * 2 ^ 33 + 34 * Ncell) + 16 * (2053 * 2 ^ 31 + 32 * Ncell) :=
      Nat.le_trans hq_bound (Nat.add_le_add_left hmono16 _)
    have hN31 : Ncell=32 * 2 ^ 31:=by
      rw [hN,show (36 : Nat)=5 + 31 by decide,Nat.pow_add,show (2 ^ 5 : Nat)=32 by decide]
    have h33 : 2 ^ 33=4 * 2 ^ 31:=by
      rw [show (33 : Nat)=2 + 31 by decide,Nat.pow_add,show (2 ^ 2 : Nat)=4 by decide]
    rw [hN31,h33] at hfinal
    have hpos31 : 0 < 2 ^ 31:=Nat.two_pow_pos 31
    have hcontra : 58532 * 2 ^ 31 < 65696 * 2 ^ 31 :=
      Nat.mul_lt_mul_of_pos_right (by decide) hpos31
    have hlhs : 2053 * (32 * 2 ^ 31)=65696 * 2 ^ 31:=by
      rw [← Nat.mul_assoc,show 2053 * 32=65696 by decide]
    have hrhs : (2053 * (4 * 2 ^ 31) + 34 * (32 * 2 ^ 31)) +
        16 * (2053 * 2 ^ 31 + 32 * (32 * 2 ^ 31))=58532 * 2 ^ 31:=by
      have h1 : 2053 * (4 * 2 ^ 31)=8212 * 2 ^ 31:=by
        rw [← Nat.mul_assoc,show 2053 * 4=8212 by decide]
      have h2 : 34 * (32 * 2 ^ 31)=1088 * 2 ^ 31:=by
        rw [← Nat.mul_assoc,show 34 * 32=1088 by decide]
      have h3 : 32 * (32 * 2 ^ 31)=1024 * 2 ^ 31:=by
        rw [← Nat.mul_assoc,show 32 * 32=1024 by decide]
      rw [h1,h2,h3,← Nat.add_mul,← Nat.add_mul,← Nat.mul_assoc,← Nat.add_mul]
    rw [hlhs,hrhs] at hfinal
    omega
  exact hmain (2 ^ 36) rfl
def earlyHitAt {q : Nat} (H : Tape q) (x₀ : Nat) (j : Fin q) (r k : Nat) : Prop :=
  1 ≤ r∧r ≤ 6∧k < 2 ^ (r + 4)∧sib (H j) r=nodeSite x₀ (r + 1) k
theorem earlyHit_unique_k {q : Nat} {H : Tape q} {x₀ : Nat} {j : Fin q} {r k₁ k₂ : Nat}
    (h1 : earlyHitAt H x₀ j r k₁) (h2 : earlyHitAt H x₀ j r k₂) : k₁ = k₂ := by
  have hr6 : r ≤ 6:=h1.2.1
  have hk_le : 2 ^ (r + 4) ≤ 2 ^ 10:=Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have h10 : (2 ^ 10 : Nat)=1024:=by decide
  have hk1 : k₁ < 2053:=by have:=h1.2.2.1; omega
  have hk2 : k₂ < 2053:=by have:=h2.2.2.1; omega
  have heq : nodeSite x₀ (r + 1) k₁ = nodeSite x₀ (r + 1) k₂ := h1.2.2.2.symm.trans h2.2.2.2
  exact mod_2053_add_cancel hk1 hk2 heq
theorem earlyHit_later_cell {q : Nat} {H : Tape q} {x₀ : Nat} {j : Fin q}
    {r k r' k' : Nat} (h1 : earlyHitAt H x₀ j r k) (h2 : earlyHitAt H x₀ j r' k')
    (hlt : r < r') :
    if ((H j).path r).val=1 then
      k' / 2 ^ (r' - 1) = (k + 1) / 2 ^ (r - 1)
    else
      1 ≤ k ∧ k' / 2 ^ (r' - 1) = (k - 1) / 2 ^ (r - 1) := by
  let g := r' - r
  have hr1 : 1 ≤ r:=h1.1
  have hr'6 : r' ≤ 6 := h2.2.1
  have hg1 : 1 ≤ g:=by omega
  have hg5 : g ≤ 5:=by omega
  have hg_le : 2 ^ g ≤ 32:=by
    have:=Nat.pow_le_pow_right (by decide : 0 < 2) hg5
    have h25 : (2 ^ 5 : Nat)=32:=by decide
    omega
  have hr'_le : 2 ^ (r' + 4) ≤ 1024 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r' + 4 ≤ 10)
    have h210 : (2 ^ 10 : Nat)=1024:=by decide
    omega
  have hpow_g : 2 ^ g * 2 ^ (r + 1) = 2 ^ (r' + 1) := by
    rw [← Nat.pow_add, show g + (r + 1) = r' + 1 by omega]
  have hpow_cell : 2 ^ g * 2 ^ (r - 1) = 2 ^ (r' - 1) := by
    rw [← Nat.pow_add, show g + (r - 1) = r' - 1 by omega]
  have hpow_k : 2 ^ g * 2 ^ (r + 4) = 2 ^ (r' + 4) := by
    rw [← Nat.pow_add, show g + (r + 4) = r' + 4 by omega]
  obtain ⟨z,hz,hsib'⟩:=mark_sib_shift (H j) hlt
  have hz_lt : z < 2 ^ g:=hz
  have hbp : ((H j).path r).val=0∨((H j).path r).val=1:=by
    have:=((H j).path r).isLt; omega
  rcases hbp with hb0 | hb1
  · rw [if_neg (by omega)]
    have hrel : ((H j).site (r + 1) + 1) % 2053=sib (H j) r:=by
      rw [(H j).follow r]
      unfold normalized sib
      rw [hb0,Nat.add_zero,show 1 - 0=1 by rfl,Nat.mod_add_mod]
    have hmul_rel : (2 ^ g * (H j).site (r + 1) + 2 ^ g) % 2053 =
        (2 ^ (r' + 1) * x₀ + 2 ^ g * k) % 2053 := by
      have h1' : (2 ^ g * ((H j).site (r + 1) + 1)) % 2053 = (2 ^ g * sib (H j) r) % 2053 := by
        rw [Nat.mul_mod (2 ^ g) ((H j).site (r + 1) + 1),hrel,Nat.mod_mul_mod]
      rw [Nat.mul_add,Nat.mul_one] at h1'
      rw [h1',h1.2.2.2]
      unfold nodeSite
      rw [Nat.mul_mod_mod,Nat.mul_add,← Nat.mul_assoc,hpow_g]
    have hshift_eq : (2 ^ (r' + 1) * x₀ + (2 ^ g * k + z)) % 2053 =
        (2 ^ (r' + 1) * x₀ + (k' + 2 ^ g)) % 2053 := by
      have hL : (sib (H j) r' + 2 ^ g) % 2053 =
          (2 ^ (r' + 1) * x₀ + (2 ^ g * k + z)) % 2053 := by
        rw [hsib',Nat.mod_add_mod,
          show 2 ^ g * (H j).site (r + 1) + z + 2 ^ g =
            (2 ^ g * (H j).site (r + 1) + 2 ^ g) + z by omega,
          ← Nat.mod_add_mod,hmul_rel,Nat.mod_add_mod,Nat.add_assoc]
      have hR : (sib (H j) r' + 2 ^ g) % 2053 =
          (2 ^ (r' + 1) * x₀ + (k' + 2 ^ g)) % 2053 := by
        rw [h2.2.2.2]
        unfold nodeSite
        rw [Nat.mod_add_mod,Nat.add_assoc]
      exact hL.symm.trans hR
    have hA_lt : 2 ^ g * k + z < 2053:=by
      have hkm : 2 ^ g * k < 2 ^ g * 2 ^ (r + 4):=Nat.mul_lt_mul_of_pos_left h1.2.2.1 (Nat.two_pow_pos _)
      rw [hpow_k] at hkm; omega
    have hB_lt : k' + 2 ^ g < 2053 := by have := h2.2.2.1; omega
    have hEq:=mod_2053_add_cancel hA_lt hB_lt hshift_eq
    have hk1 : 1 ≤ k:=by
      cases k with
      | zero=>simp at hEq; omega
      | succ _=>omega
    have hk'_eq : k' = 2 ^ g * (k - 1) + z := by
      have hsub : 2 ^ g * k=2 ^ g * (k - 1) + 2 ^ g:=by
        rw [← Nat.mul_succ,show (k - 1).succ=k by omega]
      omega
    refine ⟨hk1,?_⟩
    rw [hk'_eq,← hpow_cell,← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt hz,Nat.add_zero]
  · rw [if_pos hb1]
    have hrel : (H j).site (r + 1)=(sib (H j) r + 1) % 2053:=by
      rw [(H j).follow r]
      unfold normalized sib
      rw [hb1,show 1 - 1=0 by rfl,Nat.add_zero,Nat.mod_add_mod]
    have hsib_eq : (2 ^ (r' + 1) * x₀ + (2 ^ g * (k + 1) + z)) % 2053 =
        (2 ^ (r' + 1) * x₀ + k') % 2053 := by
      have hL : sib (H j) r' = (2 ^ (r' + 1) * x₀ + (2 ^ g * (k + 1) + z)) % 2053 := by
        rw [hsib',hrel,← Nat.mod_add_mod,Nat.mul_mod_mod,Nat.mod_add_mod,h1.2.2.2]
        unfold nodeSite
        rw [Nat.mul_add,Nat.mul_one,Nat.add_assoc,
          ← Nat.mod_add_mod (2 ^ (r' - r) * _), Nat.mul_mod_mod, Nat.mod_add_mod]
        congr 1
        change 2 ^ g * (2 ^ (r + 1) * x₀ + k) + (2 ^ g + z) =
          2 ^ (r' + 1) * x₀ + (2 ^ g * (k + 1) + z)
        rw [Nat.mul_add,← Nat.mul_assoc,hpow_g,Nat.mul_add,Nat.mul_one]
        omega
      exact hL.symm.trans h2.2.2.2
    have hA_lt : 2 ^ g * (k + 1) + z < 2053:=by
      have hkm : 2 ^ g * (k + 1) ≤ 2 ^ g * 2 ^ (r + 4):=Nat.mul_le_mul_left _ h1.2.2.1
      rw [hpow_k] at hkm; omega
    have hB_lt : k' < 2053 := by have := h2.2.2.1; omega
    have hk'_eq:=mod_2053_add_cancel hA_lt hB_lt hsib_eq
    rw [← hk'_eq,← hpow_cell,← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt hz,Nat.add_zero]
private theorem exists_min_nat (P : Nat→ Prop) :
   ∀ n, (∃ r ≤ n, P r) → ∃ r, r ≤ n ∧ P r ∧ ∀ r', r' < r → ¬ P r'
 | 0,⟨r,hr,hP⟩=>by
     have hr0 : r=0:=by omega
     subst hr0
     exact ⟨0,Nat.le_refl 0,hP,fun _ h=>by omega⟩
 | n + 1,hex=>by
     classical
     by_cases hprev : ∃ r ≤ n,P r
     · obtain ⟨r,hr,hP,hmin⟩:=exists_min_nat P n hprev
       exact ⟨r,by omega,hP,hmin⟩
     · obtain ⟨r,hr,hP⟩:=hex
       have hrn : r=n + 1:=by
         apply Classical.byContradiction
         intro hne
         exact hprev ⟨r,by omega,hP⟩
       subst hrn
       exact ⟨n + 1, Nat.le_refl _, hP, fun r' hr' hP' => hprev ⟨r', by omega, hP'⟩⟩
private theorem div_adj_of_succ (k d : Nat) (hd : 0 < d) :
  (k + 1) / d=k / d∨(k + 1) / d=k / d + 1:=by
 have h1 : k / d ≤ (k + 1) / d:=Nat.div_le_div_right (Nat.le_succ k)
 have h2 : (k + 1) / d ≤ (k + d) / d:=Nat.div_le_div_right (by omega)
 rw [Nat.add_div_right k hd] at h2
 omega
theorem earlyCellHit_at_most_two_adjacent {q : Nat} {H : Tape q} {x₀ : Nat} {j : Fin q} :
    (∀ m₁ m₂,earlyCellHit H x₀ m₁ j→ earlyCellHit H x₀ m₂ j→
      m₁ ≠ m₂ → m₁ + 1=m₂ ∨ m₂ + 1=m₁) ∧
    (∀ m₁ m₂ m₃,earlyCellHit H x₀ m₁ j→ earlyCellHit H x₀ m₂ j→ earlyCellHit H x₀ m₃ j→
      m₁ = m₂ ∨ m₁ = m₃ ∨ m₂ = m₃):=by
  have hpair : (∃ m,earlyCellHit H x₀ m j)→
      ∃ m₀ m₁,(m₁ = m₀ ∨ m₁ = m₀ + 1∨m₀ = m₁ + 1) ∧
        ∀ m,earlyCellHit H x₀ m j→ m=m₀ ∨ m=m₁ := by
    rintro ⟨m_any,r_any,hr1,hr6,k_any,hk_any,_,hsib_any⟩
    obtain ⟨r₀,hr₀6,⟨k₀,hhit₀⟩,hmin⟩ :=
      exists_min_nat (fun r => ∃ k,earlyHitAt H x₀ j r k) 6
        ⟨r_any,hr6,k_any,hr1,hr6,hk_any,hsib_any⟩
    let d:=2 ^ (r₀ - 1)
    have hd : 0 < d:=Nat.two_pow_pos _
    let m₀ := k₀ / d
    by_cases hb : ((H j).path r₀).val=1
    · refine ⟨m₀,(k₀ + 1) / d,?_,?_⟩
      · rcases div_adj_of_succ k₀ d hd with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · rintro m ⟨r,hr1',hr6',k,hk,hkm,hsib⟩
        have hge : r₀ ≤ r:=by
          classical
          apply Classical.byContradiction
          intro hlt
          exact hmin r (by omega) ⟨k,hr1',hr6',hk,hsib⟩
        by_cases heq : r=r₀
        · subst heq
          have hkk : k=k₀ := earlyHit_unique_k ⟨hr1',hr6',hk,hsib⟩ hhit₀
          subst hkk
          exact .inl hkm.symm
        · have hlat := earlyHit_later_cell hhit₀ ⟨hr1', hr6', hk, hsib⟩ (by omega)
          rw [if_pos hb] at hlat
          exact .inr (hkm.symm.trans hlat)
    · refine ⟨m₀,(k₀ - 1) / d,?_,?_⟩
      · cases k₀ with
        | zero=>exact .inl rfl
        | succ k₀' =>
          simp only [Nat.add_sub_cancel]
          rcases div_adj_of_succ k₀' d hd with h | h
          · exact .inl h.symm
          · exact .inr (.inr h)
      · rintro m ⟨r,hr1',hr6',k,hk,hkm,hsib⟩
        have hge : r₀ ≤ r:=by
          classical
          apply Classical.byContradiction
          intro hlt
          exact hmin r (by omega) ⟨k,hr1',hr6',hk,hsib⟩
        by_cases heq : r=r₀
        · subst heq
          have hkk : k=k₀ := earlyHit_unique_k ⟨hr1',hr6',hk,hsib⟩ hhit₀
          subst hkk
          exact .inl hkm.symm
        · have hlat := earlyHit_later_cell hhit₀ ⟨hr1', hr6', hk, hsib⟩ (by omega)
          rw [if_neg hb] at hlat
          exact .inr (hkm.symm.trans hlat.2)
  constructor
  · intro m₁ m₂ h1 h2 hne
    obtain ⟨a,b,hab,hall⟩:=hpair ⟨m₁,h1⟩
    rcases hall m₁ h1 with rfl | rfl <;> rcases hall m₂ h2 with rfl | rfl
    · exact absurd rfl hne
    · omega
    · omega
    · exact absurd rfl hne
  · intro m₁ m₂ m₃ h1 h2 h3
    obtain ⟨a,b,_,hall⟩:=hpair ⟨m₁,h1⟩
    rcases hall m₁ h1 with rfl | rfl <;>
      rcases hall m₂ h2 with rfl | rfl <;>
      rcases hall m₃ h3 with rfl | rfl <;> omega
theorem no_r1_hit_if_touches_pair {q : Nat} {H : Tape q} {t : Mark}
    (ht : t.owner < 16) (hh : ∀ j,(H j).owner < 16) (hno : ¬ Occupied H t 2)
    {j : Fin q} {c : Nat} (hc : c < 16)
    (h2c : earlyCellHit H (winBase2 t) (2 * c) j)
    (h2c1 : earlyCellHit H (winBase2 t) (2 * c + 1) j) :
    ∀ k < 32,sib (H j) 1 ≠ nodeSite (winBase2 t) 2 k:=by
  intro k hk hsib1
  have hhit1 : earlyHitAt H (winBase2 t) j 1 k:=⟨by decide,by decide,hk,hsib1⟩
  have hcell_forced : ∀ m,earlyCellHit H (winBase2 t) m j→
      m=k ∨
      (if ((H j).path 1).val=1 then m=k + 1 else 1 ≤ k∧m=k - 1):=by
    rintro m ⟨r,hr1,hr6,k',hk',hkm,hsib'⟩
    by_cases hr_eq : r=1
    · subst hr_eq
      have hkk : k' = k := earlyHit_unique_k ⟨hr1, hr6, hk', hsib'⟩ hhit1
      subst hkk
      simp only [Nat.sub_self,Nat.pow_zero,Nat.div_one] at hkm
      exact .inl hkm.symm
    · have hlat := earlyHit_later_cell hhit1 ⟨hr1, hr6, hk', hsib'⟩ (by omega)
      simp only [Nat.sub_self,Nat.pow_zero,Nat.div_one] at hlat
      right
      by_cases hb : ((H j).path 1).val=1
      · rw [if_pos hb] at hlat ⊢
        exact hkm.symm.trans hlat
      · rw [if_neg hb] at hlat ⊢
        exact ⟨hlat.1,hkm.symm.trans hlat.2⟩
  have hsite1 : (H j).site 1=nodeSite (winBase2 t) 1 c:=by
    have hmul2 : (2 * (H j).site 1) % 2053=(2 * nodeSite (winBase2 t) 1 c) % 2053:=by
      have hbp : ((H j).path 1).val=0∨((H j).path 1).val=1:=by
        have:=((H j).path 1).isLt; omega
      rcases hbp with hb0 | hb1
      · have hc1:=hcell_forced (2 * c) h2c
        have hc2:=hcell_forced (2 * c + 1) h2c1
        rw [if_neg (by omega)] at hc1 hc2
        have hk_eq : k=2 * c + 1:=by omega
        subst hk_eq
        unfold sib at hsib1
        rw [hb0,show 1 - 0=1 by rfl] at hsib1
        have hnode : nodeSite (winBase2 t) 2 (2 * c + 1) =
            (2 * nodeSite (winBase2 t) 1 c + 1) % 2053:=by
          simpa only [hi] using (nodeSite_hi (winBase2 t) 1 c).symm
        rw [hnode] at hsib1
        have hlt1:=Nat.mod_lt (2 * (H j).site 1) (by decide : 0 < 2053)
        have hlt2:=Nat.mod_lt (2 * nodeSite (winBase2 t) 1 c) (by decide : 0 < 2053)
        have hswap : (1 + (2 * (H j).site 1) % 2053) % 2053 =
            (1 + (2 * nodeSite (winBase2 t) 1 c) % 2053) % 2053:=by
          rw [Nat.add_comm 1,Nat.add_comm 1,Nat.mod_add_mod,Nat.mod_add_mod]
          exact hsib1
        exact mod_2053_add_cancel hlt1 hlt2 hswap
      · have hc1:=hcell_forced (2 * c) h2c
        have hc2:=hcell_forced (2 * c + 1) h2c1
        rw [if_pos hb1] at hc1 hc2
        have hk_eq : k=2 * c:=by omega
        subst hk_eq
        unfold sib at hsib1
        rw [hb1,show 1 - 1=0 by rfl,Nat.add_zero] at hsib1
        have hnode : nodeSite (winBase2 t) 2 (2 * c) =
            (2 * nodeSite (winBase2 t) 1 c) % 2053:=by
          simpa only [lo] using (nodeSite_lo (winBase2 t) 1 c).symm
        rw [hnode] at hsib1
        exact hsib1
    exact mod_2053_mul2_cancel ((H j).bounded 1) (Nat.mod_lt _ (by decide)) hmul2
  let l_off:=c / 2
  have hl_lt : A156.Partition.other t.leaf 2 * 8 + l_off < 64:=by
    have:=other2_lt_8 t.leaf; omega
  let l : Fin 64:=⟨A156.Partition.other t.leaf 2 * 8 + l_off,hl_lt⟩
  have hwl : window t.leaf 2 l:=by
    apply (window_iff (by decide : 2 < 6) t.leaf l).mpr
    unfold branch
    change (A156.Partition.other t.leaf 2 * 8 + l_off) / 8=A156.Partition.other t.leaf 2
    omega
  have hnd:=u16_no_date0_or_date1 H t ht hh hno hwl
  have hat : AtLeaf t l=(winBase2 t + l_off) % 2053:=by
    unfold AtLeaf winBase2
    congr 1; change 64 * t.owner + (A156.Partition.other t.leaf 2 * 8 + l_off)=_; omega
  have hparity : c=2 * l_off∨c=2 * l_off + 1:=by omega
  rcases hparity with hce | hco
  · have hlo_eq : lo (AtLeaf t l)=nodeSite (winBase2 t) 1 c:=by
      rw [hat,← nodeSite_zero,nodeSite_lo,hce]
    exact hnd.2.2.1 ⟨j,hsite1.trans hlo_eq.symm⟩
  · have hhi_eq : hi (AtLeaf t l)=nodeSite (winBase2 t) 1 c:=by
      rw [hat,← nodeSite_zero,nodeSite_hi,hco]
    exact hnd.2.2.2.2 ⟨j,hsite1.trans hhi_eq.symm⟩
private theorem fin_pigeonhole : ∀ {n m : Nat},m < n→
    ∀ f : Fin n→ Fin m,∃ i₁ i₂ : Fin n,i₁ ≠ i₂ ∧ f i₁ = f i₂
  | 0,_,hlt,_=>by omega
  | _ + 1,0,_,f=>Fin.elim0 (f 0)
  | n + 1,m + 1,hlt,f=>by
      classical
      by_cases hhit : ∃ i : Fin n,f i.succ=f 0
      · obtain ⟨i,hi⟩:=hhit
        exact ⟨i.succ,0,Fin.succ_ne_zero i,hi⟩
      · let f' : Fin n → Fin m := fun i =>
          if hlt' : (f i.succ).val < (f 0).val then ⟨(f i.succ).val, by have := (f 0).isLt; omega⟩
          else ⟨(f i.succ).val - 1,by
            have hne : (f i.succ).val ≠ (f 0).val:=fun h=>hhit ⟨i,Fin.ext h⟩
            have:=(f i.succ).isLt; omega⟩
        obtain ⟨i₁,i₂,hne,heq⟩:=fin_pigeonhole (by omega : m < n) f'
        refine ⟨i₁.succ,i₂.succ,fun h=>hne (Fin.succ_inj.mp h),?_⟩
        have hval : (f' i₁).val = (f' i₂).val := congrArg Fin.val heq
        have hne1 : (f i₁.succ).val ≠ (f 0).val:=fun h=>hhit ⟨i₁,Fin.ext h⟩
        have hne2 : (f i₂.succ).val ≠ (f 0).val:=fun h=>hhit ⟨i₂,Fin.ext h⟩
        apply Fin.ext
        have h1' : (f' i₁).val = if (f i₁.succ).val < (f 0).val then (f i₁.succ).val else (f i₁.succ).val - 1 := by
          dsimp only [f']; split <;> rfl
        have h2' : (f' i₂).val = if (f i₂.succ).val < (f 0).val then (f i₂.succ).val else (f i₂.succ).val - 1 := by
          dsimp only [f']; split <;> rfl
        rw [h1',h2'] at hval
        split at hval <;> split at hval <;> omega
private theorem fin_inj_surj : ∀ {n : Nat} (g : Fin n→ Fin n),
    (∀ i j,g i=g j→ i=j)→ ∀ y : Fin n,∃ x : Fin n,g x=y
  | 0,_,_,y=>Fin.elim0 y
  | n + 1,g,hinj,y=>by
      classical
      by_cases hy : ∃ x : Fin (n + 1),g x=y
      · exact hy
      ·
        let f : Fin (n + 1) → Fin n := fun x =>
          if hlt : (g x).val < y.val then ⟨(g x).val,by have:=y.isLt; omega⟩
          else ⟨(g x).val - 1,by
            have hne : (g x).val ≠ y.val:=fun h=>hy ⟨x,Fin.ext h⟩
            have:=(g x).isLt; omega⟩
        obtain ⟨x₁,x₂,hne,heq⟩:=fin_pigeonhole (Nat.lt_succ_self n) f
        have hval : (f x₁).val=(f x₂).val:=congrArg Fin.val heq
        have hne1 : (g x₁).val ≠ y.val:=fun h=>hy ⟨x₁,Fin.ext h⟩
        have hne2 : (g x₂).val ≠ y.val:=fun h=>hy ⟨x₂,Fin.ext h⟩
        have hg_eq : g x₁ = g x₂ := by
          apply Fin.ext
          have h1' : (f x₁).val = if (g x₁).val < y.val then (g x₁).val else (g x₁).val - 1 := by
            dsimp only [f]; split <;> rfl
          have h2' : (f x₂).val = if (g x₂).val < y.val then (g x₂).val else (g x₂).val - 1 := by
            dsimp only [f]; split <;> rfl
          rw [h1',h2'] at hval
          split at hval <;> split at hval <;> omega
        exact absurd (hinj x₁ x₂ hg_eq) hne
def subset17 (c : Fin 16) (i : Fin 17) : Nat :=
 if i.val ≤ c.val then 2 * i.val else 2 * i.val - 1
theorem subset17_lt (c : Fin 16) (i : Fin 17) : subset17 c i < 32:=by
 unfold subset17; have:=c.isLt; have:=i.isLt; split <;> omega
theorem subset17_inj (c : Fin 16) {i₁ i₂ : Fin 17} (hne : i₁ ≠ i₂) :
    subset17 c i₁ ≠ subset17 c i₂ := by
  have hval : i₁.val ≠ i₂.val:=fun h=>hne (Fin.ext h)
  unfold subset17; split <;> split <;> omega
theorem subset17_unique_adj (c : Fin 16) {i₁ i₂ : Fin 17}
    (hadj : subset17 c i₁ + 1=subset17 c i₂) :
    subset17 c i₁ = 2 * c.val∧subset17 c i₂ = 2 * c.val + 1:=by
  unfold subset17 at hadj ⊢
  by_cases h1 : i₁.val ≤ c.val <;> by_cases h2 : i₂.val ≤ c.val <;>
    simp only [h1,h2,ite_true,ite_false] at hadj ⊢ <;> omega
theorem all_histories_no_r1_hit {q : Nat} (hq : q ≤ 17) (H : Tape q) (t : Mark)
    (ht : t.owner < 16) (hh : ∀ j,(H j).owner < 16) (hf : First H t 2) :
    ∀ (j : Fin q) (k : Nat),k < 32→ sib (H j) 1 ≠ nodeSite (winBase2 t) 2 k:=by
  classical
  obtain ⟨a,ha⟩:=reserved_history_exists H t hf
  have hq1 : 1 ≤ q:=Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)
  let toIdx (j : Fin q) (hja : j ≠ a) : Fin (q - 1) :=
    if hlt : j.val < a.val then ⟨j.val,by have:=a.isLt; omega⟩
    else ⟨j.val - 1,by
      have hne : j.val ≠ a.val:=fun h=>hja (Fin.ext h)
      have:=j.isLt; omega⟩
  have toIdx_inj : ∀ {j₁ j₂ : Fin q} (h1 : j₁ ≠ a) (h2 : j₂ ≠ a),
      toIdx j₁ h1=toIdx j₂ h2→ j₁ = j₂ := by
    intro j₁ j₂ h1 h2 heq
    have hval:=congrArg Fin.val heq
    have hne1 : j₁.val ≠ a.val:=fun h=>h1 (Fin.ext h)
    have hne2 : j₂.val ≠ a.val:=fun h=>h2 (Fin.ext h)
    apply Fin.ext
    have h1' : (toIdx j₁ h1).val = if j₁.val < a.val then j₁.val else j₁.val - 1 := by
      dsimp only [toIdx]; split <;> rfl
    have h2' : (toIdx j₂ h2).val = if j₂.val < a.val then j₂.val else j₂.val - 1 := by
      dsimp only [toIdx]; split <;> rfl
    rw [h1',h2'] at hval
    split at hval <;> split at hval <;> omega
  have hpair_hist : ∀ c : Fin 16,∃ j : Fin q,j ≠ a ∧
      earlyCellHit H (winBase2 t) (2 * c.val) j ∧
      earlyCellHit H (winBase2 t) (2 * c.val + 1) j:=by
    intro c
    have hex : ∀ i : Fin 17,∃ j : Fin q,j ≠ a∧earlyCellHit H (winBase2 t) (subset17 c i) j :=
      fun i=>cell_has_unreserved_early_hit hq H t ht hh hf a ha (subset17_lt c i)
    let pick : Fin 17→ Fin q:=fun i=>Classical.choose (hex i)
    have hpick : ∀ i : Fin 17,pick i ≠ a∧earlyCellHit H (winBase2 t) (subset17 c i) (pick i) :=
      fun i=>Classical.choose_spec (hex i)
    let f : Fin 17→ Fin (q - 1):=fun i=>toIdx (pick i) (hpick i).1
    obtain ⟨i₁,i₂,hne,hfeq⟩:=fin_pigeonhole (by omega : q - 1 < 17) f
    have hp_eq : pick i₁ = pick i₂ := toIdx_inj (hpick i₁).1 (hpick i₂).1 hfeq
    have hm_ne : subset17 c i₁ ≠ subset17 c i₂ := subset17_inj c hne
    have h1:=(hpick i₁).2
    have h2 : earlyCellHit H (winBase2 t) (subset17 c i₂) (pick i₁):=hp_eq ▸ (hpick i₂).2
    rcases earlyCellHit_at_most_two_adjacent.1 _ _ h1 h2 hm_ne with hadj | hadj
    · obtain ⟨e1,e2⟩:=subset17_unique_adj c hadj
      exact ⟨pick i₁,(hpick i₁).1,e1 ▸ h1,e2 ▸ h2⟩
    · obtain ⟨e1,e2⟩:=subset17_unique_adj c hadj
      exact ⟨pick i₁,(hpick i₁).1,e1 ▸ h2,e2 ▸ h1⟩
  let gHist : Fin 16→ Fin q:=fun c=>Classical.choose (hpair_hist c)
  have hgHist : ∀ c : Fin 16,gHist c ≠ a ∧
      earlyCellHit H (winBase2 t) (2 * c.val) (gHist c) ∧
      earlyCellHit H (winBase2 t) (2 * c.val + 1) (gHist c) :=
    fun c=>Classical.choose_spec (hpair_hist c)
  let gIdx : Fin 16→ Fin (q - 1):=fun c=>toIdx (gHist c) (hgHist c).1
  have hgIdx_inj : ∀ c₁ c₂ : Fin 16,gIdx c₁ = gIdx c₂ → c₁ = c₂ := by
    intro c₁ c₂ heq
    have hgh : gHist c₁ = gHist c₂ := toIdx_inj (hgHist c₁).1 (hgHist c₂).1 heq
    have h1:=(hgHist c₁).2.1
    have h2:=(hgHist c₁).2.2
    have h3 : earlyCellHit H (winBase2 t) (2 * c₂.val) (gHist c₁):=hgh ▸ (hgHist c₂).2.1
    rcases earlyCellHit_at_most_two_adjacent.2 _ _ _ h1 h2 h3 with h | h | h <;>
      exact Fin.ext (by omega)
  by_cases hq16 : q - 1 < 16
  · obtain ⟨c₁,c₂,hne,heq⟩:=fin_pigeonhole hq16 gIdx
    exact False.elim (hne (hgIdx_inj c₁ c₂ heq))
  · have hq17 : q - 1 = 16 := by omega
    intro j k hk
    by_cases hja : j=a
    · rw [hja]
      exact reserved_no_early_hit H t ht hf.2.2.2.1 a ha (by decide : (1 : Nat) ≤ 4) hk
    · let g16 : Fin 16 → Fin 16 := fun c => ⟨(gIdx c).val, by omega⟩
      have hg16_inj : ∀ c₁ c₂ : Fin 16,g16 c₁ = g16 c₂ → c₁ = c₂ :=
        fun c₁ c₂ h=>hgIdx_inj c₁ c₂ (Fin.ext (congrArg Fin.val h : (g16 c₁).val=(g16 c₂).val))
      obtain ⟨c,hc⟩:=fin_inj_surj g16 hg16_inj ⟨(toIdx j hja).val,by omega⟩
      have hidx_eq : gIdx c=toIdx j hja :=
        Fin.ext (congrArg Fin.val hc : (g16 c).val=(toIdx j hja).val)
      have hj_eq : gHist c=j:=toIdx_inj (hgHist c).1 hja hidx_eq
      have h2c : earlyCellHit H (winBase2 t) (2 * c.val) j:=hj_eq ▸ (hgHist c).2.1
      have h2c1 : earlyCellHit H (winBase2 t) (2 * c.val + 1) j:=hj_eq ▸ (hgHist c).2.2
      exact no_r1_hit_if_touches_pair ht hh hf.2.2.2.1 c.isLt h2c h2c1 k hk
def globCovFrom {q : Nat} (H : Tape q) (x₀ s : Nat) (j : Fin q) (L : Nat) : Prop :=
  (∃ r,s ≤ r∧r < 38∧sib (H j) r=nodeSite x₀ (r + 1) (L / 2 ^ (37 - r))) ∨
  (H j).site 38=nodeSite x₀ 38 L
private theorem glob_single_date_bound {q : Nat} (H : Tape q) (x₀ r Nall : Nat)
    (hN : Nall=2 ^ 41) (hr1 : 2 ≤ r) (hr2 : r < 38) (j : Fin q) :
    2053 * natCount (fun L=>sib (H j) r=nodeSite x₀ (r + 1) (L / 2 ^ (37 - r))) Nall ≤
    2053 * 2 ^ (37 - r) + Nall:=by
  have hsplit : Nall=2 ^ (r + 4) * 2 ^ (37 - r):=by
    rw [hN,← Nat.pow_add,show r + 4 + (37 - r)=41 by omega]
  have hpred : (fun L=>sib (H j) r=nodeSite x₀ (r + 1) (L / 2 ^ (37 - r))) =
      fun L=>(2 ^ (r + 1) * x₀ + L / 2 ^ (37 - r)) % 2053=sib (H j) r:=by
    funext L; unfold nodeSite; exact propext eq_comm
  rw [hpred,hsplit,
    natCount_div_pow (fun u=>(2 ^ (r + 1) * x₀ + u) % 2053=sib (H j) r)
      (2 ^ (r + 4)) (37 - r)]
  have hmod:=natCount_mod_2053_le (2 ^ (r + 1) * x₀) (2 ^ (r + 4)) (sib (H j) r)
  have hmul:=Nat.mul_le_mul_right (2 ^ (37 - r)) hmod
  rw [Nat.mul_assoc,Nat.add_mul] at hmul
  have h2052 : 2052 * 2 ^ (37 - r) ≤ 2053 * 2 ^ (37 - r):=Nat.mul_le_mul_right _ (by decide)
  omega
private theorem glob_bottom_bound {q : Nat} (H : Tape q) (x₀ Nall : Nat) (j : Fin q) :
    2053 * natCount (fun L=>(H j).site 38=nodeSite x₀ 38 L) Nall ≤ 2053 + Nall:=by
  have hpred : (fun L=>(H j).site 38=nodeSite x₀ 38 L) =
      fun L=>(2 ^ 38 * x₀ + L) % 2053=(H j).site 38:=by
    funext L; unfold nodeSite; exact propext eq_comm
  rw [hpred]
  have hmod:=natCount_mod_2053_le (2 ^ 38 * x₀) Nall ((H j).site 38)
  omega
theorem per_history_global_bound {q : Nat} (H : Tape q) (x₀ Nall : Nat)
    (hN : Nall=2 ^ 41) (j : Fin q) :
    ∀ k s,2 ≤ s→ s + k=38→
      2053 * natCount (globCovFrom H x₀ s j) Nall ≤
        2053 * 2 ^ k + (k + 1) * Nall
  | 0,s,_,hsk=>by
      have hs : s=38:=by omega
      subst hs
      have hmono : natCount (globCovFrom H x₀ 38 j) Nall ≤
          natCount (fun L=>(H j).site 38=nodeSite x₀ 38 L) Nall:=by
        apply natCount_mono
        intro L _ hL
        rcases hL with ⟨r,hr1,hr2,_⟩ | hbot
        · omega
        · exact hbot
      have hbot:=glob_bottom_bound H x₀ Nall j
      have h1:=Nat.mul_le_mul_left 2053 hmono
      simp only [Nat.pow_zero,Nat.mul_one,Nat.zero_add,Nat.one_mul]
      omega
  | k + 1,s,hs,hsk=>by
      have hcov : ∀ L < Nall,globCovFrom H x₀ s j L→
          (sib (H j) s=nodeSite x₀ (s + 1) (L / 2 ^ (37 - s))) ∨
          globCovFrom H x₀ (s + 1) j L:=by
        intro L _ hL
        rcases hL with ⟨r,hr1,hr2,he⟩ | hbot
        · by_cases hrs : r=s
          · subst hrs; exact .inl he
          · exact .inr (.inl ⟨r,by omega,hr2,he⟩)
        · exact .inr (.inr hbot)
      have h1:=natCount_mono hcov
      have h2:=natCount_or_le
        (fun L=>sib (H j) s=nodeSite x₀ (s + 1) (L / 2 ^ (37 - s)))
        (globCovFrom H x₀ (s + 1) j) Nall
      have hstep:=glob_single_date_bound H x₀ s Nall hN hs (by omega) j
      have hih:=per_history_global_bound H x₀ Nall hN j k (s + 1) (by omega) (by omega)
      have hstep' : 2053 * natCount (fun L =>
          sib (H j) s=nodeSite x₀ (s + 1) (L / 2 ^ (37 - s))) Nall ≤
          2053 * 2 ^ k + Nall:=by
        have hpeq : 2 ^ (37 - s)=2 ^ k:=congrArg (2 ^ ·) (by omega)
        exact Nat.le_trans hstep (Nat.add_le_add_right (Nat.mul_le_mul_left 2053 (Nat.le_of_eq hpeq)) Nall)
      have hle:=Nat.mul_le_mul_left 2053 (Nat.le_trans h1 h2)
      rw [Nat.mul_add] at hle
      have hpow2 : 2 ^ (k + 1)=2 ^ k + 2 ^ k:=by rw [Nat.pow_succ]; omega
      have hmul_k : (k + 1 + 1) * Nall=Nall + (k + 1) * Nall:=by
        rw [Nat.add_comm (k + 1) 1,Nat.add_mul,Nat.one_mul]
      rw [hpow2,Nat.mul_add,hmul_k]
      omega
theorem u16_first_d2_impossible {q : Nat} (hq : q ≤ 17) (H : Tape q) (t : Mark)
    (ht : t.owner < 16) (hh : ∀ j,(H j).owner < 16) (hf : First H t 2) : False:=by
  have hno_r1:=all_histories_no_r1_hit hq H t ht hh hf
  have hmain : ∀ Nall : Nat,Nall=2 ^ 41→ False:=by
    intro Nall hN
    have hcover : ∀ L < Nall,∃ j : Fin q,globCovFrom H (winBase2 t) 2 j L:=by
      intro L hL
      have hL' : L < 2 ^ ((5 - 2) + 38) := by simpa [hN] using hL
      have hph:=u16_whole_pathHit_from_1 H t ht hh (by decide) hf.2.2.2.1 hf.2.2.2.2 L hL'
      rcases hph with ⟨r,hr1,hr2,⟨j,hj⟩⟩ | ⟨j,hj⟩
      · refine ⟨j,.inl ⟨r,?_,hr2,?_⟩⟩
        · by_cases hr_eq : r=1
          · subst hr_eq
            have hk_lt : L / 2 ^ 36 < 32:=by
              refine (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 36)).mpr ?_
              have h41 : 32 * 2 ^ 36=2 ^ 41:=by
                rw [show (41 : Nat)=5 + 36 by decide,Nat.pow_add,show (2 ^ 5 : Nat)=32 by decide]
              omega
            exact False.elim (hno_r1 j (L / 2 ^ 36) hk_lt (by simpa [winBase2] using hj))
          · omega
        · simpa only [winBase2,show 38 - (r + 1)=37 - r by omega] using hj
      · exact ⟨j,.inr (by simpa only [winBase2] using hj)⟩
    have hfull : natCount (fun _=>True) Nall=Nall:=natCount_true Nall
    have hcov_le:=natCount_mono (P:=fun _=>True) (fun L hL _=>hcover L hL)
    rw [hfull] at hcov_le
    have hsum_le : Nall ≤
        natSum (fun r=>if hr : r < q then natCount (globCovFrom H (winBase2 t) 2 ⟨r,hr⟩) Nall else 0) q :=
      Nat.le_trans hcov_le (natCount_exists_fin_le (globCovFrom H (winBase2 t) 2) Nall)
    have hmul_sum : ∀ k,k ≤ q→
        2053 * natSum (fun r=>if hr : r < q then natCount (globCovFrom H (winBase2 t) 2 ⟨r,hr⟩) Nall else 0) k ≤
        k * (2053 * 2 ^ 36 + 37 * Nall):=by
      intro k hk
      induction k with
      | zero=>simp [natSum]
      | succ k ihk =>
        have hklt : k < q:=by omega
        rw [natSum,dif_pos hklt,Nat.mul_add,Nat.succ_mul k]
        exact Nat.add_le_add (ihk (by omega))
          (per_history_global_bound H (winBase2 t) Nall hN ⟨k,hklt⟩ 36 2 (by decide) (by decide))
    have hq_bound:=Nat.le_trans (Nat.mul_le_mul_left 2053 hsum_le) (hmul_sum q (Nat.le_refl q))
    have h17:=Nat.le_trans hq_bound (Nat.mul_le_mul_right _ hq)
    have hN36 : Nall=32 * 2 ^ 36:=by
      rw [hN,show (41 : Nat)=5 + 36 by decide,Nat.pow_add,show (2 ^ 5 : Nat)=32 by decide]
    rw [hN36] at h17
    have hlhs : 2053 * (32 * 2 ^ 36)=65696 * 2 ^ 36:=by
      rw [← Nat.mul_assoc,show 2053 * 32=65696 by decide]
    have hrhs : 17 * (2053 * 2 ^ 36 + 37 * (32 * 2 ^ 36))=55029 * 2 ^ 36:=by
      have h1 : 37 * (32 * 2 ^ 36)=1184 * 2 ^ 36:=by
        rw [← Nat.mul_assoc,show 37 * 32=1184 by decide]
      rw [h1,← Nat.add_mul,← Nat.mul_assoc]
    rw [hlhs,hrhs] at h17
    have hcontra : 55029 * 2 ^ 36 < 65696 * 2 ^ 36 :=
      Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos 36)
    omega
  exact hmain (2 ^ 41) rfl
theorem u16_col29_zero (β : Books) (y : Target) (p : Position) (hu : stratum p = .u16)
  (q : Nat) (hq : q ≤ 17) :
  column (law β y p) q 29=0:=by
 rw [column,event_layout β y p q (fun H t=>Extra H t∧Assigned H t 29)]
 apply Mean.empty
 intro x ⟨_,_,_,hcase⟩
 generalize hc : (29 : Nat) = c' at hcase
 cases hcase with
 | root d hd =>
  have hd2 : d=2:=by omega
  subst hd2
  have ho : owners p=16:=by have:=(shape_slot p).2; rw [hu] at this; exact this
  have ht : (mark (pinned β) (target x)).owner < 16:=by
   have:=(x.1 0).1.isLt; change (x.1 0).1.val < 16; omega
  have hh : ∀ j,(marks (pinned β) (rest x) j).owner < 16:=by
   intro j; have:=(x.1 j.succ).1.isLt; change (x.1 j.succ).1.val < 16; omega
  exact u16_first_d2_impossible hq _ _ ht hh hd
 | spill _ _ _=>omega
 | fast _ _ _ _=>omega
 | mixed _ _ _ _ _=>omega
 | two _ _ _ _ _ _=>omega
 | deep _ _ _ _ _ _=>omega
theorem colUpper_u16_17_29_nonneg : 0 ≤ colUpper .u16 17 29:=by
 unfold colUpper
 rw [Rat.div_def]
 exact Rat.mul_nonneg Rat.natCast_nonneg
  (rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr (Nat.two_pow_pos 300)))
theorem u16_q17_col29_le_colUpper (β : Books) (y : Target) (p : Position)
  (hu : stratum p = .u16) :
  column (law β y p) 17 29 ≤ colUpper .u16 17 29:=by
 rw [u16_col29_zero β y p hu 17 (Nat.le_refl 17)]
 exact colUpper_u16_17_29_nonneg
end A156.U16Q17.Col29
end
section
namespace A156.Three
open A156.Partition A156.Sampling A156.Accepted A156.Tail
def slot16 : Position:=⟨0,0,0,0⟩
def legal (r : Fin (2^44)) (u : Fin (52^12)) : Draw :=
 ⟨slot16,⟨0,by decide⟩,r,0,u,0⟩
def subject:=legal 2199023255552 0
def archive (j : Fin 4) :=
 if j=0 then legal 2199023255552 ⟨52^11,by decide⟩
 else if j=1 then legal 7698728878080 0
 else if j=2 then legal 2203318222848 0
 else legal 6601364733952 0
def focal:=mark (pinned A156.Close.books) subject
def records:=marks (pinned A156.Close.books) archive
theorem sharp_dates :
  sib focal 35=0 ∧
  (∀ i,(records i).site 36=(if i=0 then 1 else if i=1 then 1027 else 513)) ∧
  (∀ i,(records i).site 37=(if i=2 then 1026 else if i=3 then 1027 else 2)) ∧
  (∀ i,sib (records i) 35=0→ i=0):=by decide +kernel
theorem sharp_rank :
  (records 0).rank 35 < focal.rank 35 ∧
  ∀ e : Fin 38,e.val ≠ 35→ focal.rank e.val ≤ (records 0).rank e.val:=by decide +kernel
theorem sharp_direct {e} (he : e<38) (ne : e≠35) : RingD records focal e:=by
  have path:=shape_fixed subject 0 ⟨52^11,by decide⟩ 0
  have same:=congrArg (fun h ↦ sib h e) path
  exact .inr ⟨0,same,sharp_rank.2 ⟨e,he⟩ ne⟩
theorem sharp_hole : Hole records focal 35:=by
 refine ⟨by decide,?_⟩
 obtain ⟨s,a,_,b⟩:=sharp_dates
 rintro (⟨i,h⟩|⟨i,h,r⟩)
 · rw [s,show 35+1=36 by rfl,a] at h
   split at h <;> (try split at h) <;> omega
 · rw [s] at h
   rw [b i h] at r
   have:=sharp_rank.1
   omega
theorem sharp_repair : Repair records focal 35 2 ∧ ¬Repair records focal 35 1:=by
 obtain ⟨s,a,b,_⟩:=sharp_dates
 have miss : ¬P records 36 0:=by
   intro p
   exact sharp_hole.2 (.inl (s.symm ▸ p))
 unfold Repair
 rw [s,show 35+1=36 by rfl,raw_two records 36 0 (by decide) miss,raw_one records 36 0 (by decide)]
 constructor
 · exact .inr (.inr (.inl ⟨⟨1,a 1⟩,⟨3,b 3⟩,⟨2,b 2⟩⟩))
 · rintro (p|⟨⟨i,h⟩,_⟩)
   · exact miss p
   · rw [a,show left 0=1026 by decide] at h
     split at h <;> (try split at h) <;> omega
theorem sharp_ok : RingOK records focal:=by
 intro e he
 by_cases eq : e=35
 · rw [eq]
   exact .inr sharp_repair.1
 exact .inl (sharp_direct he eq)
theorem sharp_private : Private records focal:=fun _ ↦ ⟨0,rfl,Nat.le_refl _⟩
theorem sharp_roots : RootOK records focal:=fun _ _ ↦ .inr ⟨0,rfl,rfl,Nat.le_refl _⟩
theorem sharp_column : Extra records focal∧Assigned records focal 22:=by
 have full : Full records focal :=
  ⟨sharp_private,fun d hd ↦ .inl (sharp_roots d hd),sharp_ok⟩
 have no : ¬Direct records focal:=fun d ↦ sharp_hole.2 (d.2.2 35 (by decide))
 have fast : ¬Spill records focal:=fun h ↦ by have:=spill_load _ _ h; omega
 have one : ¬Many records focal 35:=by
  rintro ⟨e,h,ne⟩
  exact h.2 (sharp_direct h.1 ne)
 exact ⟨⟨full,no⟩,sharp_private,sharp_ok,.two sharp_roots fast 35
  ⟨sharp_hole,sharp_repair.2⟩ one sharp_repair.1⟩
end A156.Three
end
section
namespace A156.Prices
open A156.Partition A156.Three A156.Two A156.Chronology A156.Geometry
abbrev Trace:=Tape 3
variable (H : Trace) (t : Mark)
theorem few (i : Nat) : ¬ four H i:=fun h ↦ by have:=four_load H h; omega
theorem has_owner (h : Full H t) : ∃ j,(H j).owner=t.owner:=by
 rcases h.2.1 0 (by decide) with (⟨j,s,_⟩|⟨j,s,_⟩)|w
 · exact ⟨j,s⟩
 · exact ⟨j,s⟩
 · have := no_large H t (by decide) h.1 h.2.2 w
   omega
theorem main_now (h : Full H t) {i : Nat} (hi : i≤38) :
    immediateAt H i (t.site i):=by
  have m:=trim H (light_three H (by decide) _ _) (main_raw H t h.1 h.2.2 i hi)
  apply (raw_one H i _ (t.bounded i)).mp
  cases i with
  | zero =>
    obtain ⟨j,s⟩:=has_owner H t h
    have clos : near (t.site 0) ((H j).site 0):=by
      rw [t.start,(H j).start,s]
      exact close_leaf t t.leaf (H j).leaf
    exact Classical.byContradiction fun bad ↦
      no_active H (t.bounded 0) ((H j).bounded 0) clos (few H 0) ⟨m,bad⟩ ⟨j,rfl⟩
  | succ i =>
    exact Three.immediate H (t.bounded _) (Nat.mod_lt _ (by decide))
      (edge_pair t i) (few H _) m ((sibling H t h.2.2 i (by omega)).imp_right
        (trim H (light_three H (by decide) _ _)))
def shift (x y : Nat):=rot x y
def farPin (x y : Nat):=1025 ≤ shift x y∧shift x y ≤ 1028
def contact (x y : Nat):=y=x∨y=left x∨y=right x
theorem contact_next (a t : Mark) (e : Nat) (c : contact (t.site e) (a.site e)) :
  ¬farPin (t.site (e+1)) (a.site (e+1)):=by
 rw [a.follow,t.follow]
 have ht:=t.bounded e
 have ha:=a.bounded e
 unfold contact left right at c
 unfold farPin shift rot normalized
 omega
theorem distinct (x : Nat) : left x ≠ right x:=by
 unfold left right
 omega
theorem at_target {x : Nat} (hx : x < 2053) :
    farPin x (left x)∧farPin x (right x):=by
  unfold farPin shift rot left right
  omega
theorem at_sibling {x y : Nat} (hx : x < 2053) (_hy : y < 2053) (a : Adj x y) :
    farPin x (left y)∧farPin x (right y):=by
  unfold Adj at a
  unfold farPin shift rot left right
  omega
def shock (e : Nat) := ¬P H (e+1) (t.site (e+1)) ∨ ¬ RingD H t e
theorem pins (h : Full H t) (e : Nat) (he : e<38) (d : shock H t e) :
   e<37 ∧ ∃ y,
     (y=t.site (e+1)∨y=sib t e) ∧
     P H (e+1) (left y)∧P H (e+1) (right y):=by
 rcases d with a|a
 · have lim : e<37:=by
     apply Classical.byContradiction
     intro fail
     obtain ⟨j,hj,_⟩:=h.1 0
     rw [show e+1=38 by omega] at a
     exact a ⟨j,hj⟩
   exact ⟨lim,_,.inl rfl,(main_now H t h (by omega : e+1≤38)).resolve_left a⟩
 · have q := needed_edge H t (by decide) h.1 h.2.2 e he
   rcases q with raw|signed
   · rcases raw with raw|⟨_,lim,pr⟩
     · exact False.elim (a (.inl raw))
     · exact ⟨lim,_,.inr rfl,pr⟩
   · exact False.elim (a (.inr signed))
theorem pins_off (h : Full H t) (e : Nat) (he : e<38) (d : shock H t e) :
   ∃ j k : Fin 3,j≠k ∧ ¬ contact (t.site e) ((H j).site e) ∧
     ¬ contact (t.site e) ((H k).site e):=by
 obtain ⟨_,y,hy,⟨j,hj⟩,⟨k,hk⟩⟩:=pins H t h e he d
 have fp : farPin (t.site (e+1)) (left y)∧farPin (t.site (e+1)) (right y):=by
   rcases hy with rfl|rfl
   · exact at_target (t.bounded _)
   · exact at_sibling (t.bounded _) (Nat.mod_lt _ (by decide)) (edge_pair t e)
 refine ⟨j,k,?_,fun c ↦ contact_next (H j) t e c (hj.symm ▸ fp.1),
   fun c ↦ contact_next (H k) t e c (hk.symm ▸ fp.2)⟩
 intro same
 subst k
 exact distinct y (hj.symm.trans hk)
theorem choose_three (a b c d : Fin 3) (ab : a≠b)
  (ca : c≠a) (cb : c≠b) (da : d≠a) (db : d≠b) : c=d:=by omega
theorem single (h : Full H t) (e : Nat) (he : e<38) (d : shock H t e) :
   ∃ j,(H j).site e=t.site e ∧
     ∀ k,contact (t.site e) ((H k).site e)→ k=j:=by
 obtain ⟨a,b,ab,na,nb⟩:=pins_off H t h e he d
 have unique : ∀ j k,contact (t.site e) ((H j).site e)→
     contact (t.site e) ((H k).site e)→ j=k:=by
   intro j k x y
   apply choose_three a b j k ab
   · rintro rfl; exact na x
   · rintro rfl; exact nb x
   · rintro rfl; exact na y
   · rintro rfl; exact nb y
 rcases main_now H t h (by omega : e≤38) with ⟨j,hj⟩|⟨⟨j,hj⟩,⟨k,hk⟩⟩
 · exact ⟨j,hj,fun k c ↦ unique k j c (.inl hj)⟩
 · have eq:=unique j k (.inr (.inl hj)) (.inr (.inr hk))
   subst k
   exact False.elim (distinct _ (hj.symm.trans hk))
end A156.Prices
end

