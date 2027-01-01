-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.G2Adaptive
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.TailFiniteSieve
import Std
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SheetReserve
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4Tiers
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RepricingCoverage
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningBernstein
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 9000
section
namespace A156.Three
open A156.Partition A156.Geometry A156.Two
variable {q : Nat} (H : Tape q)
def leg (i : Nat) (j : Fin q):=((H j).site i,(H j).site (i+1))
def sep {X : Type} (a b c d : X) :=
  a≠b∧a≠c∧a≠d∧b≠c∧b≠d∧c≠d
def four (i : Nat) := ∃ a b c d,sep (leg H i a) (leg H i b) (leg H i c) (leg H i d)
theorem four_names {i : Nat} (v : four H i) :
    ∃ a b c d : Fin q,sep a b c d ∧
      sep (leg H i a) (leg H i b) (leg H i c) (leg H i d):=by
  obtain ⟨a,b,c,d,h⟩:=v
  refine ⟨a,b,c,d,?_,h⟩
  unfold sep at *
  grind
theorem four_load {i : Nat} (v : four H i) : 4 ≤ q:=by
  obtain ⟨a,b,c,d,h,_⟩:=four_names H v
  unfold sep at h
  omega
def near (x y : Nat) :=
 (x≤y+64∧y≤x+64)∨x+1989≤y∨y+1989≤x
theorem near_symm {x y} (h : near x y) : near y x:=by unfold near at *; omega
theorem near_self (x) : near x x := .inl ⟨by omega,by omega⟩
def alt (x z : Nat):=z=left x∨z=right x
def centre (x : Nat):=right (lo x)
def side (x z : Nat):=z=left (lo x)∨z=right (hi x)
def far (x z : Nat):=z=centre x∨side x z
def role (x : Nat) (u : Nat × Nat):=alt x u.1∨far x u.2
theorem no_alt {x y} (hx : x<2053) (hy : y<2053) (h : near x y) : ¬alt x y:=by
  unfold near at h
  simp only [alt,left,right]
  omega
theorem lift_near {x y} (hx : x<2053) (hy : y<2053) (h : near x y) :
    ∃ u v : Nat,x+u*2053 ≤ y+v*2053+64∧y+v*2053 ≤ x+u*2053+64:=by
  rcases h with p|p|p
  · exact ⟨0,0,by omega⟩
  · exact ⟨1,0,by omega⟩
  · exact ⟨0,1,by omega⟩
theorem in_far {x z} (p : far x z) :
    ∃ k,1026 ≤ k∧k ≤ 1028∧z=(2*x+k)%2053:=by
  rcases p with p|p|p
  · exact ⟨1027,by decide,by decide,p.trans (Nat.mod_add_mod _ _ _)⟩
  · exact ⟨1026,by decide,by decide,p.trans (Nat.mod_add_mod _ _ _)⟩
  · exact ⟨1028,by decide,by decide,by rw [p,right,hi,Nat.mod_add_mod,Nat.add_assoc]⟩
theorem far_gap {x y} (hx : x<2053) (hy : y<2053) (h : near x y) (v : Nat)
    (hv : v ≤ 2∨(2052 ≤ v∧v ≤ 2055)) : ¬far x ((2*y+v)%2053):=by
  intro p
  obtain ⟨k,hk,lk,hp⟩:=in_far p
  obtain ⟨a,b,e⟩:=Nat.mod_eq_mod_iff.mp hp
  obtain ⟨u,w,l,r⟩:=lift_near hx hy h
  clear hp
  rcases hv with hv|hv <;> by_cases eq : a+2*u ≤ b+2*w <;>
    by_cases eq' : b+2*w ≤ a+2*u <;> omega
theorem no_far {x y} (hx : x<2053) (hy : y<2053) (h : near x y) (i) (b : Fin 2) :
    ¬far x (normalized i y b):=far_gap hx hy h _ (.inl (by omega))
theorem no_far_alt {x y z} (hx : x<2053) (hy : y<2053) (h : near x y)
    (a : alt y z) (i) (b : Fin 2) : ¬far x (normalized i z b):=by
  rcases a with a|a
  · rw [a,normalized,left,← Nat.mod_add_mod (2*_),Nat.mul_mod_mod,Nat.mod_add_mod,
        show 2*(y+1026)+b.val=2*y+(2052+b.val) by omega]
    exact far_gap hx hy h _ (.inr (by omega))
  · rw [a,normalized,right,← Nat.mod_add_mod (2*_),Nat.mul_mod_mod,Nat.mod_add_mod,
        show 2*(y+1027)+b.val=2*y+(2054+b.val) by omega]
    exact far_gap hx hy h _ (.inr (by omega))
theorem centre_new {x y} (hx : x<2053) (hy : y<2053) (h : near x y)
    (ne : x≠y) : ¬far x (centre y):=by
  intro p
  obtain ⟨k,hk,lk,hp⟩:=in_far p
  rw [centre,right,lo,Nat.mod_add_mod] at hp
  obtain ⟨a,b,e⟩:=Nat.mod_eq_mod_iff.mp hp
  obtain ⟨u,w,l,r⟩:=lift_near hx hy h
  clear hp
  have eq : a+2*u=b+2*w:=by apply Nat.le_antisymm <;> omega
  have eq' : x+u*2053 = y+w*2053 := by omega
  exact ne (by by_cases hu : u≤w <;> by_cases hw : w≤u <;> omega)
theorem separate (x : Nat) : left (lo x) ≠ centre x ∧
  right (hi x) ≠ centre x∧left (lo x) ≠ right (hi x):=by
 simp only [centre,left,right,lo,hi,Nat.mod_add_mod]
 refine ⟨?_,?_,?_⟩ <;> intro h <;> obtain ⟨a,b,e⟩:=Nat.mod_eq_mod_iff.mp h <;> omega
end A156.Three
end
section
namespace A156.Three
open A156.Partition A156.Geometry A156.Two
variable {q : Nat} (H : Tape q)
def delayed (i x : Nat):=R H 2 i x ∧ ¬R H 1 i x
theorem shape {i x} (hx : x<2053) (d : delayed H i x) :
    P H (i+1) (centre x) ∧
      ((∃ a : Fin q,alt x ((H a).site i))∧(∃ b : Fin q,side x ((H b).site (i+1))) ∨
       P H (i+1) (left (lo x))∧P H (i+1) (right (hi x))):=by
  have miss:=fun p ↦ d.2 ((raw_one H i x hx).mpr (.inl p))
  rcases (raw_two H i x hx miss).mp d.1 with ab|⟨⟨a,ha⟩,c,⟨b,hb⟩⟩|⟨⟨a,ha⟩,c,⟨b,hb⟩⟩|⟨e,c,d⟩
  · exact False.elim (d.2 ((raw_one H i x hx).mpr (.inr ab)))
  · exact ⟨c,.inl ⟨⟨a,.inl ha⟩,⟨b,.inr hb⟩⟩⟩
  · exact ⟨c,.inl ⟨⟨a,.inr ha⟩,⟨b,.inl hb⟩⟩⟩
  · exact ⟨c,.inr ⟨e,d⟩⟩
theorem exhaust {i x} (f : ¬four H i) {a b c : Fin q}
    (ha : role x (leg H i a)) (hb : role x (leg H i b)) (hc : role x (leg H i c))
    (ab : leg H i a ≠ leg H i b) (ac : leg H i a ≠ leg H i c) (bc : leg H i b ≠ leg H i c)
    (j : Fin q) : role x (leg H i j):=by
  apply Classical.byContradiction
  intro nj
  exact f ⟨a,b,c,j,ab,ac,fun e ↦ nj (e ▸ ha),bc,fun e ↦ nj (e ▸ hb),fun e ↦ nj (e ▸ hc)⟩
theorem alt_disjoint {i x y} (hx : x<2053) (hy : y<2053) (h : near x y)
    {a : Fin q} (ha : alt y ((H a).site i)) : ¬far x ((H a).site (i+1)):=by
  rw [(H a).follow]
  exact no_far_alt hx hy h ha _ _
theorem ends {i} {a b : Fin q} (h : (H a).site (i+1) ≠ (H b).site (i+1)) :
    leg H i a ≠ leg H i b:=fun e ↦ h (congrArg Prod.snd e)
theorem covered {i x} (hx : x<2053) (f : ¬four H i) (d : delayed H i x) :
    ∀ j,role x (leg H i j):=by
  obtain ⟨⟨c,hc⟩,extra⟩:=shape H hx d
  have fc : far x ((H c).site (i+1)) := .inl hc
  obtain ⟨ec,dc,ed⟩:=separate x
  rcases extra with ⟨⟨a,ha⟩,⟨b,hb⟩⟩|⟨⟨e,he⟩,⟨b,hb⟩⟩
  · have na:=alt_disjoint H hx hx (near_self x) ha
    have fb : far x ((H b).site (i+1)) := .inr hb
    refine exhaust H f (a:=a) (b:=b) (c:=c) (.inl ha) (.inr fb) (.inr fc)
      (ends H (fun h ↦ na (h ▸ fb))) (ends H (fun h ↦ na (h ▸ fc))) (ends H ?_)
    intro h
    rcases hb with left|right
    · exact ec (left.symm.trans (h.trans hc))
    · exact dc (right.symm.trans (h.trans hc))
  · exact exhaust H f (a:=e) (b:=b) (c:=c) (.inr (.inr (.inl he))) (.inr (.inr (.inr hb)))
      (.inr fc) (ends H (fun h ↦ ed (he.symm.trans (h.trans hb))))
      (ends H (fun h ↦ ec (he.symm.trans (h.trans hc))))
      (ends H (fun h ↦ dc (hb.symm.trans (h.trans hc))))
end A156.Three
end
section
namespace A156.Three
open A156.Partition A156.Geometry A156.Two
variable {q : Nat} (H : Tape q)
theorem alt_pair {x y} (hx : x<2053) (hy : y<2053)
    (a : alt x (left y)) (b : alt x (right y)) : x=y:=by
  unfold alt left right at a b
  omega
theorem no_active {i x y} (hx : x<2053) (hy : y<2053) (h : near x y)
    (f : ¬four H i) (d : delayed H i x) (p : P H i y) : False:=by
  obtain ⟨j,hj⟩:=p
  rcases covered H hx f d j with a|b
  · exact no_alt hx hy h (hj ▸ (show alt x ((H j).site i) from a))
  · change far x ((H j).site (i+1)) at b
    rw [(H j).follow,hj] at b
    exact no_far hx hy h _ _ b
theorem forced_alt {i x y z} (hx : x<2053) (hy : y<2053) (h : near x y)
    (f : ¬four H i) (d : delayed H i x) (a : alt y z) (p : P H i z) : alt x z:=by
  obtain ⟨j,hj⟩:=p
  rcases covered H hx f d j with left|right
  · exact hj ▸ (show alt x ((H j).site i) from left)
  · exact False.elim (alt_disjoint H hx hy h (a:=j) (hj ▸ a) right)
theorem no_centre {i x y} (hx : x<2053) (hy : y<2053) (h : near x y) (ne : x≠y)
    (f : ¬four H i) (d : delayed H i x) (p : P H (i+1) (centre y)) : False:=by
  obtain ⟨j,hj⟩:=p
  rcases covered H hx f d j with a|b
  · exact alt_disjoint H hy hx (near_symm h) (a:=j) a (.inl hj)
  · exact centre_new hx hy h ne (hj ▸ (show far x ((H j).site (i+1)) from b))
theorem no_raw {i x y} (hx : x<2053) (hy : y<2053) (h : near x y) (ne : x≠y)
    (f : ¬four H i) (d : delayed H i x) (p : R H 2 i y) : False:=by
  by_cases r : R H 1 i y
  · rcases (raw_one H i y hy).mp r with a|⟨a,b⟩
    · exact no_active H hx hy h f d a
    · exact ne (alt_pair hx hy (forced_alt H hx hy h f d (.inl rfl) a)
        (forced_alt H hx hy h f d (.inr rfl) b))
  · exact no_centre H hx hy h ne f d (shape H hy ⟨p,r⟩).1
theorem adj_near {x y} (h : Adj x y) : near x y:=by
  unfold Adj at h
  unfold near
  omega
theorem near_two {x y z}
    (xy : Adj x y) (zy : Adj z y) : near x z:=by
  unfold Adj at xy zy
  unfold near
  omega
theorem immediate {i x y} (hx : x<2053) (hy : y<2053) (adj : Adj x y)
    (f : ¬four H (i+1)) (r : R H 2 (i+1) x) (s : E H i y∨R H 2 (i+1) y) :
    R H 1 (i+1) x:=by
  apply Classical.byContradiction
  intro miss
  have d : delayed H (i+1) x:=⟨r,miss⟩
  rcases s with ⟨j,hj⟩|other
  · have h:=edge_pair (H j) i
    rw [hj] at h
    exact no_active H hx ((H j).bounded _) (near_two adj h) f d ⟨j,rfl⟩
  · exact no_raw H hx hy (adj_near adj) (adj_ne adj) f d other
end A156.Three
end
section
namespace A156.Three
open A156.Partition A156.Geometry A156.Two
variable {q : Nat} (H : Tape q)
def light (i n : Nat) := ∀ d,i ≤ d→ d+1 < i+n→ ¬four H d
theorem light_three (hq : q≤3) (i n) : light H i n :=
 fun _ _ _ v ↦ (by have:=four_load H v; omega)
theorem step_down {i x y} (hx : x<2053) (hy : y<2053) (adj : Adj x y)
    (f : ¬four H (i+1)) (r : E H i x∨R H 2 (i+1) x) (s : E H i y∨R H 2 (i+1) y) :
    E H i x∨R H 1 (i+1) x:=r.imp_right (fun p ↦ immediate H hx hy adj f p s)
theorem trim {i x n} (few : light H i n) (r : R H n i x) : R H 2 i x:=by
  induction n generalizing i x with
  | zero=>exact raw_mono H (by decide) r
  | succ n ih =>
    by_cases small : n<2
    · exact raw_mono H (by omega) r
    have tail : light H (i+1) n:=fun d l u ↦ few d (by omega) (by omega)
    have f:=few (i+1) (by omega) (by omega)
    rcases (raw_step H _ _ _).mp r with a|⟨a,b⟩
    · exact .inl a
    have r₀ := a.imp_right (ih tail)
    have r₁ := b.imp_right (ih tail)
    have l : lo x < 2053:=Nat.mod_lt _ (by decide)
    have u : hi x < 2053:=Nat.mod_lt _ (by decide)
    have ad : Adj (lo x) (hi x) := .inl (Nat.mod_add_mod _ _ _)
    exact (raw_step H 1 i x).mpr (.inr ⟨step_down H l u ad f r₀ r₁,
      step_down H u l (adj_symm ad) f r₁ r₀⟩)
theorem along {i n x y} (hx : x<2053) (hy : y<2053) (h : near x y) (ne : x≠y)
    (few : light H i n) (a : R H n i x) (b : R H n i y) : R H 1 i x:=by
  by_cases small : n≤1
  · exact raw_mono H small a
  apply Classical.byContradiction
  intro miss
  exact no_raw H hx hy h ne (few i (Nat.le_refl _) (by omega))
    ⟨trim H few a,miss⟩ (trim H few b)
theorem joint {i n x y} (hx : x<2053) (hy : y<2053) (h : near x y) (ne : x≠y)
    (a : R H n i x) (b : R H n i y) (d : ¬R H 1 i x) :
    ∃ k,i ≤ k∧k+1 < i+n∧four H k:=by
  apply Classical.byContradiction
  intro none
  exact d (along H hx hy h ne (fun k l u v ↦ none ⟨k,l,u,v⟩) a b)
variable (t : Mark)
theorem slow_four (priv : Private H t) (ok : RingOK H t) {e} (slow : Slow H t e) :
    ∃ k,e < k∧k+1 < 38∧four H k:=by
  have he:=slow.1.1
  have a:=fault_repaired H t ok slow.1
  have b:=main_raw H t priv ok (e+1) (by omega)
  unfold Complete at b
  rw [show 38-(e+1)=37-e by omega] at b
  have ad:=adj_symm (edge_pair t e)
  obtain ⟨k,l,u,v⟩ := joint H (Nat.mod_lt _ (by decide)) (t.bounded _)
    (adj_near ad) (adj_ne ad) a b slow.2
  exact ⟨k,by omega,by omega,v⟩
theorem slow_load (priv : Private H t) (ok : RingOK H t) {e} (slow : Slow H t e) :
    4 ≤ q:=by
  obtain ⟨_,_,_,v⟩:=slow_four H t priv ok slow
  exact four_load H v
end A156.Three
end
section
namespace A156.Three
open A156.Partition A156.Two A156.Geometry
variable (t h : Mark)
theorem edge_rel (e : Nat) (u v : Nat) (hu : u<2) (hv : v<2)
   (eq : advance (rel t h e) u=v) :
   rel t h e=0∨rel t h e=1026∨rel t h e=1027:=by
 have cap : rel t h e<2053:=Nat.mod_lt _ (by decide)
 unfold advance at eq
 by_cases z : 2*rel t h e+u<2053
 · rw [Nat.mod_eq_of_lt z] at eq
   omega
 · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at eq
   omega
theorem start_rel {e} (s : Start t h e) :
    rel t h e=1026∨rel t h e=1027:=by
  have u:=(h.path e).isLt
  have v:=(t.path e).isLt
  have n : rel t h e≠0:=fun a ↦ s.1 ((zero_iff t h e).mp a)
  rcases s.2 with join|raw|⟨signed,_⟩
  · rw [t.follow] at join
    exact (edge_rel t h e _ _ u v ((active_hit t h e _ v).mp join)).resolve_left n
  · have w : 1-(t.path e).val<2 := by omega
    exact (edge_rel t h e _ _ u w ((active_hit t h e _ w).mp raw)).resolve_left n
  · have w : 1-(t.path e).val<2 := by omega
    exact (edge_rel t h e _ _ (show 1-(h.path e).val<2 by omega) w
      ((hit t h e _ _ w).mp signed)).resolve_left n
def within (k x : Nat):=x+1 ≤ k∨2054 ≤ x+k
theorem next_rel (e : Nat) :
  rel t h (e+1)=(2*rel t h e+(h.path e).val+(2053-(t.path e).val))%2053:=by
 rw [update,show active t h e+2053-(t.path e).val =
   active t h e+(2053-(t.path e).val) by omega,active,advance,Nat.mod_add_mod]
theorem next_start {e} (s : h.site e=t.site e∨Start t h e) :
    within 3 (rel t h (e+1)):=by
  have p : rel t h e=0∨rel t h e=1026∨rel t h e=1027 :=
    s.imp (zero_iff t h e).mpr (start_rel t h)
  rw [next_rel,within]
  rcases p with a|a|a <;> rw [a] <;> omega
theorem grow {e k} (hk : k≤384) (p : within k (rel t h e)) :
    within (k*2) (rel t h (e+1)):=by
  have cap : rel t h e<2053:=Nat.mod_lt _ (by decide)
  rw [next_rel,within]
  rcases p with p|p <;> omega
theorem after {e r} (s : h.site e=t.site e∨Start t h e) (hr : r ≤ 8) :
    within (3*2^r) (rel t h (e+1+r)):=by
  induction r with
  | zero=>exact next_start t h s
  | succ k ih =>
    have z:=Nat.pow_le_pow_right (n:=2) (by decide) (show k≤7 by omega)
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact grow t h (by omega) (ih (by omega))
theorem no_restart {e d} (s : h.site e=t.site e∨Start t h e)
    (l : e<d) (u : d≤e+9) : ¬Start t h d:=by
  intro a
  have p:=after t h s (show d-(e+1) ≤ 8 by omega)
  rw [show e+1+(d-(e+1))=d by omega] at p
  have b:=Nat.pow_le_pow_right (n:=2) (by decide) (show d-(e+1)≤8 by omega)
  have v:=start_rel t h a
  unfold within at p
  omega
end A156.Three
end
section
namespace A156.Close
open A156.Partition A156.Two A156.Tail A156.C4 A156.Sampling A156.Accepted
abbrev Trio (A : Type):=A × A × A
abbrev V:=Trio Nat
def project (r : List Nat) : V:=(r.getD 0 0,r.getD 1 0,r.getD 2 0)
def tris:=A156.Fts.c52List.map project
theorem tri_length : tris.length=52:=by simp [tris,A156.Fts.c52_length]
def tri (i : Fin 52) : V:=tris[i.val]'(tri_length.symm ▸ i.isLt)
theorem tri_map : (List.finRange 52).map tri=tris:=by decide +kernel
def rank3 (i : Fin 52) (d : Fin 3) : Nat :=
 match d.val with
 | 0=>(tri i).1
 | 1=>(tri i).2.1
 | _=>(tri i).2.2
def books : Books where
 roots g r d:=(A156.Fts.rootWord g.val r.val).getD d 0
 triples:=rank3
 terminal:=readWord
def need (m t a : Nat) : Nat :=
 if m=0 then 0 else if (m=1∨m=3)∧t ≤ a then 0 else
 if m=2∨m=3 then 1 else 2
def missing (m t a : V) : V :=
 (need m.1 t.1 a.1,need m.2.1 t.2.1 a.2.1,need m.2.2 t.2.2 a.2.2)
def meets (k t b : Nat) : Bool:=k == 0 || (k == 1 && t ≤ b)
def supplies (k t b : V) : Bool :=
 meets k.1 t.1 b.1 && meets k.2.1 t.2.1 b.2.1 && meets k.2.2 t.2.2 b.2.2
def matches3 (m t a b : V):=supplies (missing m t a) t b
def keys:=[(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1)]
def countB (t k : V):=(tris.map fun b ↦ if supplies k t b then 1 else 0).sum
def cache (t : V):=keys.map (countB t)
def fetch (q : List Nat) (k : V) :=
 if k.1 ≤ 1∧k.2.1 ≤ 1∧k.2.2 ≤ 1 then q.getD (4*k.1+2*k.2.1+k.2.2) 0 else 0
def fast (m : V) :=
 (tris.map fun t ↦ (tris.map fun a ↦ fetch (cache t) (missing m t a)).sum).sum
theorem cache_ok (t k : V) : fetch (cache t) k=countB t k:=by
 rcases k with ⟨x,y,z⟩
 by_cases h : x≤1∧y≤1∧z≤1
 · have hx : x=0 ∨ x=1 := by omega
   have hy : y=0∨y=1:=by omega
   have hz : z=0∨z=1:=by omega
   rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> rfl
 · have no (b : V) : supplies (x,y,z) t b=false:=by
     apply Bool.eq_false_iff.mpr; intro e
     simp only [supplies,meets,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
       decide_eq_true_eq] at e
     omega
   simp [fetch,h,countB,no]
   decide +kernel
theorem fast_ok (m : V) :
  fast m=(tris.map fun t ↦ (tris.map fun a ↦
   (tris.map fun b ↦ if matches3 m t a b then 1 else 0).sum).sum).sum:=by
 simp only [fast,cache_ok,countB,matches3]
 rfl
end A156.Close
end
section
noncomputable section
namespace A156.C4Gates.Bridge
open A156.Partition A156.Sampling A156.Accepted A156.C4 A156.Tail A156.G2.Consumer
open scoped Classical
theorem agree3 : ∀ r i,frozenBooks.triples r i=A156.Close.rank3 r i:=by
 decide +kernel
theorem same : frozenBooks=A156.Close.books:=by
 have roots : frozenBooks.roots=A156.Close.books.roots :=
  funext fun b=>funext fun r=>funext (frozenBooks_roots_eq_fts b r)
 have triples : frozenBooks.triples=A156.Close.books.triples :=
  funext fun r=>funext (agree3 r)
 have last : frozenBooks.terminal=A156.Close.books.terminal :=
  funext fun r=>funext (frozenBooks_terminal_eq_readWord r)
 change Books.mk frozenBooks.roots frozenBooks.triples frozenBooks.terminal=_
 rw [roots,triples,last]
theorem small (y : Target) (p : Position) (s : stratum p ≠ .u64) :
  gap frozenBooks y p 2 ≤ rowUpper (stratum p) 2 :=
 A156.Two.row_ok frozenBooks y p s
end A156.C4Gates.Bridge
end
end
section
namespace A156.Two.Envelope
set_option maxHeartbeats 5000000 in
theorem either_count : A156.Close.fast (3,3,3)=31864:=by decide +kernel
theorem either_limit : A156.Close.fast (3,3,3) ≤ 12 * 52^2:=by
 rw [either_count]
 decide
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
open A156.Close A156.Tail
theorem tri_chain :
  ∀ i j : Fin 52,rank3 i 0 ≤ rank3 j 0→ rank3 i 1 ≤ rank3 j 1→
   rank3 i 2 ≤ rank3 j 2→ i=j:=by decide +kernel
def endCode (i : Fin 178) :=
 1000 * readWord i 0 + 100 * readWord i 1 + 10 * readWord i 2 + readWord i 3
theorem ordered : ∀ i : Fin 177,endCode i.castSucc < endCode i.succ:=by decide +kernel
theorem end_sum : ∀ i : Fin 178,
  readWord i 0 + readWord i 1 + readWord i 2 + readWord i 3=9:=by decide +kernel
theorem end_order (i j : Fin 178) (h : i.val < j.val) : endCode i < endCode j:=by
 obtain ⟨j,hj⟩:=j
 change i.val < j at h
 induction j with
 | zero=>omega
 | succ j ih =>
   have e : endCode ⟨j,by omega⟩ < endCode ⟨j+1,hj⟩:=ordered ⟨j,by omega⟩
   by_cases a : i.val=j
   · rw [show i = ⟨j,by omega⟩ from Fin.ext a]
     exact e
   exact Nat.lt_trans (ih (by omega) (by omega)) e
theorem end_chain (i j : Fin 178) (a : readWord i 0 ≤ readWord j 0)
   (b : readWord i 1 ≤ readWord j 1) (c : readWord i 2 ≤ readWord j 2)
   (d : readWord i 3 ≤ readWord j 3) : i=j:=by
 have si:=end_sum i
 have sj:=end_sum j
 have eq : endCode i=endCode j:=by unfold endCode; omega
 rcases Nat.lt_trichotomy i.val j.val with h|h|h
 · have:=end_order i j h
   omega
 · exact Fin.ext h
 · have:=end_order j i h
   omega
end
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
open A156.Close A156.Tail
variable {A : Type}
def who (s : State) (u : ThreeOf A):=if s.1=0 then u.2.1 else u.2.2
def covers (f : A→ Nat) (u : ThreeOf A) : Prop :=
 f u.1 ≤ f u.2.1∨f u.1 ≤ f u.2.2
def covered (u : ThreeOf (Fin 52)) : Prop :=
 covers (fun r=>rank3 r 0) u∧covers (fun r=>rank3 r 1) u ∧
  covers (fun r=>rank3 r 2) u
theorem meets_either (t a b : Nat) :
  meets (need 3 t a) t b=true ↔ t ≤ a∨t ≤ b:=by
 by_cases h : t ≤ a <;> simp [meets,need,h]
theorem match_iff (t a b : Fin 52) :
  matches3 (3,3,3) (tri t) (tri a) (tri b)=true ↔ covered (t,a,b):=by
 simp only [matches3,supplies,missing,Bool.and_eq_true,meets_either,and_assoc]
 rfl
theorem flag_matches (t a b : Fin 52) :
   flag (covered (t,a,b)) =
     if matches3 (3,3,3) (tri t) (tri a) (tri b) then 1 else 0:=by
 by_cases h : covered (t,a,b)
 · rw [if_pos ((match_iff t a b).mpr h),flag,if_pos h]
 · rw [if_neg (fun e=>h ((match_iff t a b).mp e)),flag,if_neg h]
theorem coverage_count :
  tot (box 52) (fun u=>flag (covered u)) ≤ 12 * 52^2:=by
 refine Nat.le_trans ?_ either_limit
 rw [box,tot_cube,fast_ok]
 let f:=fun t a b : V=>if matches3 (3,3,3) t a b then 1 else 0
 change _ ≤ tot tris (fun t=>tot tris (fun a=>tot tris (f t a)))
 simp only [← tri_map,tot_map,flag_matches,f]
 exact Nat.le_refl _
theorem who_le (s : State) (u : ThreeOf A) (f : A→ Nat)
   (h : f u.1 ≤ f (who s u)) : covers f u:=by
 unfold who at h
 split at h
 · exact .inl h
 · exact .inr h
theorem covered_of_same (s : State) (u : ThreeOf (Fin 52)) (h : u.1=who s u) :
   covered u :=
 ⟨who_le s u _ (by rw [h]; exact Nat.le_refl _),who_le s u _ (by rw [h]; exact Nat.le_refl _),
  who_le s u _ (by rw [h]; exact Nat.le_refl _)⟩
theorem same_cost (s : State) (n : Nat) :
   tot (box n) (fun u=>flag (u.1=who s u)) ≤ n^2:=by
 let l:=List.finRange n
 let g:=fun a b : Fin n=>if s.1=0 then a else b
 let f:=fun x a b : Fin n=>flag (x=g a b)
 rw [box,tot_cube]
 change tot l (fun x=>tot l (fun a=>tot l (f x a))) ≤ _
 rw [flip_sum l l (fun x a=>tot l (f x a))]
 have e (a : Fin n) : tot l (fun x=>tot l (f x a)) ≤ n:=by
   rw [flip_sum l l (fun x b=>f x a b)]
   refine Nat.le_trans (tot_le l (g:=fun _=>1) ?_) ?_
   · exact fun b=>simple_fin n (g a b)
   · simp [tot_const,l]
 refine Nat.le_trans (tot_le l e) ?_
 simp [tot_const,l,Nat.pow_two]
def Ordinary (s : State) (c : Nat) (u : ThreeOf (Fin 52)) : Prop :=
 0 < c∧(52 ≤ c∨(12 ≤ c∧covered u)∨u.1=who s u)
def Terminal (s : State) (c : Nat) (u : ThreeOf (Fin 178)) : Prop :=
 0 < c∧(178 ≤ c∨u.1=who s u)
theorem full_cost {n c : Nat} (p : ThreeOf (Fin n)→ Prop) (h : n ≤ c) :
    tot (box n) (fun u=>flag (p u)) ≤ c * n^2:=by
  refine Nat.le_trans (tot_le (box n) (fun u=>flag_le (p u))) ?_
  rw [tot_const,Nat.mul_one,box_len,Nat.pow_two]
  exact Nat.mul_le_mul_right _ h
theorem same_bound {n c : Nat} (p : ThreeOf (Fin n)→ Prop) (s : State)
    (h : ∀ u,p u→ 0 < c∧u.1=who s u) :
    tot (box n) (fun u=>flag (p u)) ≤ c * n^2:=by
  by_cases e : 0 < c
  · refine Nat.le_trans (tot_le (box n) (fun u=>flag_mono (fun a=>(h u a).2))) ?_
    exact Nat.le_trans (same_cost s n) (Nat.le_mul_of_pos_left _ e)
  · have a (u) : flag (p u)=0:=if_neg (fun v=>e (h u v).1)
    simp only [a,tot_const,Nat.mul_zero,Nat.zero_le]
theorem ordinary_bound (s : State) (c : Nat) :
   tot (box 52) (fun u=>flag (Ordinary s c u)) ≤ c * 52^2:=by
 by_cases h : 52 ≤ c
 · exact full_cost _ h
 by_cases b : 12 ≤ c
 · refine Nat.le_trans (tot_le (box 52) (g:=fun u=>flag (covered u)) ?_) ?_
   · intro u
     apply flag_mono
     rintro ⟨_,a|a|a⟩
     · contradiction
     · exact a.2
     · exact covered_of_same s u a
   · exact Nat.le_trans coverage_count (Nat.mul_le_mul_right _ b)
 · exact same_bound _ s (by simp only [Ordinary,h,b,false_and,false_or]; exact fun _=>id)
theorem terminal_bound (s : State) (c : Nat) :
   tot (box 178) (fun u=>flag (Terminal s c u)) ≤ c * 178^2:=by
 by_cases h : 178 ≤ c
 · exact full_cost _ h
 · exact same_bound _ s (by simp only [Terminal,h,false_or]; exact fun _=>id)
end
end A156.Two.Envelope
end
section
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
namespace A156.Two.Envelope.Poplar
noncomputable section
open scoped Classical

structure Plan where
  wt : Nat
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat

def rJ : Plan := ⟨17,5,7,8,8,9,10⟩

def oddParts (p : Plan) (n m : Nat) :=
 (cart (parts2 n) (parts3 m)).filter fun x =>
    decide (x.1.1 + x.2.1 ≤ p.c1 ∧ x.1.2 + x.2.2.1 ≤ p.c3)
def evenParts (p : Plan) (n m : Nat) :=
 (cart (parts3 n) (parts3 m)).filter fun x =>
   decide (x.1.1 + x.2.1 ≤ p.c0 ∧ x.1.2.1 + x.2.2.1 ≤ p.c2 ∧ x.1.2.2 + x.2.2.2 ≤ p.c4)

def paired (p : Plan) (g : Nat) : List Ticket :=
 (List.range (p.c5+1)).flatMap fun z =>
  (List.range (p.wt-z+1)).flatMap fun b =>
   if (b+z)%2=g then
    (List.range (z+1)).flatMap fun d =>
     if d%2=0 then
      (cart (oddParts p b (z-d)) (evenParts p (p.wt-z-b) d)).map fun o =>
        (z,(o.1.1,o.2.1),o.2.2,o.1.2)
     else []
   else []

def pairedCount (p : Plan) (g : Nat) : Nat :=
 tot (List.range (p.c5+1)) fun z =>
  tot (List.range (p.wt-z+1)) fun b =>
   if (b+z)%2=g then
    tot (List.range (z+1)) fun d =>
     if d%2=0 then (oddParts p b (z-d)).length * (evenParts p (p.wt-z-b) d).length else 0
   else 0

theorem paired_len (p : Plan) (g : Nat) : (paired p g).length=pairedCount p g := by
 rw [paired,len_flat,pairedCount]
 apply tot_congr
 intro z
 rw [len_flat]
 apply tot_congr
 intro b
 split
 · rw [len_flat]
   apply tot_congr
   intro d
   split <;> simp only [List.length_nil,List.length_map,cart_len]
 · rfl

structure Bound (p : Plan) (r : Nat→Nat) (g : Fin 2) : Prop where
 total : r 0 + r 2 + r 4 + (r 1 + r 3 + r 5)=p.wt
 color : (r 1 + r 3 + r 5)%2=g.val
 bound : r 5 ≤ p.c5
 early : r 0 ≤ p.c0 ∧ r 1 ≤ p.c1 ∧ r 2 ≤ p.c2 ∧ r 3 ≤ p.c3 ∧ r 4 ≤ p.c4

def orderedRoot (r s : Nat→ Nat) : Prop :=
 r 0 ≤ s 0∧r 1 ≤ s 1∧r 2 ≤ s 2∧r 3 ≤ s 3∧r 4 ≤ s 4
def encode (r s : Nat→ Nat) : Ticket :=
 (r 5,((r 1,r 3),(r 0,r 2,r 4)),(s 0-r 0,s 2-r 2,s 4-r 4),
  (s 1-r 1,s 3-r 3,s 5))
theorem cover_ticket {u : Plan} (r s : Nat→ Nat) (g : Fin 2) (a : Bound u r g) (b : Bound u s g)
   (p : orderedRoot r s) : encode r s ∈ paired u g.val:=by
 obtain ⟨h,c,d,_⟩:=a
 obtain ⟨h',c',_,f⟩:=b
 unfold orderedRoot at p
 let v:=(s 0-r 0) + (s 2-r 2) + (s 4-r 4)
 have hv : v % 2=0:=by unfold v; omega
 have hy : v + ((s 1-r 1) + (s 3-r 3) + s 5)=r 5:=by unfold v; omega
 unfold encode paired
 refine List.mem_flatMap.mpr ⟨r 5,List.mem_range.mpr (by omega),?_⟩
 refine List.mem_flatMap.mpr ⟨r 1+r 3,List.mem_range.mpr (by omega),?_⟩
 rw [if_pos c]
 refine List.mem_flatMap.mpr ⟨v,List.mem_range.mpr (by omega),?_⟩
 rw [if_pos hv]
 let o : Duo × TrioN := ((r 1,r 3),(s 1-r 1,s 3-r 3,s 5))
 let e : TrioN × TrioN := ((r 0,r 2,r 4),(s 0-r 0,s 2-r 2,s 4-r 4))
 refine List.mem_map.mpr ⟨(o,e),?_,rfl⟩
 apply cart_in
 · refine List.mem_filter.mpr ⟨cart_in (parts2_mem _ _ _ rfl)
     (parts3_mem _ _ _ _ (by omega)),decide_eq_true ?_⟩
   dsimp [o]
   omega
 · refine List.mem_filter.mpr ⟨cart_in (parts3_mem _ _ _ _ (by omega))
     (parts3_mem _ _ _ _ rfl),decide_eq_true ?_⟩
   dsimp [e]
   omega

set_option maxHeartbeats 20000000 in
theorem withinJ (g : Fin 2) : (paired rJ g.val).length ≤ rootLimit := by
 rw [paired_len]
 have a : g.val=0∨g.val=1:=by omega
 rcases a with h|h <;> rw [h] <;> decide +kernel
end
end A156.Two.Envelope.Poplar
end
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
open A156.Fts
abbrev Root:=Fin 8112
abbrev Roots:=ThreeOf Root
def rk (g : Fin 2) (i : Root) (d : Nat):=A156.Close.books.roots g i d
def six (r : Nat→ Nat):=[r 0,r 1,r 2,r 3,r 4,r 5]
theorem as_six (l : List Nat) (h : l.length=6) :
  six (fun i=>l.getD i 0)=l:=by
 match l,h with
 | [_,_,_,_,_,_],_=>rfl
theorem rk_six (g : Fin 2) (i : Root) : six (rk g i)=rootWord g.val i.val :=
 as_six _ (rootWord_spec g.val i).1
structure Shape (r : Nat→ Nat) (g : Fin 2) : Prop where
 total : r 0 + r 2 + r 4 + (r 1 + r 3 + r 5)=17
 color : (r 1 + r 3 + r 5)%2=g.val
 bound : r 5 ≤ 10
theorem shape_six (g : Fin 2) (r : Nat→ Nat) (l : List Nat) (e : six r=l)
  (s : l.sum=17) (c : guardWord l=g.val%2) (b : l.getD 5 0 ≤ 10) :
  Shape r g:=by
 subst l
 simp only [six,List.sum_cons,List.sum_nil] at s
 rw [Nat.mod_eq_of_lt g.isLt] at c
 exact ⟨by omega,c,b⟩
theorem shape (g : Fin 2) (i : Root) : Shape (rk g i) g :=
 shape_six g (rk g i) _ (rk_six g i) (rootWord_spec g.val i).2.1
  (rootWord_spec g.val i).2.2.1 ((rootWord_spec g.val i).2.2.2 5 (by decide))

theorem bounded_shape (g : Fin 2) (i : Root) : Poplar.Bound Poplar.rJ (rk g i) g := by
 obtain ⟨t,c,d⟩ := shape g i
 have mem := rootWord_mem g.val i
 have h := mem_lexWords (List.mem_filter.mp mem).1
 have bk (k : Nat) (hk : k < 6) : rk g i k ≤ rootMax k := by
   change (rootWord g.val i.val).getD k 0 ≤ _
   have hl : k < (rootWord g.val i.val).length := by rw [(rootWord_spec g.val i).1]; exact hk
   rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl]
   exact h.2.2 k hl
 exact ⟨t,c,d,bk 0 (by decide),bk 1 (by decide),bk 2 (by decide),bk 3 (by decide),bk 4 (by decide)⟩
def orderedRoot (r s : Nat→ Nat) : Prop :=
 r 0 ≤ s 0∧r 1 ≤ s 1∧r 2 ≤ s 2∧r 3 ≤ s 3∧r 4 ≤ s 4
def request (g : Fin 2) (i : Root × Root):=orderedRoot (rk g i.1) (rk g i.2)
def encode (r s : Nat→ Nat) : Ticket :=
 (r 5,((r 1,r 3),(r 0,r 2,r 4)),(s 0-r 0,s 2-r 2,s 4-r 4),
  (s 1-r 1,s 3-r 3,s 5))
def tag (g : Fin 2) (i : Root × Root):=encode (rk g i.1) (rk g i.2)
theorem recover (r s u v : Nat→ Nat) (h : orderedRoot r s) (k : orderedRoot u v)
  (e : encode r s=encode u v) : six r=six u∧six s=six v:=by
 simp only [encode,Prod.mk.injEq] at e
 unfold orderedRoot at h k
 simp only [six,List.cons.injEq,and_true]
 omega
theorem tag_inj (g : Fin 2) (i j : Root × Root) (a : request g i) (b : request g j)
  (e : tag g i=tag g j) : i=j:=by
 obtain ⟨u,v⟩:=recover _ _ _ _ a b e
 rw [rk_six,rk_six] at u v
 exact Prod.ext (rootWord_injective g.val u) (rootWord_injective g.val v)
theorem root_sum (g : Fin 2) :
  tot (cart (List.finRange 8112) (List.finRange 8112)) (fun i=>flag (request g i)) ≤
   rootLimit:=by
 refine Nat.le_trans (count_le (cart_simple (simple_fin _) (simple_fin _))
  (Poplar.paired Poplar.rJ g.val) (tag g) (request g) ?_ (tag_inj g)) (Poplar.withinJ g)
 exact fun i p=>Poplar.cover_ticket _ _ _ (bounded_shape g i.1) (bounded_shape g i.2) p
end
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
variable {A : Type}
theorem all_succ {n : Nat} (f : Nat→ A→ Prop) (x : A) (v : Fin n→ A) :
    (∀ i : Fin (n+1),f i.val (Fin.cases x v i)) ↔
      f 0 x ∧ ∀ i : Fin n,f (i.val+1) (v i):=by
  constructor
  · exact fun h=>⟨h 0,fun i=>h i.succ⟩
  · intro h i
    cases i using Fin.cases with
    | zero=>exact h.1
    | succ i=>exact h.2 i
theorem arrays_sum (l : List A) (f : Nat→ A→ Prop) (n : Nat) :
  tot (arrays l n) (fun w=>flag (∀ i : Fin n,f i.val (w i))) =
   prodN n (fun i=>tot l (fun x=>flag (f i x))):=by
 induction n generalizing f with
 | zero =>
  have a (w : Fin 0→ A) : (∀ i : Fin 0,f i.val (w i)):=fun i=>i.elim0
  simp only [arrays,prodN,flag,a,tot_const]
  rfl
 | succ n ih =>
  rw [tot_succ,prodN]
  simp only [all_succ,flag_and,tot_mul,ih (fun i=>f (i+1)),tot_right]
theorem prodN_le (a : Nat) (f g : Nat→ Nat) (n : Nat)
  (h : ∀ i,f i ≤ g i * a) : prodN n f ≤ prodN n g * a^n:=by
 induction n generalizing f g with
 | zero=>simp [prodN]
 | succ n ih =>
  rw [prodN,prodN]
  refine Nat.le_trans (Nat.mul_le_mul (h 0)
   (ih (fun i=>f (i+1)) (fun i=>g (i+1)) (fun i=>h (i+1)))) ?_
  rw [Nat.pow_succ',Nat.mul_mul_mul_comm (g 0) a]
  exact Nat.le_refl _
abbrev Body:=Fin 12→ ThreeOf (Fin 52)
abbrev Ending:=ThreeOf (Fin 178)
abbrev Words:=Body × Ending
def wordList:=cart (arrays (box 52) 12) (box 178)
def WordOK (v : Nat→ State) (w : Words) : Prop :=
 (∀ i : Fin 12,Ordinary (v (3*i.val)) (chunk v i.val) (w.1 i)) ∧
  Terminal (v 36) (endFee v 12) w.2
theorem word_in (w : Words) : w ∈ wordList :=
 cart_in (arrays_in box_in _ _) (box_in _)
def factor:=(52^2)^12 * 178^2
theorem word_bill (v : Nat→ State) :
   tot wordList (fun w=>flag (WordOK v w)) ≤ fees 38 v * factor:=by
 let f:=fun i=>Ordinary (v (3*i)) (chunk v i)
 let g:=Terminal (v 36) (endFee v 12)
 have a : tot (arrays (box 52) 12) (fun w=>flag (∀ i : Fin 12,f i.val (w i))) ≤
     prodN 12 (chunk v) * (52^2)^12:=by
   rw [arrays_sum]
   exact prodN_le _ _ _ _ (fun _=>ordinary_bound _ _)
 have b : tot (box 178) (fun y=>flag (g y)) ≤ endFee v 12 * 178^2 :=
   terminal_bound _ _
 simp only [wordList,tot_cart,WordOK,flag_and,tot_mul,tot_right]
 refine Nat.le_trans (Nat.mul_le_mul a b) ?_
 rw [Nat.mul_mul_mul_comm]
 exact Nat.le_of_eq (congrArg (· * factor) (by_chunks 12 v).symm)
end
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
open A156.Close A156.Tail
def pick (s : State) (a b : Nat):=if s.1=0 then a else b
def Holds (s t : State) : Prop:=s.1=0 ↔ t.1=0
theorem pick_who {A : Type} {s t : State} (e : Holds s t)
    (u : ThreeOf A) (f : A→ Nat) : pick t (f u.2.1) (f u.2.2)=f (who s u):=by
  unfold Holds at e
  unfold pick who
  by_cases a : s.1=0
  · rw [if_pos (e.mp a),if_pos a]
  · rw [if_neg (fun b=>a (e.mpr b)),if_neg a]
structure Comparisons (k : Nat) (s t : State) (x a b : Nat) : Prop where
 any : x ≤ a∨x ≤ b
 one : dist s ≠ 0→ x ≤ pick s a b
 back : dist t ≠ 0→ dist s ≠ 0∧Holds s t
 same : dist s=0→ stay k ≤ weight k s t
 pair : dist t=0→ merge k ≤ weight k s t
structure Pay (k : Nat) (s t : State) (x a b : Nat) : Prop where
 pos : 0 < weight k s t
 test : weight k s t < loose k→ Comparisons k s t x a b
theorem Pay.test_one {A : Type} {k : Nat} {s t : State} (u : ThreeOf A) (f : A→ Nat)
    (r : Pay k s t (f u.1) (f u.2.1) (f u.2.2)) (h : weight k s t < loose k)
    (p : State) (e : Holds p s) (d : dist s ≠ 0) : f u.1 ≤ f (who p u):=by
  rw [← pick_who e u f]
  exact (r.test h).one d
theorem hold_refl (s : State) : Holds s s:=Iff.rfl
theorem hold_trans {s t w : State} (h : Holds s t) (e : Holds t w) : Holds s w :=
  Iff.trans h e
theorem bounds3 {a b c : Nat} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a ≤ a * (b * c)∧b ≤ a * (b * c)∧c ≤ a * (b * c):=by
  have k:=Nat.le_mul_of_pos_left (b*c) ha
  exact ⟨Nat.le_mul_of_pos_right _ (Nat.mul_pos hb hc),
    Nat.le_trans (Nat.le_mul_of_pos_right _ hc) k,Nat.le_trans (Nat.le_mul_of_pos_left _ hb) k⟩
def RankOK {A : Type} (k : Nat) (s t : State) (u : ThreeOf A) (f : A→ Nat) :=
  Pay k s t (f u.1) (f u.2.1) (f u.2.2)
theorem triple (s t p q : State) (u : ThreeOf (Fin 52))
   (a : RankOK 4 s t u (fun r=>rank3 r 0))
   (b : RankOK 3 t p u (fun r=>rank3 r 1))
   (c : RankOK 2 p q u (fun r=>rank3 r 2)) :
   Ordinary s (weight 4 s t * (weight 3 t p * weight 2 p q)) u:=by
 unfold RankOK at a b c
 refine ⟨Nat.mul_pos a.pos (Nat.mul_pos b.pos c.pos),?_⟩
 by_cases high : 52 ≤ weight 4 s t * (weight 3 t p * weight 2 p q)
 · exact .inl high
 right
 obtain ⟨r,f,g⟩:=bounds3 a.pos b.pos c.pos
 have z : weight 4 s t < 52:=by omega
 have y : weight 3 t p < 52:=by omega
 have w : weight 2 p q < 52:=by omega
 by_cases mid : 12 ≤ weight 4 s t * (weight 3 t p * weight 2 p q)
 · exact .inl ⟨mid,(a.test z).any,(b.test y).any,(c.test w).any⟩
 right
 have h : dist p ≠ 0:=by
   intro l
   have fee : 12 ≤ weight 2 p q:=(c.test w).same l
   omega
 obtain ⟨ht,st⟩:=(b.test y).back h
 obtain ⟨hs,ss⟩:=(a.test z).back ht
 exact tri_chain _ _ (Pay.test_one u (fun r=>rank3 r 0) a z s (hold_refl s) hs)
   (Pay.test_one u (fun r=>rank3 r 1) b y s ss ht)
   (Pay.test_one u (fun r=>rank3 r 2) c w s (hold_trans ss st) h)
theorem terminal (s t p : State) (u : Ending)
   (a : RankOK 1 s t u (fun r=>readWord r 0))
   (b : RankOK 0 t p u (fun r=>readWord r 1))
   (c : dist p ≠ 0→ ∀ i : Fin 2,
     readWord u.1 ⟨2+i.val,by omega⟩ ≤ readWord (who p u) ⟨2+i.val,by omega⟩) :
   Terminal s (weight 1 s t * weight 0 t p) u:=by
 unfold RankOK at a b
 refine ⟨Nat.mul_pos a.pos b.pos,?_⟩
 by_cases high : 178 ≤ weight 1 s t * weight 0 t p
 · exact .inl high
 right
 have r:=Nat.le_mul_of_pos_left (weight 0 t p) a.pos
 have f:=Nat.le_mul_of_pos_right (weight 1 s t) b.pos
 have z : weight 1 s t < 178:=by omega
 have y : weight 0 t p < 178:=by omega
 have h : dist p ≠ 0:=by
   intro l
   have fee : 178 ≤ weight 0 t p:=(b.test y).pair l
   omega
 obtain ⟨ht,st⟩:=(b.test y).back h
 obtain ⟨hs,ss⟩:=(a.test z).back ht
 have e : who s u=who p u:=by
   unfold who
   simp only [show s.1=0 ↔ p.1=0 from hold_trans ss st]
 apply end_chain
 · exact Pay.test_one u (fun r=>readWord r 0) a z s (hold_refl s) hs
 · exact Pay.test_one u (fun r=>readWord r 1) b y s ss ht
 · rw [e]
   exact c h 0
 · rw [e]
   exact c h 1
end
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
open A156.Partition A156.Two
structure LocalStep (s t : State) (x a b : Nat) : Prop where
 source : Live s
 target : Live t
 normal : dist s ≠ 0→ dist s ≠ 1026→ dist t ≠ 0∧Holds s t∧x ≤ pick s a b
 paired : dist t=0→ (s.1=0∧x ≤ a)∨(s.2=0∧x ≤ b)
theorem dist_zero {s : State} (h : Live s) : dist s=0 ↔ s.1=0∧s.2=0:=by
  unfold dist gap
  rw [Nat.mod_eq_of_lt (show s.1 + s.2 < 2053 by unfold Live at h; omega)]
  unfold Live at h
  omega
theorem pair_choice {s t : State} {x a b : Nat} (h : LocalStep s t x a b)
    (e : dist t=0) (ne : dist s ≠ 0) : x ≤ pick s a b:=by
  have d:=mt (dist_zero h.source).mpr ne
  unfold pick
  rcases h.paired e with ⟨z,u⟩|⟨z,u⟩
  · rw [if_pos z]
    exact u
  rw [if_neg (fun h=>d ⟨h,z⟩)]
  exact u
theorem pay (k : Nat) {s t : State} {x a b : Nat} (h : LocalStep s t x a b) :
    Pay k s t x a b:=by
  have eq : weight k s t=price k (dist s) (dist t):=if_pos h.target.2.2
  constructor
  · rw [eq]
    unfold price loose stay merge
    repeat' first | split | decide
  intro low
  rw [eq] at low
  by_cases z : dist s=0
  · rw [price,if_pos z] at low
    have p : dist t=0:=by
      apply Classical.byContradiction
      intro hn
      rw [if_neg hn] at low
      exact Nat.lt_irrefl _ low
    refine ⟨?_,fun g=>False.elim (g z),fun g=>False.elim (g p),?_,?_⟩
    · exact (h.paired p).elim (fun a => .inl a.2) (fun b => .inr b.2)
    · intro _
      simp [eq,price,z,p]
    · intro _
      rw [eq,price,if_pos z,if_pos p]
      unfold merge stay
      repeat' first | split | decide
  by_cases l : dist s=1026
  · rw [price,if_neg z,if_pos l] at low
    have p : dist t=0:=by
      apply Classical.byContradiction
      intro hn
      rw [if_neg hn] at low
      exact Nat.lt_irrefl _ low
    refine ⟨?_,pair_choice h p,fun g=>False.elim (g p),fun g=>False.elim (z g),?_⟩
    · exact (h.paired p).elim (fun a => .inl a.2) (fun b => .inr b.2)
    · intro _
      simp [eq,price,l,p]
  obtain ⟨u,v,w⟩:=h.normal z l
  refine ⟨?_,fun _=>w,fun _=>⟨z,v⟩,fun g=>False.elim (z g),fun g=>False.elim (u g)⟩
  unfold pick at w
  split at w
  · exact .inl w
  · exact .inr w
end
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
open A156.Partition A156.Two
theorem shift_advance (z b x : Nat) (hb : b < 2) :
  shift z b x=(advance z x + 2053 - b) % 2053:=by
 unfold shift advance
 rw [Nat.add_sub_assoc (by omega),Nat.add_sub_assoc (by omega),Nat.mod_add_mod]
theorem shift_zero {z b x : Nat} (hb : b < 2) : shift z b x=0 ↔ advance z x=b:=by
  rw [shift_advance _ _ _ hb]
  have h : advance z x < 2053:=Nat.mod_lt _ (by decide)
  generalize advance z x=n at *
  have e : n+2053-b < 4106:=by omega
  constructor
  · intro k
    obtain ⟨a,t⟩:=Nat.dvd_of_mod_eq_zero k
    omega
  · intro h
    subst n
    rw [show b+2053-b=2053 by omega]
def Support (z b c x y : Nat) : Prop :=
 advance z c=1-b∨(advance z (1-c)=1-b∧x ≤ y)
theorem merged_rank {z b c x y : Nat} (hz : z < 2053) (hb : b < 2) (hc : c < 2)
    (hit : shift z b c=0) (r : Support z b c x y) : z=0∧x ≤ y:=by
  have h:=(shift_zero hb).mp hit
  rcases r with e|⟨e,g⟩
  · omega
  refine ⟨?_,g⟩
  unfold advance at h e
  have p:=Nat.mod_add_div (2*z+c) 2053
  have q:=Nat.mod_add_div (2*z+(1-c)) 2053
  have u : (2*z+c)/2053=0∨(2*z+c)/2053=1:=by omega
  rcases u with a|a <;> omega
theorem no_help {z b c x y : Nat} (hz : z < 2053) (hb : b < 2) (hc : c < 2)
    (p : gap z ≠ 0) (q : gap z ≠ 1026) : ¬Support z b c x y:=by
  have w : 1-b < 2:=by omega
  intro h
  rcases h with e|⟨e,_⟩
  · exact regular hz p q w hc ((shift_zero w).mpr e)
  · exact regular hz p q w (show 1-c < 2 by omega) ((shift_zero w).mpr e)
def Edge (s : State) (u : Bits) (x a b : Nat) : Prop :=
 ((next s u).1=0∨(next s u).2=0) ∧
 (Support s.1 u.1.val u.2.1.val x a∨Support s.2 u.1.val u.2.2.val x b)
theorem edge_sound (s : State) (u : Bits) (h : Live s) {x a b : Nat}
    (w : Edge s u x a b) : LocalStep s (next s u) x a b:=by
  have t:=step_live s u w.1
  refine ⟨h,t,?_,?_⟩
  · intro p q
    rcases h.2.2 with left|right
    · have d : dist s = gap s.2 := by rw [dist,left,Nat.zero_add]
      rw [d] at p q
      have away : (next s u).2 ≠ 0:=regular h.2.1 p q u.1.isLt u.2.2.isLt
      have atLeft:=w.1.resolve_right away
      have ok:=w.2.resolve_right (no_help h.2.1 u.1.isLt u.2.2.isLt p q)
      have obs:=merged_rank h.1 u.1.isLt u.2.1.isLt atLeft ok
      refine ⟨fun e=>away (((dist_zero t).mp e).2),iff_of_true left atLeft,?_⟩
      rw [pick,if_pos left]
      exact obs.2
    · have d : dist s = gap s.1 := by rw [dist,right,Nat.add_zero]
      rw [d] at p q
      have away : (next s u).1 ≠ 0:=regular h.1 p q u.1.isLt u.2.1.isLt
      have atRight:=w.1.resolve_left away
      have ok:=w.2.resolve_left (no_help h.1 u.1.isLt u.2.1.isLt p q)
      have obs:=merged_rank h.2.1 u.1.isLt u.2.2.isLt atRight ok
      have n : s.1 ≠ 0:=fun e=>p (by rw [e]; rfl)
      refine ⟨fun e=>away (((dist_zero t).mp e).1),iff_of_false n away,?_⟩
      rw [pick,if_neg n]
      exact obs.2
  · intro p
    obtain ⟨r,l⟩:=(dist_zero t).mp p
    rcases w.2 with left|right
    · exact .inl (merged_rank h.1 u.1.isLt u.2.1.isLt r left)
    · exact .inr (merged_rank h.2.1 u.1.isLt u.2.2.isLt l right)
end
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
open A156.Partition A156.Two
def offsets (t a b : Mark) (e : Nat) : State:=(rel t a e,rel t b e)
def route (t a b : Mark) (e : Nat) : Bits:=(t.path e,a.path e,b.path e)
theorem track (t a b : Mark) (e : Nat) :
  offsets t a b (e+1)=next (offsets t a b e) (route t a b e):=by
 simp only [offsets,route,next,shift_advance _ _ _ (t.path e).isLt,update,active]
structure Oriented (t a b : Mark) : Prop where
 center : a.owner=t.owner
 leaf : a.leaf=t.leaf
 outside : b.owner ≠ t.owner
 start : b.site 0=AtLeaf t (mate t)
 root : ∀ d,d < 5→ t.rootRank d ≤ a.rootRank d
 edge : ∀ e,e < 38→ Edge (offsets t a b e) (route t a b e) (t.rank e) (a.rank e) (b.rank e)
 final : ∀ i,(rel t a 38=0∧t.bottom i ≤ a.bottom i) ∨
  (rel t b 38=0∧t.bottom i ≤ b.bottom i)
theorem two_exists (p : Fin 2→ Prop) (i j : Fin 2) (h : i ≠ j) :
   (∃ r,p r) ↔ p i∨p j:=by
 constructor
 · rintro ⟨r,g⟩
   have e : r=i∨r=j:=by omega
   rcases e with rfl|rfl
   · exact .inl g
   · exact .inr g
 · rintro (a|b)
   · exact ⟨i,a⟩
   · exact ⟨j,b⟩
theorem oriented_edge (H : Tape 2) (t : Mark) (i j : Fin 2) (h : i ≠ j)
   (e : Nat) (g : gate H t e) :
   Edge (offsets t (H i) (H j) e) (route t (H i) (H j) e)
     (t.rank e) ((H i).rank e) ((H j).rank e):=by
 have f (p):=two_exists p i j h
 simp only [gate,f,active,signed] at g
 simp only [Edge,offsets,next,route,shift_zero (t.path e).isLt,Support]
 exact ⟨g.1,by rcases g.2 with (r|r)|(r|r)
               · exact .inl (.inl r)
               · exact .inr (.inl r)
               · exact .inl (.inr r)
               · exact .inr (.inr r)⟩
theorem orient (H : Tape 2) (t : Mark) (h : Extra H t) :
   Oriented t (H 0) (H 1)∨Oriented t (H 1) (H 0):=by
 obtain ⟨⟨i,j,n,p,l,o,r,f,_⟩,w,e⟩:=(Two.check H t (by decide)).mp h
 have u : Oriented t (H i) (H j) :=
   ⟨p,l,o,r,f,fun d hd=>oriented_edge H t i j n d (e d hd),
     fun k=>(two_exists _ i j n).mp (w k)⟩
 have a : (i=0∧j=1)∨(i=1∧j=0):=by omega
 rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · exact .inl u
 · exact .inr u
variable {t a b : Mark}
theorem start_zero (h : Oriented t a b) : rel t a 0=0:=by
 rw [zero_iff,a.start,h.center,h.leaf,t.start]
theorem live_at (h : Oriented t a b) (e : Nat) (u : e ≤ 38) :
  Live (offsets t a b e):=by
 cases e with
 | zero =>
  exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),.inl (start_zero h)⟩
 | succ e =>
  rw [track]
  exact step_live _ _ (h.edge e u).1
theorem local_pay (h : Oriented t a b) (k e : Nat) (u : e < 38) :
  Pay k (offsets t a b e) (offsets t a b (e+1)) (t.rank e) (a.rank e) (b.rank e):=by
 rw [track]
 exact pay k (edge_sound _ _ (live_at h e (Nat.le_of_lt u)) (h.edge e u))
theorem bottom_pay (h : Oriented t a b) (u : dist (offsets t a b 38) ≠ 0) (i : Fin 2) :
   t.bottom i ≤ pick (offsets t a b 38) (a.bottom i) (b.bottom i):=by
 have d:=mt (dist_zero (live_at h 38 (by decide))).mpr u
 unfold pick
 rcases h.final i with ⟨z,x⟩|⟨z,x⟩
 · rw [if_pos (show (offsets t a b 38).1=0 from z)]
   exact x
 rw [if_neg (fun e : (offsets t a b 38).1=0=>d ⟨e,z⟩)]
 exact x
end
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
open A156.Close A156.Tail A156.Partition
structure ReadOut (m : Mark) (x : Fin 12→ Fin 52) (z : Fin 178) : Prop where
 data : ∀ (i : Fin 12) (j : Fin 3),m.rank (3*i.val+j.val)=rank3 (x i) j
 last : ∀ j : Fin 2,m.rank (36+j.val)=readWord z ⟨j.val,by omega⟩
 tail : ∀ j : Fin 2,m.bottom j=readWord z ⟨2+j.val,by omega⟩
variable {t a b : Mark} {w : Words}
structure Reads (t a b : Mark) (w : Words) : Prop where
 center : ReadOut t (fun i=>(w.1 i).1) w.2.1
 first : ReadOut a (fun i=>(w.1 i).2.1) w.2.2.1
 second : ReadOut b (fun i=>(w.1 i).2.2) w.2.2.2
theorem ordinary_rank (h : Oriented t a b) (r : Reads t a b w)
  (i : Fin 12) (j : Fin 3) (k : Nat) :
  RankOK k (offsets t a b (3*i.val+j.val)) (offsets t a b (3*i.val+j.val+1))
   (w.1 i) (fun u=>rank3 u j):=by
 have p:=local_pay h k (3*i.val+j.val) (by omega)
 rw [r.center.data,r.first.data,r.second.data] at p
 exact p
theorem last_rank (h : Oriented t a b) (r : Reads t a b w) (j : Fin 2) (k : Nat) :
  RankOK k (offsets t a b (36+j.val)) (offsets t a b (36+j.val+1))
   w.2 (fun u=>readWord u ⟨j.val,by omega⟩):=by
 have p:=local_pay h k (36+j.val) (by omega)
 rw [r.center.last j,r.first.last j,r.second.last j] at p
 exact p
theorem read_ok (h : Oriented t a b) (r : Reads t a b w) : WordOK (offsets t a b) w:=by
 constructor
 · intro i
   exact triple _ _ _ _ (w.1 i)
     (ordinary_rank h r i 0 4) (ordinary_rank h r i 1 3) (ordinary_rank h r i 2 2)
 · let s := offsets t a b
   refine terminal (s 36) (s 37) (s 38) w.2 (last_rank h r 0 1) (last_rank h r 1 0) ?_
   intro ne i
   have e:=bottom_pay h ne i
   rw [r.center.tail,r.first.tail,r.second.tail] at e
   rw [← pick_who (hold_refl (s 38)) w.2 (fun x=>readWord x ⟨2+i.val,by omega⟩)]
   exact e
end
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
open A156.Partition
abbrev RouteBits:=Fin 38→ Bits
abbrev Suffix:=RouteBits × Words
def padded (b : RouteBits) (e : Nat) : Bits :=
 if h : e < 38 then b ⟨e,h⟩ else (0,0,0)
def walk (s : State) (b : RouteBits) : Nat→ State
 | 0=>s
 | e+1=>next (walk s b e) (padded b e)
theorem walk_fees (s : State) (b : RouteBits) : fees 38 (walk s b)=trail 38 s b:=by
 have h (i : Fin 38) : walk s b (i.val+1)=next (walk s b i.val) (b i):=by
  rw [walk,padded,dif_pos i.isLt]
 exact (trail_eq 38 (walk s b) b h).symm
theorem walk_eq (t a b : Mark) (s : State) (u : RouteBits)
  (hs : offsets t a b 0=s) (hu : ∀ e,route t a b e=padded u e) :
  walk s u=offsets t a b:=by
 funext e
 induction e with
 | zero=>exact hs.symm
 | succ e ih=>rw [walk,track,ih,hu]
def suffixes:=cart (arrays (box 2) 38) wordList
theorem suffix_in (y : Suffix) : y ∈ suffixes :=
 cart_in (arrays_in box_in _ _) (word_in _)
def Follows (s : State) (y : Suffix):=WordOK (walk s y.1) y.2
theorem follows_of (t a b : Mark) (s : State) (y : Suffix)
  (h : Oriented t a b) (hs : offsets t a b 0=s)
  (hu : ∀ e,route t a b e=padded y.1 e) (r : Reads t a b y.2) : Follows s y:=by
 rw [Follows,walk_eq t a b s y.1 hs hu]
 exact read_ok h r
theorem suffix_bill (s : State) (h : Live s) (d : dist s=1) :
  tot suffixes (fun y=>flag (Follows s y)) ≤ amount * factor:=by
 rw [suffixes,tot_cart]
 refine Nat.le_trans (tot_le _ (fun b=>word_bill (walk s b))) ?_
 simp only [walk_fees,tot_right,route_sum _ _ h,d,value,Nat.le_refl]
end
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
open A156.Partition
abbrev Address:=Fin 64 × Fin 64
abbrev Starts:=ThreeOf Address
def addresses:=cart (List.finRange 64) (List.finRange 64)
def raw (x : Address):=64*x.1.val+x.2.val
def neighbor (x : Address) : Address:=(x.1,flipLeaf 5 x.2)
def site (x : Address):=raw x % 2053
def launch (z : Starts) : State:=(0,(site z.2.2 + 2053 - site z.1)%2053)
def Foreign (x y : Address) : Prop:=y.1 ≠ x.1∧site y=site (neighbor x)
def StartsAt (z : Starts) : Prop:=z.2.1=z.1∧Foreign z.1 z.2.2
theorem address_in (x : Address) : x ∈ addresses :=
 cart_in (List.mem_finRange _) (List.mem_finRange _)
theorem simple_address : Simple addresses:=cart_simple (simple_fin _) (simple_fin _)
theorem raw_inj (x y : Address) (h : raw x=raw y) : x=y:=by
 unfold raw at h
 exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
theorem raw_limit (x : Address) : raw x < 4096:=by unfold raw; omega
theorem foreign_slot (x y : Address) (h : Foreign x y) :
  raw y=raw (neighbor x) + 2053∨raw y + 2053=raw (neighbor x):=by
 have n : raw y ≠ raw (neighbor x):=fun e =>
  h.1 (show y.1=(neighbor x).1 from congrArg Prod.fst (raw_inj y (neighbor x) e))
 have u:=raw_limit y
 have v:=raw_limit (neighbor x)
 have c : raw y % 2053=raw (neighbor x) % 2053:=h.2
 have d : raw y/2053=0∨raw y/2053=1:=by omega
 have b : raw (neighbor x)/2053=0∨raw (neighbor x)/2053=1:=by omega
 rcases d with d|d <;> rcases b with b|b <;> omega
theorem unique_slot (x y z : Address) (h : Foreign x y) (k : Foreign x z) : y=z:=by
 have a:=foreign_slot x y h
 have b:=foreign_slot x z k
 have u:=raw_limit y
 have v:=raw_limit z
 apply raw_inj
 omega
theorem starts_count : tot (cube addresses) (fun z=>flag (StartsAt z)) ≤ 4096:=by
 rw [tot_cube]
 refine Nat.le_trans (tot_le _ (g:=fun _=>1) ?_) ?_
 · intro x
   have one:=one_hit simple_address (p:=Foreign x) (unique_slot x)
   simp only [StartsAt,flag_and,tot_mul,tot_right]
   exact Nat.le_trans (Nat.mul_le_mul (simple_address x) one) (Nat.le_refl 1)
 · rw [tot_const,addresses,cart_len,List.length_finRange]
   decide
theorem adjacent (x : Address) :
  raw (neighbor x) + 1=raw x∨raw x + 1=raw (neighbor x):=by
 have w:=has_leaf 5 (by decide) x.2
 simp only [window,branch] at w
 simp only [neighbor,raw]
 omega
theorem neighbor_gap (x y : Nat) (h : x+1=y∨y+1=x) :
   gap ((y%2053 + 2053 - x%2053)%2053)=1:=by
 have step (w : Nat) :
     (w+1)%2053=w%2053 + 1∨(w+1)%2053 + 2053=w%2053 + 1:=by
   rw [← Nat.mod_add_mod]
   have:=Nat.mod_lt w (by decide : 0 < 2053)
   generalize w % 2053=a at *
   by_cases p : a+1 < 2053
   · exact .inl (Nat.mod_eq_of_lt p)
   · rw [show a+1=2053 by omega]
     exact .inr rfl
 have k:=step x
 have l:=step y
 rcases h with h|h
 · rw [h] at k
   rcases k with k|k
   · rw [show y%2053+2053-x%2053=2054 by omega]; rfl
   · rw [show y%2053+2053-x%2053=1 by omega]; rfl
 · rw [h] at l
   rcases l with l|l
   · rw [show y%2053+2053-x%2053=2052 by omega]; rfl
   · rw [show y%2053+2053-x%2053=4105 by omega]; rfl
theorem initial_live (z : Starts) : Live (launch z) :=
 ⟨show 0 < 2053 by decide,Nat.mod_lt _ (by decide),.inl rfl⟩
theorem initial_dist (z : Starts) (h : StartsAt z) : dist (launch z)=1:=by
 rw [launch,h.2.2]
 simp only [dist,Nat.zero_add,site]
 exact neighbor_gap _ _ (Or.symm (adjacent z.1))
end
end A156.Two.Envelope
end
section
namespace A156.Two.Envelope
noncomputable section
open scoped Classical
abbrev Case:=Starts × Roots × Suffix
def sampleSpace:=cart (cube addresses) (cart (box 8112) suffixes)
def parity (x : Address) : Fin 2:=⟨x.2.val%2,Nat.mod_lt _ (by decide)⟩
def RootOK (g : Fin 2) (r : Roots) : Prop:=request g (r.1,r.2.1)
def Selected (u : Case) : Prop :=
 StartsAt u.1∧RootOK (parity u.1.1) u.2.1∧Follows (launch u.1) u.2.2
def orientedCount:=4096 * (rootLimit * 8112 * (amount * factor))
theorem case_in (u : Case) : u ∈ sampleSpace :=
 cart_in (cube_in _ address_in) (cart_in (box_in _) (suffix_in _))
theorem root_bill (g : Fin 2) :
  tot (box 8112) (fun r=>flag (RootOK g r)) ≤ rootLimit * 8112:=by
 rw [box,tot_cube]
 have h:=root_sum g
 rw [tot_cart] at h
 simp only [RootOK,tot_const,List.length_finRange,tot_mul]
 rw [Nat.mul_comm rootLimit]
 exact Nat.mul_le_mul_left _ h
theorem product_bound {A B C : Type} (l : List A) (m : List B) (n : List C)
    (q : A→ Prop) (r : A→ B→ Prop) (s : A→ C→ Prop)
    (x y z : Nat) (u : tot l (fun a=>flag (q a)) ≤ x)
    (v : ∀ a,tot m (fun b=>flag (r a b)) ≤ y)
    (w : ∀ a,q a→ tot n (fun c=>flag (s a c)) ≤ z) :
    tot (cart l (cart m n)) (fun t=>flag (q t.1∧r t.1 t.2.1∧s t.1 t.2.2)) ≤
      x * (y * z):=by
  rw [tot_cart]
  have per (a : A) :
      tot (cart m n) (fun t=>flag (q a∧r a t.1∧s a t.2)) ≤ flag (q a) * (y*z):=by
    by_cases h : q a
    · simp only [tot_cart,h,true_and,flag_and,tot_mul,tot_right,
        show flag True=1 by simp [flag],Nat.one_mul]
      exact Nat.mul_le_mul (v a) (w a h)
    · simp [h,flag,tot_const]
  refine Nat.le_trans (tot_le _ per) ?_
  rw [tot_right]
  exact Nat.mul_le_mul_right _ u
theorem total_bill : tot sampleSpace (fun u=>flag (Selected u)) ≤ orientedCount :=
 product_bound (cube addresses) (box 8112) suffixes StartsAt
  (fun z=>RootOK (parity z.1)) (fun z=>Follows (launch z))
  4096 (rootLimit * 8112) (amount * factor) starts_count
  (fun z=>root_bill (parity z.1)) (fun z h=>suffix_bill _ (initial_live z) (initial_dist z h))
end
end A156.Two.Envelope
end
section
namespace A156.Three
open A156.Partition
open scoped Classical
theorem count_step {X : Type} (f : X→ Bool) (u : List X) (x : X) :
    ((x::u).filter f).length=(u.filter f).length + (if f x then 1 else 0):=by
  rw [List.filter_cons]
  split <;> simp
theorem count_four {X : Type} (f g h k : X→ Bool) (u : List X)
    (counts : ∀ x,(if f x then 1 else 0) + (if g x then 1 else 0) +
      (if h x then 1 else 0) + (if k x then 1 else 0) ≤ 1) :
    (u.filter f).length + (u.filter g).length + (u.filter h).length + (u.filter k).length
      ≤ u.length:=by
  induction u with
  | nil=>simp
  | cons x u ih =>
    rw [List.length_cons,count_step,count_step,count_step,count_step]
    have p:=counts x
    omega
theorem one_name (t h : Mark) (s : Nat) :
   (if h.site s == t.site s then 1 else 0) + (if decide (Start t h s) then 1 else 0) +
   (if decide (Start t h (s+1)) then 1 else 0) +
   (if decide (Start t h (s+2)) then 1 else 0) ≤ 1:=by
 simp only [beq_iff_eq,decide_eq_true_eq]
 by_cases live : h.site s=t.site s
 · have here : ¬Start t h s:=fun a ↦ a.1 live
   have n:=no_restart t h (Or.inl live) (d:=s+1) (by omega) (by omega)
   have m:=no_restart t h (Or.inl live) (d:=s+2) (by omega) (by omega)
   simp [live,here,n,m]
 by_cases a : Start t h s
 · have n := no_restart t h (Or.inr a) (d:=s+1) (by omega) (by omega)
   have m:=no_restart t h (Or.inr a) (d:=s+2) (by omega) (by omega)
   simp [live,a,n,m]
 by_cases b : Start t h (s+1)
 · have m := no_restart t h (Or.inr b) (d:=s+2) (by omega) (by omega)
   simp [live,a,b,m]
 · simp [live,a,b]
   split <;> decide
variable {q : Nat} (H : Tape q) (t : Mark)
theorem width_le (s : Nat) : Width H t s 2 ≤ q∧Width H t s 3 ≤ q:=by
 have h:=count_four (fun j ↦ (H j).site s == t.site s)
   (fun j ↦ decide (Start t (H j) s)) (fun j ↦ decide (Start t (H j) (s+1)))
   (fun j ↦ decide (Start t (H j) (s+2))) (List.finRange q) (fun j ↦ one_name t (H j) s)
 rw [List.length_finRange] at h
 simp only [Width,show List.range 2 = [0,1] by decide,show List.range 3 = [0,1,2] by decide,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
 omega
theorem spill_load (s : Spill H t) : 7 ≤ q:=by
 obtain ⟨j,_,p⟩:=s
 have h:=width_le H t (3*j)
 split at p <;> omega
end A156.Three
end
section
namespace A156.Three
open A156.Partition A156.Two
variable {q : Nat} (H : Tape q) (t : Mark)
theorem close_leaf (a b : Fin 64) : near (AtLeaf t a) (AtLeaf t b):=by
 unfold AtLeaf near
 omega
theorem leaf_one (l : light H 0 38) {a b : Fin 64} (n : a≠b)
    (p : R H 38 0 (AtLeaf t a)) (r : R H 38 0 (AtLeaf t b)) :
    R H 1 0 (AtLeaf t a) :=
  along H (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (close_leaf t a b)
    (fun e ↦ n (same_owner_injective t a b e)) l p r
def key (p a : Fin 64) (z : Nat) :=
 z=a.val∨z=a.val+(if p.val < a.val then 1027 else 1026)
def encoded (z : Nat):=(64*t.owner+z)%2053
theorem key_lt {p a : Fin 64} {z} (k : key p a z) : z<2053:=by
  unfold key at k
  split at k <;> omega
theorem key_inj {p a b : Fin 64} {z w} (k : key p a z) (g : key p b w)
    (eq : z=w) : a=b:=by
  unfold key at k g
  split at k <;> split at g <;> omega
theorem fresh {p a : Fin 64} {z} (k : key p a z) : z ≠ p.val+1027:=by
  unfold key at k
  split at k <;> omega
theorem code_inj {z w} (hz : z<2053) (hw : w<2053) (eq : encoded t z=encoded t w) : z=w:=by
  unfold encoded at eq
  rw [Nat.add_comm (64*t.owner),Nat.add_comm (64*t.owner),add_cancel,
    Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt hw] at eq
  exact eq
theorem witness (p : Fin 64) {a : Fin 64} (r : R H 1 0 (AtLeaf t a)) :
    ∃ j z,key p a z∧(H j).site 0=encoded t z:=by
  rcases (raw_one H 0 (AtLeaf t a) (Nat.mod_lt _ (by decide))).mp r with ⟨j,hj⟩|⟨⟨i,hi⟩,⟨j,hj⟩⟩
  · exact ⟨j,a.val,.inl rfl,hj⟩
  by_cases gt : p.val<a.val
  · exact ⟨j,a.val+1027,.inr (by rw [if_pos gt]), by
      rw [hj,right,AtLeaf,Nat.mod_add_mod,Nat.add_assoc]; rfl⟩
  · exact ⟨i,a.val+1026,.inr (by rw [if_neg gt]), by
      rw [hi,left,AtLeaf,Nat.mod_add_mod,Nat.add_assoc]; rfl⟩
def uses (p a : Fin 64) (j : Fin q) := ∃ z,key p a z∧(H j).site 0=encoded t z
theorem diff {p a b : Fin 64} {i j : Fin q} (n : a≠b) (u : uses H t p a i)
    (v : uses H t p b j) : i≠j:=by
  intro e
  subst j
  obtain ⟨_,k,r⟩:=u
  obtain ⟨_,g,s⟩:=v
  exact n (key_inj k g (code_inj t (key_lt k) (key_lt g) (r.symm.trans s)))
theorem extra {p a : Fin 64} {i j : Fin q} (u : uses H t p a i)
    (rightAt : (H j).site 0=right (AtLeaf t p)) : i≠j:=by
  intro e
  subst j
  obtain ⟨_,k,r⟩:=u
  rw [right,AtLeaf,Nat.mod_add_mod,Nat.add_assoc] at rightAt
  exact fresh k (code_inj t (key_lt k) (by omega) (r.symm.trans rightAt))
end A156.Three
end
section
namespace A156.Three
open A156.Partition A156.Two
variable {q : Nat} (H : Tape q) (t : Mark)
theorem load_of_indices {i j k l : Fin q} (h : sep i j k l) : 4≤q:=by
  unfold sep at h
  omega
theorem four_leaves {a b c d : Fin 64} (s : sep a b c d)
    (r : R H 1 0 (AtLeaf t a)) (u : R H 1 0 (AtLeaf t b))
    (v : R H 1 0 (AtLeaf t c)) (w : R H 1 0 (AtLeaf t d)) : 4≤q:=by
  obtain ⟨i,hi⟩:=witness H t a r
  obtain ⟨j,hj⟩:=witness H t a u
  obtain ⟨k,hk⟩:=witness H t a v
  obtain ⟨l,hl⟩:=witness H t a w
  obtain ⟨ab,ac,ad,bc,bd,cd⟩:=s
  exact load_of_indices (i:=i) (j:=j) (k:=k) (l:=l)
    ⟨diff H t (p:=a) ab hi hj,diff H t (p:=a) ac hi hk,diff H t (p:=a) ad hi hl,
      diff H t (p:=a) bc hj hk,diff H t (p:=a) bd hj hl,diff H t (p:=a) cd hk hl⟩
theorem three_leaves (hq : q≤3) {a b c : Fin 64} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (r : R H 1 0 (AtLeaf t a)) (u : R H 1 0 (AtLeaf t b))
    (v : R H 1 0 (AtLeaf t c)) : P H 0 (AtLeaf t a):=by
  rcases (raw_one H 0 (AtLeaf t a) (Nat.mod_lt _ (by decide))).mp r with p|⟨_,⟨l,h⟩⟩
  · exact p
  obtain ⟨i,hi⟩:=witness H t a r
  obtain ⟨j,hj⟩:=witness H t a u
  obtain ⟨k,hk⟩:=witness H t a v
  have hh:=load_of_indices (i:=i) (j:=j) (k:=k) (l:=l)
    ⟨diff H t (p:=a) ab hi hj,diff H t (p:=a) ac hi hk,extra H t (a:=a) hi h,
      diff H t (p:=a) bc hj hk,extra H t (a:=b) hj h,extra H t (a:=c) hk h⟩
  omega
theorem windows3 (d : Nat) (hd : d<4) :
  ∃ a b c,a≠b∧a≠c∧b≠c ∧
   window t.leaf d a∧window t.leaf d b∧window t.leaf d c:=by
 let a:=flipLeaf d t.leaf
 let b:=flipLeaf 5 a
 let c:=flipLeaf 4 a
 have w : window t.leaf d a:=has_leaf d (by omega) _
 have wb : window a 5 b:=has_leaf 5 (by decide) _
 have wc : window a 4 c:=has_leaf 4 (by decide) _
 refine ⟨a,b,c,?_⟩
 have cases : d=0∨d=1∨d=2∨d=3:=by omega
 rcases cases with rfl|rfl|rfl|rfl <;>
  simp only [window,branch] at w wb wc ⊢ <;> omega
theorem window_one (hq : q≤3) (priv : Private H t) (ok : RingOK H t)
  {d : Nat} (all : Whole H t d) {a : Fin 64} (w : window t.leaf d a) :
  R H 1 0 (AtLeaf t t.leaf)∧R H 1 0 (AtLeaf t a):=by
 have m:=main_raw H t priv ok 0 (by decide)
 rw [t.start] at m
 have n:=window_ne t w
 have l:=light_three H hq 0 38
 exact ⟨leaf_one H t l n m (all a w),leaf_one H t l n.symm (all a w) m⟩
theorem no_large (hq : q≤3) (priv : Private H t) (ok : RingOK H t)
  {d} (all : Whole H t d) : 4≤d:=by
 apply Classical.byContradiction
 intro too_small
 obtain ⟨a,b,c,ab,ac,bc,wa,wb,wc⟩:=windows3 t d (by omega)
 obtain ⟨x,u⟩:=window_one H t hq priv ok all wa
 have v:=(window_one H t hq priv ok all wb).2
 have w:=(window_one H t hq priv ok all wc).2
 have large:=four_leaves H t (a:=t.leaf) (b:=a) (c:=b) (d:=c)
  ⟨window_ne t wa,window_ne t wb,window_ne t wc,ab,ac,bc⟩ x u v w
 omega
theorem triple_origin (hq : q≤3) (priv : Private H t) (ok : RingOK H t)
  {d} (hd : d<5) (all : Whole H t d) :
  ∃ a b,a≠b∧window t.leaf d a∧window t.leaf d b ∧
   P H 0 (AtLeaf t t.leaf)∧P H 0 (AtLeaf t a)∧P H 0 (AtLeaf t b):=by
 obtain ⟨a,b,ab,wa,wb⟩:=wide t d hd
 obtain ⟨x,u⟩:=window_one H t hq priv ok all wa
 have v:=(window_one H t hq priv ok all wb).2
 have ta:=window_ne t wa
 have tb:=window_ne t wb
 exact ⟨a,b,ab,wa,wb,three_leaves H t hq ta tb ab x u v,
  three_leaves H t hq ta.symm ab tb u x v,
  three_leaves H t hq tb.symm ab.symm ta v x u⟩
end A156.Three
end
section
namespace A156.Three
open A156.Partition A156.Two
variable {q : Nat} (H : Tape q) (t : Mark)
theorem outside {d} (a : First H t d) {w : Fin 64} (hw : window t.leaf d w)
    {j} (eq : (H j).site 0=AtLeaf t w) : (H j).owner≠t.owner:=by
  intro same
  rw [(H j).start,same] at eq
  have leaf:=same_owner_injective t (H j).leaf w eq
  exact a.2.2.2.1 ⟨j,same,leaf.symm ▸ hw⟩
theorem no_alias (target : t.owner<32) (names : ∀ i,(H i).owner<32)
  {d} (a : First H t d) {w : Fin 64} (hw : window t.leaf d w) :
  ¬P H 0 (AtLeaf t w):=by
 rintro ⟨j,hj⟩
 have n:=outside H t a hw hj
 have cap:=names j
 rw [(H j).start,AtLeaf,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hj
 omega
theorem pair_installed (hq : q≤3) (priv : Private H t) (ok : RingOK H t)
   {d} (a : First H t d) (small : d<5) :
   ∃ u v,u≠v∧window t.leaf d u∧window t.leaf d v ∧
     ∃ i j k : Fin q,i≠j∧i≠k∧j≠k ∧
       (H i).site 0=AtLeaf t t.leaf ∧
       (H j).site 0=AtLeaf t u∧(H j).owner≠t.owner ∧
       (H k).site 0=AtLeaf t v∧(H k).owner≠t.owner:=by
 obtain ⟨u,v,n,wu,wv,⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩⟩ :=
   triple_origin H t hq priv ok small a.2.2.2.2
 refine ⟨u,v,n,wu,wv,i,j,k,?_,?_,?_,hi,hj,outside H t a wu hj,hk,outside H t a wv hk⟩
 · intro e
   subst j
   exact window_ne t wu (same_owner_injective t _ _ (hi.symm.trans hj))
 · intro e
   subst k
   exact window_ne t wv (same_owner_injective t _ _ (hi.symm.trans hk))
 · intro e
   subst k
   exact n (same_owner_injective t _ _ (hj.symm.trans hk))
theorem root32 (hq : q≤3) (priv : Private H t) (ok : RingOK H t)
   (target : t.owner<32) (names : ∀ i,(H i).owner<32)
   {d} (a : First H t d) : d=5:=by
 by_cases s : d<5
 · obtain ⟨_,_,_,wu,_,_,p,_⟩:=triple_origin H t hq priv ok s a.2.2.2.2
   exact False.elim (no_alias H t target names a wu p)
 have:=a.1
 omega
theorem root32_pair (hq : q≤3) (priv : Private H t) (ok : RingOK H t)
   (target : t.owner<32) (names : ∀ i,(H i).owner<32)
   {d} (a : First H t d) {w} (hw : window t.leaf d w) :
   P H 0 (left (AtLeaf t w))∧P H 0 (right (AtLeaf t w)) :=
 ((raw_one H 0 (AtLeaf t w) (Nat.mod_lt _ (by decide))).mp
   (window_one H t hq priv ok a.2.2.2.2 hw).2).resolve_left
     (no_alias H t target names a hw)
theorem root16 (hq : q≤3) (priv : Private H t) (ok : RingOK H t)
   (target : t.owner<16) (names : ∀ i,(H i).owner<16)
   {d} (a : First H t d) : False:=by
 obtain ⟨⟨i,h⟩,_⟩ := root32_pair H t hq priv ok (by omega)
   (fun j ↦ Nat.lt_trans (names j) (by decide)) a (has_leaf d a.1 t.leaf)
 have cap:=names i
 rw [(H i).start,left,AtLeaf,Nat.mod_add_mod,Nat.mod_eq_of_lt (by omega),
   Nat.mod_eq_of_lt (by omega)] at h
 omega
end A156.Three
end
section
noncomputable section
namespace A156.Three
open A156.Two A156.Partition A156.Tail A156.C4 A156.Sampling A156.Accepted
def possible (u : Owner) (q c : Nat) : Prop :=
 (c=12→ 7≤q) ∧
 (q≤3→ c=19∨(c=32∧u≠.u16)∨(c=31∧u=.u64))
theorem support {q : Nat} (H : Tape q) (t : Mark) (p : Position)
    (ht : t.owner < owners p) (hh : ∀ i,(H i).owner<owners p) {c} (a : Assigned H t c) :
    possible (stratum p) q c:=by
  obtain ⟨priv,ok,cases⟩:=a
  cases cases with
  | root d a =>
    refine ⟨by omega,?_⟩
    intro hq
    have lower:=no_large H t hq priv ok a.2.2.2.2
    have upper:=a.1
    have e:=(shape_slot p).2
    cases h : stratum p with
    | u16 =>
      rw [h] at e
      rw [e] at ht hh
      exact False.elim (root16 H t hq priv ok ht hh a)
    | u32 =>
      rw [h] at e
      rw [e] at ht hh
      have d5:=root32 H t hq priv ok ht hh a
      exact .inr (.inl ⟨by omega,by decide⟩)
    | u64 =>
      by_cases small : d=4
      · exact .inr (.inr ⟨by omega,rfl⟩)
      · exact .inr (.inl ⟨by omega,by decide⟩)
  | spill _ _ s =>
    have h:=spill_load H t s
    exact ⟨fun _ ↦ h,fun l ↦ False.elim (by omega)⟩
  | fast=>exact ⟨by omega,fun _ ↦ .inl rfl⟩
  | mixed _ _ _ slow _ | two _ _ _ slow _ _ | deep _ _ _ slow _ _ =>
    have h:=slow_load H t priv ok slow
    exact ⟨by omega,fun l ↦ False.elim (by omega)⟩
theorem empty (β : Books) (y : Target) (p : Position) (q c : Nat)
  (s : ¬possible (stratum p) q c) : column (law β y p) q c=0:=by
 have ok:=law_support β y p
 unfold column Mean.prob A156.Tail.sample A156.Tail.joint Mean.bind Mean.point
 apply ok
 intro t ht
 apply supported_tape ok q
 intro H hh
 have no : ¬Assigned H t c:=fun a ↦ s (support H t p ht hh a)
 simp [ind,no]
theorem eliminated (β : Books) (y : Target) (p : Position) (q c : Nat)
  (s : ¬possible (stratum p) q c) : column (law β y p) q c ≤ colUpper (stratum p) q c:=by
 rw [empty β y p q c s,colUpper,Rat.div_def]
 exact Rat.mul_nonneg Rat.natCast_nonneg
  (rat_inv_nonneg_of_pos (Rat.natCast_pos.mpr (Nat.pow_pos (by decide))))
def remaining (β : Books) (y : Target) (E : List Position) :=
 ∀ p ∈ E,∀ q,3 ≤ q→ q < 80→
  ∀ c ∈ selectedCols,possible (stratum p) q c→
   column (law β y p) q c ≤ colUpper (stratum p) q c
end A156.Three
end
end
section
namespace A156.Three
open A156.Partition A156.Two
variable {q : Nat} (H : Tape q) (t : Mark)
def immediateAt (i x : Nat):=P H i x∨P H i (left x)∧P H i (right x)
def rootFree (full : Bool) (d : Nat) :=
 Occupied H t d∨full=true ∧ ∀ a,window t.leaf d a→ immediateAt H 0 (AtLeaf t a)
def rootSupplier (d : Nat) (j : Fin q) :=
 (H j).owner=t.owner∧branch (H j).leaf d=branch t.leaf d
def edgeFree (full : Bool) (e : Nat) :=
 P H (e+1) (sib t e)∨full=true∧e<37 ∧
  P H (e+1) (left (sib t e))∧P H (e+1) (right (sib t e))
def rootTest (full : Bool) (d : Nat) :=
 rootFree H t full d ∨ ∃ j,rootSupplier H t d j∧t.rootRank d ≤ (H j).rootRank d
def edgeTest (full : Bool) (e : Nat) :=
 edgeFree H t full e ∨ ∃ j,sib (H j) e=sib t e∧t.rank e ≤ (H j).rank e
def quick (full : Bool) :=
 Private H t∧(∀ d,d<6→ rootTest H t full d) ∧ ∀ e,e<38→ edgeTest H t full e
theorem direct_root (d) : rootTest H t false d ↔ RootD H t d:=by
 simp only [rootTest,rootFree,rootSupplier,RootD,Bool.false_eq_true,false_and,or_false,and_assoc]
theorem direct_edge (e) : edgeTest H t false e ↔ RingD H t e:=by
 simp only [edgeTest,edgeFree,RingD,Bool.false_eq_true,false_and,or_false]
theorem direct_quick : Direct H t ↔ quick H t false:=by
 simp only [quick,direct_root,direct_edge,Direct,RootOK]
theorem sound_root {d} (h : rootTest H t true d) : RootT H t d:=by
  rcases h with (p|⟨_,w⟩)|⟨j,⟨same,b⟩,r⟩
  · exact .inl (.inl p)
  · exact .inr fun a ha ↦ raw_mono H (by decide : 1≤38)
      ((raw_one H 0 (AtLeaf t a) (Nat.mod_lt _ (by decide))).mpr (w a ha))
  · exact .inl (.inr ⟨j,same,b,r⟩)
theorem sound_edge {e} (h : edgeTest H t true e) : RingT H t e:=by
  rcases h with (p|⟨_,early,both⟩)|rank
  · exact .inl (.inl p)
  · exact .inr (raw_mono H (show 1≤37-e by omega)
      ((raw_one H _ (sib t e) (Nat.mod_lt _ (by decide))).mpr (.inr both)))
  · exact .inl (.inr rank)
theorem sound (h : quick H t true) : Full H t :=
 ⟨h.1,fun d hd ↦ sound_root H t (h.2.1 d hd),fun e he ↦ sound_edge H t (h.2.2 e he)⟩
theorem needed_root (hq : q≤3) (h : Full H t) (d) (hd : d<6) : rootTest H t true d:=by
 rcases h.2.1 d hd with (p|⟨j,same,b,r⟩)|w
 · exact .inl (.inl p)
 · exact .inr ⟨j,⟨same,b⟩,r⟩
 · exact .inl (.inr ⟨rfl,fun a ha ↦ (raw_one H 0 (AtLeaf t a)
     (Nat.mod_lt _ (by decide))).mp (window_one H t hq h.1 h.2.2 w ha).2⟩)
theorem needed_edge (hq : q≤3) (priv : Private H t) (ok : RingOK H t)
   (e) (he : e<38) : edgeTest H t true e:=by
 by_cases a : RingD H t e
 · exact a.imp_left Or.inl
 have hole : Hole H t e:=⟨he,a⟩
 have bound:=hole_bound H t ok hole
 have r : Repair H t e 1 :=
   Classical.byContradiction fun miss ↦ by
     have:=slow_load H t priv ok (e:=e) ⟨hole,miss⟩
     omega
 have f:=(raw_one H (e+1) (sib t e) (Nat.mod_lt _ (by decide))).mp r
 exact .inl (f.imp_right (fun both ↦ ⟨rfl,by omega,both⟩))
theorem full_quick (hq : q≤3) : Full H t ↔ quick H t true :=
 ⟨fun h ↦ ⟨h.1,needed_root H t hq h,needed_edge H t hq h.1 h.2.2⟩,sound H t⟩
def label (c : Nat) :=
 (c=19∧RootOK H t) ∨ ∃ d,c=27+d∧d<6 ∧ ¬RootD H t d ∧ ∀ i,i<d→ RootD H t i
theorem assignment_label (hq : q≤3) {c} (a : Assigned H t c) : label H t c:=by
  obtain ⟨priv,ok,k⟩:=a
  cases k with
  | root d u=>exact .inr ⟨d,rfl,u.1,u.2.1,u.2.2.1⟩
  | fast ready=>exact .inl ⟨rfl,ready⟩
  | spill _ _ s=>have:=spill_load H t s; omega
  | mixed _ _ _ slow _ | two _ _ _ slow _ _ | deep _ _ _ slow _ _ =>
    have:=slow_load H t priv ok slow
    omega
theorem label_unique {c v} (a : label H t c) (b : label H t v) : c=v:=by
  rcases a with ⟨e,ok⟩|⟨i,e,l,n,p⟩ <;> rcases b with ⟨f,yes⟩|⟨j,f,u,m,r⟩
  · exact e.trans f.symm
  · exact False.elim (m (ok j u))
  · exact False.elim (n (yes i l))
  · have h : ¬(i<j):=fun lt ↦ n (r i lt)
    have g : ¬(j<i):=fun lt ↦ m (p j lt)
    omega
theorem quick_column (hq : q≤3) (c) :
   Extra H t∧Assigned H t c ↔ quick H t true ∧ ¬quick H t false∧label H t c:=by
 constructor
 · rintro ⟨⟨f,d⟩,a⟩
   exact ⟨(full_quick H t hq).mp f,mt (direct_quick H t).mpr d,assignment_label H t hq a⟩
 · rintro ⟨f,d,b⟩
   have e : Extra H t:=⟨sound H t f,mt (direct_quick H t).mp d⟩
   obtain ⟨_,a⟩:=A156.Partition.covered H t e
   have u:=label_unique H t (assignment_label H t hq a) b
   exact ⟨e,u ▸ a⟩
end A156.Three
end
section
namespace A156.Three
open A156.Partition
variable {q : Nat} (H : Tape q) (t : Mark)
theorem root_mono {d} (a : RootD H t d) : rootTest H t true d:=by
  rcases a with p|⟨j,s,b,r⟩
  · exact .inl (.inl p)
  · exact .inr ⟨j,⟨s,b⟩,r⟩
theorem direct_short (h : Direct H t) : quick H t true :=
 ⟨h.1,fun d hd ↦ root_mono H t (h.2.1 d hd),fun e he ↦ (h.2.2 e he).imp_left Or.inl⟩
theorem fast_data {c} (h : Case H t c) (e : c=19) :
    RootOK H t ∧ ¬Spill H t∧(∀ i,Hole H t i→ Repair H t i 1):=by
  cases h with
  | fast r no _ a=>exact ⟨r,no,a⟩
  | _=>omega
end A156.Three
end
section
namespace A156.Three
open A156.Partition
variable {q : Nat} (H : Tape q) (t : Mark) (f : Bool)
def guardMask : Demand q 6 where
 free d:=rootFree H t f d.val
 eligible d:=rootSupplier H t d.val
def tripleMask (w : Fin 12) : Demand q 3 where
 free r:=edgeFree H t f (3*w.val+r.val)
 eligible r j:=sib (H j) (3*w.val+r.val)=sib t (3*w.val+r.val)
def lastMask : Demand q 4 where
 free r:=r.val<2∧edgeFree H t f (36+r.val)
 eligible r j:=if r.val<2 then sib (H j) (36+r.val)=sib t (36+r.val)
  else (H j).site 38=t.site 38
def readLast (h : Mark) (r : Fin 4) :=
 if s : r.val<2 then h.rank (36+r.val)
 else h.bottom ⟨r.val-2,by omega⟩
def atRoot:=meets (guardMask H t f) (fun r ↦ t.rootRank r.val)
 (fun j r ↦ (H j).rootRank r.val)
def atTriples := ∀ w : Fin 12,meets (tripleMask H t f w)
 (fun r ↦ t.rank (3*w.val+r.val)) (fun j r ↦ (H j).rank (3*w.val+r.val))
def atLast:=meets (lastMask H t f) (readLast t) (fun j ↦ readLast (H j))
theorem guard_iff : atRoot H t f ↔ ∀ d,d<6→ rootTest H t f d :=
 ⟨fun a d hd ↦ a ⟨d,hd⟩,fun b d ↦ b d.val d.isLt⟩
theorem triples_iff : atTriples H t f ↔ ∀ e,e<36→ edgeTest H t f e:=by
 constructor
 · intro a e he
   have p : edgeTest H t f (3*(e/3)+e%3):=a ⟨e/3,by omega⟩ ⟨e%3,by omega⟩
   rwa [show 3*(e/3)+e%3=e by omega] at p
 · exact fun a w r ↦ a (3*w.val+r.val) (by omega)
theorem last_iff : atLast H t f ↔ edgeTest H t f 36∧edgeTest H t f 37∧Private H t:=by
 have choices : ∀ r : Fin 4,r=0∨r=1∨r=2∨r=3:=by decide
 have pv : ∀ r : Fin 2,r=0∨r=1:=by decide
 constructor
 · intro a
   have first:=a 0
   have second:=a 1
   refine ⟨first.imp_left And.right,second.imp_left And.right,?_⟩
   intro k
   rcases pv k with h|h
   · rw [h]
     exact (a 2).resolve_left (fun no ↦ (by decide : ¬(2:Nat)<2) no.1)
   · rw [h]
     exact (a 3).resolve_left (fun no ↦ (by decide : ¬(3:Nat)<2) no.1)
 · rintro ⟨a,b,p⟩ r
   rcases choices r with h|h|h|h <;> rw [h]
   · exact a.imp_left (fun z ↦ ⟨by decide,z⟩)
   · exact b.imp_left (fun z ↦ ⟨by decide,z⟩)
   · exact .inr (p 0)
   · exact .inr (p 1)
theorem masks : quick H t f ↔ atRoot H t f∧atTriples H t f∧atLast H t f:=by
 rw [guard_iff,triples_iff,last_iff]
 constructor
 · exact fun z ↦ ⟨z.2.1,fun e he ↦ z.2.2 e (by omega),
     z.2.2 36 (by decide),z.2.2 37 (by decide),z.1⟩
 · rintro ⟨r,o,a,b,p⟩
   refine ⟨p,r,?_⟩
   intro e he
   rcases (show e<36∨e=36∨e=37 by omega) with hs|hs|hs
   · exact o e hs
   · exact hs ▸ a
   · exact hs ▸ b
end A156.Three
end

