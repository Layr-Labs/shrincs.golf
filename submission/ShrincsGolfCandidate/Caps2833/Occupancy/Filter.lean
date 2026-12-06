import ShrincsGolfCandidate.Caps2833.Occupancy.CDFCore

set_option Elab.async false

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
def atSite (hist : List Receipt) (p : Site) := hist.filter fun d=>decide (d.pos=p)
theorem visited_matches (hist : List Receipt) (p : Site) (r o : Nat) :
    visited (atSite hist p) p r o ↔ visited hist p r o := by
  constructor
  · exact visited_mono (by intro x hx;exact (List.mem_filter.mp hx).1)
  · rintro ⟨x,hx,hp,ho⟩;refine ⟨x,?_,hp,ho⟩;simp [atSite,List.mem_filter,hx,hp]

theorem known_matches (hist : List Receipt) (p : Site) :
    ∀k o,knownRev (atSite hist p) p k o ↔ knownRev hist p k o
 | 0,o => visited_matches _ _ _ _
 | k+1,o => by
   simp only [knownRev]
   split_ifs
   · exact visited_matches .. 
   · exact or_congr (visited_matches ..) (forall_congr' fun y=>known_matches hist p k _)
   · exact Iff.rfl

theorem direct_matches (hist : List Receipt) (t : Receipt) (r:Fin 12) (j:Fin 5) :
    direct (atSite hist t.pos) t r j ↔ direct hist t r j := by
  constructor
  · rintro ⟨x,hx,rest⟩;exact ⟨x,(List.mem_filter.mp hx).1,rest⟩
  · rintro ⟨x,hx,hp,rest⟩;refine ⟨x,?_,hp,rest⟩;simp [atSite,hx,hp]

theorem bottomUp_matches (hist : List Receipt) (t : Receipt) (r:Fin 12) (j:Fin 5) :
    bottomUp (atSite hist t.pos) t r j ↔ bottomUp hist t r j := by
  exact forall_congr' fun _=>imp_congr_right fun _=>known_matches .. 

theorem cover_matches (hist : List Receipt) (t : Receipt) :
    bgsCoveredList (atSite hist t.pos) t ↔ bgsCoveredList hist t := by
  unfold bgsCoveredList
  apply forall_congr';intro r;apply forall_congr';intro j
  apply imp_congr_right;intro _
  exact or_congr (direct_matches ..) (and_congr_right fun _=>bottomUp_matches ..)

theorem cover_iff_same_site {a b : List Receipt} (t : Receipt)
    (same : ∀d,d.pos=t.pos → (d∈a ↔ d∈b)) :
    bgsCoveredList a t ↔ bgsCoveredList b t := by
  rw [←cover_matches a,←cover_matches b]
  apply Iff.intro <;> apply bgsCoveredList_mono
  · intro d hd
    simp only [atSite,List.mem_filter,decide_eq_true_eq] at hd ⊢
    exact ⟨(same d hd.2).1 hd.1,hd.2⟩
  · intro d hd
    simp only [atSite,List.mem_filter,decide_eq_true_eq] at hd ⊢
    exact ⟨(same d hd.2).2 hd.1,hd.2⟩

#print axioms cover_iff_same_site
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Grid
open ShrincsGolfCandidate.Caps2833.Forest.Rows
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000

def address (axis:List Nat) (w:Nat) : Nat := match axis with
 | []=>0
 | D::tail=>(w%32+1)+D*address tail (w/32)
def insert (r:Bool) (j:Nat) (axis:List Nat) (start count:Nat) : Nat :=
 let src:=cells r j
 (List.range count).foldl (fun total o=>
   let i:=start+o
   let c:=cell src.2 i
   total+(expected r j i <<< (17*address axis (c/65536)))) 0
def geometry (b:Nat) : Nat→List Nat→List (Nat×Nat×Nat)
 | _,[]=>[]
 | fuel,D::rest=>
   ((List.range fuel).filterMap fun k=>
     if 2^k<D then some (b,D,2^k) else none) ++ geometry (b*D) fuel rest
def stage (V x:Nat) (bdh:Nat×Nat×Nat) :=
 let (b,D,h):=bdh
 let slab:=17*b*D
 let localMask:=((2^(17*b*(D-h))-1) <<< (17*b*h))
 let mask:=localMask*((2^(17*V)-1)/(2^slab-1))
 x+((x <<< (17*b*h)) &&& mask)

def prefixGrid (r:Bool) (j:Nat) (axis:List Nat) :=
 (geometry 1 6 axis).foldl (stage axis.prod) (insert r j axis 0 (cells r j).1)
end F5Caps2833.Occupancy.Grid
end
