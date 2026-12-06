import Mathlib.Tactic.ByContra
import ShrincsGolfCandidate.Caps2833.Forest.Rows
import ShrincsGolfCandidate.Caps2833.Occupancy.GridLedger
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ShrincsGolfCandidate.Caps2833.Occupancy.CDFCore

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Bounds
open ShrincsGolfCandidate.Caps2833.Forest.Rows
set_option autoImplicit false
def rankCount : Nat → Nat
 | 0 => 2048 | 1 | 2 | 3 | 4 | 6 | 7 => 1024 | 5 => 65536
 | 8 | 9 | 10 => 8192 | 11 => 16384 | _ => 0
theorem last_cell (r : Bool) (j : Fin 12) : 0 < (cells r j.val).1 ∧
  cell (cells r j.val).2 ((cells r j.val).1-1) % 65536+1=rankCount j.val := by
  exact (by decide +kernel : ∀ (v : Bool) (i : Fin 12), 0 < (cells v i.val).1 ∧ cell (cells v i.val).2 ((cells v i.val).1-1) % 65536+1=rankCount i.val) r j

theorem select_bounded (cs : Array Nat) (rk n : Nat) (last : rk ≤ cell cs (n-1)%65536) :
    ∀ k lo hi, lo<n → hi≤n → select cs rk k lo hi<n
  | 0,_,_,hl,_ => hl
  | k+1,lo,hi,hl,hh => by
    rw [select];split
    · rename_i run
      dsimp only
      split
      · apply select_bounded cs rk n last k _ _ hl;omega
      · rename_i miss
        apply select_bounded cs rk n last k _ _ _ hh
        by_contra! h
        have eq:(lo+hi)/2=n-1 := by omega
        exact miss (eq ▸ last)
    · exact hl

theorem selected_in_range (r : Bool) (j : Fin 12) (rk : Nat) (hr : rk<rankCount j.val) :
  select (cells r j.val).2 rk 12 0 (cells r j.val).1 < (cells r j.val).1 := by
  have h:=last_cell r j
  exact select_bounded _ _ _ (by omega) _ _ _ h.1 le_rfl
#print axioms selected_in_range
end F5Caps2833.Occupancy.Bounds
end

section
namespace F5Caps2833.Occupancy.Mask
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
theorem sum_fin : ∀ (n:Nat) (f:Fin n→Nat),sum n f=∑i,f i
 | 0,f=>by simp [sum]
 | n+1,f=>by rw [sum,Fin.sum_univ_succ,sum_fin n]

def packing (n:Nat) (p:Fin n→Bool) :=pack n (fun i=>mask (p i))
def meet (n:Nat) : List (Fin n→Bool)→BitVec (17*n)
 | []=>packing n (fun _=>true)
 | p::rest=>packing n p &&& meet n rest

theorem and_mask (n:Nat) (p q:Fin n→Bool) :
 packing n p &&& packing n q=packing n (fun i=>p i && q i) := by
   unfold packing;rw [pack_filter]
   apply congrArg (pack n);funext i
   change (if q i then mask (p i) else 0)=mask (p i && q i)
   cases a:p i <;> cases b:q i <;> rfl
theorem meet_packing (n:Nat) : ∀ ps:List (Fin n→Bool),meet n ps=packing n (fun i=>ps.all fun p=>p i)
 | []=>rfl
 | p::ps=>by rw [meet,meet_packing n ps,and_mask];rfl

/-- Count a vector-valued rectangular donor event by physical coefficient masks, with every
coefficient retained at its actual frequency. The full row total serves all its rectangles. -/
theorem rectangular_sum (n:Nat) (f:Fin n→Cell) (filters:List (Fin n→Bool)) (h:(∑i,(f i).toNat)<131071) :
   ((pack n f &&& meet n filters).toNat)%131071 =
   ∑i,if filters.all (fun p=>p i) then (f i).toNat else 0 := by
   rw [meet_packing]
   unfold packing
   rw [selected_sum,sum_fin]
   rw [sum_fin]
   apply lt_of_le_of_lt _ h
   apply Finset.sum_le_sum;intro i _
   split <;> omega
#print axioms rectangular_sum
end F5Caps2833.Occupancy.Mask
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 1300000
def relocate (e:Site≃Site) (x:Receipt) : Receipt := {x with pos:=e x.pos}
theorem relocated_owner (e:Site≃Site) (x:Receipt) : ∀j,ownerNat (relocate e x) j=ownerNat x j
 | 0=>rfl
 | n+1=>by rw [ownerNat,ownerNat,relocated_owner e x n];rfl
private theorem visible (e:Site≃Site) (h:List Receipt) (p:Site) (j o:Nat) :
 visited (h.map (relocate e)) (e p) j o ↔ visited h p j o := by
   simp only [visited,List.mem_map,exists_exists_and_eq_and,relocated_owner]
   constructor
   · rintro ⟨x,hm,hp,ho⟩;exact ⟨x,hm,e.injective hp,ho⟩
   · rintro ⟨x,hm,hp,ho⟩;exact ⟨x,hm,congrArg e hp,ho⟩
private theorem known (e:Site≃Site) (h:List Receipt) (p:Site) : ∀j o,
 knownRev (h.map (relocate e)) (e p) j o ↔ knownRev h p j o
 | 0,o=>visible e h p 11 o
 | j+1,o=>by
   rw [knownRev,knownRev]
   split
   · exact visible ..
   · split
     · simp only [visible,known e h p j]
     · rfl
private theorem dir (e:Site≃Site) (h:List Receipt) (t:Receipt) (r:Fin 12) (j:Fin 5) :
 direct (h.map (relocate e)) (relocate e t) r j ↔ direct h t r j := by
   simp only [direct,List.mem_map,exists_exists_and_eq_and,relocated_owner]
   constructor
   · rintro ⟨x,hm,hp,ho,m⟩;exact ⟨x,hm,e.injective hp,ho,m⟩
   · rintro ⟨x,hm,hp,ho,m⟩;exact ⟨x,hm,congrArg e hp,ho,m⟩
theorem relocated_coverage (e:Site≃Site) (h:List Receipt) (t:Receipt) :
 bgsCoveredList (h.map (relocate e)) (relocate e t) ↔ bgsCoveredList h t := by
   unfold bgsCoveredList; simp only [dir,bottomUp,relocated_owner]
   have hk:=known e h t.pos
   change (∀ r j, _→direct h t r j ∨ (_ ∧ ∀ x:Fin 16, _→knownRev _ (e t.pos) _ _)) ↔ _
   simp only [hk]
   rfl
#print axioms relocated_coverage
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open ShrincsGolfCandidate.Caps2833.Forest.Rows
set_option autoImplicit false

def cellCheck (r : Bool) (j i : Nat) : Bool :=
  let (n,cs) := cells r j
  decide (lower cs i+expected r j i=endpoint cs i+1 ∧
        (i+1<n → lexKey (packedWord cs i)<lexKey (packedWord cs (i+1))))

def sliceCheck (r : Bool) (j start n : Nat) := (List.range n).all fun d=>cellCheck r j (start+d)

theorem slice_join {r : Bool} {j s n m : Nat}
    (a : sliceCheck r j s n=true) (b : sliceCheck r j (s+n) m=true) :
    sliceCheck r j s (n+m)=true := by
  simp only [sliceCheck,List.all_eq_true,List.mem_range] at *
  intro i hi
  by_cases hn : i<n
  · exact a i hn
  · have h:=b (i-n) (by omega)
    simpa only [show s+n+(i-n)=s+i by omega] using h

theorem check_of_slice {r : Bool} {j n : Nat} (hlen : (cells r j).1=n)
    (head : 0<n ∧ n<4096 ∧ endpoint (cells r j).2 (n-1)+1=rankCount j)
    (rest : sliceCheck r j 0 n=true) : checkCells r j=true := by
  unfold checkCells
  generalize he : cells r j=z at *
  obtain ⟨len,cs⟩:=z
  change len=n at hlen
  subst len
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨head,?_⟩
  simp only [sliceCheck,cellCheck,he,Nat.zero_add] at rest
  exact rest

end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part0 : sliceCheck false 0 0 16=true := by decide +kernel
private theorem part16 : sliceCheck false 0 16 16=true := by decide +kernel
private theorem part32 : sliceCheck false 0 32 16=true := by decide +kernel
private theorem part48 : sliceCheck false 0 48 16=true := by decide +kernel
private theorem part64 : sliceCheck false 0 64 16=true := by decide +kernel
theorem chunk0R0B0 : sliceCheck false 0 0 80=true := (slice_join (r:=false) (j:=0) (s:=0) (n:=32) (m:=48) (slice_join (r:=false) (j:=0) (s:=0) (n:=16) (m:=16) part0 part16) (slice_join (r:=false) (j:=0) (s:=32) (n:=16) (m:=32) part32 (slice_join (r:=false) (j:=0) (s:=48) (n:=16) (m:=16) part48 part64)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part80 : sliceCheck false 0 80 16=true := by decide +kernel
private theorem part96 : sliceCheck false 0 96 16=true := by decide +kernel
private theorem part112 : sliceCheck false 0 112 16=true := by decide +kernel
private theorem part128 : sliceCheck false 0 128 16=true := by decide +kernel
private theorem part144 : sliceCheck false 0 144 16=true := by decide +kernel
theorem chunk0R0B1 : sliceCheck false 0 80 80=true := (slice_join (r:=false) (j:=0) (s:=80) (n:=32) (m:=48) (slice_join (r:=false) (j:=0) (s:=80) (n:=16) (m:=16) part80 part96) (slice_join (r:=false) (j:=0) (s:=112) (n:=16) (m:=32) part112 (slice_join (r:=false) (j:=0) (s:=128) (n:=16) (m:=16) part128 part144)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part160 : sliceCheck false 0 160 16=true := by decide +kernel
private theorem part176 : sliceCheck false 0 176 16=true := by decide +kernel
private theorem part192 : sliceCheck false 0 192 16=true := by decide +kernel
private theorem part208 : sliceCheck false 0 208 16=true := by decide +kernel
private theorem part224 : sliceCheck false 0 224 16=true := by decide +kernel
theorem chunk0R0B2 : sliceCheck false 0 160 80=true := (slice_join (r:=false) (j:=0) (s:=160) (n:=32) (m:=48) (slice_join (r:=false) (j:=0) (s:=160) (n:=16) (m:=16) part160 part176) (slice_join (r:=false) (j:=0) (s:=192) (n:=16) (m:=32) part192 (slice_join (r:=false) (j:=0) (s:=208) (n:=16) (m:=16) part208 part224)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part240 : sliceCheck false 0 240 6=true := by decide +kernel
theorem chunk0R0B3 : sliceCheck false 0 240 6=true := part240
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
theorem audit0_0 : checkCells false 0=true :=
 check_of_slice (r:=false) (j:=0) (n:=246) (by decide +kernel) (by decide +kernel) (slice_join (r:=false) (j:=0) (s:=0) (n:=160) (m:=86) (slice_join (r:=false) (j:=0) (s:=0) (n:=80) (m:=80) chunk0R0B0 chunk0R0B1) (slice_join (r:=false) (j:=0) (s:=160) (n:=80) (m:=6) chunk0R0B2 chunk0R0B3))
end F5Caps2833.Occupancy
end
