import ShrincsGolfCandidate.Caps2833.Signer.ForestCanonicalDomain

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KG.Heap
open Signer
set_option autoImplicit false
set_option maxHeartbeats 260000

def leaf (i : Nat) := if i<124 then 512+i else 194+i
def node (d i : Nat) := 2^(9-d)+i

theorem leaf_deep (i : Nat) (hi : i<124) : leaf i=node 0 i :=by simp [leaf,node,hi]
theorem leaf_short (i : Nat) (lo : 62≤ i) (hi : i<256) : leaf (i+62)=node 1 i :=by
  simp [leaf,node,show ¬ i+62<124 by omega];omega
theorem different_leaves {i j : Nat} (hi : i<318) (hj : j<318) :
    leaf i=leaf j ↔ i=j :=by unfold leaf;split <;> split <;> omega
theorem short_separation (lf i : Nat) (h1 : 124≤lf) (h2 : lf<318) (h3 : i<62) :
  leaf lf≠node 1 i :=by simp [leaf,node,show ¬lf<124 by omega];omega

theorem child_addr (d : Fin 9) (i : Nat) :
    node d (2*i)=2*node (d.val+1) i ∧ node d (2*i+1)=2*node (d.val+1) i+1 :=by
  have sm:=d.isLt
  have h : 9-d.val=(9-(d.val+1))+1:=by omega
  simp only [node,h,pow_succ];omega

theorem rowCapacity (d : Fin 9) :
    let n:=rowWidth false 3 (d.val+1)
    n>0 ∧ n≤2^(9-(d.val+1)) ∧ (d.val=0 → n=62) :=by fin_cases d <;> decide

theorem coding (d : Fin 9) (i : Nat) (hi : i<rowWidth false 3 (d.val+1)) :
    node (d.val+1) i≤511 ∧ 2*node (d.val+1) i+1<1024 ∧
    node (d.val+1) i<2*node (d.val+1) i :=by
  fin_cases d <;> simp [node,rowWidth,height] at * <;> omega

#print axioms child_addr
#print axioms coding
end ShrincsGolfCandidate.Caps2833.KG.Heap
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Pool
open ShrincsGolf Logical
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192

/-- Literal keygen pool offsets are 24 bytes apart, starting at address 0x220000. -/
def physicalIndex (leaf chain : Nat) :=
  if leaf<124 then leaf*21+chain else 2604+(leaf-124)*20+chain

def physicalLocation (cell : Nat) : Logical.Location :=
  if cell<2560 then ⟨258*(cell/512),512,cell%512⟩
  else if cell<2604 then ⟨1290,44,cell-2560⟩
  else if cell<6188 then ⟨1314+258*((cell-2604)/512),512,(cell-2604)%512⟩
  else ⟨3120,296,cell-6188⟩

theorem top_location (leaf chain : Nat) (hl : leaf<318)
    (hc : chain<(if leaf<124 then 21 else 20)) (route : Bool) :
    physicalLocation (physicalIndex leaf chain) = Logical.startLocation route 3 leaf chain := by
  by_cases deep : leaf<124
  · rw [if_pos deep] at hc
    have extent : leaf*21+chain<2604 :=by omega
    simp [physicalLocation,physicalIndex,startLocation,deep,extent]
  · rw [if_neg deep] at hc
    let j:=(leaf-124)*20+chain
    have lo : ¬(2604+j<2560) :=by omega
    have next : ¬(2604+j<2604) :=by omega
    have shared : (2604+j<6188 ↔ j<3584) :=by omega
    have tail : 2604+j-6188=j-3584 :=by omega
    rw [physicalIndex,if_neg deep,Nat.add_assoc]
    unfold startLocation
    rw [if_pos rfl,if_neg deep]
    change physicalLocation (2604+j) =
      (if j<3584 then ⟨1314+258*(j/512),512,j%512⟩ else ⟨3120,296,j-3584⟩)
    unfold physicalLocation
    rw [if_neg lo,if_neg next,show 2604+j-2604=j by omega,tail]
    by_cases h : j<3584
    · rw [if_pos ((shared).2 h),if_pos h]
    · rw [if_neg (fun x=>h (shared.1 x)),if_neg h]


theorem valid (cell : Nat) (inside : cell<6484) :
  let loc:=physicalLocation cell
  loc.slot<loc.size ∧ loc.first + PacketModel.lowWords loc.size + PacketModel.highWords loc.size≤3270 := by
  unfold physicalLocation;split <;> (try split) <;> (try split) <;>
    simp [PacketModel.lowWords,PacketModel.highWords] <;> omega

theorem full_pool (tape : List Dig) (r : Bool) (lf c : Nat) (hl : lf<318)
    (hc : c<(if lf<124 then 21 else 20)) (tree : Nat) :
  let cell:=physicalIndex lf c
  let loc:=physicalLocation cell
  PacketModel.node loc.size (fun j=>(tape[loc.first+j]?).getD 0) loc.slot=Signer.startsFrom tape r 3 tree lf c := by
  dsimp only
  rw [top_location lf c hl hc r]
  rfl

#print axioms top_location
#print axioms full_pool
end ShrincsGolfCandidate.Caps2833.KG.Pool
end

section

namespace ShrincsGolfCandidate.Caps2833.KG.Cohorts
open PacketModel
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192

structure Cohort where
  size : Nat
  firstLabel : Nat
  firstQuery : Nat
  deriving BEq,DecidableEq

/-- Order of the four executable call sites: five 512-label packets, a 44-label
packet, seven 512-label packets, and a 296-label packet. -/
def cohort (i : Nat) : Cohort :=
  if i<5 then ⟨512,512*i,258*i⟩
  else if i=5 then ⟨44,2560,1290⟩
  else if i<13 then ⟨512,2604+512*(i-6),1314+258*(i-6)⟩
  else ⟨296,6188,3120⟩

def queryCount (i : Nat) := lowWords (cohort i).size+highWords (cohort i).size

theorem boundaries : (cohort 0).firstLabel=0 ∧ (cohort 0).firstQuery=0 ∧
  (∀ i : Fin 13,(cohort (i.val+1)).firstLabel=(cohort i.val).firstLabel+(cohort i.val).size ∧
   (cohort (i.val+1)).firstQuery=(cohort i.val).firstQuery+queryCount i.val) ∧
  (cohort 13).firstLabel+(cohort 13).size=6484 ∧ (cohort 13).firstQuery+queryCount 13=3270 :=by decide +kernel

theorem packet_of (cell : Nat) (inside : cell<6484) :
  let i:=if cell<2560 then cell/512 else if cell<2604 then 5 else if cell<6188 then 6+(cell-2604)/512 else 13
  i<14 ∧ (cohort i).firstLabel≤cell ∧ cell<(cohort i).firstLabel+(cohort i).size ∧
  Pool.physicalLocation cell=⟨(cohort i).firstQuery,(cohort i).size,cell-(cohort i).firstLabel⟩ := by
  dsimp only
  by_cases a : cell<2560
  · have b : cell/512<5:=by omega
    simp only [if_pos a,cohort,if_pos b,Pool.physicalLocation]
    refine ⟨by omega,by omega,by omega,?_⟩
    congr 1;omega
  · by_cases b : cell<2604
    · simp [if_neg a,if_pos b,cohort,Pool.physicalLocation];omega
    · by_cases c : cell<6188
      · have d : 6+(cell-2604)/512<13:=by omega
        have e : ¬6+(cell-2604)/512<5:=by omega
        have f : 6+(cell-2604)/512≠5:=by omega
        simp only [if_neg a,if_neg b,if_pos c,cohort,if_neg e,if_neg f,if_pos d,Pool.physicalLocation]
        refine ⟨by omega,by omega,by omega,?_⟩
        rw [show 6+(cell-2604)/512-6=(cell-2604)/512 by omega,
          show cell-(2604+512*((cell-2604)/512))=(cell-2604)%512 by omega]
      · simp [if_neg a,if_neg b,if_neg c,cohort,Pool.physicalLocation];omega

#print axioms boundaries
#print axioms packet_of
end ShrincsGolfCandidate.Caps2833.KG.Cohorts
end
