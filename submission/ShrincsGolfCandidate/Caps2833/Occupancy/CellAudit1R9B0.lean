import ShrincsGolfCandidate.Caps2833.Occupancy.RankBounds
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit0R1B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit0R2B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit0R3B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit0R4B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit0R5B9
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit0R7B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit0R8B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit0R9B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit0R10B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit0R11B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R0B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R1B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R2B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R3B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R4B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R5B8
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R7B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R8B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R10B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R11B0
import ShrincsGolfCandidate.Caps2833.Occupancy.CDFCore
import Init
import Mathlib.Algebra.BigOperators.Fin
import Init.Data.BitVec.Lemmas
import Init.Omega
import Mathlib.Algebra.BigOperators.Group.List.Basic
import ShrincsGolfCandidate.Caps2833.Forest.DigitFacts
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

set_option Elab.async false

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part0 : sliceCheck true 9 0 16=true := by decide +kernel
private theorem part16 : sliceCheck true 9 16 16=true := by decide +kernel
private theorem part32 : sliceCheck true 9 32 16=true := by decide +kernel
private theorem part48 : sliceCheck true 9 48 16=true := by decide +kernel
private theorem part64 : sliceCheck true 9 64 16=true := by decide +kernel
theorem chunk1R9B0 : sliceCheck true 9 0 80=true := (slice_join (r:=true) (j:=9) (s:=0) (n:=32) (m:=48) (slice_join (r:=true) (j:=9) (s:=0) (n:=16) (m:=16) part0 part16) (slice_join (r:=true) (j:=9) (s:=32) (n:=16) (m:=32) part32 (slice_join (r:=true) (j:=9) (s:=48) (n:=16) (m:=16) part48 part64)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part80 : sliceCheck true 9 80 16=true := by decide +kernel
private theorem part96 : sliceCheck true 9 96 16=true := by decide +kernel
private theorem part112 : sliceCheck true 9 112 16=true := by decide +kernel
private theorem part128 : sliceCheck true 9 128 16=true := by decide +kernel
private theorem part144 : sliceCheck true 9 144 16=true := by decide +kernel
theorem chunk1R9B1 : sliceCheck true 9 80 80=true := (slice_join (r:=true) (j:=9) (s:=80) (n:=32) (m:=48) (slice_join (r:=true) (j:=9) (s:=80) (n:=16) (m:=16) part80 part96) (slice_join (r:=true) (j:=9) (s:=112) (n:=16) (m:=32) part112 (slice_join (r:=true) (j:=9) (s:=128) (n:=16) (m:=16) part128 part144)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private theorem part160 : sliceCheck true 9 160 16=true := by decide +kernel
private theorem part176 : sliceCheck true 9 176 16=true := by decide +kernel
private theorem part192 : sliceCheck true 9 192 16=true := by decide +kernel
private theorem part208 : sliceCheck true 9 208 16=true := by decide +kernel
private theorem part224 : sliceCheck true 9 224 1=true := by decide +kernel
theorem chunk1R9B2 : sliceCheck true 9 160 65=true := (slice_join (r:=true) (j:=9) (s:=160) (n:=32) (m:=33) (slice_join (r:=true) (j:=9) (s:=160) (n:=16) (m:=16) part160 part176) (slice_join (r:=true) (j:=9) (s:=192) (n:=16) (m:=17) part192 (slice_join (r:=true) (j:=9) (s:=208) (n:=16) (m:=1) part208 part224)))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
theorem audit1_9 : checkCells true 9=true :=
 check_of_slice (r:=true) (j:=9) (n:=225) (by decide +kernel) (by decide +kernel) (slice_join (r:=true) (j:=9) (s:=0) (n:=80) (m:=145) chunk1R9B0 (slice_join (r:=true) (j:=9) (s:=80) (n:=80) (m:=65) chunk1R9B1 chunk1R9B2))
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
theorem allCells (r : Bool) (j : Fin 12) : checkCells r j.val = true := by
  cases r
  · exact Fin.cases audit0_0 (Fin.cases audit0_1 (Fin.cases audit0_2 (Fin.cases audit0_3 (Fin.cases audit0_4 (Fin.cases audit0_5 (Fin.cases audit0_6 (Fin.cases audit0_7 (Fin.cases audit0_8 (Fin.cases audit0_9 (Fin.cases audit0_10 (Fin.cases audit0_11 (fun z=>Fin.elim0 z)))))))))))) j
  · exact Fin.cases audit1_0 (Fin.cases audit1_1 (Fin.cases audit1_2 (Fin.cases audit1_3 (Fin.cases audit1_4 (Fin.cases audit1_5 (Fin.cases audit1_6 (Fin.cases audit1_7 (Fin.cases audit1_8 (Fin.cases audit1_9 (Fin.cases audit1_10 (Fin.cases audit1_11 (fun z=>Fin.elim0 z)))))))))))) j
#print axioms allCells
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
instance concreteRows : TableCorrect := ⟨allCells⟩
theorem physical_word_fiber (r : Bool) (j : Fin 12) (i : Bin r j) :
    Fintype.card {rk : Rank j // ShrincsGolfCandidate.Caps2833.Forest.Rows.word r j.val rk.val =
      packedWord (rowCells r j) i.val} = expected r j.val i.val := word_fiber r j i
#print axioms physical_word_fiber
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Grid.Table
set_option autoImplicit false
def cut (packed width side v o:Nat):Nat:=let b:=2^width;((packed/(b^side)^o%(b^side))/b^v)%b
end F5Caps2833.Occupancy.Grid.Table
end

section
namespace F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
def squareFold (r:Bool) (j:Nat) (n:Nat) := (List.range n).foldl (fun a i=>a+(expected r j i)^2) 0
theorem square0_0 : squareFold false 0 246=42696 := by decide +kernel
theorem square0_1 : squareFold false 1 240=4840 := by decide +kernel
theorem square0_2 : squareFold false 2 240=4728 := by decide +kernel
theorem square0_3 : squareFold false 3 240=4706 := by decide +kernel
theorem square0_4 : squareFold false 4 240=4704 := by decide +kernel
theorem square0_5 : squareFold false 5 1197=4473154 := by decide +kernel
theorem square0_6 : squareFold false 6 240=4918 := by decide +kernel
theorem square0_7 : squareFold false 7 240=4736 := by decide +kernel
theorem square0_8 : squareFold false 8 240=299606 := by decide +kernel
theorem square0_9 : squareFold false 9 225=316008 := by decide +kernel
theorem square0_10 : squareFold false 10 240=301246 := by decide +kernel
theorem square0_11 : squareFold false 11 704=521636 := by decide +kernel
theorem square1_0 : squareFold true 0 246=33690 := by decide +kernel
theorem square1_1 : squareFold true 1 240=4762 := by decide +kernel
theorem square1_2 : squareFold true 2 240=4754 := by decide +kernel
theorem square1_3 : squareFold true 3 240=4754 := by decide +kernel
theorem square1_4 : squareFold true 4 240=4748 := by decide +kernel
theorem square1_5 : squareFold true 5 1253=4484280 := by decide +kernel
theorem square1_6 : squareFold true 6 240=4982 := by decide +kernel
theorem square1_7 : squareFold true 7 240=4770 := by decide +kernel
theorem square1_8 : squareFold true 8 240=303548 := by decide +kernel
theorem square1_9 : squareFold true 9 225=319280 := by decide +kernel
theorem square1_10 : squareFold true 10 240=305376 := by decide +kernel
theorem square1_11 : squareFold true 11 704=546014 := by decide +kernel
#print axioms square1_11
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
private def q0 : Array Nat := #[42696,4840,4728,4706,4704,4473154,4918,4736,299606,316008,301246,521636]
private def q1 : Array Nat := #[33690,4762,4754,4754,4748,4484280,4982,4770,303548,319280,305376,546014]
def qOne (r:Bool) (j:Fin 12) := (if r then q1 else q0).getD j.val 0
theorem all_squares (r:Bool) (j:Fin 12) : squareFold r j.val (rowSize r j)=qOne r j := by
 cases r
 · exact Fin.cases square0_0 (fun x=>Fin.cases square0_1 (fun x=>Fin.cases square0_2 (fun x=>Fin.cases square0_3 (fun x=>Fin.cases square0_4 (fun x=>Fin.cases square0_5 (fun x=>Fin.cases square0_6 (fun x=>Fin.cases square0_7 (fun x=>Fin.cases square0_8 (fun x=>Fin.cases square0_9 (fun x=>Fin.cases square0_10 (fun x=>Fin.cases square0_11 (fun z=>Fin.elim0 z) x) x) x) x) x) x) x) x) x) x) x) j
 · exact Fin.cases square1_0 (fun x=>Fin.cases square1_1 (fun x=>Fin.cases square1_2 (fun x=>Fin.cases square1_3 (fun x=>Fin.cases square1_4 (fun x=>Fin.cases square1_5 (fun x=>Fin.cases square1_6 (fun x=>Fin.cases square1_7 (fun x=>Fin.cases square1_8 (fun x=>Fin.cases square1_9 (fun x=>Fin.cases square1_10 (fun x=>Fin.cases square1_11 (fun z=>Fin.elim0 z) x) x) x) x) x) x) x) x) x) x) x) j
theorem square_product0 : (∏j:Fin 12,qOne false j)=33525923691072630318500470444484411452745086731477319680 := by decide +kernel
theorem pair_upper0 : 2^224*150987337442366381756155255135587669923696997235560149723473180392161280≤413238914239220632763165*2^382 := by decide +kernel
theorem square_product1 : (∏j:Fin 12,qOne true j)=29646406734718935948038158059848331497197991629946880000 := by decide +kernel
theorem pair_upper1 : 2^224*66757773161677181497503983456552167407947397038081878952371279626240000≤182710087916411567257946*2^382 := by decide +kernel
#print axioms all_squares
#print axioms square_product0
end F5Caps2833.Occupancy
end

section
namespace F5Caps2833.Occupancy.Tape
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
def rBits (j:Nat) := ([10,9,9,9,9,15,9,9,12,12,12,13]:List Nat)[j]?.getD 0
def rOff (j:Nat) := ([0,10,19,28,37,36,46,55,0,12,24,51]:List Nat)[j]?.getD 0
def rBase (j:Nat) := if j=5 ∨ 8≤j then 127 else 63
def edgeWidth (j:Nat) := if j=11 then 3 else 4
def ownerWidth (r:Bool) := 3+r.toNat
def spareWidth (r:Bool) := if r then 0 else 1
abbrev Owner (r:Bool) := BitVec (ownerWidth r)
abbrev Edges := (j:Fin 12)→BitVec (edgeWidth j.val)
abbrev Ranks := (j:Fin 12)→BitVec (1+rBits j.val)
abbrev Fields (r:Bool) := Owner r × Edges × Ranks × BitVec (spareWidth r)
def splitTail (r:Bool) (x:BitVec 191) : Fields r :=
  (x.extractLsb' 47 (ownerWidth r),fun j=>x.extractLsb' (4*j.val) (edgeWidth j.val),
    fun j=> (x.extractLsb' (47+ownerWidth r+j.val) 1) ++ (x.extractLsb' (rBase j.val+rOff j.val) (rBits j.val)),
    x.extractLsb' 62 (spareWidth r))

inductive Tag where
| owner (k:Nat)
| edge (j:Fin 12) (k:Nat)
| rank (j:Fin 12) (k:Nat)
| spare (k:Nat)
deriving DecidableEq,Inhabited
def valid (r:Bool) : Tag→Bool
| .owner k => k<ownerWidth r
| .edge j k => k<edgeWidth j.val
| .rank j k => k<1+rBits j.val
| .spare k => k<spareWidth r
def addr (r:Bool) : Tag→Nat
| .owner k=>47+k
| .edge j k=>4*j.val+k
| .rank j k=>if k<rBits j.val then rBase j.val+rOff j.val+k else 47+ownerWidth r+j.val
| .spare k=>62+k
def bit {r:Bool} (z:Fields r) : Tag→Bool
| .owner k=>z.1.getLsbD k
| .edge j k=>(z.2.1 j).getLsbD k
| .rank j k=>(z.2.2.1 j).getLsbD k
| .spare k=>z.2.2.2.getLsbD k
theorem split_bit (r:Bool) (x:BitVec 191) (a:Tag) (ok:valid r a=true) :
  bit (splitTail r x) a = x.getLsbD (addr r a) := by
   cases a with
   | owner k => simpa only [bit,splitTail,addr,BitVec.getLsbD_extractLsb',show decide (k<ownerWidth r)=true from ok,Bool.true_and]
   | edge j k => simp only [bit,splitTail,addr,BitVec.getLsbD_extractLsb',show decide (k<edgeWidth j.val)=true from ok,Bool.true_and]
   | spare k => simp only [bit,splitTail,addr,BitVec.getLsbD_extractLsb',show decide (k<spareWidth r)=true from ok,Bool.true_and]
   | rank j k =>
      change decide (k<1+rBits j.val)=true at ok
      have hk:=of_decide_eq_true ok
      by_cases low : k<rBits j.val
      · simp only [bit,splitTail,addr,BitVec.getLsbD_append,low,↓reduceIte,BitVec.getLsbD_extractLsb',decide_true,Bool.true_and]
      · have eq:k=rBits j.val:=by omega
        simp only [bit,splitTail,addr,BitVec.getLsbD_append,low,↓reduceIte,BitVec.getLsbD_extractLsb',
          show k-rBits j.val=0 by omega,show decide ((0:Nat)<1)=true by rfl,Bool.true_and,Nat.add_zero]
private def indices0 : Array Tag := #[.edge 0 0,.edge 0 1,.edge 0 2,.edge 0 3,.edge 1 0,.edge 1 1,.edge 1 2,.edge 1 3,.edge 2 0,.edge 2 1,.edge 2 2,.edge 2 3,.edge 3 0,.edge 3 1,.edge 3 2,.edge 3 3,.edge 4 0,.edge 4 1,.edge 4 2,.edge 4 3,.edge 5 0,.edge 5 1,.edge 5 2,.edge 5 3,.edge 6 0,.edge 6 1,.edge 6 2,.edge 6 3,.edge 7 0,.edge 7 1,.edge 7 2,.edge 7 3,.edge 8 0,.edge 8 1,.edge 8 2,.edge 8 3,.edge 9 0,.edge 9 1,.edge 9 2,.edge 9 3,.edge 10 0,.edge 10 1,.edge 10 2,.edge 10 3,.edge 11 0,.edge 11 1,.edge 11 2,.owner 0,.owner 1,.owner 2,.rank 0 10,.rank 1 9,.rank 2 9,.rank 3 9,.rank 4 9,.rank 5 15,.rank 6 9,.rank 7 9,.rank 8 12,.rank 9 12,.rank 10 12,.rank 11 13,.spare 0,.rank 0 0,.rank 0 1,.rank 0 2,.rank 0 3,.rank 0 4,.rank 0 5,.rank 0 6,.rank 0 7,.rank 0 8,.rank 0 9,.rank 1 0,.rank 1 1,.rank 1 2,.rank 1 3,.rank 1 4,.rank 1 5,.rank 1 6,.rank 1 7,.rank 1 8,.rank 2 0,.rank 2 1,.rank 2 2,.rank 2 3,.rank 2 4,.rank 2 5,.rank 2 6,.rank 2 7,.rank 2 8,.rank 3 0,.rank 3 1,.rank 3 2,.rank 3 3,.rank 3 4,.rank 3 5,.rank 3 6,.rank 3 7,.rank 3 8,.rank 4 0,.rank 4 1,.rank 4 2,.rank 4 3,.rank 4 4,.rank 4 5,.rank 4 6,.rank 4 7,.rank 4 8,.rank 6 0,.rank 6 1,.rank 6 2,.rank 6 3,.rank 6 4,.rank 6 5,.rank 6 6,.rank 6 7,.rank 6 8,.rank 7 0,.rank 7 1,.rank 7 2,.rank 7 3,.rank 7 4,.rank 7 5,.rank 7 6,.rank 7 7,.rank 7 8,.rank 8 0,.rank 8 1,.rank 8 2,.rank 8 3,.rank 8 4,.rank 8 5,.rank 8 6,.rank 8 7,.rank 8 8,.rank 8 9,.rank 8 10,.rank 8 11,.rank 9 0,.rank 9 1,.rank 9 2,.rank 9 3,.rank 9 4,.rank 9 5,.rank 9 6,.rank 9 7,.rank 9 8,.rank 9 9,.rank 9 10,.rank 9 11,.rank 10 0,.rank 10 1,.rank 10 2,.rank 10 3,.rank 10 4,.rank 10 5,.rank 10 6,.rank 10 7,.rank 10 8,.rank 10 9,.rank 10 10,.rank 10 11,.rank 5 0,.rank 5 1,.rank 5 2,.rank 5 3,.rank 5 4,.rank 5 5,.rank 5 6,.rank 5 7,.rank 5 8,.rank 5 9,.rank 5 10,.rank 5 11,.rank 5 12,.rank 5 13,.rank 5 14,.rank 11 0,.rank 11 1,.rank 11 2,.rank 11 3,.rank 11 4,.rank 11 5,.rank 11 6,.rank 11 7,.rank 11 8,.rank 11 9,.rank 11 10,.rank 11 11,.rank 11 12]
private def indices1 : Array Tag := #[.edge 0 0,.edge 0 1,.edge 0 2,.edge 0 3,.edge 1 0,.edge 1 1,.edge 1 2,.edge 1 3,.edge 2 0,.edge 2 1,.edge 2 2,.edge 2 3,.edge 3 0,.edge 3 1,.edge 3 2,.edge 3 3,.edge 4 0,.edge 4 1,.edge 4 2,.edge 4 3,.edge 5 0,.edge 5 1,.edge 5 2,.edge 5 3,.edge 6 0,.edge 6 1,.edge 6 2,.edge 6 3,.edge 7 0,.edge 7 1,.edge 7 2,.edge 7 3,.edge 8 0,.edge 8 1,.edge 8 2,.edge 8 3,.edge 9 0,.edge 9 1,.edge 9 2,.edge 9 3,.edge 10 0,.edge 10 1,.edge 10 2,.edge 10 3,.edge 11 0,.edge 11 1,.edge 11 2,.owner 0,.owner 1,.owner 2,.owner 3,.rank 0 10,.rank 1 9,.rank 2 9,.rank 3 9,.rank 4 9,.rank 5 15,.rank 6 9,.rank 7 9,.rank 8 12,.rank 9 12,.rank 10 12,.rank 11 13,.rank 0 0,.rank 0 1,.rank 0 2,.rank 0 3,.rank 0 4,.rank 0 5,.rank 0 6,.rank 0 7,.rank 0 8,.rank 0 9,.rank 1 0,.rank 1 1,.rank 1 2,.rank 1 3,.rank 1 4,.rank 1 5,.rank 1 6,.rank 1 7,.rank 1 8,.rank 2 0,.rank 2 1,.rank 2 2,.rank 2 3,.rank 2 4,.rank 2 5,.rank 2 6,.rank 2 7,.rank 2 8,.rank 3 0,.rank 3 1,.rank 3 2,.rank 3 3,.rank 3 4,.rank 3 5,.rank 3 6,.rank 3 7,.rank 3 8,.rank 4 0,.rank 4 1,.rank 4 2,.rank 4 3,.rank 4 4,.rank 4 5,.rank 4 6,.rank 4 7,.rank 4 8,.rank 6 0,.rank 6 1,.rank 6 2,.rank 6 3,.rank 6 4,.rank 6 5,.rank 6 6,.rank 6 7,.rank 6 8,.rank 7 0,.rank 7 1,.rank 7 2,.rank 7 3,.rank 7 4,.rank 7 5,.rank 7 6,.rank 7 7,.rank 7 8,.rank 8 0,.rank 8 1,.rank 8 2,.rank 8 3,.rank 8 4,.rank 8 5,.rank 8 6,.rank 8 7,.rank 8 8,.rank 8 9,.rank 8 10,.rank 8 11,.rank 9 0,.rank 9 1,.rank 9 2,.rank 9 3,.rank 9 4,.rank 9 5,.rank 9 6,.rank 9 7,.rank 9 8,.rank 9 9,.rank 9 10,.rank 9 11,.rank 10 0,.rank 10 1,.rank 10 2,.rank 10 3,.rank 10 4,.rank 10 5,.rank 10 6,.rank 10 7,.rank 10 8,.rank 10 9,.rank 10 10,.rank 10 11,.rank 5 0,.rank 5 1,.rank 5 2,.rank 5 3,.rank 5 4,.rank 5 5,.rank 5 6,.rank 5 7,.rank 5 8,.rank 5 9,.rank 5 10,.rank 5 11,.rank 5 12,.rank 5 13,.rank 5 14,.rank 11 0,.rank 11 1,.rank 11 2,.rank 11 3,.rank 11 4,.rank 11 5,.rank 11 6,.rank 11 7,.rank 11 8,.rank 11 9,.rank 11 10,.rank 11 11,.rank 11 12]
def label (r:Bool) (i:Fin 191) := (if r then indices1 else indices0)[i.val]?.getD default
theorem valid_label (r:Bool) (i:Fin 191) : valid r (label r i)=true ∧ addr r (label r i)=i.val := by
  have check : (List.range 191).all (fun n=>let i:Fin 191:=⟨n%191,Nat.mod_lt _ (by decide)⟩; (valid r (label r i)) && decide (addr r (label r i)=i.val))=true := by
    cases r <;> decide +kernel
  have v:=List.all_eq_true.mp check i.val (List.mem_range.mpr i.isLt)
  simpa only [Nat.mod_eq_of_lt i.isLt,Fin.eta,Bool.and_eq_true,decide_eq_true_eq] using v
theorem split_injective (r:Bool) : Function.Injective (splitTail r) := by
   intro a b equal
   apply BitVec.eq_of_getLsbD_eq;intro n hn
   let i:Fin 191:=⟨n,hn⟩
   obtain ⟨v,h⟩:=valid_label r i
   have eq:=congrArg (fun z=>bit z (label r i)) equal
   simpa only [split_bit r _ _ v,h] using eq
#print axioms split_injective
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
open ShrincsGolfCandidate.Caps2833 Forest
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
private theorem digit_sum (n:Nat) (d:Nat→Nat) :
 (∑i:Fin n,d i.val)=((List.range n).map d).sum := by
   induction n with
   | zero=>simp
   | succ n ih=>
     rw [Fin.sum_univ_castSucc,List.range_succ,List.map_append,List.sum_append]
     simpa using congrArg (fun z=>z+d n) ih

private theorem rank_width: ∀j:Fin 12, 2^(1+rBits j.val)=Bounds.rankCount j.val := by decide +kernel

theorem weights (route:Bool) (j:Fin 12) (k:BitVec (1+rBits j.val)) :
  (∑i:Fin (digitCaps route j.val).length,Rows.digit route j.val k.toNat i.val)=rowWeight j.val := by
  let entries:=Rows.cells route j.val
  let index:=Rows.select entries.2 k.toNat 12 0 entries.1
  let packed:=Rows.cell entries.2 index / 65536
  have hb:=k.isLt
  rw [rank_width j] at hb
  have ok:=Bounds.selected_in_range route j k.toNat hb
  have hc:= (cellsCheck_correct (digits_checked route j) ok).2
  change (∑i:Fin (digitCaps route j.val).length,packedDigit packed i.val)=_
  rw [digit_sum]
  exact hc

#print axioms weights
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
private def asFin (n:Nat) : BitVec n ≃ Fin (2^n) :=
  ⟨BitVec.toFin,BitVec.ofFin,fun _=>rfl,fun _=>rfl⟩
local instance bvFintype (n:Nat) : Fintype (BitVec n) := Fintype.ofEquiv _ (asFin n).symm
private theorem cardBV (n:Nat) : Fintype.card (BitVec n)=2^n := by simpa using Fintype.card_congr (asFin n)
theorem fields_card (r:Bool) : Fintype.card (Fields r)=2^191 := by
   simp only [Fields,Owner,Edges,Ranks,Fintype.card_prod,Fintype.card_pi,cardBV]
   cases r <;> decide +kernel
noncomputable def splitEquiv (r:Bool) : BitVec 191 ≃ Fields r :=
  Equiv.ofBijective (splitTail r) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨split_injective r,by rw [fields_card,cardBV]⟩)
#print axioms splitEquiv
end F5Caps2833.Occupancy.Tape
end

section
namespace F5Caps2833.Occupancy.Tape
set_option autoImplicit false
def lanes (b c d:BitVec 64) : BitVec 191 := (d ++ c) ++ b.extractLsb' 0 63

private theorem low_bit (b c d:BitVec 64) (n:Nat) (hn:n<63) :
 (lanes b c d).getLsbD n=b.getLsbD n := by
   simp only [lanes,BitVec.getLsbD_append,hn,↓reduceIte,BitVec.getLsbD_extractLsb',decide_true,Bool.true_and,Nat.zero_add]
private theorem mid_bit (b c d:BitVec 64) (n:Nat) (hn:n<64) :
 (lanes b c d).getLsbD (63+n)=c.getLsbD n := by
   simp only [lanes,BitVec.getLsbD_append,show ¬63+n<63 by omega,↓reduceIte,show 63+n-63=n by omega,hn]
private theorem hi_bit (b c d:BitVec 64) (n:Nat) (hn:n<64) :
 (lanes b c d).getLsbD (127+n)=d.getLsbD n := by
   simp only [lanes,BitVec.getLsbD_append,show ¬127+n<63 by omega,↓reduceIte,show 127+n-63=64+n by omega,
     show ¬64+n<64 by omega,show 64+n-64=n by omega]
private theorem slice_low (b c d:BitVec 64) (off w:Nat) (h:off+w≤63) :
 (lanes b c d).extractLsb' off w=b.extractLsb' off w := by
   apply BitVec.eq_of_getLsbD_eq;intro n hn
   simp only [BitVec.getLsbD_extractLsb',hn,decide_true,Bool.true_and,low_bit b c d _ (by omega : off+n<63)]
private theorem slice_mid (b c d:BitVec 64) (off w:Nat) (h:off+w≤64) :
 (lanes b c d).extractLsb' (63+off) w=c.extractLsb' off w := by
   apply BitVec.eq_of_getLsbD_eq;intro n hn
   simp only [BitVec.getLsbD_extractLsb',hn,decide_true,Bool.true_and,Nat.add_assoc,mid_bit b c d _ (by omega : off+n<64)]
private theorem slice_hi (b c d:BitVec 64) (off w:Nat) (h:off+w≤64) :
 (lanes b c d).extractLsb' (127+off) w=d.extractLsb' off w := by
   apply BitVec.eq_of_getLsbD_eq;intro n hn
   simp only [BitVec.getLsbD_extractLsb',hn,decide_true,Bool.true_and,Nat.add_assoc,hi_bit b c d _ (by omega : off+n<64)]
theorem owner_lanes (r:Bool) (b c d:BitVec 64) :
 (splitTail r (lanes b c d)).1=b.extractLsb' 47 (ownerWidth r) := by
 apply slice_low;cases r <;> decide
theorem edge_lanes (r:Bool) (b c d:BitVec 64) (j:Fin 12) :
 (splitTail r (lanes b c d)).2.1 j=b.extractLsb' (4*j.val) (edgeWidth j.val) := by
 apply slice_low;have := j.isLt;unfold edgeWidth;split <;> omega
private theorem small (j:Fin 12) : rOff j.val+rBits j.val≤64 := by
 have h : (List.range 12).all (fun n=>decide (rOff n+rBits n≤64))=true:=by decide +kernel
 exact of_decide_eq_true (List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt))
theorem rank_lanes (r:Bool) (b c d:BitVec 64) (j:Fin 12) :
 (splitTail r (lanes b c d)).2.2.1 j =
 (b.extractLsb' (47+ownerWidth r+j.val) 1) ++
 ((if j.val=5 ∨ 8≤j.val then d else c).extractLsb' (rOff j.val) (rBits j.val)) := by
 change _ ++ _ = _ ++ _
 congr 1
 · apply slice_low;have:=j.isLt;have hown:ownerWidth r≤4:=by cases r <;> decide
   omega
 · unfold rBase;split
   · exact slice_hi b c d _ _ (small j)
   · exact slice_mid b c d _ _ (small j)
#print axioms rank_lanes
end F5Caps2833.Occupancy.Tape
end
