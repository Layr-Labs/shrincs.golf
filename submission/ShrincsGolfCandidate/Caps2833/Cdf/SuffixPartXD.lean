import ShrincsGolfCandidate.Caps2833.Cdf.SuffixTable
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartXA
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartXB
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartXC
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsB
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsC
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsD
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsE
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartFG
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsG
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsH
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsI
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsJ
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsK
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartLD
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsM
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsN
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsO
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsP
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsQ
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixPartRG
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsS
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsT
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsU
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsV
import ShrincsGolfCandidate.Caps2833.Cdf.SuffixCellsW

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 8500000
set_option maxRecDepth 16384
private theorem block : checkWords true 11 576 128=true := by decide +kernel
theorem partX3 (i : Nat) (lo : 576 ≤ i) (hi : i<704) : packed true 11 i=rawWord true 11 i := word_checked block i lo hi
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
theorem wordsX (i : Nat) (bound : i<704) : packed true 11 i=rawWord true 11 i := by
  by_cases cut0:i<192
  · exact partX0 i (by omega) cut0
  by_cases cut1:i<384
  · exact partX1 i (by omega) cut1
  by_cases cut2:i<576
  · exact partX2 i (by omega) cut2
  exact partX3 i (by omega) bound
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option autoImplicit false
set_option maxHeartbeats 1000000
theorem packed_eq (r : Bool) (j : Fin 12) (i : Nat) (bound : i<(Rows.cells r j.val).1) :
    packed r j.val i = rawWord r j.val i := by
  cases r <;> fin_cases j
  · exact wordsA i bound
  · exact wordsB i bound
  · exact wordsC i bound
  · exact wordsD i bound
  · exact wordsE i bound
  · exact wordsF i bound
  · exact wordsG i bound
  · exact wordsH i bound
  · exact wordsI i bound
  · exact wordsJ i bound
  · exact wordsK i bound
  · exact wordsL i bound
  · exact wordsM i bound
  · exact wordsN i bound
  · exact wordsO i bound
  · exact wordsP i bound
  · exact wordsQ i bound
  · exact wordsR i bound
  · exact wordsS i bound
  · exact wordsT i bound
  · exact wordsU i bound
  · exact wordsV i bound
  · exact wordsW i bound
  · exact wordsX i bound
#print axioms packed_eq
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem tab0 : ∀ sg : Bool,checkShape sg 0=true := by decide +kernel
theorem tab1 : ∀ sg : Bool,checkShape sg 1=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem tab2 : ∀ sg : Bool,checkShape sg 2=true := by decide +kernel
theorem tab3 : ∀ sg : Bool,checkShape sg 3=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem tab4 : ∀ sg : Bool,checkShape sg 4=true := by decide +kernel
theorem tab5 : ∀ sg : Bool,checkShape sg 5=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine RomParams
set_option autoImplicit false

theorem suffix_value (sg : Bool) (shape : Fin 6) (col weight : Nat) (hc : col<5) (hw : weight<19) :
    raw sg (off sg shape.val col weight) 16=suffix shape.val col weight := by
  apply of_check sg shape.val _ _ _ hc hw
  fin_cases shape
  exacts [tab0 sg,tab1 sg,tab2 sg,tab3 sg,tab4 sg,tab5 sg]

theorem suffix_loaded {s : MachineState} {sg : Bool} (rom : Loaded sg s)
    (shape : Fin 6) (col weight : Nat) (hc : col<5) (hw : weight<19) :
    (s.getHalfword (locationAt sg (off sg shape.val col weight))).toNat=suffix shape.val col weight :=
  (RomParams.half rom _ (aligned sg _ _ _) (in_image sg shape.isLt hc hw)).trans (suffix_value sg shape _ _ hc hw)

#print axioms suffix_loaded
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine RomParams
set_option autoImplicit false
set_option maxHeartbeats 650000

def columnCount (j : Fin 12) := 4 + if j.val=5 then 1 else 0

def shapeRam (s : MachineState) (sg r : Bool) (j : Fin 12) :=
  (s.getByte (locationAt sg (shapeOff sg r j))).toNat

def capsRam (s : MachineState) (sg : Bool) (shape : Nat) (j : Fin 12) :=
  (List.range (columnCount j)).map fun c=>(s.getByte (locationAt sg (capsOff sg shape c))).toNat

def wordRam (s : MachineState) (sg r : Bool) (j : Fin 12) (i : Nat) :=
  let sh:=shapeRam s sg r j
  let caps:=capsRam s sg sh j
  let weight:=(s.getByte (locationAt sg (wtOff sg sh))).toNat
  wordWith (fun c m=>(s.getHalfword (locationAt sg (off sg sh c m))).toNat) caps 0 weight i

private theorem take_congr (f g : Nat→Nat) (w : Nat) (agree : ∀m,m ≤ w→f m=g m) :
  ∀ fuel d i, take f w fuel d i=take g w fuel d i
  | 0,_,_=>rfl
  | fuel+1,d,i=>by
    simp only [take,agree (w-d) (Nat.sub_le _ _)]
    split
    · rfl
    · exact take_congr f g w agree fuel _ _

private theorem path_congr (f g : Nat→Nat→Nat) :
  ∀ (cs : List Nat) (c w i : Nat), (∀a,c ≤ a→a<c+cs.length→∀m,m ≤ w→f a m=g a m) →
    wordWith f cs c w i=wordWith g cs c w i
  | [],_,_,_,_=>rfl
  | cap::rest,c,w,i,agree=>by
    have e:=take_congr (f c) (g c) w (agree c (by omega) (by simp)) (min cap w) 0 i
    simp only [wordWith,e]
    apply congrArg (fun n=>(take (g c) w (min cap w) 0 i).1+32*n)
    exact path_congr f g rest (c+1) _ _ (fun a low high m hm=>
      agree a (by omega) (by simpa only [List.length_cons] using (show a<c+(rest.length+1) by omega))
        m (hm.trans (Nat.sub_le _ _)))

private theorem geo (r : Bool) (j : Fin 12) :
    shape r j<6  ∧  rowWeight j<19  ∧  (rowCaps r j).length=columnCount j  ∧  columnCount j ≤ 5 := by
  have all : ∀ (r : Bool) (j : Fin 12), shape r j<6  ∧  rowWeight j<19  ∧ 
    (rowCaps r j).length=columnCount j  ∧  columnCount j ≤ 5 := by decide +kernel
  exact all r j

theorem parameters_loaded {s : MachineState} {sg : Bool} (rom : Loaded sg s)
    (r : Bool) (j : Fin 12) :
    shapeRam s sg r j=shape r j ∧ capsRam s sg (shape r j) j=rowCaps r j ∧
    (s.getByte (locationAt sg (wtOff sg (shape r j)))).toNat=rowWeight j := by
  obtain ⟨hs,hw,len,hc⟩:=geo r j
  have param:=row_loaded rom r j 0
  have sEq : shapeRam s sg r j=shape r j:=param.1
  have wEq : (s.getByte (locationAt sg (wtOff sg (shape r j)))).toNat=rowWeight j := by
    simpa only [←sEq,shapeRam] using param.2.2
  have cEq : capsRam s sg (shape r j) j=rowCaps r j := by
    apply List.ext_getElem
    · simp only [capsRam,List.length_map,List.length_range,len]
    · intro k left right
      have hk : k<5 := by omega
      have t : (s.getByte (locationAt sg (capsOff sg (shapeRam s sg r j) k))).toNat=(rowCaps r j)[k]?.getD 0 :=
        (row_loaded rom r j ⟨k,hk⟩).2.1
      rw [sEq] at t
      simpa only [capsRam,List.getElem_map,List.getElem_range,List.getElem?_eq_getElem right,Option.getD_some] using t
  exact ⟨sEq,cEq,wEq⟩

theorem word_loaded {s : MachineState} {sg : Bool} (rom : Loaded sg s)
    (r : Bool) (j : Fin 12) (i : Nat) : wordRam s sg r j i=packed r j.val i := by
  obtain ⟨hs,hw,len,hc⟩:=geo r j
  obtain ⟨sEq,cEq,wEq⟩:=parameters_loaded rom r j
  simp only [wordRam,packed,sEq,wEq,cEq]
  exact path_congr _ _ _ _ _ _ (fun col _ hcol weight bound=>
    suffix_loaded rom ⟨shape r j,hs⟩ col weight (by omega) (by omega))

#print axioms word_loaded
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine RomParams
set_option autoImplicit false

/-- The selected digit at column k, with the same zero padding as the output structure. -/
def emitted (lookup : Nat→Nat→Nat) : List Nat→Nat→Nat→Nat→Nat→Nat
 | [],_,_,_,_=>0
 | cap::_,c,w,i,0=>(take (lookup c) w (min cap w) 0 i).1
 | cap::rest,c,w,i,k+1=>
   let p:=take (lookup c) w (min cap w) 0 i
   emitted lookup rest (c+1) (w-p.1) p.2 k

private theorem next (d x k : Nat) (hd : d<32) :
    ((d+32*x) >>> (5*(k+1)))%32=(x >>> (5*k))%32 := by
  have shift : (2:Nat)^(5*(k+1))=32*2^(5*k) := calc
    _ = 2^(5+5*k) := by congr 1;omega
    _ = 2^5*2^(5*k) := Nat.pow_add _ _ _
    _ = _ := rfl
  simp only [Nat.shiftRight_eq_div_pow]
  rw [shift,←Nat.div_div_eq_div_mul]
  rw [show (d+32*x)/32=x by omega]

theorem emitted_eq (f : Nat→Nat→Nat) : ∀ (cs : List Nat) (c w i k : Nat),
    (∀n∈cs,n<32) → emitted f cs c w i k=(wordWith f cs c w i >>> (5*k))%32
  | [],_,_,_,_,_=>by simp [emitted,wordWith,Nat.shiftRight_eq_div_pow]
  | cap::rest,c,w,i,k,limits=>by
    let p:=take (f c) w (min cap w) 0 i
    have cap_lt:=limits cap (by simp)
    have d : p.1<32 := (show p.1≤min cap w by simpa only [Nat.zero_add] using
      (take_bounds (f c) w (min cap w) 0 i).2.1).trans_lt ((Nat.min_le_left _ _).trans_lt cap_lt)
    cases k with
    | zero=>simp only [emitted,wordWith,Nat.mul_zero,Nat.shiftRight_zero];change p.1=(p.1+32*_)%32;omega
    | succ k=>
       simp only [emitted,wordWith];rw [next _ _ _ d]
       exact emitted_eq f rest _ _ _ k (fun n mem=>limits n (by simp [mem]))

def emittedRam (s : MachineState) (sg r : Bool) (j : Fin 12) (i k : Nat) :=
  let sh:=shapeRam s sg r j
  let caps:=capsRam s sg sh j
  let weight:=(s.getByte (locationAt sg (wtOff sg sh))).toNat
  emitted (fun c m=>(s.getHalfword (locationAt sg (off sg sh c m))).toNat) caps 0 weight i k

theorem emitted_loaded {s : MachineState} {sg : Bool} (rom : Loaded sg s)
    (r : Bool) (j : Fin 12) (i k : Nat) :
    emittedRam s sg r j i k=(wordRam s sg r j i >>> (5*k))%32 := by
  obtain ⟨sEq,cEq,_⟩:=parameters_loaded rom r j
  unfold emittedRam wordRam
  apply emitted_eq
  rw [sEq,cEq]
  have all : (rowCaps r j).all (fun n=>decide (n<32))=true := by
    fin_cases j <;> cases r <;> decide +kernel
  intro n mem
  exact of_decide_eq_true (List.all_eq_true.mp all n mem)

#print axioms emitted_loaded
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end
