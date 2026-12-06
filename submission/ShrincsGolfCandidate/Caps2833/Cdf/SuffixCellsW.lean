import ShrincsGolfCandidate.Caps2833.Cdf.SuffixTable

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 8500000
set_option maxRecDepth 16384
private theorem block0 : checkWords true 10 0 96=true := by decide +kernel
private theorem block1 : checkWords true 10 96 96=true := by decide +kernel
private theorem block2 : checkWords true 10 192 48=true := by decide +kernel

theorem wordsW (i : Nat) (bound : i<240) : packed true 10 i=rawWord true 10 i := by
  by_cases cut0:i<96
  · exact word_checked block0 i (by omega) cut0
  by_cases cut1:i<192
  · exact word_checked block1 i (by omega) cut1
  exact word_checked block2 i (by omega) bound
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
open RomParams
set_option autoImplicit false

def takeReads (f : Nat→Nat) (w : Nat) : Nat→Nat→Nat→Nat
  | 0,_,_=>0
  | fuel+1,d,i=>if i<f (w-d) then 1 else 1+takeReads f w fuel (d+1) (i-f (w-d))

theorem take_bounds (f : Nat→Nat) (w : Nat) :
    ∀ (fuel d i : Nat), let out:=(take f w fuel d i).1
      d ≤ out  ∧  out ≤ d+fuel  ∧  takeReads f w fuel d i ≤ out-d+1
  | 0,_,_=>by simp [take,takeReads]
  | fuel+1,d,i=>by
    simp only [take,takeReads]
    split
    · simp
    · have h:=take_bounds f w fuel (d+1) (i-f (w-d))
      exact ⟨by omega,by omega,by omega⟩

def rowReads (lookup : Nat→Nat→Nat) : List Nat→Nat→Nat→Nat→Nat
  | [],_,_,_=>0
  | cap::rest,c,w,i=>
    let p:=take (lookup c) w (min cap w) 0 i
    takeReads (lookup c) w (min cap w) 0 i + rowReads lookup rest (c+1) (w-p.1) p.2

theorem row_reads_le (lookup : Nat→Nat→Nat) :
    ∀ (cs : List Nat) (c w i : Nat), rowReads lookup cs c w i ≤ w+cs.length
  | [],_,_,_=>by simp [rowReads]
  | cap::rest,c,w,i=>by
    let p:=take (lookup c) w (min cap w) 0 i
    have d:=take_bounds (lookup c) w (min cap w) 0 i
    have pw : p.1 ≤ w := by exact (show p.1 ≤ min cap w by simpa only [Nat.zero_add] using d.2.1).trans (Nat.min_le_right _ _)
    have bill : takeReads (lookup c) w (min cap w) 0 i ≤ p.1+1 := by simpa only [Nat.sub_zero] using d.2.2
    have rem := row_reads_le lookup rest (c+1) (w-p.1) p.2
    change takeReads (lookup c) w (min cap w) 0 i + rowReads lookup rest (c+1) (w-p.1) p.2 ≤ w+(rest.length+1)
    omega

theorem full_reads_le (r : Bool) (lookup : Fin 12→Nat→Nat→Nat) (index : Fin 12→Nat) :
  ∑ j : Fin 12, rowReads (lookup j) (rowCaps r j) 0 (rowWeight j) (index j)  ≤  188 := by
  calc
    _  ≤  ∑ j : Fin 12, (rowWeight j+(rowCaps r j).length) :=
      Finset.sum_le_sum (fun j _=>row_reads_le _ _ _ _ _)
    _ = _ := by cases r <;> decide +kernel

#print axioms full_reads_le
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
set_option maxHeartbeats 8500000
set_option maxRecDepth 16384
private theorem block : checkWords false 5 0 192=true := by decide +kernel
theorem partF0 (i : Nat) (lo : 0 ≤ i) (hi : i<192) : packed false 5 i=rawWord false 5 i := word_checked block i lo hi
end ShrincsGolfCandidate.Caps2833.Forest.Physical.Suffix
end
