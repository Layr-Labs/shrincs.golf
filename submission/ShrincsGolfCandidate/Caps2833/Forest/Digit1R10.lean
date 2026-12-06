import ShrincsGolfCandidate.Caps2833.Forest.Rows

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem checked1R10 : cellsCheck true 10=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem checked1R2 : cellsCheck true 2=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem checked1R3 : cellsCheck true 3=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem checked1R4 : cellsCheck true 4=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem checked1R6 : cellsCheck true 6=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem checked1R7 : cellsCheck true 7=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem checked1R8 : cellsCheck true 8=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
theorem checked1R9 : cellsCheck true 9=true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option autoImplicit false
def chunkOK (r : Bool) (j block : Nat) : Bool :=
  let pair:=Rows.cells r j
  (List.range 96).all (fun n =>
    let i:=block*96+n
    decide (pair.1≤ i) || shapeCheck r j (Rows.cell pair.2 i / 65536))

theorem check_of_chunks (r : Bool) (j : Nat)
    (ok : ∀ b : Fin (((Rows.cells r j).1+95)/96), chunkOK r j b.val=true) : cellsCheck r j=true := by
  simp only [cellsCheck,List.all_eq_true,List.mem_range]
  intro i hi
  have bound : i/96 < ((Rows.cells r j).1+95)/96 := by omega
  have ow:=ok ⟨i/96,bound⟩
  simp only [chunkOK,List.all_eq_true,List.mem_range] at ow
  have e:=ow (i%96) (Nat.mod_lt _ (by decide))
  have recon : i/96*96+i%96=i := by omega
  simp only [recon,show ¬(Rows.cells r j).1≤ i by omega,decide_false,Bool.false_or] at e
  exact e
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R11B0 : chunkOK false 11 0 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R11B1 : chunkOK false 11 1 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R11B2 : chunkOK false 11 2 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R11B3 : chunkOK false 11 3 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
theorem ok0R11B4 : chunkOK false 11 4 = true := by decide +kernel
end ShrincsGolfCandidate.Caps2833.Forest
end
