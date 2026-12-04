import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectImage
import ShrincsGolfCandidate.Bgs4.Machine.WidthProjectStep
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthProject
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def start (j : Fin 5) : Word := BitVec.ofNat 64 (5152+648*j.val)
def loc (j : Fin 5) (off : Nat) : Word := start j + BitVec.ofNat 64 off
def leafPc (j : Fin 5) (b : Bool) : Word := if b then loc j 616 else loc j 604
theorem code_tag (j : Fin 5) : TestCode image (loc j 4) 0 255 0 (loc j 28) (loc j 604) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_kind0 (j : Fin 5) : TestCode image (loc j 28) 8 15 0 (loc j 172) (loc j 52) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_kind1 (j : Fin 5) : TestCode image (loc j 52) 8 15 1 (loc j 616) (loc j 76) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_kind2 (j : Fin 5) : TestCode image (loc j 76) 8 15 2 (loc j 316) (loc j 100) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_kind3 (j : Fin 5) : TestCode image (loc j 100) 8 15 3 (loc j 412) (loc j 124) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_kind5 (j : Fin 5) : TestCode image (loc j 124) 8 15 5 (loc j 532) (loc j 148) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_kind6 (j : Fin 5) : TestCode image (loc j 148) 8 15 6 (loc j 556) (loc j 604) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_f_odd (j : Fin 5) : TestCode image (loc j 172) 33 1 1 (loc j 196) (loc j 604) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_fl0 (j : Fin 5) : TestCode image (loc j 196) 12 15 0 (loc j 268) (loc j 220) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_fl1 (j : Fin 5) : TestCode image (loc j 220) 12 15 1 (loc j 268) (loc j 244) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_fl2 (j : Fin 5) : TestCode image (loc j 244) 12 15 2 (loc j 292) (loc j 616) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_f35 (j : Fin 5) : TestCode image (loc j 268) 33 127 35 (loc j 604) (loc j 616) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_f65 (j : Fin 5) : TestCode image (loc j 292) 33 127 65 (loc j 604) (loc j 616) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_h_odd (j : Fin 5) : TestCode image (loc j 316) 28 1 1 (loc j 340) (loc j 604) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_hl3 (j : Fin 5) : TestCode image (loc j 340) 12 15 3 (loc j 364) (loc j 388) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_h7 (j : Fin 5) : TestCode image (loc j 364) 28 31 7 (loc j 604) (loc j 616) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_h9 (j : Fin 5) : TestCode image (loc j 388) 28 31 9 (loc j 604) (loc j 616) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_g1 (j : Fin 5) : TestCode image (loc j 412) 28 31 1 (loc j 484) (loc j 436) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_g3 (j : Fin 5) : TestCode image (loc j 436) 28 31 3 (loc j 484) (loc j 460) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_g6 (j : Fin 5) : TestCode image (loc j 460) 28 31 6 (loc j 484) (loc j 508) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_godd (j : Fin 5) : TestCode image (loc j 484) 33 1 1 (loc j 616) (loc j 604) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_geven (j : Fin 5) : TestCode image (loc j 508) 33 1 0 (loc j 616) (loc j 604) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_bnode (j : Fin 5) : TestCode image (loc j 532) 28 1 0 (loc j 616) (loc j 604) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_mtop (j : Fin 5) : TestCode image (loc j 556) 28 31 5 (loc j 604) (loc j 580) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem code_modd (j : Fin 5) : TestCode image (loc j 580) 28 1 1 (loc j 616) (loc j 604) := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
end ShrincsGolfCandidate.Bgs4.Machine.WidthProject
