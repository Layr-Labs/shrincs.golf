import ShrincsGolfCandidate.BigRung.M.Ver.StartForestLoop

namespace ShrincsGolfCandidate.BigRung.M.Ver.Start

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Spec (SigFlat Admissible)

variable {im : Riscv.Image} (B : Blocks im) (htree : TreeHyp im B.vtree) (H : Hash) {v : Inputs}
include htree

omit htree in
private theorem pre_steps {s t u : MachineState} {k b : ℕ} {qs : List Query}
    (step : ShrincsGolfCandidate.ShrincsRv.Steps im s k k t) (r : Run H im t u b qs) : Run H im s u (k+b) qs :=
  (Run.steps (H := H) step).cat r

def forestProg (flat : SigFlat) (d : BitVec 256) := (List.range 4).mapM (treeSpec flat d)

omit htree in
theorem forest_trace (flat : SigFlat) (d : BitVec 256) : Spec.qtrace H (forestProg flat d) =
    ((List.range 4).map (fun i => Spec.qtrace H (treeSpec flat d i))).flatten :=
  Spec.qtrace_mapM H (treeSpec flat d) (List.range 4)

omit htree in
theorem forest_eval (flat : SigFlat) (d : BitVec 256) : Spec.eval H (forestProg flat d) =
    List.ofFn (fun i : Fin 4 => Spec.eval H (treeSpec flat d i)) :=
  (Spec.eval_mapM H (treeSpec flat d) (List.range 4)).trans (VLAYER.map_range_ofFn 4 _)

theorem forest_run (flat : SigFlat) (hu : Spec.unpack v.sig = some flat) (d : BitVec 256) (hd : Admissible d)
    (s : MachineState) (pc : s.pc = B.entry + 124) (hs : Keep v s) (data : Parsed d s) : ∃ t,
      Run H im s t 404065 (Spec.qtrace H (forestProg flat d)) ∧ t.pc = B.entry + 180 ∧ Keep v t ∧ Parsed d t ∧
      Roots (fun i => Spec.eval H (treeSpec flat d i)) 4 t := by
  obtain ⟨u, su, pu, ux, um⟩ := B.forest s pc
  obtain ⟨t, rt, pt, _, kt, dt, roots⟩ := forest_iter B htree H flat hu d hd u pu (hs.same um)
    (data.move (fun x _ => um.2 x)) ux 4 le_rfl
  refine ⟨t, ?_, pt, kt, dt, roots⟩
  exact Eq.subst (motive := Run H im s t 404065) (forest_trace H flat d).symm (pre_steps H su rt)

end ShrincsGolfCandidate.BigRung.M.Ver.Start

#print axioms ShrincsGolfCandidate.BigRung.M.Ver.Start.forest_run
