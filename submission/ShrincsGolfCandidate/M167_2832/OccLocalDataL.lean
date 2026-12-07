import ShrincsGolfCandidate.M167_2832.OccLocalDataLBase

namespace ShrincsGolfCandidate.M167_2832.OccLocalDataL

open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalData0
open ShrincsGolfCandidate.M167_2832.OccLocalDataM

set_option Elab.async false

private theorem locGL160_cert_M_a :
    ([0] : List Nat).all (locGL160CheckV false) = true := by decide +kernel
private theorem locGL160_cert_M_b :
    ([1] : List Nat).all (locGL160CheckV false) = true := by decide +kernel
private theorem locGL160_cert_M_c :
    ([2, 3] : List Nat).all (locGL160CheckV false) = true := by decide +kernel
private theorem locGL160_cert_M_d :
    ([4, 5, 6] : List Nat).all (locGL160CheckV false) = true := by decide +kernel
theorem locGL160_cert_M :
    (List.range 7).all (fun v =>
      (List.range (7 - v)).all fun o =>
        (List.range (ZC + 1)).all fun u =>
          decide (locGLNum false v o u * (UNIT : Int) ≤
            (locGL160 false v o u : Int) * (locGLDen false v o u : Int))) = true := by
  change (List.range 7).all (locGL160CheckV false) = true
  have hcat : List.range 7 = [0] ++ ([1] ++ ([2, 3] ++ [4, 5, 6])) := by decide
  rw [hcat, List.all_append, List.all_append, List.all_append,
      locGL160_cert_M_a, locGL160_cert_M_b, locGL160_cert_M_c, locGL160_cert_M_d]
  rfl


/-- Exact soundness of `tvL160 m` against `Bin(m, 1/4) * localFractionLGT m v` for `m = 1..6`. -/
def tvL160Check (m : Nat) : Bool :=
  let pairs := (List.range (m + 1)).map fun v =>
    let f := OccLocalTablesL.localFractionLGT m v
    (m.choose v * 3 ^ (m - v) * f.1, 4 ^ m * f.2)
  let den := pairs.foldl (fun acc p => acc * p.2) 1
  let num := pairs.foldl (fun acc p => acc + p.1 * (den / p.2)) 0
  decide (num * UNIT ≤ tvL160 m * den)

theorem tvL160_cert_all :
    (List.range 6).all (fun i => tvL160Check (i + 1)) = true := by
  decide +kernel

end ShrincsGolfCandidate.M167_2832.OccLocalDataL
