-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
import VCVio.OracleComp.QueryTracking.WriterCost
import VCVio.OracleComp.QueryTracking.QueryBound
import VCVio.EvalDist.Expectation
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic

/-!
# EXT-10 · Scheme-independent `ProbComp` base for the abstract R97 chain (`R97ProbBase.lean`)

EXT-3's abstract chain `DetachedGameR97 → BlindGameR97 → BlindGameR97Inv → BlindBoundMaxForm`
imported `VariableTapeCore`, hence `BlindGameBase` (Wave D's blind game §1–§5a on the 2,925 B
`Scheme`, `Circuit`, `BgsOccupancy`). An audit of every identifier it uses shows that it needs
exactly two scheme-independent `ProbComp` lemmas from that file:
`evalSPMF_bind_left` and `evalSPMF_bind_const_of_probFailure_zero`.
They are copied here verbatim (proofs unchanged), in a fresh namespace, so that the abstract chain
compiles on the 2,899 B core (EXT-6) without the stale Wave D `Circuit`/`BgsOccupancy`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase

open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

theorem evalSPMF_bind_left {α β : Type} {m1 m2 : ProbComp α}
    (h : 𝒮[m1] = 𝒮[m2]) (k : α → ProbComp β) :
    𝒮[m1 >>= k] = 𝒮[m2 >>= k] := by
  simp only [evalSPMF_bind, h]

theorem evalSPMF_bind_const_of_probFailure_zero {α β : Type}
    (m : ProbComp α) (hm : Pr[⊥ | m] = 0) (k : ProbComp β) :
    𝒮[m >>= fun _ => k] = 𝒮[k] := by
  apply evalSPMF_ext; intro y
  rw [probOutput_bind_eq_tsum, ENNReal.tsum_mul_right, tsum_probOutput_eq_sub, hm, tsub_zero, one_mul]

end ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase
