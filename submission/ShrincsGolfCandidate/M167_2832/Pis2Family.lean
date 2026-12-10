import ShrincsGolfCandidate.M167_2832.Pis2Pot
import ShrincsGolfCandidate.M167_2832.Pis2Seed
import ShrincsGolfCandidate.M167_2832.Pis2GF

/-!
# PIS-2: the concrete 4-wise family and the transfer statement T1 (`Pis2Family.lean`, M1MAX P1 / WP6)

Glue between the scheme (`Pis2Seed.pisStart`, used by `Scheme` / `SchemeCorrect.htSeedVal`) and the bill
(`Pis2.pis_closure`, P2). It sits BELOW the T1 proof (P2 / WP4) and below `SecFinish`, so both can use it:
* `pisFamily`: `start a c = pisStart (a 0) (a 1) (a 2) (a 3) c` with `a = (lo prf0, hi prf0, lo prf1, hi prf1)`
  (the same coefficient order as `SchemeCorrect.htSeedVal`); `fourWise` is WP1's (VAST3) `GF(2^128)` bridge
  `Pis2GF.pisStart_fourWise` (Vandermonde over `GF128`, unit certificates for the point differences).
* `PisTransfer F` (T1): the real experiment of the PIS-2 scheme is within `2^-145` of the detached game run
  on the PIS tables of `F` (the PIS analog of M167's `real_le_detached_plus_cap`).
-/

namespace ShrincsGolfCandidate.M167_2832.Pis2

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Budgets (M167Sizes idealProgram)
open ShrincsGolfCandidate.M167_2832.SecTransfer
open ShrincsGolfCandidate.M167_2832.SecCircuit hiding M_WOTS htSearchCap htSearchCap_le htSearchCap_M_WOTS M_WOTS_le_pow24
open ShrincsGolfCandidate.M167_2832.SecFrame
open ShrincsGolfCandidate.M167_2832.SecDetached
open scoped ENNReal

/-- **The concrete PIS-2 family** (polynomial basis `x^128 + x^7 + x^2 + x + 1`, points `x_c` = bit pattern `c`).
`fourWise`: WP1 (VAST3, `Pis2GF.pisStart_fourWise`) -- at 4 distinct chain points the coefficient vector ↦
starts map is a bijection (Vandermonde over `GF(2^128)`; `gfMulSmall 5 v c` is the field product with `x_c`). -/
def pisFamily : PisFamily where
  start a c := pisStart (a 0) (a 1) (a 2) (a 3) c.val
  fourWise := Pis2GF.pisStart_fourWise

/-- **T1 (WP4).** Real experiment ≤ detached game on the PIS tables of `F` + `2^-145`. -/
def PisTransfer (F : PisFamily) : Prop :=
  ∀ (adv : Adversary M167Sizes) (Q : Nat),
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment idealProgram adv] ≤
      Pr[= true | sampleFullSecretsPIS F (allDomain Q adv) >>= fun ω =>
        (simulateQ shared (detachedGame ω Q adv)).run' ∅] + ENNReal.ofReal ((1 / 2 : ℝ) ^ 145)

theorem pisFamily_start (a : Fin 4 → BitVec 128) (c : Fin 22) :
    pisFamily.start a c = pisStart (a 0) (a 1) (a 2) (a 3) c.val := rfl

end ShrincsGolfCandidate.M167_2832.Pis2
