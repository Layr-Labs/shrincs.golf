import ShrincsGolfCandidate.M167_2832.SplitMax
import ShrincsGolfCandidate.M167_2832.SplitOff
import ShrincsGolfCandidate.M167_2832.SplitRun
import ShrincsGolfCandidate.M167_2832.TwoTier

/-! # Heavy-path split: both tables and the max form without open hypotheses (`SplitFinal.lean`) -/

namespace ShrincsGolfCandidate.M167_2832.SplitFinal

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccComplete
open ShrincsGolfCandidate.M167_2832.VarDecomp (digestD)
open ShrincsGolfCandidate.M167_2832.MaxFormClosure
open ShrincsGolfCandidate.M167_2832.SplitClosure
open ShrincsGolfCandidate.M167_2832.SplitRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped ENNReal

/-- **Both tables hold.** -/
theorem splitTables : SplitTables := fun _ h1 hq => ⟨SplitOff.offF_le_tbl h1 hq, cost_ok h1 hq⟩

/-- **Max form with the heavy-path split**. -/
theorem maxFormHyp_final {G Pos : Type} [Fintype Pos] [DecidableEq Pos]
    (P : Prm G (Pos × BgsChoice)) (posD : ProbComp Pos)
    (hdist : P.dist = digestD posD sampleBgsChoice)
    (hpos : ∀ p, Pr[= p | posD] = (Fintype.card Pos : ℝ≥0∞)⁻¹)
    (hN : M_PR ≤ Fintype.card Pos) (hN_le : Fintype.card Pos ≤ HT_INST)
    (hacc : P.accProb ≤ ENNReal.ofReal aAccR) :
    MaxFormHyp P covPair (2 ^ 40) R97_EARLY_CAP cMax (ENNReal.ofReal B_splitR) :=
  SplitMax.maxFormHyp_split P posD hdist hpos hN hN_le hacc splitTables

/-- **What the security proof needs from the tables** (`SecFinish.m167_certificate_of_machine`). -/
theorem strongFacts : TwoTier.StrongFacts :=
  fun P posD hdist hpos hN hN_le hacc =>
    ⟨maxFormHyp_final P posD hdist hpos hN hN_le hacc, cov2Hyp_m167 P posD hdist hpos hN⟩

end ShrincsGolfCandidate.M167_2832.SplitFinal
