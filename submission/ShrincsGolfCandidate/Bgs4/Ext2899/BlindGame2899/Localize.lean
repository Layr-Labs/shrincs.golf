import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899.CoverGT

/-! The blind game uses the circuit's verification-run invariant. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Security.Circuit
open scoped BigOperators ENNReal

abbrev GoodVerificationRun2899 := GoodVerificationRun

abbrev localize_forgery2899 := @Security.Circuit.localize_forgery

end ShrincsGolfCandidate.Bgs4.Ext2899.BlindGame2899
