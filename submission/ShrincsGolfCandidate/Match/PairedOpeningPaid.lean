import ShrincsGolfCandidate.Match.PairedRanks
import ShrincsGolfCandidate.Match.PairedEarly5To10
import ShrincsGolfCandidate.Match.PairedFees11To17
import ShrincsGolfCandidate.Match.PairedFees18To21
import ShrincsGolfCandidate.Match.PairedFees22To24
import ShrincsGolfCandidate.Match.PairedFees25To26
import ShrincsGolfCandidate.Match.PairedFees27To28

-- 2026-12-18, Kasimir. Apply the two checked books to the opening contribution.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open ShrincsGolfCandidate.CodeW
set_option Elab.async false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

theorem opening_paid (k q : ℕ) (hk : k < 3) (lo : 5 ≤ q) (hi : q ≤ 28) :
    EarlyAt k q (Sheet.own k) (readBoth (Sheet.own k) q).1 (readBoth (Sheet.own k) q).2 := by
  interval_cases k
  · interval_cases q
    · exact (Entry5.first_5 all_laws.2).1
    · exact (Entry6.first_6 all_laws.2).1
    · exact (Entry7.first_7 all_laws.2).1
    · exact (Entry8.first_8 all_laws.2).1
    · exact (Entry9.first_9 all_laws.2).1
    · exact (Entry10.first_10 all_laws.2).1
    · exact (Entry11.first_11 all_laws.2).1
    · exact (Entry12.first_12 all_laws.2).1
    · exact (Entry13.first_13 all_laws.2).1
    · exact (Entry14.first_14 all_laws.2).1
    · exact (Entry15.first_15 all_laws.2).1
    · exact (Entry16.first_16 all_laws.2).1
    · exact (Entry17.first_17 all_laws.2).1
    · exact (Entry18.first_18 all_laws.2).1
    · exact (Entry19.first_19 all_laws.2).1
    · exact (Entry20.first_20 all_laws.2).1
    · exact (Entry21.first_21 all_laws.2).1
    · exact (Entry22.first_22 all_laws.2).1
    · exact (Entry23.first_23 all_laws.2).1
    · exact (Entry24.first_24 all_laws.2).1
    · exact (Entry25.first_25 all_laws.2).1
    · exact (Entry26.first_26 all_laws.2).1
    · exact (Entry27.first_27 all_laws.2).1
    · exact (Entry28.first_28 all_laws.2).1
  · interval_cases q
    · exact (Entry5.first_5 all_laws.2).2.1
    · exact (Entry6.first_6 all_laws.2).2.1
    · exact (Entry7.first_7 all_laws.2).2.1
    · exact (Entry8.first_8 all_laws.2).2.1
    · exact (Entry9.first_9 all_laws.2).2.1
    · exact (Entry10.first_10 all_laws.2).2.1
    · exact (Entry11.first_11 all_laws.2).2.1
    · exact (Entry12.first_12 all_laws.2).2.1
    · exact (Entry13.first_13 all_laws.2).2.1
    · exact (Entry14.first_14 all_laws.2).2.1
    · exact (Entry15.first_15 all_laws.2).2.1
    · exact (Entry16.first_16 all_laws.2).2.1
    · exact (Entry17.first_17 all_laws.2).2.1
    · exact (Entry18.first_18 all_laws.2).2.1
    · exact (Entry19.first_19 all_laws.2).2.1
    · exact (Entry20.first_20 all_laws.2).2.1
    · exact (Entry21.first_21 all_laws.2).2.1
    · exact (Entry22.first_22 all_laws.2).2.1
    · exact (Entry23.first_23 all_laws.2).2.1
    · exact (Entry24.first_24 all_laws.2).2.1
    · exact (Entry25.first_25 all_laws.2).2.1
    · exact (Entry26.first_26 all_laws.2).2.1
    · exact (Entry27.first_27 all_laws.2).2.1
    · exact (Entry28.first_28 all_laws.2).2.1
  · interval_cases q
    · exact (Entry5.first_5 all_laws.2).2.2
    · exact (Entry6.first_6 all_laws.2).2.2
    · exact (Entry7.first_7 all_laws.2).2.2
    · exact (Entry8.first_8 all_laws.2).2.2
    · exact (Entry9.first_9 all_laws.2).2.2
    · exact (Entry10.first_10 all_laws.2).2.2
    · exact (Entry11.first_11 all_laws.2).2.2
    · exact (Entry12.first_12 all_laws.2).2.2
    · exact (Entry13.first_13 all_laws.2).2.2
    · exact (Entry14.first_14 all_laws.2).2.2
    · exact (Entry15.first_15 all_laws.2).2.2
    · exact (Entry16.first_16 all_laws.2).2.2
    · exact (Entry17.first_17 all_laws.2).2.2
    · exact (Entry18.first_18 all_laws.2).2.2
    · exact (Entry19.first_19 all_laws.2).2.2
    · exact (Entry20.first_20 all_laws.2).2.2
    · exact (Entry21.first_21 all_laws.2).2.2
    · exact (Entry22.first_22 all_laws.2).2.2
    · exact (Entry23.first_23 all_laws.2).2.2
    · exact (Entry24.first_24 all_laws.2).2.2
    · exact (Entry25.first_25 all_laws.2).2.2
    · exact (Entry26.first_26 all_laws.2).2.2
    · exact (Entry27.first_27 all_laws.2).2.2
    · exact (Entry28.first_28 all_laws.2).2.2

end ShrincsGolfCandidate.J9.Stride91.Price.Batch
