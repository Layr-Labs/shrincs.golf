-- Exact correspondence between the procedurally generated rank tables and the nine rank sections.
import ShrincsGolfCandidate.Match.Machine.RankCwGen

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

def part (i : Nat) := (dataSections[i]?.getD (0,[])).2

def ranks := serial CwGen.expectedCells

theorem ranks_len : ranks.length = 10288 := by
  rw [ranks, size, CwGen.expected_stats.1]

theorem ranks_parts : ranks = part 7 ++ part 8 ++ part 9 ++ part 10 ++ part 11 ++
    part 12 ++ part 13 ++ part 14 ++ part 15 :=
  CwGen.expected_serial_eq

end ShrincsGolfCandidate.S2769.Machine.RankBoot
