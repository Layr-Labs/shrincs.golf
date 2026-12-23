-- Modified 2026-12-16 by PiHiker. Exact computation against the nine original rank sections.
import ShrincsGolfCandidate.Match.Machine.RankBytes

import ShrincsGolfCandidate.Match.Machine.RankTape
set_option debug.skipKernelTC true

namespace ShrincsGolfCandidate.S2769.Machine.RankBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

def part (i : Nat) := (dataSections[i]?.getD (0,[])).2

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem mid_ok : serial (flat Tape.mid) = part 7 := by decide +kernel

theorem last_ok : serial (flat Tape.last) = part 8 := by decide +kernel

theorem wideCap_ok : serial (flat Tape.wideCap) = part 9 := by decide +kernel

theorem wide_ok : serial (flat Tape.wide) = part 10 := by decide +kernel

theorem synCap_ok : serial (flat Tape.synCap) = part 11 := by decide +kernel

theorem syn_ok : serial (flat Tape.syn) = part 12 := by decide +kernel

theorem rawCap_ok : serial (flat Tape.rawCap) = part 13 := by decide +kernel

theorem raw_ok : serial (flat Tape.raw) = part 14 := by decide +kernel

theorem zero_ok : serial (flat Tape.zero) = part 15 := by decide +kernel

theorem cat (xs ys : List Cell) :
    serial (flat (xs ++ ys)) = serial (flat xs) ++ serial (flat ys) := by
  simp only [serial,flat,List.flatMap_append]

def ranks := serial (flat Tape.entries)

theorem length_flat : (flat Tape.entries).length = 2572 := by decide +kernel

theorem ranks_len : ranks.length = 10288 := by
  rw [ranks,size,length_flat]

theorem ranks_parts : ranks = part 7 ++ part 8 ++ part 9 ++ part 10 ++ part 11 ++
    part 12 ++ part 13 ++ part 14 ++ part 15 := by
  simp only [ranks,Tape.entries,cat,mid_ok,last_ok,wideCap_ok,wide_ok,synCap_ok,syn_ok,
    rawCap_ok,raw_ok,zero_ok]

end ShrincsGolfCandidate.S2769.Machine.RankBoot
