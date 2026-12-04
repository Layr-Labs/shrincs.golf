import ShrincsGolfCandidate.Bgs4.Machine.CompactBlocks
import ShrincsGolfCandidate.Bgs4.Machine.CompactContracts
import ShrincsGolfCandidate.Bgs4.Machine.CompactSignModel
namespace ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base CompactBlocks
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
/-- One comparison against a binomial threshold. -/
def lt (r bound : Word) : Word := if BitVec.ult r bound then 1 else 0
def bar4 (r initial : Word) : Word :=
  (((((((((((((initial - lt r 1) - lt r 5) - lt r 15) - lt r 35) - lt r 70) - lt r 126) - lt r 210) - lt r 330) - lt r 495) - lt r 715) - lt r 1001) - lt r 1365) - lt r 1820)
def amount4 (r initial : Word) : Word := CompactSign.four (bar4 r initial)
def bar3 (r initial : Word) : Word :=
  (((((((((((((initial - lt r 1) - lt r 4) - lt r 10) - lt r 20) - lt r 35) - lt r 56) - lt r 84) - lt r 120) - lt r 165) - lt r 220) - lt r 286) - lt r 364) - lt r 455)
def amount3 (r initial : Word) : Word := CompactSign.three (bar3 r initial)
def bar2 (r initial : Word) : Word :=
  (((((((((((((initial - lt r 1) - lt r 3) - lt r 6) - lt r 10) - lt r 15) - lt r 21) - lt r 28) - lt r 36) - lt r 45) - lt r 55) - lt r 66) - lt r 78) - lt r 91)
def amount2 (r initial : Word) : Word := CompactSign.two (bar2 r initial)
def step4 (r : Word) := r - amount4 r 16
def step3 (r : Word) := r - amount3 r 15
def step2 (r : Word) := r - amount2 r 14
def gaps (r : Word) : Word :=
  let r3 := step4 r
  let b4 := bar4 r 16
  let r2 := step3 r3
  let b3 := bar3 r3 15
  let r1 := step2 r2
  let b2 := bar2 r2 14
  ((((b4-b3+18446744073709551615) <<< 12) ||| ((b3-b2+18446744073709551615) <<< 8)) |||
    ((b2-r1+18446744073709551615) <<< 4)) ||| r1
def digitsWord (h : CompactColex.Highs) : Word :=
  ((BitVec.ofNat 64 h.h0 ||| ((BitVec.ofNat 64 h.h1) <<< 4)) |||
    ((BitVec.ofNat 64 h.h2) <<< 8)) ||| ((BitVec.ofNat 64 h.h3) <<< 12)


end ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
