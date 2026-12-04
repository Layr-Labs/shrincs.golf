import ShrincsGolfCandidate.Bgs4.Machine.CompactBlocks
import ShrincsGolfCandidate.Bgs4.Machine.CompactContracts
namespace ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base CompactBlocks
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
/-- Each threshold below the residual contributes one bar position and the difference
between consecutive binomial coefficients. -/
def hit (r bound delta : Word) := (((if BitVec.ult r bound then 1 else 0 : Word) + 18446744073709551615) &&& delta)
def bar4 (r : Word) : Word :=
  (((((((((((((hit r 1 1 + 3) + hit r 5 1) + hit r 15 1) + hit r 35 1) + hit r 70 1) + hit r 126 1) + hit r 210 1) + hit r 330 1) + hit r 495 1) + hit r 715 1) + hit r 1001 1) + hit r 1365 1) + hit r 1820 1)
def amount4 (r : Word) : Word :=
  ((((((((((((hit r 1 1 + hit r 5 4) + hit r 15 10) + hit r 35 20) + hit r 70 35) + hit r 126 56) + hit r 210 84) + hit r 330 120) + hit r 495 165) + hit r 715 220) + hit r 1001 286) + hit r 1365 364) + hit r 1820 455)
def bar3 (r : Word) : Word :=
  (((((((((((((hit r 1 1 + 2) + hit r 4 1) + hit r 10 1) + hit r 20 1) + hit r 35 1) + hit r 56 1) + hit r 84 1) + hit r 120 1) + hit r 165 1) + hit r 220 1) + hit r 286 1) + hit r 364 1) + hit r 455 1)
def amount3 (r : Word) : Word :=
  ((((((((((((hit r 1 1 + hit r 4 3) + hit r 10 6) + hit r 20 10) + hit r 35 15) + hit r 56 21) + hit r 84 28) + hit r 120 36) + hit r 165 45) + hit r 220 55) + hit r 286 66) + hit r 364 78) + hit r 455 91)
def bar2 (r : Word) : Word :=
  (((((((((((((hit r 1 1 + 1) + hit r 3 1) + hit r 6 1) + hit r 10 1) + hit r 15 1) + hit r 21 1) + hit r 28 1) + hit r 36 1) + hit r 45 1) + hit r 55 1) + hit r 66 1) + hit r 78 1) + hit r 91 1)
def amount2 (r : Word) : Word :=
  ((((((((((((hit r 1 1 + hit r 3 2) + hit r 6 3) + hit r 10 4) + hit r 15 5) + hit r 21 6) + hit r 28 7) + hit r 36 8) + hit r 45 9) + hit r 55 10) + hit r 66 11) + hit r 78 12) + hit r 91 13)
def step4 (r : Word) := r - amount4 r
def step3 (r : Word) := r - amount3 r
def step2 (r : Word) := r - amount2 r
def dig3 (r : Word) : Word := (bar4 r + 18446744073709551615) - bar3 (step4 r)
def dig2 (r : Word) : Word := (bar3 (step4 r) + 18446744073709551615) - bar2 (step3 (step4 r))
def dig1 (r : Word) : Word := (bar2 (step3 (step4 r)) + 18446744073709551615) - step2 (step3 (step4 r))
def dig0 (r : Word) : Word := step2 (step3 (step4 r))


end ShrincsGolfCandidate.Bgs4.Machine.CompactCodec
