import ShrincsGolfCandidate.V3.Compact2943.Counters
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Compact2943.SignMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
def hi (x k : Word) : Word := rv64_divu (x >>> 13) k
def mid (x k : Word) : Word := rv64_remu (x >>> 13) k
def low (x : Word) : Word := (x <<< 51) >>> 51
def two (x : Word) : Word := ((x+1)*x) >>> 1
def three (x : Word) : Word := rv64_divu (((x+1)*x)*(x+2)) 6
def four (x : Word) : Word := rv64_divu ((((x+1)*x)*(x+2))*(x+3)) 24

def sum (a b c d : Word) : Word :=
  hi a 46 + hi b 56 + hi c 52 + hi d 33

def mixed (a b c d : Word) : Word :=
  let h := hi a 46
  let ab := h + hi b 56
  let abc := ab + hi c 52
  let abcd := abc + hi d 33
  let r := (h + two ab + three abc) + four abcd
  (((r*33+mid d 33)*52+mid c 52)*56+mid b 56)*46+mid a 46


end ShrincsGolfCandidate.V3.Compact2943.SignMachine
