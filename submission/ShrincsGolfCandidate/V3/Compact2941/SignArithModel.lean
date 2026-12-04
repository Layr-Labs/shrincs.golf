import ShrincsGolfCandidate.V3.Compact2941.Counters
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Compact2941.SignMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
def hi (x k : Word) : Word := rv64_divu (x >>> 8) k
def mid (x k : Word) : Word := rv64_remu (x >>> 8) k
def low (x : Word) : Word := x &&& 255
def two (x : Word) : Word := ((x+1)*x) >>> 1
def three (x : Word) : Word := rv64_divu (((x+1)*x)*(x+2)) 6
def four (x : Word) : Word := rv64_divu ((((x+1)*x)*(x+2))*(x+3)) 24

def sum (a b c d : Word) : Word :=
  hi a 25 + hi b 28 + hi c 34 + hi d 41

def mixed (a b c d : Word) : Word :=
  let h := hi a 25
  let ab := h + hi b 28
  let abc := ab + hi c 34
  let abcd := abc + hi d 41
  let r := (h + two ab + three abc) + four abcd
  (((r*41+mid d 41)*34+mid c 34)*28+mid b 28)*25+mid a 25


end ShrincsGolfCandidate.V3.Compact2941.SignMachine
