import ShrincsGolfCandidate.V3.Compact2942.Counters
import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Compact2942.SignMachine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
def hi (x k : Word) : Word := rv64_divu (x >>> 13) k
def mid (x k : Word) : Word := rv64_remu (x >>> 13) k
def hi3 (x k : Word) : Word := rv64_divu (x >>> 14) k
def mid3 (x k : Word) : Word := rv64_remu (x >>> 14) k
def low2 (x : Word) : Word := (x <<< 51) >>> 53
def low3 (x : Word) : Word := (x <<< 50) >>> 53
def two (x : Word) : Word := ((x + 1) * x) >>> 1
def three (x : Word) : Word := rv64_divu (((x + 1) * x) * (x + 2)) 6
def four (x : Word) : Word := rv64_divu ((((x + 1) * x) * (x + 2)) * (x + 3)) 24

def sum (a b c d : Word) : Word :=
  hi a 50 + hi b 53 + hi c 58 + hi3 d 19

def mixed (a b c d : Word) : Word :=
  let h := hi a 50
  let ab := h + hi b 53
  let abc := ab + hi c 58
  let abcd := abc + hi3 d 19
  let r := (h + two ab + three abc) + four abcd
  (((r * 19 + mid3 d 19) * 58 + mid c 58) * 53 + mid b 53) * 50 + mid a 50

end ShrincsGolfCandidate.V3.Compact2942.SignMachine
