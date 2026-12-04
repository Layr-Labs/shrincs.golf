import ShrincsGolfCandidate.Bgs4.Machine.Rv
namespace ShrincsGolfCandidate.Bgs4.Machine.CompactSign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv
def two (x : Word) : Word := ((x+0xffffffffffffffff)*x) >>> 1
def three (x : Word) : Word := rv64_divu (((x+0xffffffffffffffff)*x)*(x+0xfffffffffffffffe)) 6
def four (x : Word) : Word := rv64_divu ((((x+0xffffffffffffffff)*x)*(x+0xfffffffffffffffe))*(x+0xfffffffffffffffd)) 24
def rank (a b c d : Word) : Word :=
  let x := a >>> 19
  let ab := x + (b >>> 19) + 1
  let abc := ab + (c >>> 18) + 1
  let abcd := abc + (d >>> 20) + 1
  ((x + two ab) + three abc) + four abcd

def low (f a b c : Word) : Word :=
  (((((f <<< 39) >>> 39) ||| (((a <<< 45) >>> 45) <<< 25)) |||
    (((b <<< 45) >>> 45) <<< 44)) ||| (((c <<< 46) >>> 46) <<< 63))
def high (c d r : Word) : Word := ((((c <<< 46) >>> 46) >>> 1) ||| (((d <<< 44) >>> 44) <<< 17)) ||| (r <<< 37)


end ShrincsGolfCandidate.Bgs4.Machine.CompactSign
