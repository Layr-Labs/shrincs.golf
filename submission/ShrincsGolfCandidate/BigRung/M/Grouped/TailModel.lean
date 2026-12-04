import ShrincsGolf.Riscv

namespace ShrincsGolfCandidate.BigRung.M.Grouped
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

def words256 (w0 w1 w2 w3 : Word) : BitVec 256 :=
  w3 ++ w2 ++ w1 ++ w0

def packFieldBits (q0 q1 q2 q3 q4 r : Word) (h : BitVec 137) : BitVec 216 :=
  (h) ++ ((r).extractLsb' 0 29) ++ ((q4).extractLsb' 0 10) ++ ((q3).extractLsb' 0 10) ++ ((q2).extractLsb' 0 10) ++ ((q1).extractLsb' 0 10) ++ ((q0).extractLsb' 0 10)

def expandFieldBits (q0 q1 q2 q3 q4 : Word) (h : BitVec 137) : BitVec 256 :=
  (0#2) ++ (h) ++ ((q4).extractLsb' 0 23) ++ ((q3).extractLsb' 0 23) ++ ((q2).extractLsb' 0 23) ++ ((q1).extractLsb' 0 23) ++ ((q0).extractLsb' 0 25)

def wordRank (q0 q1 q2 q3 q4 : Word) : Word :=
  ((((((q4 >>> 10) * 36 + (q3 >>> 10)) * 39 + (q2 >>> 10)) * 41 + (q1 >>> 10)) * 164) + (q0 >>> 10))

def wordJoin (l h : Word) : Word :=
  (l ||| (h <<< 10)) * 106

def wordHigh0 (r : Word) : Word :=
  r % 164

def wordHigh1 (r : Word) : Word :=
  r / 164 % 41

def wordHigh2 (r : Word) : Word :=
  r / 164 / 41 % 39

def wordHigh3 (r : Word) : Word :=
  r / 164 / 41 / 39 % 36

def wordHigh4 (r : Word) : Word :=
  r / 164 / 41 / 39 / 36

def packNative (x : BitVec 256) : BitVec 216 :=
  let q0 : Word := ((x).extractLsb' 0 25).zeroExtend 64 / 106
  let q1 : Word := ((x).extractLsb' 25 23).zeroExtend 64 / 106
  let q2 : Word := ((x).extractLsb' 48 23).zeroExtend 64 / 106
  let q3 : Word := ((x).extractLsb' 71 23).zeroExtend 64 / 106
  let q4 : Word := ((x).extractLsb' 94 23).zeroExtend 64 / 106
  packFieldBits q0 q1 q2 q3 q4 (wordRank q0 q1 q2 q3 q4) ((x).extractLsb' 117 137)

def expandNative (x : BitVec 216) : BitVec 256 :=
  let r : Word := ((x).extractLsb' 50 29).zeroExtend 64
  let q0 := wordJoin (((x).extractLsb' 0 10).zeroExtend 64) (wordHigh0 r)
  let q1 := wordJoin (((x).extractLsb' 10 10).zeroExtend 64) (wordHigh1 r)
  let q2 := wordJoin (((x).extractLsb' 20 10).zeroExtend 64) (wordHigh2 r)
  let q3 := wordJoin (((x).extractLsb' 30 10).zeroExtend 64) (wordHigh3 r)
  let q4 := wordJoin (((x).extractLsb' 40 10).zeroExtend 64) (wordHigh4 r)
  expandFieldBits q0 q1 q2 q3 q4 ((x).extractLsb' 79 137)

end ShrincsGolfCandidate.BigRung.M.Grouped
