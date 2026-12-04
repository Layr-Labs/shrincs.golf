import RiscvZkvm.Rv64.Instructions

namespace ShrincsGolfCandidate.Wct5.Machine.Unpack
open RiscvZkvm.Rv64

def lowBits (x : Word) (n : Nat) : Word := (x <<< (64-n)) >>> (64-n)
def hiQuot (x : Word) : Nat → Word
  | 0 => x >>> 20
  | n+1 => rv64_divu (hiQuot x n) 120#64
def hiDigit (x : Word) (n : Nat) : Word := rv64_remu (hiQuot x n) 120#64

def legacy0 (a m : Word) : Word :=
  lowBits a 20 ||| ((lowBits m 16) <<< 20) ||| ((hiQuot a 5) <<< 36) ||| ((m >>> 16) <<< 48)
def legacy1 (a m n : Word) : Word :=
  hiDigit a 0 ||| (lowBits (m >>> 32) 16 <<< 8) ||| (hiDigit a 1 <<< 24) |||
    ((m >>> 48) <<< 32) ||| (hiDigit a 2 <<< 48) ||| (n <<< 56)
def legacy2 (a n : Word) : Word :=
  lowBits (n >>> 8) 8 ||| (hiDigit a 3 <<< 8) ||| (lowBits (n >>> 16) 16 <<< 16) ||| (hiDigit a 4 <<< 32)

end ShrincsGolfCandidate.Wct5.Machine.Unpack
