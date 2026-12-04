import ShrincsGolfCandidate.Sparse2928.Proof.SparseRankedWords

namespace ShrincsGolfCandidate.Sparse2928.RankedWords

/-- This is the bounded scan in the linked RV64 word decoder. The counter `fuel`
counts remaining candidates before the maximal legal digit. -/
def scan (ways : Nat→Nat) (sum : Nat) : (fuel digit rank : Nat) → Nat×Nat
  | 0, digit, rank => (digit,rank)
  | fuel+1, digit, rank => if rank < ways (sum-digit) then (digit,rank)
      else scan ways sum fuel (digit+1) (rank-ways (sum-digit))

def pick (ways : Nat→Nat) (cap sum rank : Nat) := scan ways sum (min cap sum) 0 rank

/-- Frozen uint16 suffix-count cells. Other indices contain zero. -/
def suffixWays : Bool→Nat→Nat→Nat
  | false, 0, t => ([1, 5, 15, 35, 70, 126, 210, 325, 470, 640, 826, 1015, 1190] : List Nat).getD t 0
  | false, 1, t => ([1, 4, 10, 20, 35, 56, 84, 116, 149, 180, 206, 224, 231] : List Nat).getD t 0
  | false, 2, t => ([1, 3, 6, 10, 15, 21, 28, 33, 36, 37, 36, 33, 28] : List Nat).getD t 0
  | false, 3, t => ([1, 2, 3, 4, 5, 6, 7, 6, 5, 4, 3, 2, 1] : List Nat).getD t 0
  | false, 4, t => ([1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] : List Nat).getD t 0
  | false, 5, t => ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD t 0
  | true, 0, t => ([1, 4, 10, 20, 35, 56, 84, 120, 162, 208, 256, 304, 349, 388, 418, 436, 442] : List Nat).getD t 0
  | true, 1, t => ([1, 3, 6, 10, 15, 21, 28, 36, 43, 49, 54, 58, 60, 60, 58, 54, 49] : List Nat).getD t 0
  | true, 2, t => ([1, 2, 3, 4, 5, 6, 7, 8, 8, 8, 8, 8, 7, 6, 5, 4, 3] : List Nat).getD t 0
  | true, 3, t => ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] : List Nat).getD t 0
  | true, 4, t => ([1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List Nat).getD t 0
  | _, _, _ => 0

def slotCap (last : Bool) (k : Nat) := if last then (if k=3 then 11 else 7) else 6

def unrank (last : Bool) (k sum rank : Nat) : Nat→List Nat
  | 0 => []
  | n+1 => let result:=pick (suffixWays last (k+1)) (slotCap last k) sum rank
           result.1 :: unrank last (k+1) (sum-result.1) result.2 n

def middleDigits (rank : Nat) := unrank false 0 12 rank 5
def terminalDigits (rank : Nat) := unrank true 0 16 rank 4

end ShrincsGolfCandidate.Sparse2928.RankedWords
