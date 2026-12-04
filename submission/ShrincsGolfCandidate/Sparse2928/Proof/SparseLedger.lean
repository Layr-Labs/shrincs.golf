import ShrincsGolfCandidate.Sparse2928.Proof.SparseCircuit

namespace Sparse2928.Cost
open Sparse2928

/-- Work for one sparse owner, accounting for every seed, edge, guard, and merge. -/
def owner (s : Nat) : Nat :=
  let d := Circuit.depth s
  let leaves := 2^d
  leaves + leaves*(1 + Circuit.cap s d) +
    ((List.range d).map (fun j => 2^j*(1+2*Circuit.cap s j))).sum

/-- The initial owner table has 64 entries; all ten later tables have 256 entries. -/
def forest : Nat := ((List.range 11).map (fun s => (if s=0 then 64 else 256)*owner s)).sum +63

/-- Work for all leaves and the binary root in one XMSS tree, including one independent PRF per chain. -/
def tree (s : Fin 4) : Nat :=
  let l := Digits.htL s
  let leaves := Digits.htN s
  let capBlocks := (2+2*l+7)/8
  leaves * (l*(Digits.htW s-1) + l + capBlocks) + (leaves-1)

def signature : Nat := 1 + forest + tree 0 + tree 1 + tree 2 + tree 3
def rowVerification (s : Nat) := (if s=10 then 16 else 12) + 1 +
  ((List.range (Circuit.depth s)).map (fun j => Circuit.cap s j + 1)).sum

def forestVerify := 1 + 6 + ((List.range 11).map rowVerification).sum

def verifier : Nat := forestVerify + ((List.finRange 4).map (fun l =>
  Digits.htTargetSum l + (2+2*Digits.htL l+7)/8 + Digits.htH l+1)).sum

theorem owner_blocks : owner 0=323 ∧ owner 10=209 := by decide
theorem forest_blocks : forest=818431 := by decide +kernel
theorem upper_blocks : tree 0=594943 ∧ tree 1=594943 ∧ tree 2=998399 ∧ tree 3=365311 := by decide +kernel
theorem signature_blocks : signature=3372028 := by decide +kernel
theorem keygen_budget : tree 3 ≤ 395263 := by decide +kernel
theorem verify_budget : forestVerify=458 ∧ verifier=2400 ∧ verifier*5024 ≤ 2928*4121 := by decide +kernel
end Sparse2928.Cost
