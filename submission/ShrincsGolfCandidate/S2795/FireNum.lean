import ShrincsGolfCandidate.S2795.FireChain
import ShrincsGolfCandidate.S2795.FireTab
import ShrincsGolfCandidate.S2795.Targets
import Mathlib.Tactic.FinCases
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Fire
open ShrincsGolfCandidate.S2795
open Finset
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
def rt (q i : Nat) : Nat := Sheet.at2 rowT q i
def rho (r : Nat) : ℚ := (r : ℚ) / 1024
def alp (a : Nat) : ℚ := (a : ℚ) / 2 ^ 60
def b0 (q : Nat) : ℚ := alp (rt q 1) ^ 12 * rho (rt q 0) ^ q
def b1 (q : Nat) : ℚ := alp (rt q 3) ^ 8 * rho (rt q 2) ^ q
def b (q : Nat) : ℚ := alp (rt q 5) ^ 8 * rho (rt q 4) ^ q
def b2 (q : Nat) : ℚ := alp (rt q 8) * alp (rt q 7) ^ 7 * rho (rt q 6) ^ q
def tanN (x y a r n : Nat) : Bool := Nat.ble (x * (2 ^ 60 * 1024 ^ n)) (a * r ^ n * y)
def c5 (n : Nat) : Nat := n.descFactorial 5 / 120
def okP (q : Nat) : Bool := (Nat.ble 1024 (rt q 0) && Nat.ble 1024 (rt q 2) && Nat.ble 1024 (rt q 4) && Nat.ble 1024 (rt q 6)) && (List.range (q + 1)).all fun n =>
  tanN n 32 (rt q 1) (rt q 0) n && tanN n 64 (rt q 3) (rt q 2) n && tanN (n * 32768 + 64 * c5 n) 2097152 (rt q 5) (rt q 4) n &&
    tanN (n * 32768 + 64 * c5 n) 2097152 (rt q 7) (rt q 6) n && tanN (c5 n) 32768 (rt q 8) (rt q 6) n
def mN (k i : Nat) : Nat := if i ≤ 64 then Sheet.at2 Sheet.Mt k i else if i ≤ 80 then Sheet.at2 Sheet.Mf k 0 else if i ≤ 96 then Sheet.at2 Sheet.Mf k 1 else Sheet.at2 Sheet.Mf k 2
def t2 (k q : Nat) : ℚ := (Sheet.at2 tab2 k q : ℚ) / 2 ^ 300
def tN (k q : Nat) : ℚ := (Sheet.at2 tabN k q : ℚ) / 2 ^ 300
def t0 (k q : Nat) : ℚ := min 1 ((mN k q : ℚ) / 2 ^ 200 + tN k q)
def okT (k q : Nat) : Bool :=
  let d := c2 q (b q) * t2 k (q + 1) + 77 * f4b q
  decide (1 ≤ t2 k q ∨ (mN k q : ℚ) / 2 ^ 200 + d ≤ t2 k q) &&
    decide (1 ≤ tN k q ∨ d + c0 (4 + k) q (b0 q) (b1 q) * t0 k (q + 1) + cB (b2 q) * t2 k (q + 1) + 29 * f4b q ≤ tN k q)
def gB (k q : Nat) : ℚ := if q < 104 then tN k q else 1
end ShrincsGolfCandidate.S2795.Fire
