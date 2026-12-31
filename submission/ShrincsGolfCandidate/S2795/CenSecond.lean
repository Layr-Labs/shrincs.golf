import ShrincsGolfCandidate.S2795.CenStrong
import ShrincsGolfCandidate.S2795.CenCount
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Cen
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open ShrincsGolfCandidate.S2795.Security
open scoped BigOperators ENNReal
set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000
variable {S : Finset HTPos} {P : Prm Salt GoodDigest} {y : Nat}
open Classical in
noncomputable def ndL (U : Nat) (l : List Choice) : ℚ := umean Choice fun t => if covered U (lst l) t ∧ ¬ coveredD U (lst l) t then 1 else 0
noncomputable def covT (k : Nat) (l : List Choice) : ℚ := if l.length ≤ 128 then covDir (Sheet.own k) (lst l) + ndL (Sheet.own k) l else 0
noncomputable def cross (k : Nat) (l : List Choice) : ℚ :=
  if l.length ≤ 128 then ndL (Sheet.own k) l * (2 * covDir (Sheet.own k) (lst l) + ndL (Sheet.own k) l) else 0
noncomputable def sqD (k : Nat) (l : List Choice) : ℚ := covR 0 k l * (Sheet.fr l.length / 2 ^ 45)
def mt (y : Nat) : ℚ := Sheet.s3 fun k => Sheet.sh y k *
  ((((Sheet.sm 64 fun i => wy y k (i + 1) * Sheet.at2 Sheet.Mt k (i + 1) * 1) + Sheet.far (wy y) (fun _ => 1) k : Nat) : ℚ) / 2 ^ 320)
def dg (y : Nat) : ℚ := Sheet.s3 fun k => Sheet.sh y k * (Sheet.slot k / Sheet.Y y *
  ((((Sheet.sm 64 fun i => wy y k (i + 1) * Sheet.at2 Sheet.Mt k (i + 1) * Sheet.fr (i + 1)) + Sheet.far (wy y) Sheet.fr k : Nat) : ℚ) / 2 ^ 365))
def ld (i : Nat) : Nat := if i ≤ 64 then i else if i ≤ 80 then 80 else if i ≤ 96 then 96 else 128
noncomputable def crossSum (S : Finset HTPos) (P : Prm Salt GoodDigest) : ℝ≥0∞ := ∑ p, rr S p ^ 2 * expectedValue (tape P) (fun t => ofQ (cross p.sh (chs p t)))
def m2X (y : Nat) (x : ℚ) : ℚ := (1 + 1 / 10 ^ 6) * (mt y + Sheet.fire / Sheet.acc) ^ 2 + 2 * Sheet.last y + (dg y + x)
def m2F (y : Nat) : ℚ := m2X y (65 / 64 * (36 / Sheet.Y y) * (Sheet.fire / Sheet.acc))
def CrossFact : Prop := ∀ (S : Finset HTPos) (P : Prm Salt GoodDigest), IsKey S P → Sheet.Zw ≤ wgt S → crossSum S P ≤ ofQ (1 / 2 ^ 168)
def m2N : ℚ := 3 / 2 ^ 161
end ShrincsGolfCandidate.S2795.Cen
