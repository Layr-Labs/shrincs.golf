import ShrincsGolfCandidate.S2795.PairEJ3
import ShrincsGolfCandidate.S2795.PairEJ4
set_option Elab.async false
/-! # Two owners, round 0 (`PairEJ5.lean`) -/
/-! Two owners of one group, round 0 -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
set_option maxHeartbeats 4000000
def XX0 : List T4 := [tX0, tX1, tX2, tX3, tX4, tX5, tX6, tX7, tX8, tX9, tX10, tX11, tX12, tX13, tX14, tX15]
theorem XX0_eq : ∀ U < 16, exJ 8 B560 PI R01 (wL 0 1024 1434 1024) U = get [] XX0 U := by
  intro U hU
  interval_cases U
  exacts [tX0_eq, tX1_eq, tX2_eq, tX3_eq, tX4_eq, tX5_eq, tX6_eq, tX7_eq, tX8_eq, tX9_eq, tX10_eq, tX11_eq, tX12_eq, tX13_eq, tX14_eq, tX15_eq]
clit WtJ0 := wL 0 1024 1434 1024
def gnX (A n q c B P Q : ℕ) (XX : List T4) : List (List (List ℕ)) :=
  (List.range A).map fun a => (List.range (a + 1)).map fun a' => (cols n q (a + a')).map fun b => pk1 B P (c ^ (a + a' + 2) * 16384 ^ (a + a' + b)) (a + a' + b + 1) Q (vX XX a a' 0 b - vX XX a a' 1 b)
clit tJ0 := gnX 8 1 28 173 B560 P64 Q40 XX0
theorem tJ0_k : chX 8 1 28 173 B560 P64 Q40 WtJ0 XX0 tJ0 = true := by decide +kernel
theorem tJ0_ok : chX 8 1 28 173 B560 P64 Q40 (wL 0 1024 1434 1024) XX0 tJ0 = true := (by decide +kernel : WtJ0 = wL 0 1024 1434 1024) ▸ tJ0_k
clit tJ0b := gnO 8 29 28 173 1 B560 P64 Q40 WtJ0 R01
theorem tJ0b_k : chO 8 29 28 173 1 B560 P64 Q40 WtJ0 R01 tJ0b = true := by decide +kernel
theorem tJ0b_ok : chO 8 29 28 173 1 B560 P64 Q40 (wL 0 1024 1434 1024) R01 tJ0b = true := (by decide +kernel : WtJ0 = wL 0 1024 1434 1024) ▸ tJ0b_k
end P512G
