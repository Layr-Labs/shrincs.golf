import ShrincsGolfCandidate.S2795.PairET2
set_option Elab.async false
/-! # Round 1, two leaves (`PairET4.lean`) -/
/-! Checked tables (made by gen.py) -/
namespace P512G
set_option maxRecDepth 1000000
set_option exponentiation.threshold 1000000
clit WuT9 := wX 9 1229 1024
clit uT9 := gnT 8 29 28 255 B480 P64 Q40 WuT9 9 0 B10 C10
theorem uT9_k : chT 8 29 28 255 B480 P64 Q40 WuT9 9 0 B10 C10 uT9 = true := by decide +kernel
theorem uT9_ok : chT 8 29 28 255 B480 P64 Q40 (wX 9 1229 1024) 9 0 B10 C10 uT9 = true := (by decide +kernel : WuT9 = wX 9 1229 1024) ▸ uT9_k
end P512G
