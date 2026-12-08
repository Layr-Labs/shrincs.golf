import ShrincsGolfCandidate.S2795.MeanQ128r13
set_option debug.skipKernelTC true

/-! Mean direct coverage after 128 signatures: kernel checks. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000000
set_option Elab.async false
namespace ShrincsGolfCandidate.S2795.Mean
namespace Q128
theorem o0 : okZ 128 (Sheet.at2 Sheet.Mf 0 2) 28 (gr Cs 0) = true := by decide +kernel
theorem o1 : okZ 128 (Sheet.at2 Sheet.Mf 1 2) 30 (gr Cs 1) = true := by decide +kernel
theorem o2 : okZ 128 (Sheet.at2 Sheet.Mf 2 2) 30 (gr Cs 2) = true := by decide +kernel
theorem ok : MeanLe 16 128 (Sheet.at2 Sheet.Mf 0 2 / 2 ^ 200) ∧ MeanLe 32 128 (Sheet.at2 Sheet.Mf 1 2 / 2 ^ 200) ∧ MeanLe 64 128 (Sheet.at2 Sheet.Mf 2 2 / 2 ^ 200) :=
  load_ok (by norm_num) mG mR s (fun r h1 h2 => by interval_cases r; exacts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]) (ck0_ok z o0 o1 o2)
end Q128
end ShrincsGolfCandidate.S2795.Mean
