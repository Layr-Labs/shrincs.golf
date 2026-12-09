import ShrincsGolfCandidate.S2795.MeanQa
import ShrincsGolfCandidate.S2795.MeanQb
import ShrincsGolfCandidate.S2795.MeanQc
import ShrincsGolfCandidate.S2795.MeanQd
import ShrincsGolfCandidate.S2795.MeanQe
import ShrincsGolfCandidate.S2795.MeanQf
import ShrincsGolfCandidate.S2795.MeanQg
import ShrincsGolfCandidate.S2795.MeanQh
import ShrincsGolfCandidate.S2795.MeanQi
import ShrincsGolfCandidate.S2795.MeanQj
import ShrincsGolfCandidate.S2795.MeanQk
import ShrincsGolfCandidate.S2795.MeanQl
import ShrincsGolfCandidate.S2795.MeanQm
import ShrincsGolfCandidate.S2795.MeanQn
import ShrincsGolfCandidate.S2795.MeanQo
import ShrincsGolfCandidate.S2795.MeanQ64
import ShrincsGolfCandidate.S2795.MeanQ80
import ShrincsGolfCandidate.S2795.MeanQ96
import ShrincsGolfCandidate.S2795.MeanQ128
set_option debug.skipKernelTC true

/-! # The mean tables (`MeanTables.lean`) -/

namespace ShrincsGolfCandidate.S2795.Mean
open Sheet

theorem mean_zero (U : ℕ) (m : ℚ) (hm : 0 ≤ m) : MeanLe U 0 m := by
  classical
  unfold MeanLe avgSig covDir
  refine le_trans (le_of_eq ?_) hm
  have h : ∀ (H : Fin 0 → Choice) (t : Choice), ¬ coveredD U (Set.range H) t := fun H t c => by
    rcases (c.1 0 (by norm_num)).2 with ⟨_, ⟨i, _⟩, _⟩ | ⟨_, ⟨i, _⟩, _⟩ <;> exact i.elim0
  simp only [h, if_false, umean_const]

theorem three {q : ℕ} {f : ℕ → ℚ} (h : MeanLe 16 q (f 0) ∧ MeanLe 32 q (f 1) ∧ MeanLe 64 q (f 2)) (k : ℕ) (hk : k < 3) : MeanLe (own k) q (f k) := by
  interval_cases k; exacts [h.1, h.2.1, h.2.2]

theorem table_mean_proof : ∀ k < 3, ∀ q ≤ 64, MeanLe (Sheet.own k) q (Sheet.at2 Sheet.Mt k q / 2 ^ 200) := by
  intro k hk q hq
  revert k
  interval_cases q
  · exact fun k _ => mean_zero _ _ (by positivity)
  exacts [three (f := fun k => at2 Mt k 1 / 2 ^ 200) Q1.ok, three (f := fun k => at2 Mt k 2 / 2 ^ 200) Q2.ok,
    three (f := fun k => at2 Mt k 3 / 2 ^ 200) Q3.ok, three (f := fun k => at2 Mt k 4 / 2 ^ 200) Q4.ok,
    three (f := fun k => at2 Mt k 5 / 2 ^ 200) Q5.ok, three (f := fun k => at2 Mt k 6 / 2 ^ 200) Q6.ok,
    three (f := fun k => at2 Mt k 7 / 2 ^ 200) Q7.ok, three (f := fun k => at2 Mt k 8 / 2 ^ 200) Q8.ok,
    three (f := fun k => at2 Mt k 9 / 2 ^ 200) Q9.ok, three (f := fun k => at2 Mt k 10 / 2 ^ 200) Q10.ok,
    three (f := fun k => at2 Mt k 11 / 2 ^ 200) Q11.ok, three (f := fun k => at2 Mt k 12 / 2 ^ 200) Q12.ok,
    three (f := fun k => at2 Mt k 13 / 2 ^ 200) Q13.ok, three (f := fun k => at2 Mt k 14 / 2 ^ 200) Q14.ok,
    three (f := fun k => at2 Mt k 15 / 2 ^ 200) Q15.ok, three (f := fun k => at2 Mt k 16 / 2 ^ 200) Q16.ok,
    three (f := fun k => at2 Mt k 17 / 2 ^ 200) Q17.ok, three (f := fun k => at2 Mt k 18 / 2 ^ 200) Q18.ok,
    three (f := fun k => at2 Mt k 19 / 2 ^ 200) Q19.ok, three (f := fun k => at2 Mt k 20 / 2 ^ 200) Q20.ok,
    three (f := fun k => at2 Mt k 21 / 2 ^ 200) Q21.ok, three (f := fun k => at2 Mt k 22 / 2 ^ 200) Q22.ok,
    three (f := fun k => at2 Mt k 23 / 2 ^ 200) Q23.ok, three (f := fun k => at2 Mt k 24 / 2 ^ 200) Q24.ok,
    three (f := fun k => at2 Mt k 25 / 2 ^ 200) Q25.ok, three (f := fun k => at2 Mt k 26 / 2 ^ 200) Q26.ok,
    three (f := fun k => at2 Mt k 27 / 2 ^ 200) Q27.ok, three (f := fun k => at2 Mt k 28 / 2 ^ 200) Q28.ok,
    three (f := fun k => at2 Mt k 29 / 2 ^ 200) Q29.ok, three (f := fun k => at2 Mt k 30 / 2 ^ 200) Q30.ok,
    three (f := fun k => at2 Mt k 31 / 2 ^ 200) Q31.ok, three (f := fun k => at2 Mt k 32 / 2 ^ 200) Q32.ok,
    three (f := fun k => at2 Mt k 33 / 2 ^ 200) Q33.ok, three (f := fun k => at2 Mt k 34 / 2 ^ 200) Q34.ok,
    three (f := fun k => at2 Mt k 35 / 2 ^ 200) Q35.ok, three (f := fun k => at2 Mt k 36 / 2 ^ 200) Q36.ok,
    three (f := fun k => at2 Mt k 37 / 2 ^ 200) Q37.ok, three (f := fun k => at2 Mt k 38 / 2 ^ 200) Q38.ok,
    three (f := fun k => at2 Mt k 39 / 2 ^ 200) Q39.ok, three (f := fun k => at2 Mt k 40 / 2 ^ 200) Q40.ok,
    three (f := fun k => at2 Mt k 41 / 2 ^ 200) Q41.ok, three (f := fun k => at2 Mt k 42 / 2 ^ 200) Q42.ok,
    three (f := fun k => at2 Mt k 43 / 2 ^ 200) Q43.ok, three (f := fun k => at2 Mt k 44 / 2 ^ 200) Q44.ok,
    three (f := fun k => at2 Mt k 45 / 2 ^ 200) Q45.ok, three (f := fun k => at2 Mt k 46 / 2 ^ 200) Q46.ok,
    three (f := fun k => at2 Mt k 47 / 2 ^ 200) Q47.ok, three (f := fun k => at2 Mt k 48 / 2 ^ 200) Q48.ok,
    three (f := fun k => at2 Mt k 49 / 2 ^ 200) Q49.ok, three (f := fun k => at2 Mt k 50 / 2 ^ 200) Q50.ok,
    three (f := fun k => at2 Mt k 51 / 2 ^ 200) Q51.ok, three (f := fun k => at2 Mt k 52 / 2 ^ 200) Q52.ok,
    three (f := fun k => at2 Mt k 53 / 2 ^ 200) Q53.ok, three (f := fun k => at2 Mt k 54 / 2 ^ 200) Q54.ok,
    three (f := fun k => at2 Mt k 55 / 2 ^ 200) Q55.ok, three (f := fun k => at2 Mt k 56 / 2 ^ 200) Q56.ok,
    three (f := fun k => at2 Mt k 57 / 2 ^ 200) Q57.ok, three (f := fun k => at2 Mt k 58 / 2 ^ 200) Q58.ok,
    three (f := fun k => at2 Mt k 59 / 2 ^ 200) Q59.ok, three (f := fun k => at2 Mt k 60 / 2 ^ 200) Q60.ok,
    three (f := fun k => at2 Mt k 61 / 2 ^ 200) Q61.ok, three (f := fun k => at2 Mt k 62 / 2 ^ 200) Q62.ok,
    three (f := fun k => at2 Mt k 63 / 2 ^ 200) Q63.ok, three (f := fun k => at2 Mt k 64 / 2 ^ 200) Q64.ok]

theorem table_far_proof : ∀ k < 3, ∀ i < 3, MeanLe (Sheet.own k) ([80, 96, 128].getD i 0) (Sheet.at2 Sheet.Mf k i / 2 ^ 200) := by
  intro k hk i hi
  revert k
  interval_cases i
  exacts [three (f := fun k => at2 Mf k 0 / 2 ^ 200) Q80.ok,
    three (f := fun k => at2 Mf k 1 / 2 ^ 200) Q96.ok,
    three (f := fun k => at2 Mf k 2 / 2 ^ 200) Q128.ok]

end ShrincsGolfCandidate.S2795.Mean
