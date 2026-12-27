import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.PairedGrossCenter
set_option debug.skipKernelTC true
-- 2026-12-18, Kasimir. The three scalar prices reuse the
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (RanksAt drawsAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}
proof_archive 2138 "rVXNbtNAEL7nKeboRVaUVoJDIEUFhRNIERwRsjbx2l7F3nXXayfNFYTEDSFx4dIrHHkRHiJPwsyu7bhtWvXQm3f+dr75vlnHIoFKqjQXc5jCG6ng9Okz2H/7DO+5WlfnFiawyYQRIwCr39QKprM2gQLQKlVD5i05tuMTtOQisRGaISKbSXK0GZlmA+PC6Hgstpa8EHyol76k1WoscllA8O8vhVE/JwxTIjaymdBGFKCViAy3AgKDHe+//GT4JTgdXmmd46nqkOC3JrO0FVww7AIg4Gh4x82aLBCkhxPsv/7Acr8YTF1kXQiuIKBC3ndudYEpCYJtYHYGrgl3cwUaOA6qgSeQQqAQGA7OeBtjMHMFASrLU0zxSYFQwqSXmExHhqEakznBXl5iwkqrJjJZ5a7awMedMDpyFUJs57vvLxIXtWw6BkNMKoraik80cZFIJdowLJYa6Ft/GVEAFiUMYcGrKjyULOo8cnTdU2V3rUqV6U2vInQNBILHxOiCeA49c2pNdVcZVziLQCZQyDjO20kGVagZDiEIJuGOhQ0DpB1ZOJk6ZkReCZiwo2Nup/zAikfy2+JYpSpzaeHF8zMEUpSjGHcEe3+tK/tAqR2T2YJGuR2ojPptRbbgqzUF9gTxan1UWpavBfVMLo7GyfW98AJ7xB7dSDvsg4bSXtMtgq4oIcgQQeulx8CiBlDUyIsr4Mav/bSzPsx3fnrXauz83i1pNqkDGHdj2MGSscHekCDbjm8vSqBLoRbSTTtsPSW+RfdIPeulHpMacBp5dw1V756jB61cxhsBc/cqIoKI2HTP2MyRs7yEWKxkLJhH5pkftAxBhgJmg9vn7lp8YYcqwIVT9hF5Tzhx1RMPseEb+jNwT0pE8HApfdiBO3dG8lqOXayE0lO4v/pdwiSU+6s/7CZ17StH+ByUTtbq9qCOwW/X/rHQW1MfB6+96wCYjjfwRjfwTu7GOxDQ/GJs8aGsUDR+maNuPYYa4bevxp7ctUcuJdWILV/ZgzzpOevH0t1wHBPoUY/J9sXfykaMS13WObdSk6dDyNnoPw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. Residual transfers leave the direct
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset Function
open Pair54.Row.Live (Pop)
open Pair54.Row.Live.High.Cache.Paired (freeQ)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
proof_archive 1986 "jVTNbpwwEL7vU8ytOEEkbFol2mQjVVWqHKqqPa+2iIABI7AtA5sf5VhF6a2q1EtPvfUReu+j7JN0bAz7Q6LsHhaY+Tz+ZuabqTMqFC2hViGvEqqChKmqBkfBBN4zDv4bAk6mv5S3CAs4A/81WiLr1u8Jvi+//oTlww98/iIwGQH+PrAF9bqwoCBCZMNBwvQcEnAkHBIC06eMkylc3WIM9NCbGiS+ZuGCwiU4+ereCTjdFUnCInNDbqgghT0dzbjDOH5XhFWFd+QYHaaGHLx4WFPpmQA+giisaAUZonLkfWjM//5C1VxhwXIb1hC9QMwg/KE+1EaEhieiiDcwp1DJgtUBSyo4Oz0HlRQ2pLqG2YULH8PaQwp1cEeVcEH/B2VTrN7mBl+xUsJsI3U30y4dZqMn2mjQghe3MLt0lw/fMZuyjao/+ivRqtFRFvKUgtPWrhBhPCwjGVSRwAEEmHywRUKfCEyQzHCRTZXpIte69YwWcaDZjWqrUKmEDNOwpjtKVKLhk5AvCLSPitxlK8bGirGxCt229arok+mDuMBqqlqONxSrszVWClOFMSTENQx2AB8heN7XAMWlwrSvwG4p2kO2VZcszbyM1RWMCZw8lbFczcjxXjcJ+7ab+OITcnDSF2FT8GvRjeB9WD7+Gbp8MwvoshcNAOMOMHQdoevYzlFMIxbT9VbYZF0Uhqe13HC2CBLRGIVxocqANyXOk+e7F97Y/q+eY3dzcvQE4EcQibIE360ycQ3O0WoJLb/9Rp49E32JGV7G075pikqKXY67rvG2V893zXmxbeTLjM+fVKstaL9Ur5Anb5H5asnu52trlvG4iWomNPCa1Rma7s1S0fh2Dd3jXogi9LMMjaNuK3X61c4glLK4fYUTkLWLaG17t+hN8dphu3uG5J2mSFz0zPsAbfW3U/FNMtOhw8n3UaoEEiXKVVk0px4ZCZ6qtyrVR7CJoqRpuDZuiaK7z5oGf35mnkyGdnwkDhA615eIOeoONtzYkGqVRdwtHXXbe/Qf"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. Single-owner scalar rates at each
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live (Pop population)
open Pair54.Row.Live.High.Cache.Paired
  (frontProb rearProb oddQ evenQ front_bound rear_bound opposite binomial)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {q : ℕ}
proof_archive 2295 "vVU7b9swEN7zK26kGsVwMgVJnKFBiwxtkHYNCoG2KImuTMqUnDhbmxSBs7UFunRJhwJtge7d81P0S3pHSvIjD6dA0MEyebznd9+RoYjA8JPXvBDAhrAF5YcvHjAjuMHNU61T3OW4fC4VbOC63+hkuDrUGa5iWhkRyTGUF5/x+KsHW50VAInOyVORCIVbAB2Gr2AITChh4lPIIeJpLjxoA4tGCkbQ2YUYyqufI2j77fLqlwd9yNBUoJr1II6Fus+FXHAirZNsBVPQRgxAKxGkIsCa76tSk1gWOQw9G5VxFLzk5i1Jbi+YJSQtJ+9A+phMefkdk5AIhCtciT2dFw6OHDRwShF1avCH9RHr6ZEqNkmFQNbZKOWF1Iq2GKED3VP02OO5yK0Jbq7/gDmBIyotMloVbxxSY94rwAqCLvoMMaaFKCCA2h7+V4hlJEgsZFkDGdMmFAaBUrGYosxaUqVgotSbj0uZ+BClMgtcY2ZzoMMqBSaohMXesYikmBLHsm1SWdPErGHC9CBZPFmWa4g0R8iS+3o+xujdht13cjoVBShKl692q+0tNTnyc+gQFSY/0PEObNo5gHZF55vTgQJlSbG+4VTLySdsTzmZgCuNqdV1z7dWh0Z3MXAbxkjOtbGHESQ8cZBJC4trAAXqYoUKXK9rWBudZrIeGp3E/QXxmvR86wQc4ZrsuM2r32S22rf0ujM33OqB5Klrdn8m3b7ttET46lHG0QnE8JHH2I3rP05lp6rdUmypBRF9XrA+O9oJPxbwjLYv5LFo7cs4ae3xXiJah1waEbaKEx30uAlzOy6FGYnaah8Luv49DQy7MB/YBYGRinQaglPcBj0QMa99HFgfNnSqebhYbHn5DVFBN0oXAf5ag8wAs+pTxcBacq+ppjx7D0zWw4XWmdEZjxHiIJIG78UNYJhXKHoyFDcAtlxQDReUu6FmnJ+Ry8iI2tsy+/aC/flD7e+ip6roidPtzd3OsLO9a8mRy0GGr0B6CkcVuXxii08vom8fNZ8I3LK3B9I6oL76MgqsgBZWUBHtwN/3naY2PqFLnzP6nLuLF8PSzbf47C27A//bu/eYA0NvUHnxsboPqH737Mw89XPhk3jlLw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. At a common owner and leaf, take both
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (RanksAt drawsAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}
proof_archive 2242 "rVQ9b9swEN39K24UC8FwPQZwi7RIphQIuhaBQFuURFgSFZLyR+ai6FgU6NIlY9tf0L0/xb+kd6Qk06mTekgABzp+PL67e+9sIZQWFdi1SjS3AiINZ7D7+I3hl+AUvFGqxMiAxeBS1jDFSNGGtAZu2QjwL+K48I7rJa1AlO8j2H36ioDfGZy5k20leA0RAfm9c6sqvJK1Naxg9sodAnBkHAMDCjhMcPNFsGqD1RyiWmzsuQXt1xiDWYdjLM/xir8UiVrofIuQFLIhtl2sEAoTmcF8i9cXql4lujBICvQaPtwJrRKHFyPxLz6TRNy2coXF4vXSXHOpe7AY71dVa8UNQmmRyVp0NxA319DnC68TOoD4lFwM/j/hV9yYhNdp7L7CN6u2TLTMC/sE9t0BtinUGh5ypDOQqnZeive4NayOX+JvCplWFeisjDt14OUYUqnFwiYV39Db822y4EYYKArseCXTtOz6E5lYMSxmFE1iBGTxisHu84/DMzY8M6UziPnnt2Mss6RRBByDqgWlfONaappSWvdFB7Oy/yQFQFFT1mLDFxYueWnEWJSyggjXi+IQvBa5A3ddPY7uIZtHIAvcYiGRVGRUqbfK2JPNc8w419TRTeAb0jK3V4JnvSO8+knr1OolJMQxh+XIBn720n9WJi7dPscDLvnguM7gPSwRLPa+BiiFReGhyWSXDnKuEUNgbaEYjnn209OMe+fnx9yXgVJOzweNzxkLXE3t7zKIfVGPuFk1or6WiyUmEHc7jVbpE3YrBrulRlYNarbsXyP0fr6eNAwKvhJwQYwpkcTypZ/LM9ez+RZSsZCpYD5BPwcDyqhNdBILXr9wz6JEQ3mgvWv7rILIyB6hIiDVfG2wE9z3x8l0wrqD+6a6OOyqX+i04K5KaHxzd/c/G5jEcnf/iz1sajedKWWXXW+B+t/aHatIN7ieryBWt4/VQ/nNfQ0oDEvg4rACyYMKTB6vQKCyi9uxxdFtUFl+FCS9sUIh8f8RQb6OxBEKRNKPx0HRNACHovXvnZIvqNGQrx2eupIrMW5U05bcSkU7ffacjf4C"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. Both ranks at a common leaf use
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live (Pop population)
open Pair54.Row.Live.High.Cache.Paired
  (frontProb rearProb oddQ evenQ front_bound rear_bound opposite binomial)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {q : ℕ}
proof_archive 2465 "zVbNTttAEL7zFHO0i4kCJwQkB1ArDi2iZ1RZm3htb+rsOmsHwq2FCoVbW6mXXuihUlup9955FD9JZ3Ztx0kIBYlDD0l2Zmfn55tvdhPwEDQ721d5DM4IdqD48MUFR3OmUdhXKkEpgxyFF0LCFkqD2irF1bFKcRXRSvNQTKC4+ozbX13Y6awBCHRPvvKYSxQBVBC8hhE4XHIdnUMGIUsy7taKvFaEYwlj6HQhguLm5xjaXru4+eXCAFL0xNHIOOSnXD7Co1jwKYzPdA0TVJoPIT9TfsJ9xOR+FBRtiDyDkWvScBgqXjH9ljR3A+LEpC2m70B40Ibi+jumIRAo4wADH6gst3BRLAWM0kSrqkGj2abTV2OZb5MRNUKl44TlQkkSMUoHeufotc8ynplDKNz+AX0GJ1RgqJXM31j4JqyPCJHC76HPAKMaoHyCqe3ib4lbSorYAJfWwDlKB1wjXDLiDehbQur5vaoL7nwmlJsHYSJS37ZrTmimSJZlhg6nCpf6HTa0ddMZQmQKSOu2pzWVZhvx4s7j6wpwlBDw2M7SfdyZYFa9eopWzk7Cc5BUE1vvleIdhdshY9AhSk1/oOM92DbzBu1yTpanEBXSUGtzy5oW00/Y4mI6BVuWI9c3Xc+cOtaqh4GXxmmCnN+YuBhQwDOLrDDo2aZR3B4WLMHSp0K/tqkn+KHJkHqwoN4QrmecgOXwqmSZSXNQJ7o+MARemSqKaihYYikyaGQ/MPwQCG51ZZTj6fPRk18Z9mp49Px3SkhqOj7gHM36vGKzeZXE7JTDcxJfilPeOhRR3Dpg/Zi3jpnQPGjRNPeZDjIzcrke8+rUIRZ2+3sWGLowH9gGgbEMVRKANdwFNeQRq3wcGR8mdKJYsFhycf0N0UE3UuU+flrDFOfUmM8MfXOSuXU1xcV7cEQ1iHg61SplEcu5HwqNd/EWOJhXwPsi4EswG2bImhnS3ogN5xfkMtS88vav8+2F85cPPb+KrLIkK94E7txrAHu7XUORTAxTUDI5h5OSZF7FGY9eas+8rh7RuWUmCUnuU289EfpGQQujKCl35B161lJpjxCmrwv6urS3OYYGHSaLDy6F/W9e3KcfH3rviquPjbuC0LAvW+Mvx0IqcbT2Fw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. Group identical unequal-leaf charges.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live (population)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {q r : ℕ} {a b : Marks q} {d : Fin 4} {rear : Bool}
    {F : Bits q → Charge q} {same : Prop}
theorem reduce8 (f : Fin 8 → ℚ) (h : ∀ i, f (center 3 8 i i) = f i) :
    ∑ i, f i = f 0 + (f 1 + 2 * f 2 + 4 * f 4) := by
  have E : ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + f 7)))))) := by
    simp only [Fin.sum_univ_succ, Fintype.sum_empty, add_zero]
    rfl
  have E₃ : f 2 = f 3 := h 3
  have E₅ : f 4 = f 5 := h 5
  have E₆ : f 4 = f 6 := h 6
  have E₇ : f 4 = f 7 := h 7
  rw [E,← E₃,← E₅,← E₆,← E₇]
  ring
def differentPay (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a b : Marks q) (g : Prefix → Prefix → ℚ) :=
  atLeaf rear s t o a b 1 g +
    2 * atLeaf rear s t o a b 2 g + 4 * atLeaf rear s t o a b 4 g
theorem leaf_parts (rear : Bool) (s t : Fin 2) (o : Bits q)
    (a b : Marks q) (f g : Prefix → Prefix → ℚ) :
    jointPay rear s t o a b (fun y => if y = 0 then f else g) =
      atLeaf rear s t o a b 0 f + differentPay rear s t o a b g := by
  let L (y : Fin 8) := atLeaf rear s t o a b y (if y = 0 then f else g)
  have E (y : Fin 8) : L (center 3 8 y y) = L y := by
    have H : center 3 8 y y = 0 ↔ y = 0 := by
      have A : centerE checks3 y 0 = 0 := (checks3 y).1
      exact ⟨fun h => (centerE checks3 y).injective (h.trans A.symm),
        fun h => by subst y; exact (checks3 0).1⟩
    simp only [L,H,leaf_center]
  exact reduce8 L E
def Shared.other (H : Shared q rear F same) (a b : Marks q) (k l : Prefix) :=
  passive H.left a k * passive H.right b l
theorem Shared.parts (H : Shared q rear F same) (hr : 2 ≤ r) (s t : Fin 2) (o : Bits q)
    (h : relation d a b) (hd : d ≤ 1) :
    coupled r rear s t o F a b same ≤
      atLeaf rear s t o a b 0 (fun k _ => passive H.both a k) +
        differentPay rear s t o a b (H.other a b) := by
  refine le_trans (H.price hr s t o h hd) (le_of_eq ?_)
  rw [← leaf_parts]
  congr 1
  funext y k l
  by_cases e : y = 0 <;> simp only [fee,other,e,if_true,if_false]
theorem Shared.diagonal (H : Shared q rear F same) (hr : 2 ≤ r) (s t : Fin 2) (o : Bits q)
    (a : Marks q) (pos : ∀ k, 0 ≤ passive H.both a k) :
    coupled r rear s t o F a a same ≤
      cashBoth rear s t (count8 o a) (population a 0) (population a 1) (passive H.both a) +
        differentPay rear s t o a a (H.other a a) := by
  have E : relation 0 a a := fun i => Or.inl ⟨rfl,Fin.zero_le _⟩
  exact le_trans (H.parts hr s t o E (by decide)) (add_le_add
    (two_le_cash rear s t o a _ pos) le_rfl)
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. Conditional on the two incoming direct
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (first_count)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
variable {q : ℕ} {a b : Marks q} {d : Fin 4} {o z : Bits q}
proof_archive 2037 "jVTLbtNAFN3nK+7SBpMmiAUKpEiUdMdDLKpWVRSN7XE84FfH4zY2ICGBUNkBGyQ2ZUf5AvbwJ/kS7sz4MU5TqQvLc+/cx5lzH8R1OT2FJyWFyRT2WQL34N/3/uHuwKcB+GhipTCBx0zkcGKDRcBF8Snhr7XMUJL2eJ7UEQcgzZjj4scCwCNMYQTr80v01WcR0gRSFGiUUxjbA1SknMbgM049sfDSIhFXMpt5VyitP/7ArJgOEyqP+xiTNBe3YAVTdQmY+yuCgR6aXwpAi2alsYwkJW6JfvwMjnVUJ2A8r0E5z4gYegTFvIgd/BZxEc2lOQ1YQkFqvDRZcuBBBEGRYI4FTHfh0QKN3HKBvjSHEFFug/LwwS7kLM7gOJx3pJRUZgNLenEaEcHSBHwM4NobJAV1Fdafvpn01O8PwJIVlSRhJeyWHqu7bwo3tm24vZ1WTGKNHN8Z2XfqkzKuY5m1cA0n5N7v2B5ptiUgZ1RHkicZySyA2Q9OT8AnflFsE99f+CwXnLlblTcuTp5Rj5GIVRTLw1BRJEEaIc0RWyYU/wJC1IbklMIBviw1Glufxxo7pDFdkl65SVdv1P/9o6OEkiA9E/6Gq+mMdzV3sj241h7AGRMhUHiLX9c2WF8nJE7oOvj35z0QXTYTxKyFdhWDRqnzrz//bKbDsLgBGgllVoPZANnv8ZgIL7ymyxWDRjdOG6ECYusVoN5n9J5h4naD8AEyNJudFOx0+IJynCq9vrB3zt/LIZATUqkJsTI1JGDMTNucERVwKKX2slYeNcqqVioOI5oskR+r0PPZwAG5O0WZUVwp3Ic3DHZ2MKwsRvEOpttuj5rbBokeFNMSl4UrBQe2a5UUsEhQ3hPmKhrJsqiEds2x5BUOHcM3WC8nUznNykoVMk3Q8ri3ETs/QTuhojztpDShOpXkCwe/akmR20I+DJdFJV+pl8W4Xs3KxwtJsqTXbrSNi6q+aHlqdmnodKe6FVs8XZG6ClDZMM+DPWRrdgJWXc/Crr0yaWvprsrZMib7zKVcyXBoD/MyjoeCkyTXrWpa7smF9JItQ8xta6PrIh3ZMh9dEU/A+uIyc/QKwwUmd/KhJADVzMHttr74bQ8znmaUixKFwX8="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. Average the retained visitor bits over
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ} {a b : Marks q} {d : Fin 4} {o z : Bits q}
proof_archive 2091 "pVW9btswEN7zFLdVAgghzRQYcAMHcJECBeo9MATKokzWkqiQtCJ76lAUmTt2ydj0tfwkPVKiJDtB2qLWYP7cfXf33Q8NZ1KxAqjexKlQbGUg4DCBw8MXEAQoCJjCORy+fQfp1nsQ4RngL9Ao9l6UcBFC0HTrS1zXuF7Q1QbuQpg4UQQHo7YMNIJQaKBGoNHhvjucTCHZoYZimSgZFFTreCXLtYJsW4KB6Tu4ivFei6ICWeY7uJWJJiKLLRApRJrmjCwoxpFGbTREc3lfzsxygKVl2qF+yLJIZTkEmVQ0z9vTN87YZzTmfH9+FVs/pOowrmIPEw4mWCO0GfsurE5vOFZizY274KKPSt3DLUdJLpZnpkuLkYbmccVUAUGFvM7vtqKOFm5v+b4LkfBFR/6dS9NCycoT79QxPO/BwqII1Jl2V4ue8xGn7orAiqo0zkRumLLssYZicaAds6tYpLdFzKwzUCEh8RAkEjF4TzfsT84fFZvzztZGX2SvF5Y1MDNtGdFRnLWPs7GRHgnVeOZj5rRmMLfbEc/VCAcjFjVzXXB4+An3nCkLVbtOaMJj2lphwpdADcxPKHU+EOdLSaCr2IFWVxYztW5tly5XtpaaqNjg9jxEQDNq1f8jddy5EtfXwmhL6t+38UCR9FTbFn4hA9OXuv95AhQ1zPN/JBwUVG1YCvUJ2wPNLYMDPzmjWSxVypRumVAsp0bIElJETCw9FE9XcluaS2dl6jc4iDqKeDIWScYiFkHjNBo43I1oW1vaXOq6buyXh68/eibNR3TSB2qcEwnsYG3pOrnb93eeNZkYitYOj08V4dXh8Ze9SXcsLqhZccCPAk88vTMIMP2T40KwGn3N4cRIo0zbyV+1NeIUrzvFpFdMThRduhub7ia6iN6GJwBzBxDgiJsMD8nDk4OZ2pqe9G9Ka8EH2OnfvGLswhuL9K4onI4tDtpVB7JBZuSacOFfhyVstSjXcNNN2pZm0v7ZRkRDdZxz7YYYChSMlrHmIjNQjV6PrTsfJnt9NL+HiVfBjIx310tvePTSUhshxVD2dtE3z943T9dP7SMxx1XwSUWizPEkDIlvymO45J/h1Alc7/9og+7/Bg=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. Both rounds now have the same outer
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ} {a b : Marks q} {d : Fin 4}
proof_archive 1888 "vVXNbhMxEL7nKebGurKq0FNVmlYFiROI3qvI8ma9idVdO/V6QzdnhDgijlx6hD4Bdx4lT8L4J7tOKBWVEJEi2fM/33zjLUQJpbwVxTtTCAOZEdzACbzUuiKQNWDx8loqOMLb2imkbeCGjAB/GYccRW+5uXYyyLpofIznOZ4vjcDYsPn4JT1uPnwlcDLBEG0tuILMudx41YXVNYGyVbCCyZlPYrgV4KtqYA0cxqg6SKQWpTl0TurtAeaQWX4tLmww4JDppVCXcnaNWbI1XRECY7JrlD9k1JGRXQhtRO2NmMdpHxQ9gLIPSADpKaB4D27fCF6CNa0Al0sD9x3OYZKO6gH9yQTyDmOY93AVolAM/jngzMRNK1dpn4RGzdLoYop+4pbPbJTNtGosZH1rj2YegCqNVvY/I1XyqvkdqkiubUZHqjWSKoVwcFz/MwxNWY0KXCrtMryqeNPsL9X+1mhIFisshneYBKBdzzPdKnvs25tsL67kzadvgy5PdXk/EV8IW+q/qCOpwuM7hlOofQdJN3GpctBkByxnSD0WHgaclxJQyFVI3bS1OzxDIuEgJDA3inNG/D/LO0CltHIlbefY8PMHNMtKWjh9cQaNrJdBFgi6ufuuaS1q1iocBqPo7Uzgaqhyurm730UAa1hgg0ZU3EqtoHA9kMcfPL3/4D2ZoY+id7AlcHzedvgbH7M/sDhqAeQO04boaIXtq5TtfZaB7MLxf9yPccYbEYLEEThUtaq6ON0hE3V4Hfr9wZ1gjqg03NClkqKhsgzS5DWhWglWt9XUVx9mmb4XOwikrBr2D72ZkfOFTTjWZ5ibYcvPGRrkHQstCZxVApPfqwhT6NSlwoodVQXtD7FeChVOiUUaLSATbsvJ4fP+dESTL4QrLfBRTEe/AA=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. Only unresolved levels require digit
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable
variable {q L : ℕ} {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
proof_archive 3031 "zVZNjxtFEL3vr6hbZmBksYjTCrPKIkVCWuDIIVpGbU9Puifjbm9P+2NIIkUiipYrgnM4IBGk3LnvT/Evoaq6PZmxvUawAiGNvOv66lfvVfW4kCWIWi8lJALO4EvhnjZwnUKyxm8XTpipkg1comGFhkfawDVsXv84cJ2NTwCSzc33oDMQoGEMH6WwuXkLPdvmh1/hFA2/USWdjpaixrg1/T0pEISTja2XsrgHjqRC1+bVz4cR8dniiYNLqMK5PSTku30XvEn14Wm6G8H9YNHNzUto4VP4GL6Fy2ynXsuQDtVhD6bDX1PSMh2FnAlT3FsUNDyR+HVU6tpLB+XCINrxZwiyI1zAGlZQ8bEr4bnAPUTQW1fE0Kefmq/w82bbH5+d3SULQ6rF9Ok9ADHpSYHub6wrHhmMXQ5iO/Nwekjo/vBg5J3Dg74lxlU4FwUS6ZW0Ts7ASFn8F8jPOLK2U1E/9IhQbBGS2prU7o1xgVA3r3/iFIirHyYgCPTyoEC374IMIZJqIFtjmLRYx8lSGyxiinxqDXL0RVmOXIm8vHl7nmfn+ebN7xh2+wdo450FhbmqAmMZg514gR1hrKoy5TCWCs/kLA8jO5rNMZpD3VQ0yAzlJxTAwx38Kay0V1RFZwofmSn/XHms9lxxLp4u12LqQTlIvnYjbephNIamw8jEWGRP4SPTkbE+x01S/o5qDlS63yQHT9o8Anco397axXqui9nvhNtwUbLu7P0uooUTDkYjylCmlqXvwFlELECZQHJQsyO5U8HRSX3asVhULIXznJND75E0toTDa5/bMo8c0lQqT2OpzB56F9Fvd2gu2nxBxCQeyXs43NjhOlwMnf21C6v0d25PzggHb+9EFgyzEBIumccdiJbtIoTuF/BdaD4yORNNExeDOp9T40yXW8FjviKycFNcHdulpLRO1HWwPujucYa571J8xxPfocp5ThQsTGnrIlyo78/az+Yr40BRfeRAed31VTQad9Kauo1NKkkvO1xwneHA4COvUeKrTuPKInN5oRv+Bx5/ZY2czX0LF1cHZac1+rxvCvIukfqj8zDZuYjb4TyEKkfebIpeEOG1MJgJ6o7f+1vrBEvTjRvHKLS1PzfR4hA3Z6Qwjlu7mElhIOnhODR3HxyL61Xl95k2hZxL/EAoioPCXu3gCcb3yTsiNXIunPDyXxLp2UCkF/9ApGdFdH3yIgjmZC28tgboxp2QihRR4I+vX+hX6v9IoZ018BhAbBElax6osJt0t+oHtG2dGAqwKTKPTsk3Oj35Ew=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. Exact joint digit law by inclusion and
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
attribute [local instance 10] Classical.propDecidable
variable {q L : ℕ} {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
proof_archive 3858 "vVdLa+NWFN77V5ylLhUmnmU6mSGdZlYpJMTQhGCEYl1FcvSKHo7jtjCLIcyupbQUupllW5h99+k/8S/peUjXkhyn005oIHqcl875zuu6DHSa6xhitygcN4pgF1bv3sA3CT28/fk7sDJ8eh0mkMDq7kfY5+tRnmbKHgD+kSJYfpXAsie494JNhTZkEIK1hFAp2EPa90QTPeQoNPMt7JAUalzcQhHGGZwT34Yq1m7iTNOkKCcsl3w2MpL8/fwGzld3P0gA+roK52ChF0PSOZBXcs6pnbPQgCL1faVsogyzPPWcKgnnTlFNpxIUgDFJmLCF0ISH2uj3kMTVRJzQfphoOLgelrmbFPDSAUu0E4+C3FEfAREbrHFSbbNsCeO5zEGMoNpLhyUYqzSJbuGcYvHTHP11UEuCgQ4SNvANCdrxEye+WvOdpc7TJnZDJBuTgad9qBJP52C56P9Xbn5VwDVGtMC3LzDeaaALOETCTR3eNYfXYrFhy0P212nuvU5QdiyyhS6pzpDQ4EuW/ZbkLlcb7O6hEQJrhtd3MLbBxZTswQ5/y0VsDpG1GM7diBwJFT8Rz0f6c/BgNijrYi/Cy0R7zkVaBmCdwIYrGeRS/utih12O4TCc66Gon1QxnEhaTykjPdaYc3WGnBrV0AeLk83+n3LKFT7/JmQJ68zGT88UoKcJjEBHhabi2RtsWjix4f7DQzbGxNi0gghKzwTuHEsVrCM4rsFVcP6lnoaeexFpOJq03447b6hDHztWkxoPzCp6VVPle9Zod/X2V7X2nfxueCzcC67nHuDNmboFFk6A/h3D889f1DMhoG6jR4e6/sBuY86NOoacRDoGNoFBifs/260T+k6WorQ0s16403LD9Anma9TSPA/sbsYn/fKSCbe1vGSSPlRk7ZGKhbWZ8+X2rC8x7029fFK5PuYGF+9yW/myC8rks0r8NPLY2qAzsGjEtlGmUU8ZqKeeGf0bY++haWu1e5owR5SXiDW6o9SwuI1jI6zqLGZRWDqhX3CB5X4k5No4f3c/vwSrj6GMcr0owWApNuEfdcdd3bO27qY7NHfR5asjN+TRe9Ebvrf/evzq9gCeQ9WV56uZulRCPfctT8e00FxYwI2CbaXUiF2gh7WYqav28jdJleXCVnFMn9JhYY6XpZSXcNkYBnBG3Iq5pt9YQhb1Ey6oeUfWkE973Swt2+oBbI7InaIHTUBzGsWru5+aVf9wuDXkq/e/Ey4BUmcQzAieQJ5QUzjyJhyRWr3/w4DhhZdYR9K7/3fNbDkQNrJmtkTp1I32ccYSCrKx5YRFY6bZ3QrBWZPn6yMkFsWGHSyP7XZ0i1wZO+spiUvJjbCG65xQ0cm7FB2vK9OIhOmC6YQNAdLbX53l84jdetzc9NdPa0ImWnuFHQxH+P/MLvNK04FyYs69rUWzods4bK/bAwtIzodoxO6ccHnsiieJvhRPmmNCL4vKbP77D2A9VSY/PZnr4wMFIsgB39pbnTsokN7BVgsQW0IX4R2OqIs6EMpPkBoT6wAcVf8gaY4hpulmaZiUDrfek7Rdac4HpvXoyPCqS/qYbmTPcBm6twhsieDXw7um5GiintNNN3CEYO3DX7/AKxnfWftY8B+7BWPKhiMOJBs+Uw91Tgt6dttGH+11mUrld48TlOtpGsdVqYkpSe6fHPjnYmsuPurU4G8="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. First fix the active visitors' leaves.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (first_count)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ} {a b : Marks q} {d : Fin 4}
proof_archive 3103 "rVbNjtRIDL73U/iYoDq0kEAI6EGAxGlXjMQRjaJKp5KumSTVXan+PSPEESFx4cKR3SfY+z5KPwm2K//TAzOze+mucrlsf/bncmQcW7WBd0vjKghW8BSOH76G8HQGb3QJKzh+/MKrJ5NEpbDQDgKJSn9Ke1XBKoRgizt/m3Y73LE6rnW9XrE5OXd6o0CChuOnH7DF/xns2GqBxiCwSlq88cqYPLynkwmAToENuYUq2dkMpqDySnHsEv3uQLPXg7LmlSbU540NRntuzRINHygW7T1i+M44mUO6LsnkGZzXMA7eAxt0Mnvp7otj4A5jUKneeUTH739550GLIBRDnDXCDhFnlM+9PhyO3/+eoK6xquB8R3OzLt0948OoANjAE8yAxAyMXDu7Vq1rSl+8xzt2C+/9LZFqWzkfgzh+/AxzaZMo1blTlveMuBZc4FW1Q/7U0rkpM9uVIt5DpYslvCfPFy1IrEbk5JW6X0EY4QB0sBmwhFYPHz1ukkGesPh1ygOzVOW5nl+hcnAQtHvpTEG7rdiEYYgknNV86arUy9RcVqryR8+fnYFNc2aYsYmyb9Q1TDvYQwFl07xB1lHIM7pdHj9846a57Bp93DS4oeg8v/e4uvTyjJhYiCkyiValXzHxplQhWtQ6utW5JN41Pa6SE7FLiAcVMV3OfRGGJdr3OPkbmAytTRl7DWrSGpBhbxPjZtRj03Aoi1G2R1k26CKVRGr1e0QDHvXxeIR3weRv6JoLr3NZVQ2FYiBPda2CEbumcAgHQgZEQl/BEGZsGnqV6tkl3axWoMa44aVBM+Tm1LFPIB1fJzlu/v2n18XsXjSlEx1UwQDoQWBlU+b7W90QOo3oTRL0E+HVXKuKH5ruLbxgnq7Wxl3jaAWuLtHDUwwdF/wO9Ryxezh00Pql0fRKFzrxWaz4vZ3CNuwJHQpjLBAKH0xuVcL/VMC2AzhXJxpgnK7D/5iwWzYA3lHJW9Jo8uY4c5Sm7Brl14WSJQRdHWi4bGm4eDq0JkxrYttnco+MfKFlFr8PRNd4H3m6LxDeDZH7LqAhiWxdGtQVPRwCyChHijbXeuOnjJ8r+EHgT5bWJBeMivJWqlrcjUxG9SLyKgNXTLW+l2KdR1ZnC/dLg5uRwWbuinZRLcwWxjMQ50o7wbEJtNiADiG1qIHTTljJzGr+Rx2PQZcqw6ApROKqaKOqXPcJkCuZRr4M+Ihj4q3KpdOmhIRyHt6xze/M0oIqHJysNnYqSPcHBniKXDfxsi1gfdDOlJtpGg6+vjgWrHaTz4iETRt331lzUxRrNBhNfgI="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. Simultaneously integrate each visitor's
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}
proof_archive 2417 "nVXNjts2EL7vU8xR6hKOd48GXCApdk9FYZ8XC0ErUhLXlmiT0jK7SYA2KILtKUWBXnpJb21fS0/SGZKSrNjJITBgcYbD+fnmGzK9u9PiAV6pujWwWEL365/Qffjj4PvXmWl0mzWtFvCDkjXYUmhxBrAVeQMLskRBy6IcJSuCeI32l4MjLnLnYpZmDUQZ7pMUQ1Tg0qWAawn33k+M+aCvKJsFd3P4Dgo0OM9mFBtt73HpIsdwDoPdhbNDPzG8gEsXlevUUiyD7rBO+FGa5kRwBCAzs1xtuR4TLc6aUigtKq/KVFW1jaD8+ckKFpg0YDauSO5dxLAEHsruNRjs7hFt87YWrxvKFwUjqx2oevsIN2jGIOU8cRUmFBeNfO3ojD5H+/cQAEED9711vanHGjJCIdkJXcEbhIJP0HgHUYkyYrAiA25OVTZiiecLKmxQcFL0dcmaI22kqqEEK5sSVW+hlltYfg863zoxU+QGEpAlqcVrwgaVhX6pi4Ch9CeNTXdAmGPUwZQP7UAnzqzRKbpM8Fd273+hv/ejOalm3oI2HDUIkJfYlxWsA2H3jrArrXZYvp0oJ3x2ZA27caCC52z36V+ZwwrbhbDXSEixNQLmDFC7PtJakN2n/1wyZqdFyr8xma9NUVuJtIbolWwMJYucgyfExTU06p4/woaBhQ1ET7CJ4zBoOFRPQit3aAVPNHCHqjWqBl712qQMBfhMo/35RXxYguzTitr+fogpKqYecvMs+yx4dO1GDxvXUiJLZwM+Rwf1HLrnf3BziasJvPGho4gK3xAhVrCZmTbLYsShZ6y2cNObskY16dZVczudyz6ThEwZDCJ5Y/1xOqMqUaQDQL61zuqwv0cA2aONaZ99y46mMjCHHFs3lVEgttfMY3/7eLMePUJDejRkQGPUrU/o7KD70gVWpg8CrsYyDgi66FkYum4pS0zt3MJF/OJy8Ocb4WwZoWvaKmlr+ZA0VpGiedyJWZZqnuSyZj+lDQqmSVSOy9vQRl8n6z787oMmYt/Kh5FGV16kwpIJ4FikTy9mLhV/eqcVZ3DFhlfhC5xwbtGQPqgQSV4nFY7WZDo8Z8ilL8sRxwX7KrUgrXmCT7HwqzxFetON0q8ICHoO/Fnffe+2ardJaozKmK+GZP98mFJZiC4WoSPdb3/j+Nw9AheZ5MKBiTf1ZxQW+8C57vlneLP3A/3umy6tnogjndkxkw8eb3qpZiq/rqf0xhurcLf/nK3YmllWUB8DmSb0DF27GXyywJTp3AegCHzX6reA5Djhe6Sa79GAEBsydRu33hqx/B8="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. The two unresolved rank masks give a
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (digitAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}
proof_archive 2929 "tVbNbtNAEL7nKeZoV1ZVfoUqBUSRcgqoooe2qiJrE6+dpfZu6l0ncSpuCHFESAiJF+ARuMOb9EmY/bFjO6E/graNau/Mzs73zTezUVMqcpqBZAmnUZizZKrAO4J9GDAuqYKrD1998OLWAlx9/IL/v6NhggbztN8D/BmyOd21sY6KDI4ghh2YQH/T4MUFhyX0n6PLUjthiD6MSwwjWTYDwdMSztrbAllkYVakAX5CIqWYjHoRjSGlStH8mNrkc0pyzOpAiBQTJDDGl9ckP5dwge8LfDuaCWXfSosLnvkmfa+AOa4cizwacDSfwGmXCeZ26N0r9/xQ544BMswJNK68Mjx5ighN6IJHNAdvqFE+8oHAHiyggBNg4EUsYeolpk45zZMSVqAx+IB/V59+bNs+hhK3zzG9a7c32HklEMU9k2NIGDKpdkU84CgOPFPnleEBJieEvYA9v7kyxpXSHdCqo/M3dtBH43m+RaR30+gt4ed3AWTPWIPaAJSYOLyQNZKWZr2IZoRHnRr6puAnWsg3+ZuiWf/TShZRThauNM06bQUPCR6411OuZS0LYY40hPTi3phwtc8owYoeMKsNjWFVYQDQORwS1tL3GJMtjcbnzgts0zPNVVez2EvMt7r1b+u2U8cFpMZb0VyY/Db1tvK3m6340OxD3wVraGujCMm2EVVhD1ozNGiqIdTkBY3QQbMpAxynn0HO8LgICzlqh7frwRuidjWCkERR0OwTOwG1T3n7frb6Jimm2B1JOHC6BqNbc8yMsK1tJ0GtR+EdpdftOlahqZhHvXNw+quG6u9v1Xz13cB1Wvxb+TaGpKyG5O4Df9OqaisCSjAyTSVt9N5FIRQ1rXc9FUIbWAN5l5suE4c5jdnSXLCNR3vXtqpp+7LTlp7JyyLXiQiDv0ThLtYKr4tYu9UkWfYGlK7JE8aSrG/ngscijSwD+DouwwmRVMIUs2sVDo2/fkK+gLPqxIDF4Uyg68jdaSaS26RgalYb2s9YFLzDFlGhqY+s9we6Ywx2/XXAdpyNqY+biCwrFHULSCKnznkieJLXgoEXoXGhSzJR3XH639RzHak92OCH08Tys42dG7gxe4MaqlSBGRlI0ahWbkpJbIV72dLie7iMnBYfvwfPVjMligkOkU7aCfiWar+Tsvdd6+K3Jw+vIJyLqX5e04WzHikYYurbtF0J2zVD3SK6zgtd539UvC6Roc062/JY0XRlZY5rDIew+9v7Aw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. Delete inactive visitors and keep the
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ} {A : Type}
proof_archive 2015 "rVXNbtNAEL7nKeZoqysrvRpSqVTpCVByrqLV1l7HK5zdxHawgzgggVDOCJ4BDty591HyJMzO+i9RCxXllPXM7Mw33zc7iWUCS1GmMgdvBiFcKw0bOHz+ArPcrH3wkiPjpQ/hZATgvVRFGZjkWkOy1aBgcgEqgRmeMJeGwqykvat8kFkhQRst/SBRWSnzV2INKh5hnMnlqqnOUyniHoK3OTv374PROywURAIt/BkkMCEDQCZLKIXKEGzXncPZNoN4EWxQbKPIb31oS1pbk4h6GrueEjyEoctLTbUVbncYfbvjkShkASnWsHeeP7uAQq3WYHS2gxsHg3W8cVvGfXa08MjogqVs5ErzMt9Khr+JwHJMxVxuFqe8yRpTFI8Vz5uj5XIQ4ij0DvuPUMNhvx+wyWAOteX6K1i3YiTvYf8d7U7atnel421UKmMLVapM0fQe3sncWEqJg6b9BXls5xipUnRT+VS8lTAFr7bgECSyCpYZ0tiB2xG42gqQWWA7B2xOqH8MY1o3gaPqVCOvWhA0aszyEjjyeKKcHAuK/JuSKeu0gU4cmLJmZKyDC40VyDM8mhxvpItRjI+uFBkmI9mO9GgaJ9Ph0zci7GZhiRzTuQ7DurCfLsEM8OvMzWnt5vTcTef4dFIGFf95UFwO1L8fEx8mUBp09JvgyXPCqA6jtA/MzKmeFEvHp6jo6v5JydeiDEQccwvbqXlCc2SUfvx7jDqar/CeWztedRRGDmQcjS+M3hZNUCFwxYbI84fuaWJwZRWAyBHfRr5R6z7y7mcXbC0ls/WUH4gId6bVstU6zkV15Zrpt33lwxKDBr7hKAQr3O2RDfnPqwHToc0bTtjDu3tgq072ee8h+vgwlmjifjddJ6t6MGxuwqJU6KW07I0de17PCoelfRe8Sza9fyrJePdrOJg4jGuDAe6/YdX+KxDeMaSLppM8yeh0fFPLJd6kTij2Nw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. The exposed sibling tests and the rank
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ}
proof_archive 794 "lZI9TsMwFMf3nuI/JqKqaMtQVYSBARaYOIHTuKmDmxTbTZMNCYQyIyGOAENPUW6Sk/DsqJFaRYIOkd7H//3eR8zCUPEct2uuDaYBbkSKC/x8HhqTXsTnyIUWJlMaHkOIKe6ZetR48uFtyHtYZcZ5RJmvUwgEV1Yp+iF9GwjfQcKMqehvQszMgivSzYzIORhJ2va2dtPQNGcGnhYRp/rrLJOkK8h0+ziQIJFNEy5FMRgNhuBSczKHjsCiSHGtj8usctRuHUre1cWdhmxJ9p2gA7b1PcCrqxcsUFcVZL8Z1BEWCHDuU/wbB4r9IDZfuM6zbLmS3JzU2ksoUL9+/GcICn+BxQpjJLRwziTdez+F73xSEAXYbRudl5wN/W6tW8mJ6+oZJS4x6R/RS9Rv752sJnMw7PEoAUp3laXQWqTx6f9DsTTmGPuDuZCG3pZ9pIl9pLtte2nHLCCR9H4B"
variable {a b k : Marks q} {w : Spots q} {side : Bool}
proof_archive 1008 "vZPNbtQwFIX38xRnmUjWiAoWaNDArhISb4Aqy5lcJzf1T7HdIdl1USHYA0/AQ/A88yQ4f4hW02XJJlZuzjm+37VTSz6QxZEjV4YkfULRYgd1SHwkKOzX5XW5QX4KytXT1zuwQCSVELkmFKM++RCzosJncJmF1+Or6PP/l+zwusRucliiZmGPovIq1LOuxOnLdygz5hUfsNvjZZlt+uyY19WQ9ZHtDbwzAz4uRmIyEI1KLQVJPccURStITD4iZ2+Pykh23VXWB9LsCD7Ig3dNwDuJ91pvgza5SH1uFrPFUte3Doz9WyhXS9ZaBm7aJL2W40bGajuVqwG3TntTL7zewFtq1CYtgA/e3hhKz0y46Ebt/Y+V9Zp6HnY34Q4UvTlS/Zh4d475avgk9NXteVlPzT3gPX2ZPVveXmzjYC1OP3/nlgfUdBj736F4sbB6lY/at1+4KP8OyHKM7Jr/cQOWqPND2efd2gzgqQtAfUL3cCiLn5iFwpKVmk2iIP49dS3oavMH"
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. Inactive visitors contribute unit weight
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (digitAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ} {a b : Marks q}
proof_archive 2238 "xVTNjtMwEL73KeaYSFZVQCC0UCRAWk5wQWgXIRQ5zSTxbhJ3bafbcuKA0HJFgutyAyQegDOP0idh/NM0pd0uJ1CqamzPz+dvPk+GORQtavOUq1OIFHIFWmQIB/BIyiqGaE7moWjgLtkl2U+sdwwH4wGAyMFFmBIb0MiNjy1hDCPASiPwLFOotduaD7JVtRdNhgqiqyu1ZB9JlR02tDj2BxoNLN99iqkwbGCJZj1vB2x58RZO6P8CjtkWsOX7j8ALBbfIZT6c8QqiDmbs1tZjRqf3oYWTNerHktB5jjrQiw3Qs03YL68BfgAupYd8+U30e+HK5NySOCLgjuIbntQRc5m23Y1qERa7vfO2gTcwfgA1p4valQrQb96+Q/vOCfrtWRVv4ZhSRpkohHloIMIGVbGgZLZmDPRbXnzdDg9gZsTC3ujl5XdHsZLnuwjmkNLC3lHDGa3PafV8Ko1fren35F7XAs/1hOpYLHXHHIdzGMX9nZR2FrRToTGojlAUpVn5ujOwtahAPCC2pcLa3iBxBPgm84kRM3oCJLpgpvHm7Tzmq270t4ISIcJGl6JfWNB9nc+K2134QcC4372149olmgktjFQ6BNvEY0gXFFdyKlWm67IpJaTDEpaff0IpyEWLegqyqRbwKgBhvgOsK8gs8awUYcu2m9l3y1aFWXiiXsyWvaHTZ4JniVUaE3niNqzhNkrBypRZM+FN9priVF5t9Eqfiul/btWvH/1mRYUr17R61bhof+fiIYVDQbCLHQ3pkm+3xDkht1ens+WHL/TOycOOBbRDgsBFKRVqclllgZN7IGsseNyF2xrp7vB0bzj54dzAKVR71WFte0HWf4OstdOFIWeYMi8BSlAJDNIIC68Barw37NDrlNHWyJtkIhtt1rrzcvEJKYwJg4nGKl/N2qCuZ9wMSYrJG1SSyQaTuq2ctkRTdOKayHpqG/OPtLVDN5nijkq9GmB+sXN+Wf2EAdALi1LJVead42HN6aVcNR7i2MmPchScKFDJxKVI3LdXwRTYyTyMzjLEhS/2Z+6p/nk0+A0="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. Exact price for any one placement of
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
open Pair54.Row.Live.High.Cache.Paired (digitAt)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable
variable {q : ℕ} {a b : Marks q} {d : Fin 4}
proof_archive 2498 "rVbdihMxFL7fpziXEyllXVBkoYLKrgoriF6oyDKkncxM3JmkJum2cy+it6IIXgs+iG/SJ/GcJDPNtl1hxd2b/M055/s5SQtRwlxL5SxkDRzDmbQOHi+EdQyyFS6cSgX3GBxPwPGm6SArFwpqmNwHXhRGWEsTWDFoDlwttBFtjJeL95BxmGKMZ9xcWHiPEZc4eznXLszS+AeAf30lU81NAfTxksEK4zuN2SGrpcPVJaU7nuAXFcecJg+V5fR/UCAgK5xrRAFZt0mwgw4RXUorp42AkjdWwCE0sP70a1h1ZiGgS3DFsB5YjdH4zMlLgQVN+uF0B2K3DbGvrdtCuf74FYzgRRcWcN8j5KrIZ1pVBrJYV+QVy+cYf0qDmHZCcTIrC0FjD4qBKZugWU6a4YxBznwlNw1IfDBUezcace7BvODqAjKEYRD2Q62bPbwnlIQyFnCJK6+0KU4Vblf+U7WwUeMzJHZsZaVE8XLRQtZKa6WqNqIxoIJeU0HXne2lDEff4FGfujB8+QgtR94ft3yOyalGWgIPogMq7jW8YQwqzHU4eMHDzY3He70XUiYC2Gvd8Tca/Kcbgn3Uq+4JhVYw8UcBWuw4kZzuPRVOkcIdnqw51nlC00jUzbwVEF3E43uMdtjnePIPObzdkhTTPd4jEFa2c9AKL4C3A0WjDf7RyejJaKbbOcoC9fnGq8+NnIlts1pwUZIjnEl4h7P1h2+xjlQu0ue5EaVcYet+SYfrDz/2XjcYQ5ZJ/zeAZlKwaAVXkPmcd+7C7+8Qh8Gspjfrlv4N3SCFrKR74CATSpiqA+v3UIvxbba764bdIxZ9kqHdhDkVIgQlwFm8hBs4ZMmkww6gr4Tvuq0++PuNeD3FgVZNm9LteyFuwHjSJUFan5ayZTO9UO4eaO+4YTKltqm2GqlvoDmXCdkUpW+hLHhr4IzWtd+p2E5nbT9cyOKVx2wa1o5DWr8Rr3vSXvpndvMCyLLMdenZ9iun/imWeDk9LcsxdsSedvBcjHo4o+QNq0fDQ41Nklxo9WiAeD4I3Qhe5oEqL7URDXdSK/DUIa91gasFrD//hNt7r76rvXVF9BvL3HL84RHM+6ih8UYKBreAuzMsd6Od9ltdckHGrhucRnQv+1b7H0bqnWCW8NZzF6g9pxZa0V3kK0jEpuwxRlS4bbXKUTDUuC5Yiia4bWy7tj34Aw=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-18, Kasimir. Any permutation of the active visitor
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1300000
attribute [local instance 10] Classical.propDecidable
variable {l m : List Guest} {A : Type}
proof_archive 1407 "lVTNjtMwEL7vU8wxkaIIcUKLCirS9rSHCA6AUBWliRN78U9kO20j4MBqxQMguPAi3HmUPglj578qCJoqnv+Zb2YcS4nSRIDNOG/TmmgBHxrYwzXcMmNh/QkCikwTJ061DyFIkF3D6ctXSLSqQ7i+Avx5f0iggdVIY5QV7FrUM1k0uWVKAoUDsxRFH0EyDqtnoEvu2VxJAyk+jHrxAd75QFH3ZnTrzcwhq53eMFGDkpioM9s+BSVIlXkjq7M+GD3df3ave+dDjlluvSjuLJziyvYtMMRaToquCR4171ALRN0iu2ESngyAe2togWMzvs14McKe1dirI9gzw3acREBjQUTKynI7ViCYMUxWlyswrCAoeaEUR+54Xk/vC97siEWtzkVTXeRo4Q5P1+PeKBpPLKpk3BI9I7dLMLkSNSeWRBcw7FSmi5eZfH8ZhSaZnlBMXfUYgm7zXitdbCSqK28pGzOAHIODj8Ox286lQrBnKjGqBtAO7GgUwYxctJ2e8w67JiWTxK1opde6guCW7UlsWCVJ8aoRkGKxZSNdX/GAN27Znqfh/3u+nTy7ZfWOG9QEc4pJM7Q3FngfMEoVwiP8L+eQaJaTfxmEAduP4nE/CgZ3KDk9fF8uv59J4lAd+2/ASJ4efizm5JN303DhXcAW58GHYf1BP63prk3zzBADN5hzdt9Q9evnNE8fJ5qRrExrhV4DEQSLq02hDWPc5Ztw293kabFr7Kw10exjSKOzhe724W+5Jam63I4IhIWL6bXP/xs="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
