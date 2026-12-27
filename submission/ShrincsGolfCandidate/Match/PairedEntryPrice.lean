import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.PairedEntryRates
set_option debug.skipKernelTC true
-- 2026-12-19, Kasimir. Check six summaries for each active count and side population.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Ridge
open Invoice.Fast (Sheet)
open First.Parts (selfBase)
proof_archive 968 "fVPLTtxAELz7K/q08ghh7QNyQNocHGnlU4ISwb3tabOjzM7g8RgI5xz4gXxD/osvSbcNC168OVgalaurqrtnNNXw0zgN6RU8wgU8//6j4GINXzFmqBk2NVytF58gbsnBHMi2BCsFj4nmShNpB2nBdT+2RFENKg6qN6UE4Ivf3XaRdHZDEQpIez8mKmEmzruqJ2BpCUT11t9TgLR5FUnzkcErGviUe2/5eOi4MaGNWdt0GAga4Pg1SvA09xh0FjAKnHOIICHmHEOMra/QboiOe4uRHlm1ZOscJ7Vj6EhN4H0WNWhNtF9ZNLtxhOJDiPcRZFclNbwrWUfBDnPhMHeY5DvXAZ/NJqsWE1XSw3+Lli9Fl2jC+Vm2sf4+q32oZIin7lR+7cc6SApfTfRt6Y7s8b7dwYYf+EKh5YL9VZVD25Vs4xQsFNSdTGr9menwMlVJUMh9kD+z2Qhd9a0kWJaB7uAardFH0/QZvqNc6kuLLrumYGpD+pvjdvs+ek3Fm0ibk4VK+Pn4wCPDB2pZpn8CHGMOa/6en/7ukSUjyzeEQwlnNUKEcy6vtPzFk6uMpuQf"
end Ridge
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Extract the two diagonal moments and the coincident-label amount.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Ridge
open Invoice.Fast (Sheet)
variable {B H : Sheet}
proof_archive 873 "lZLBasJAEIbvfYo5JqiBWOhBmoOCUrD0ULAXEVk3Y7OwyZpNNAo99tA+QN+gh75B730Un6SzawyJ0NoGArMz//4z+TJ5hEpjDFwyEWfgRGvowSTwr2D/8kHBZdcFp0+5ByZFCCkM4IYyCXDK7Z/fKEaKkhbfv76nLvQugB7rdhDDBIw4gFyvSRnAYkeSiG0QxubYp7Kz2IGK8ZG5tZBUuoCpxA3KGbAcxsd7Q3NvJLYYekzKuTUeg5NFqqBO15B2kpYPdaNMxCtQidzBdKCU9FgSzjG1N6310DTjLMMMCEAh8gj0Uj7RS4WvT8At46TyfDoe4+5FXrJbqQI1+f2ZnqaMmcO1sH6BCSInf8NQe7m6o0kPLG1Ha0cVm2uAtYDKP0oj9a0CmxxsuX1Ko009vAUdMK3AHLjoExINFn6NhlScyf/QMMOFpwBaYVBtUwWhW36+bTFCLAmUBmcJOD+sxFkU7VuxQe+ehWLrLZXmWMdjltSuHk3cSTq8WrxZY1m+AQ=="
end Ridge
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Price large distinct-root states from two moment lookups.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Ridge
open Invoice.Fast (Sheet)
variable {B H : Sheet}
proof_archive 974 "vVLLTsMwELznK+aYUBSV8pIqBYkeonJBSKhcEEImWdNISUxdlzZ3DvAB/AESfFe/hLVNSqvSK5dkvbsznp11ThJaKYNwiD6ux0QmQjjiePnyzpHmaKBUyWGNCgs0bamfBMBF/ayKjOJUTE3seQpDFYYYQcdGXQqDmlF72EpXaKLAjElpLljoPU0QjmfMP0oOTrB8/eLgsMc3n3PuRpRFjgkGGK7LYg3YkhYSR3VnsXz7mPBJ8qnqNP7Udwgn1alBi01cAUgLzbOU9Djl21iHFOWUfr7hQAmdx1oYclIYH/2dXClK8NAws57j1l66/6TmpO2oPOm5u34B2sqyOZB3FifLIOcdGVGUu3aUc5QWNY5+lpSBNpZUSNRJ1xla8Z89r9EF2YFsiX055eInKhetlZ0jV6LQx0dxWqp5LJXO2IUMHYvMk57vrjxZN4Kc2XmSs13IcB2WeRhFTLdRqFs+T9i0hBtNh76Jh977XadfU2t+x6EOeusdRs9WDc5ZKTTCycrMwT9ZHPy+NfEktEmJkP/xlqzeaGe+1eL9Cr4B"
end Ridge
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Restrict comparisons of the binomial prices to the prescribed total.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace First.Parts
proof_archive 1015 "rZNLbsJADIb3nOJfJgJxAKQU9QJVK3VXVdEAk0wgM3nTIoTURYXaXVWpN+jJcpLaCQnh0ceiLGDs33j8f05yJaNUamRxGORuKLEusITBCOXzxwZrDz6dL3VUmHwDS7Hw8oQA8wGC/twxKLfv8DiB8vWTqulkY9QDfaqmqBt6ldzNUGMHkxVVpg+4qwfICj1oT/csSS8wEhTRcJyEVxi6QwVwLnAl8qEuQpbqHy+HC+ubtKIvF2PXtqmxEkvJA2ip3VQYXw51TF1JibT0RS/fgUkKMau4xGT9OoqJSXJE54ZKNpXhLh8sEFaM+ot+6CQdTiTsWXHU8OK7ECPZwWrDPanCeFE4q5WpEqkvsw6kZoeMSGBCHidM6SDPV6pgfpLnodQi5Lxqpxy753nI5L95OD/ScA5ZkMwrpvUKkwfZSmtYzZ4aj9xUshtrb0fa9B+7nuyP9T7VN9azKIx+sX6rUinPed85P/LduibPVfvWbxscviXl9q0anOVBN+B3RT6Kad4uyDpxVj//LtnqfQE="
end First.Parts
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Decompose the common side charge at the active-count threshold.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Ridge
open Invoice.Fast (Sheet)
open First.Parts (sideBase)
variable {B H : Sheet}
proof_archive 749 "dVLNToNAEL73Kb4jBNLUajRpxaQ9GA+eTPRiDFnYoWwCbFmogmcP+gC+gYm+gXcfpU/iLK0/xMppMt/PDN9snZI2lKNaZqqGk64wwWWwd4j14xsX+2MXzox7VyJTEiXmOOOO5M6pKnDgDsCfUyBHDOLu+uGZ8ZSrwsu92KOgdDHpWJWSNBcVsYuEM9fCyKERNXWul6jNitwd/URkFQNfI4LOC6iFynDGuPyGPOaareqnOwkQtQM7Pl9CF1mL669NfGvis8g/V7c0vBBSNcNEm5hCKm9YE7VhzLwKwv5QMOpSyYMRQx/vvx1VEi410/x7MjoUUlq1ueuAghYM/Cl6/pH1Xz+9HPGEV+S2+m9G1JvRx61x5DMUWo7FM6rR2AxijkclkMEYdUo2HOJcMdpyWstxfhPiDYGj9/pAsVXa26fililNd+6Gty43cWNVJDqTaKbbh3U8PYHOaSG+NTwQudf+1bS7NDZKo3XNdwG/0dnmVXQ3bnh33oBav0ewz6mP3ww+AQ=="
end Ridge
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Apply the moment table across all active populations.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Ridge
open Invoice.Fast (Sheet)
open First.Parts (mine others solo quad_eq quad_add solo_eq)
variable {B H : Sheet}
proof_archive 726 "nZE9TsNAEIX7nOKVaxFZIiCKSEZKCpSCAgmZBqFoyY7jldY/2d0Q0iNEScMdOFdOwuw6BiJEAZXHM/b33ptRVKDZ1BAr5Bhj9/SWQMy4ui6JfIJxNgBcYxqIS/1A6Yb0svQOeYIVRLGuUWOBObJzaE8VZowZhV4yUIxupbYQX2TF1YWucbon6wIqG8GXVHPfOp9eSetd2korjSHDNDKODmaOwtQT8ihhpF3Sr/5/KH4nrdZSQUSPOVRM5KU2MYTqAjRszR7Sp/+nF9LyY9rhmdxYXhmvf048LNcMy7PjM+xe3rk4GbHAhHs30mgV/5uxDKsAla4JwdQUWbxfqDl2hvstfyDb1mzj2ZjM7/QoFx79tRQo3EuYZiFNkGblST9JUretqi9zIb/7g7+DlUSvHWLvVrHf7mKdY4Wj/Y77eZ/BbnAbvxzG+XD3/Bo2OpdK3X1Gip1gzrVG+y4Ir/YD"
end Ridge
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Combine all costs except the small distinct and joint terms.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Ridge
open Invoice.Fast (Sheet)
open First.Parts (basePrice blend repeats)
def twice (U : ℕ) (f : Fin 4 → ℕ) :=
  if U=16 then 112*f 2 + 128*f 3 else 480*f 2 + 512*f 3
def wide (q U : ℕ) (H : Sheet) :=
  U*own q U H + twice U (large q U H)
def narrow (q U : ℕ) (B : Sheet) :=
  twice U (other q U B)
theorem base_eq (hu : U=16 ∨ U=32) {B H : Sheet} (A : Valid q B H) :
    basePrice q U B = wide q U H + narrow q U B := by
  simp only [basePrice,own_eq hu A,others_eq hu A]
  rcases hu with rfl|rfl <;>
    simp (config := {decide := true}) [wide,narrow,twice,repeats,blend] <;> ring
end Ridge
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Propose the coincident fare using certified profile data and the uniform upper tail.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
proof_archive 1209 "rVPLitswFN3nKy6UAckmHtuTpmnAKTTDwCxm0+2QgBLLqTyKZGQ5abMuhW4L/YN+Wb6kV5abR0mghYaApSOfo3vPPc55AUstpciFWgFRMIb9lx8UyMqvYP/1++mTdvA4g8c8Mo2CXPcAJLewbixYbZl0hzGChTbQgFDwPFZhMvNvenjj4Pdav0R1xUzN/ZpZyeqHFAomEVIQQzJEhY7nbxFOfXMzOoEWLXQ7OgNLDw4HZ2jl0DIcBU04HATi5MTorTv7u5oWJ8TC0QjSo0Ko/B0U6MkWsglsb14naZZVNFpxe9864n6iQMoEdexHrjoMjsa1i/BRbbRY8uiB1Ta6N6ywUVMBIZtb1KQBKdonLlbO4WCFHpQUxQy3jVFwgS71lpvuGpIM5ypAhTlJQ0VpL8cUFI2UH5jlQKY44ydmqYuDcEZ2g896bfVq/+1nMmrLv3SR5WaNGnpdNZbnHbjkUsIU7VOoeoFUS22hvc11wZ3VV3sg6Tx5MwwWQum1wG6QdtwQ1RcUyuBuXgauP9z2S0p9y77Rigkz1bU9b/R37nEIbvDy/30C4vInUB7gvpidZ3zn6Id5TL0xx/jsJn+E55BsPJR+MEmcDoIyvPNetrvOizBJr6VuF1w3vXJZc/OZp85NJyjC5B8y106N9rA6bfgaXEyEYvJJfEI/D82+ep5B8tb9Y8gAOXHs6lt8hpwvRc4hfOFGcdn7BQ=="
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
-- 2026-12-19, Kasimir. Prepare two diagonal averages and one monotone scalar average.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
proof_archive 753 "dVI9T8MwEN37K96YQBVBJYSEVIYUITEgVawIKpOcWyPHTm23pcws/ABmFgb4W/0lnJOW8lGmXO7dvbv3zj64WRFmjnBpKzLBYzEhRx3AkHA4wblW40nw+fLK2sBpuTNba6HMn3xJEnfC05UIhCRn/FKEFMkUj3jAHQrOrJ5eUpz0mWNM4eiwh5zBJLfClZnXNmAaS1MUDVu1XvIX2YbmS0RDqClgzuF2h5zZkt7eY7pGFzvR/cOIr17fa0e1YGumkDMDhXto9E+RzNs4ve11/ytZ7CpZrF4/GhmetGxNGXzpGG7X5z/D5pQ/7FESpn+AMCGDA5D28UitDBll1MJ7NScMs/YY3N8UxL7V89tx21lYrVWpzBgGssEjEzcrN7A+YMB5fhK82UYPq7kwc6sKys6FD9mZEzJksxrJdmLzVuLC3JCm2G+I8ZNVijhIdngN66hqPBjZSoVA5f8+fHdha9sAQ/YgYn3+xhsueaRXVQ1r9BLXm8ouTUcx7io5irJuOp8="
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
-- 2026-12-19, Kasimir. Build six proposed moments from the shared checked pointwise rates.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
open Lean
open Invoice.Fast.Draft (Grid Mat loadGrid matrix lower up term slot put)
open Computed.Draft (Flights triangular cell advance draws row)
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
proof_archive 530 "lZDBSsQwFEX38xV32SoTcAQXBTczIrgQiltxkWleJDJJOmkySNf+gj/ol/jSlIGCLoZuyrv3HMhVpBGMeidUW+zQ4FnGGtWR/36+vutyQHOPJyVCclB+BRwowqYIn0rkTt50JB7lEMVDkDoKK2Mwn7hj0/VNzYj2ASOMw2uzeSuW4mmzwXpLLg7Y4ohxinLflT4bzkQJujlYu0VUhCoLOVp3i7PM514axa90/FW9HAZzIrTCkcxOVS+A/f+A/quvc3+gg36RkZhpmeHSuTOPtfO2T5HUPJRxH9SVJavbq7GeIHkZxAtP2P5CbFMwzVigmILL0eoX"
elab "momentBook " src:ident dst:ident q:num : command => do
  let name := `ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated ++ src.getId
  let B ← Invoice.Fast.Draft.loadGrid name
  let C ← Invoice.Fast.Draft.loadGrid `Pair54.Row.Live.High.Cache.start2
  let H := ridge B C q.getNat
  Pair54.Split.proofTable dst.getId (H.toList.map Array.toList)
theorem table_axes : Ridge.kind 32 2 = 5 ∧ Board.slot 28 1 1 = 30 := by decide
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.Rated.Plan
-- 2026-12-19, Kasimir. A weighted sum with two outcomes and a fixed count.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
structure Ratio where
  a : ℕ
  b : ℕ
namespace Ratio
variable (p : Ratio) (n : ℕ) (f g : ℕ → ℕ → ℕ)
proof_archive 2488 "tVXNbtNAEL73KeboTSwrXAuphFArDqiHihsKlmOv7VXsXdfZELviwAFVwAkh8QKIJ8uTMLPr3ySlPwhFivdvZr/5vpnZiMew1rwAp4BTuAq0UAycGMe7zz9hd/tj+MWdCmq7x+B0fgLwRnzg3muRpN6rIEy5p0XO11B4ATpRZcjBuQy0F0QRVPCMQbyRcAPzM4jxUzOY/sXF8sBFTS4QXMXYiU65KnluwPv8eowMvQJ6MIHhcdyZE6ZJjMem6KOGKV0woT2nppXTOSxrNFuLvAAlsxrekbV7FNzB6rLk4Vu7ehVEovIMcITlNtDbYb7JaGjwhUrSui80N3tLHPPrBYEoMqF9Ea/hxfMzA8kPsqyBdcNL5aMfl9zSxDUrOFucRKhmUBRZfTnWU7bM3K2sUZNgYCjg5EpjMMQKKeaTYketkNDugOWbgbQw9FMwkEoWv0TfM5j1Om/C8PEOm0QwYCTpHNtM0HSB02ZIL38aYNTn6K7DMTJroR2xBBAy2oQITeKBrdCpWfwIpA7RU8ZZs2JCkSBSWuZVEGrKhaR8WSZt0gqyHmxdIMlONzqHGRtQQ6UxjFRaUUzanzX5P4WEvmwQfmyKwI6TLo5hFAmXvAwycSNkgseTNqz9oMYhGSTlFgsIF93+b3f7HQ8szLZhso/aaXAws4ngeaUJrpnulWRTI3gFourTIwwy7BSr/RZwyMcKJpYT4mI16dl4AANPjf+/ho6u1noY+jhs31bnisKly6bY+Nh7OVndH/DqMGCbk46SnHoQevXWdZ57ugzkGpxlbQIv1NZ0pgW7j5xUbduUPwA7mFPvXhFwRB2XKjdeOra6DrQ/b98G3/5ckboEja4+wmOupAInJRq/fCIJXKim9VyadmKraPf1d1tH4wSLzda/VpMlN6W+98DMGqaUSJs2pNEboU15b2CZcEdZZK9rX6iM0xtiH1t6pjKjMH5ijeQhL8QhKaxyngSMsUaERxi0TOu0VJskxWema+EXx1v48VY+LugLUfHIKxW+kDk5Inkwfxp4o12yEk1CHfoxA8GOiJffWQiFZ8tPYktuq4BYMMf8Qf7nAwkHZd3DM/Jsch99JNzmKD6iZLX79qsTEiVyqZP8AQ=="
end Ratio
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Collapse the six root labels into three pairs.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
proof_archive 2321 "nVU7b9swEN79K26kYlawnU5uHaBLpyBDgEyBIdASZVPQK7KcWC4KdCiKdi3QuR3bv+Vf0rvTw7QTN04XyyS/++7j8R6BDiEssrQEcQNj2H7+4eDnWpUmg/EEtj9/X5p77T5oM1+US7iBgTzYGG5//ukFSFNoVZzKMoJXIA6ZoQ+H3I48H7X8sQlLHZAHAxHErR8RkqssK92rVTLTxRJdT3qA+3ytG8dV5RWahKsU1jCDycXBUcRHFSR4hHZoyTdpTmM+9cEjw5AZRNT3HTYQBv/1yoXOCp1AmMWBp8oM91WnjrSO4b1J4TWuSPWlWZa14HeIbS7AANh++W79q8PIkhhO/CCEkkZGzngcO6hnAgrO8Etu+hYMZVPkZxWa+wuVzjX4WYrmV6p0Z/oOzQboes/AId1HyBz05CHX0iQ5ZGlcwS3xefrOM6WWDSsupwTKY1PC2zcXDPdUHHcxmq1wY6njkCKzi8vayhpySzCUYTDeE1j3h91d2P9th2HHKgg8P0sSaSma7nvMcFXAB+sxPoJY4H8D22+/IDouIaolHBVgR2Ehkdq9V7Fn0minQK8xHr6xS+yJpBWUWj6n1aaTsnt8JFH0frzIlSm4jJwmJVu7CRtgClspzk8qMIhOBxQbWvWtQpgxag1iRicWCmHHOLkWfMKLin5JwFOcLaoCkdB3Y3N2tfYIbMlsQTvG5sLO/rvUiWnFS+7CJU3opXqON6wg0L4JNEZZjMZ1CmIWDBzJqp7DYVMiTFmstNzVfG3L/etaBWaNlVP4GjND7nJeWrm4Tz9o6Dkbh42Q09Aj5zjt0AYOnqMdnko7ehHt6OBuR4HnL6I9/y/aUUO7XGQPsP36CebSanS3U5hjtQ9oJCbc+LntF2EsOaslJSJ1uMKk866+l6XOPQKLvJ16TYVjEbed/LCj5y6ZcQevJ1NFnnJXnbXFWmHm5+7sjMuSC4znGqL1utyJO1zXxJh4yO1hz+5UUlP22OkpI5RFNiO3hYt/dyKnaT+dFY5HVB3xMOrbZDhB8eDRdoQDkg7Cp6q6xsm2mUqOs7tc+b5sH6DZw3nQnvoq1vWD06AgsEen7dRg63ax0UU27f0F"
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Sum the two active classes before applying the common tariff.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
abbrev Fee := ℕ → ℕ → ℕ → ℕ → ℕ
def dot (i : ℕ) (f g : Amount) := Rounded.area i fun x y => f x y * g x y
def cross (i j : ℕ) (A B : Amount) (C : Fee) :=
  dot i A fun x y => dot j B (C x y)
namespace Ratio
variable (p : Ratio) (n i j : ℕ) (A B : Amount) (C : Fee)
proof_archive 1330 "pZJNbsIwEIX3nOItiRSxaHcgKgESSxbdoigyifNTJXFkOy3sqx6gUi/ISTp2A4EQyl82kT3znuebGZ1wIXkOJjlDf44htp8/2H597/+TXFSFdjDsgb5ywPQCBfpRVWCNDcYveKWEkIcD65EaFwo4DsZWgXbcKBlWRtnlZtUmgZ4cY7UhE5XmJUSRbbA89HJ1IkUVJ15P1xSh0H7GI30vCekbAEwbhDpwdekk7qqebFxTuUfXgSje/SxRRshkjKcR+Fob9cien//O5DiC/MBywfQgrzI/EHnuHduqgGXc3LGypDM5x3JCFv3jzjuUQdXWr9CBr1mgcWgMH/5RN2UaJw+2c3K6EfvADQ39p51u3YBd4YEUSvlRKtXdpVsLqvGt2QbMGoCD8E07MevCsGbubnfbGIrTPMPHOfZj6Oa4bRgXOOzWnCWS/Nxc5pxfCzM93apWeIcjoS8imaTuHWtBeb1f"
end Ratio
proof_archive 722 "nZFNTsMwEIX3OcVbxhKqxDZSkAAJdiyQukKocpNJcXHsYruo2XMFLshJGLsJ+ZG6wauZefZ8M881NZBVUJ+EfI0CP1/fArnn6M5azaEZigVuW3s0AUWJ5mggsUV5kwF54yyX12IlwxNMEk/oWIST5v3eehbh0UjtCddJ48dZzeiD9H7B3nH06OzxwLEe4Q9EU/IZEOmOpBvgOukV6ghviUKC71Klf5WwrQxOneYbh3Hn6QgKe4xjlEysnPUesZ73zsXtlJikAXtOh+XWPIEWWXgj66jt4Rv6+Aef8UvDFefJ8fgdC22f/OjQnr1K56Jhw4XZhhd+cCtmUviTmMXS3HohUutysD22ilK/Woltxxe8ag+wRnd4eZZB2VWaYuPIh6tpwVNlTT0rNcr58Mo9XKOzXw=="
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Amortize integer rounding over one collapsed terminal state.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
proof_archive 1236 "nVPLbtswELz7K/ZIRraAXAM4BZqmx6BoEeQQpAItUhFdirQp2pHuRYHeeukf9MvyJR1Sjzgt0ENh2FrvLHdmZympKmpLYRRdrMkL++WdsnQ2RQsJ+PEgvCR2S5q2ZOiCnr/+5ChfEDHmlfB0y3ORzeGGfzZ0llBWeWfDiM8xCrbg+AesASdVnC9CrZxXDZXe7YqNO1hokdTNOkii+L3ulMxjCUXs+fsv/GaIMdWmhxb/RPc3IuTNwRSla5rly4kHwKoTZSAWK6Q+FrHKqKJVpiLWZUyuzjknyfMAY1pim55cox7Fi7qgfKOtMNGn/aSNtRQQv3XO4M8dwg9el6rFn1desjqWaQje4mtoTXsMBlk07uaMjK6CkjQtgTVKBW0fkbgDH3h4HDodIWpE8LoDFvnZXd7WwuNwqhrOZ+NW56We2PT87cfYoVD7aI5RgXaxZFzRmPLpyqSlj5ljKjpYeL+hnrAzbGB9mVTB6bZNbCxerivXhiSwEqZVdB6P8FdQmCF04sPECfpjIHBwMNTiqOgaNu5yEW5AxCYh68sxt03aoi6kfEqZlDqR+eL4Xw6nZmyblTz1YBrRqev/TQzfTg3Lxqs/LwVrUZW2Ct0aZx0oCnwmlrobiBK0naHYre4HwgSZGYokdRmhN8XQHlsfx13G56dSWOx+2dbuiTDwivUZVrDGyenmD9h+1a02q8GTNbpO6ENqe7CVM5KOM0e8WXW3TI9+qBlevJN3GyIBtLrZkbOmp/uPImiXCymXQ5TMGePS2TY8kAh0Pb/E14vf"
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Verify each sum on a triangle of active counts.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
proof_archive 2201 "xVXNitRAEL7vU9QxcYZhdxRBcRQU1IOICLIH0dBJKkkvne6ZTsfMLh48iOhNBN/Ad/Duo+yTWNWdZDLruAcvMjBd3V1/39dVFZGmFt/BozZFuLuCy4/f4fLTt0PrUY4FNJnQEHVw11vEEGkS6TIm4yOA58ItLGYQ1cbJd95j0WpIYHW/N+ggCicXIOEMFN2QXbAUeQ7RKBTGZrjbSziJvbMtO7ughaxjbwt/KJ8NyudBWZKg4r9pK9aOfEJxHIP2SFOpFESvBnhRA47kh8Yo2pQkPrGmXcc9EwPSCaZaOCu38ArYsuxvZlC2wuZ06vdHrkJjsQZsnCQD5IibMeYpSS+szLC5msD4Ah5SVLHJ5w/B6Rzk7GymVhv/ch5HSCI6XTSVsJjzLu4zuvzygx5F7tiMBhRDFgQueJzp1YYAey0qBIVwA5QsHI54IHppDJGaZW3dKo/HH6yFtA0pLcldjeikLml3SlB9JjrmNPrX8SXWwZjFCtJzupI6bzMnjaabEjVaoeQF+wlqnXQVab2HC7SGHx23IiPIDm0ttWAKfDAKGgwwXjgrdMPkDSfeQdNmGUevhtLMKqFLvB4xbtdC53+gHQruH1nxtEDivdgOXjdrJV3SOFzPuXbJWUL1O5XfhMeR9RqMVudkQmzOn1EvLl6KXG4XvvQT3Mz74icx2AS+hlOFybQb+/0Ah7iJ5IyaxhOQnoOpsRSULt9IiM74bu8mnpgyb5FilYnC2AkNsaD+cx9cqXFLjc3pLA8+Exv2NbuBY//zs3BsaTY99YE7qEadHfYROhWaLa+D3vXAPaBROICfg/0zB6Nx7zTdmwSpQs3VvwyDnJWp24bvgnfWQ4yJuuXbkzu3J829I5Xc3mCo9Hf71tsNrY/lFvOF60zMUzg8QclD9iD5e97hOmfjCBHrNbUElzSVsykS7hmSwlI4+ihFTWU6yv1enya9UY6ZzD2/FgupEcgiDI4HCeBRaMzLT19h7MKmMdmbvXCTQFaWleutPLi5JzRZDitb+j6n9ddPqAR9Rp/uVz3h6btkV1oD91QCvHryFKUrbJKZOqUR6GfnrWPi5ikUQjXY/8/g5vTQ2XZy5neD3slyd8Z/PYwdwsJxsJoh7MbJIZZD9snkR3lPkqJ58Bs="
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Share equal row lookups and skip zero coefficients.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
open Live.High.Cache (times)
proof_archive 1416 "jVTRbtMwFH3vV9zHZIoimNAkBps0Jg0e0IQmqj6gLXJiJ3Vx4tZx1pZnXvgA/oAv25dwrpM0qwSITuqur+17zj33uFKV1GqpKJrTOT19/xlT1CJ6Z61B2JCm1bhxfjEjKq0rFDVUdg3VdHE5JHRI7KbEiiJReP2oaE4tTu7imQRWbmzx9TlYhei9s90asSGBEsd4kVPC0TxOhb8lE1AKkoyTC65U8Z045F7QKmBsdSPt9u8gY3m6UQogoaagHNB71D302IM1U0siJPSU2IXEakpEt8KnQkoU2wOqb3ZOFQUdewXapXWelR3JPVKJ+Kq2XeOHpu8QSyVTgeYHrZnghPPI6zhsbDntda1ahFEZNmZ+qaxTdQ+Wqc0/8AZCDXH+gqQdYyiT70FGrNdmT4VtKnflKoqOycWsV9eonWdkLFpdr8k2uPLlI8af3gmpd2ngDSJJYJqEnQ+6WqbXoliqNHeq+JwAQ+JMpr1KWMkcMa5wWHcG4T3XXxvt6e2by4CUCWMGtG/K2Qzn7oPMpWj9san9ZOtnfjin6y4/2IDdbnoTjKOMen00An4n7GYdD27P+6M0aLg6nEEMmMGIbADDp2OG7oSTSAWkaVBMN8zpPxgHxNAfk/Gojklp6DAux8kNcwlQx5Ph2wnfSUaHJMw86RknfxrcoMcwBVeaA/fC1uvOK8nkNwf6C0SfnC5Uyy9hSAfqEeTGD4FqWIdTeBZaMnH4uC1Eg8TUW7RI2yWcJnkF/TZ45fiL6YROH16+PqOnH79C0TCFQhiFHcCdMBl8nb162OD/jd7BsX5rY3wGBSuWk5gyONRKed1UWC5oc1Sd/lWsf64FGFYqlFpQNjXUuynjxozKbBkGnO/JbfsJsJaokZOa/QY="
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Charge at most one unit for rounding each background draw.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
proof_archive 1701 "lVTBjtowEL3zFXNrAlG0dFc9rMRKVaWKQ9UfQCEyiZOYxjY1zkJWPfbSD+gf9Mv2Szp2EieEBbHiADP2vHnz5pmUZlDKA3g5PMJnLiuhffcLHheQVQIYbGHxNAHIwWOzuY/hDO6nOR54WxPPYP7RhttJioAZUTcCPlwG2ZDkR66wKj3F8gRwDF9//0XcBWJgt/WKR+DhHOuViCD3J7qgUlEOihIVp4ocrmAgBAy75SDA44bRoplkdMbbvl8rkWgmRcg0VUTTeF8lSUx2u7L+ALH5OBqZkkK/n4cnDAuOPOyK3uIBmxrrmEgrywUvH5guMPULXqiSqDLQI0n0LWxNkckiCCua/QCoA6ycigErAhdE9hzXSY8ajlDbcM/4DqQoa1gh5wD1a64pJnInx75gmY7PbIdqIMypHvNPMLWiODnu7KXXP/96Uawcd749mJmSTpdm9ETJXbyxuuFZPKJxZla7lKtEOn90RJxLur28k0i/2Likt5FZoxjYaECJOzpjnzg6TdG0KX3LOzkVaI6SveC2bNXYTLZ7XyEuVgwNaD2x6lkF5mfwjT3TcMnyIvxCkoKGxi7jnKz0nqU0agGtOcXAnI09+9cVfCc6JGkam9YB7OTB2jxqLw/MObwYAdEI2l6qRCbL1JirTRTkmcLS6GWKeFXikuLmK9PgoawC99R72miOSvhneKbNss2WTJh3lEi+YYJYMZe4IxzNOxprmYXd43oxcQSv7v4fu0x9y2PtZjTXbGCfPP0Zm6QUNDjVpyWKZp7cNrb1kRvdPAJnN3+E2I9+YfCHa7P+Bw=="
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Collapse the shared and distant draws into one three-term recurrence.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
namespace Ratio
proof_archive 1042 "lVJLbtswEN37FLMUbUJAmqKLACqQfZBFtkEjUPxIbCRSpag6CbIsCnTXTXuCHqLn8Uk6Q1myk6BBCwPSaDzvzbx5o7SBfhwayHo4gysRrWeQGYzPOz+6yJYIzgowowMBFRTvVwCXIuZCKcieBN3YQp8L5PBB6sOfAk5YwltEg8FXxRiywAGWna4JuYG3+K7YC4qKKHA2wdgL6MmbdYbgDQGnosSvUF4drHoqrz6Slzn82H35gUKLvaigJWSdj/aznkWXNPQMqZE/5Qxl+zztzzBwq9hoH3SXWpb606tdLXxcOicxOH68BDeRS1BEXgl5WwfEKOxKOUQxKLA2qaphz1NAdY8k1qlRYjeH+Vo7HURrH6yrU9HWxgZrHuFBB0/kwbTpexilJKJm8hUgbOGaknyIui9xnA8pLRvhak27mEVnhzkY9Uhlg+168K69h2sTvIulCmLLgxZhilq/5UYEjpbyQYpWc9twouMJDnCBi8+vhLJ3eboA3CTf38AcoucYTmMFFJiMlqL/542T18+WuIHlgm4crPGm3t24tWOLq2hP2er/M5U4kOtv3h67uvv2C+tIxHNbyY/d1+/TsrCA48f+xCiU3g2RAlwQrUTfCRmRqvPOo1v0m9uSxfjY/fx9dFokaplj9Qc="
end Ratio
def pushPrice (U : ℕ) (g : Group) (l : ℕ) : Fee := fun a b x y =>
  force a fun i => force x fun j => force l fun n => force (Nat.add b y) fun z =>
    (rear U).cap (g i j) n 0 z
theorem force_le (U : ℕ) (g : Group) (l a b x y : ℕ) :
    16^l * passive U g l a b x y ≤ pushPrice U g l a b x y :=
  (rear U).atN_le (g a x) l 0 (b+y)
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Move the common background bound through both active weighted sums.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
proof_archive 1977 "pVXNbtswDL73KXi0EyPALjsEyIB2SHcZhqFAdhk6Q7ZlW6lsJZLcprcddtgeYG+wJ+uTjJQt/6Qplm3xwTRJkfz4UYwtudK8gkzZ2KRMcghquIMlPH37GUJQwD3Kl5VqahvC8gLwh65Qoz7ImxoYJLB6A3ezgsQQVih6hwKWK0ge8ZAR1Q5ULR/hMxqjGwyX8WzBNGfRtTigqJWUMd/jV224XVSNjE1T3eJZfmCpBfyIU1UXGnQugTLH+GDmFw0fWBtG8tyiR1U5Q3xhR4hZlhFej5ZKLs/C69DCHL071APmeS+X/4DfV42VRQQN33EmjNUiuZ2U3jL1UuUBJ9P3ryBgG6ENX/D04xf6oHQMrHCm/6h6SpPkRJ2jQgwcjbTbY4JizxMasHIqsceaamVMh7bq8V7C1RgtkbGEa86nyHGQZYQMdaKDmfgv3wWXACg4BWXOaarD2KsL8F2Pu6fFtyUkRxYPIeM55FrV9hOTDQLYjK7VEt5p1exQphjSW1wiUyptMURgRMZhAzmTBkOGLuXBDaCrvPXbHvkhvcGuMeVHLVLSFhgdDw0dHUpC6s6ryqUbQdl0IyVh5Uy+i6QLcA7E/aTuY9WJEsNTUzdkjBxWuiCENXqP0RY3LBOHRa50yrsZxA3Qo6wY3pmDG5wBoQGL8pVS8s9wX73+ImHWxcEi6axHTTNysh0eRMkQ7po++/k9uzcue79sDvBII0bVzHbMmNaXSO2snf+zfgZtZ6RXTFvryor6rX8LzMKaWvgwbvvkbq/dQKdcSmrp/tTYLOFtk3CC7W+HbIcVyw/EHHmfne7bnDz2aC0apjM0OPWwBDBpR+X+L8l0+wBTz+VqP6KWciUCoTwn1iGkRMekmiYxFvZdl+h0RL6Tnb1TD+7dbzekTKVDE0lNOx2XHr20KEoLwQurcJjhSZVhiH9jvwE="
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Combine all four order choices before multiplying the row weights.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
proof_archive 2104 "fVXLahsxFN37K+5SYxsTp6WLgAttCc2ilBIwXoTUaGbkGbkaja2Zie3QZSl0W+gf9MvyJb1Xj3k4oTbY0n3onvs4Uio2YEqlRApsCXu4gqcffyJgGa4+mrLZRXC1gCrhGlgilAIyyiL8uaDvqM5FaURhLdZVkyTADuj6oYkFnqJBwhZUOPVqBPixhx1QOZlHXr+wilaFsSQpSTXphBLYlsRnwi0wRWLEaTaqReSyWisxTGyFqy9GJqLCTQU1bt+XpQrg2PzN1z2M6XyFGYzBNNrmfAmsEKKWOsPtCgXoG8HTr7+hfGTEVrMq5wZ3VouI4hMeq0QNGe36apTn/EHA9bMyMYErOdlO1EQv9gEZQAcNCxRL2wzKANsRTiA8z5vVnu/xAEidNkktS426TGhhuJKPlJszPMg6t3bf4VGYEhZvQRx5UgOdSiVdugJAcBDe2k4AhsvRxaM2B7hrp2ParT7zelY0as3TtL++924uHilQiCFJB2y496bYNQzYjQyLT1AWIuNRZDXd3PQ00cC5m6KeyciBb8FVVZkQPAeNBTlicX+bGtY4U1hGX6GVrdFZq9gGJ2rtv1hYdMexRUCz2nBduSm8DgQb4EmRrAchs7wmunKIe3TNe4R1C2o3xXIdenQd8QVs0QMnZ29C9QryGFjeyW3ouNEp0SnznIGnn7+7RXtbYJQW5By/rN29voBXF+S/4aoS7jfq9rVphO9L54MO80uyIW3PxW69R6D8DlskH7Ad8ggM84dbjjNu76Fhod4VZaORoLaGlOTggtrNMiNT16gjnKhJfJzZ5QTicU6rQKpwc3EkpvfLvAptO2HuhYGC/yWgp19HPrrXXqRXknOdCQyyayqkgA+2Bu1u1oXHNdBmQRsADrS517qrWhY7KLU6wZ0tpTWdfsIaz255Ko+zTWkSsRb7lsF+SRzFpcwdnQ1mZkdop7i2F/IL7wwbvhVU2cSUVeXIiZTDsEgjNysyeiba+tEJbdNQUO2YEdzAMvJNpT5qugtwEE+Toj89hM3NzvJlYrXjcvaiuayWvaklQ3Q9f9/4OJgGztFABVl+dk3b5+EGGAJu48F5CEqnPZ9S/4bPIk0sttbmagWu1Xm792/loMMWxvRm2mPR1DZgmpa1vabp3z6M96N/"
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Use a single collapsed matrix with one allowance for all rounding.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
proof_archive 2610 "lVbNbttGEL77KeZI2oRhKYbRGFUKNEDrU9GL6kMgE0tySW664krLZS0FPRYBeisC5A36Dr33UfwknZkll5TkuAgk8GeWM/PNN98OWcgSrGwdREvQcAtPf3yO4XYBUWSlsLCML8VFuMziBw3nEM1uHvS5js8KdN6IgnwVvJ/6nwHk1rQt2yORO/WbhCWUQrcSVHxieo+msmsg7X+LNx4VgorPXC2NlWsorWlc2m60Yrh9sqjCqx+t6TZ4fQgDUYD3+kXojrJVPdAFbLRoppYLriQUsoBsj+72Ed6NAVK5XaGxFoj8DqId7EMq2HRt/bNVuY+pgRYXDAAhYGUNrKmqwGVlVUHYd9DE+PgVRPuLdYwwhroJgy01hmjVegOm0Xt4x6gTRJowvcldUhiXiqJYcTMy0zXFW6k18bMF8RxHt/C2yyRFJ1g9HW8wDXY1UhfYCezwKTsCzROG4t5EWtjiueqEHRdDyxhQajAWA3oWzgiaHplhzgXkw20VWoFo5c75BIekhAAJuSUTmSSYOV13enUESBBDh3C+N0bD08dP48WgqQaeUVWbiwaiEfrshrDP5mhDk5ZQxTEEetkl07Ip6MG513oLjhThI+UhCKLBldE7Dgyopuhw2xgSUyUbaYVWH1Qz9OhRuRqf+h0+SGt8S3EX1qKpJLwINOyJLyA8wTZ0mYmY9IHc03miytTZTiZjX3yqhFWVrtXupFErjmWxGK6g7fKc6q+HMmgfElEprSSq9v/V/yEILpP4tE9ys85UI4vjMfJFEfBEUyUsF8gDaqmBgT2QNL+qfo7xkVM4UbWT8NjDA3fqAHvO+GnUqFNIRK7c/iUv78O2V3Nvu/7mqo/0en7lUxsn9OmGe7m4AwRL3NHHCqdwEVe1xICBwSUrfYsDDH9hm3WNNfqrMHCDPHK/7wc5Lo/USIE572SrDDsk26e5aGULdYfJiDc0/vsP6imjoXosF06XTCtPqMBkKC7oqB8jSZgeiUexOvvqeI2sEF0SBmMyaHaIOFCY1zL/1Ut05PAer/gt0+JN1pu5rAhH+oS/+8u2Fhbdz2H+MHt9A09//h2GNbZWS57zGR2o29HNNS/9oHayuHSPJo7joSsVtYijYifWUjqaOUu4h218EP6lYKFFYrNBqn4S7lLL1JREa6plfyodvvsjWqT7jcEdlO0Bzwq/FkiYt6iyb+lNhamjtjaPfM/1YHgoZK4KGRMjVpZIOWBoZ0XTwncpyP6F/vTxLxhyiLY1PB1GXBNEVlW1672YhcQLOzStP7MOaI55uQ0fCKRYr3mu33cYY/sOkXaZX41AhU29SgQP+OsrpO9uOlTwfftqaiRdjja+G57D0RJsdOgLGGsrHSVbE2q5wy+x47KHRoyAh++yND77Dw=="
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Compute the second and third background draws with their actual support.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
open Live.High
open Invoice.Fast (Sheet)
proof_archive 1289 "nVRNb9pAEL3zK97RK5AV0w9VVt1DK+XUSlEqqERVocW7jq3Yu2AvYHKueu6lfzC/JLNrG5sGtREH0DAfb96bnUHIBInOhRTwNgjx+PMPg7cg62sqpSE7hTj612TdcnUvhX+jM0XhMBqBAMpYUtQPGJKtQo3oQ++cNk5FTsoFPvE4lb7emioTEgHewTt1TRG87Xy53lOK/f2FG3II3/BVLrHBgiFlEAy23xWuRiaVupRFK2cpNy9QFDpG7QAIEzYWoesllcjU3U2ZWSXnCFikCKuDHcJWydpgTWYuDeY28KyEgnHK1Z28cArzVjNNlT6B1Y3IaZitfVHyfQXvc7aTvil5kmQxobxiFpvCKx7fE8rcsj5BoPpyj+9VSl0ugWkInH3Ys/lJqQtXcqrYvdjqACFjWx/Cm4bXmULwhvk7nuM9gtcMSyyZXx2K4kdLu20xefz1G//BC57jTRrufTGN+kWFrn2SjwQdUKZ22q3I7LhvFQzZH7XO/1q+Ggc8IB6s4OCC6vFh/DCOx6I5mc3gjrpVoq+Y7u+bLkWFGWwfB9lU7Lsju85qm1zqdV8qpNJFlz3wGhkbqvQGZ0D8GDteVKvPzeUiiY5SN6WG9AJ9Wn8oVcHzHP/QOizrLs9uQQs+cVt7y0VW+25wxPms7/gn0b3jEw=="
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Restrict the matched prices to the short active rows.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
open Invoice.Fast (Sheet)
proof_archive 1457 "jVRLbttADN37FFxa/sENCgMNqixaoN3UmzTeuHCMkTSSBpU0siTHktddpAfoDQK0N+i+R/FJ+uYjwXbSNDbgIYfkI/mGdMBD8mWayoz6G1rQJR2+/XCov4T0Oea8glxSBe2dlImD82MhtzlduhRuM6qpoT355F71iERItTulw/0vanBWMc9oSjwpOYxEoSx8jizjetyM92Pf0QiBiVUfkd1JAZcFqYzLDjygofWwEM1wb4I9BLeXdXuZqctrVvFgwnJWVLQBlsGsEdHAAZi9AJ1vthJu553P/9s7yokY+isek2BoGKJEOnx/oJmhwVKs8ixtJSamY4dsyRlnBfWNXFay4DZo7iCutr37NHhpUIVEhhu/h1JgS03ba755rvEbyO9lmm8VJvr/ek6GLsDmTESpeLRJ6caZlDErcKMi3Jbm1qxhXPIaQJQizUlmSUNfjqFGRvGBEnGVfWQwRoZ21L5CMMjndcflU2jg3RMZD5R3mSeiwqlj4va1kCKLOHXuTz+TS2vtXeyOkOE6MsdKG71m7bOSlxTvQdPRKmjrn986WoTrXCqXkZX6XkMy5RFzVl0KmDIeWSclnTsdNfpJ3PHJNQtEPdGbAG5GdpOUOGeVH6Pe1Jyd7okkgdqunq2ljOUOO/sWjR/uf2qp0dLxRJ/UUoRJN1d5gaRYpwUYfPlUedbXDBSH5iU8C/AGF9RX+6WH6IpKn+FPKmRlZbe5/3iuHAfaVH0dGtDF7as3M1W07ZIURsJhQdKBqhM/s9e3G5wfRI2Sqp108LHTHel1V92gkhQdiCyC+q+hp81JUnouR7cALM/xir7l5HSG2z1VPPOa+RXx3l8="
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Evaluate the collapsed active counts with shared background draws.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
open Invoice.Fast (Sheet)
proof_archive 1479 "lVNLb9NAEL7nV8xxN7GitkKRCAoHKpVe4ADNhaqN1vba3sTe9WNN454RErde+Af8svwSZtaPPKBFyFKynp3H9xiHMgJf6BDYElIQMIfdt58cWIyn96Wpc46HKylhvoCo1rCFBjRksHg7AohMGUgM0YXCUBfQLrDeB1IXsPsA+yjsVIQhNsu4u3xsOwL0N4yVUpSw5NO4VCEBUrDm2OQMHnnbIKsJMeZVFpZgOR+FyEZGkQqU1JYoFc9Ruqz9gRM2Rohu/jC978/OZ/dMTdYcG1SJKS1ms0qFEidGIq0kKD4I01Fo89YneQieOaVboWOq4NRWwNiNKfA/rkVJGQ4SErKJNKXM9qRWsniJl5u/V6BNjGEBvql1eCnTdIgheb8hE2stt7adiK+J+CrhGhjx6SbM4RQ3LNwgV9ytA/zh1xY0x5IzYM0EXZ4AEe3MSml8GdHASmU5GJ02cDsA9wa4nhMTWXvXXp4KLb1chF5QmqryQmNXaJb7rwKRSu9wg6imcxGPd3hF82hDSmFlK2Iv4Rf4gOfPiZQW6RI5rLIqTxGObRDvGHCAdu3ZsbzMirhC2sACk/lKSxKKFbWxeCrwjL3J5gKFwGdwlEAMZv4VB7uhPTVZXmOr6TtjNr3BjgDVUf4CrLGi9ZV9EpSbqupgOtzwaZWIEiO9553J838WLOCYSSvOsDRk/8p91ifvrororQ4f8uABbgk+2nm40709vTpFrYLNf2rD/C63swnfjoQaw8X9+esZ7H78Gr43tzacPkCffshoNnvlrq7UFlvbB8PJvlb4mD4z1/ACWIZIlI7J7mdUhIIfTX1pxuCN3IrAQpDIYON2iTT0EV/jtNt9f+pX5+5Nlyv56Dc="
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Accumulate all coincident counts by polynomial multiplication.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
open Invoice.Fast (Sheet)
namespace Pack
proof_archive 1245 "fZTNjtowEMfvPMVcunJA0A3dIhWVPbRSe+uh0l6pHMehZg1OHAcC56pSr5X6BvtkPEnH43i3ge4KyXHs+fjNfybksgCtthJYBnegoIU5nH78SWC+GAB8Uq3MJ9ZoDUyN21GaQNFs4QiLW/jC3WTT4EWtcom+Bde1pAjHBJi/Lc0eMnwb5D6J5DtZhzRVTMJWuPtsTVPivoUdiGfTV+N2vBuLfxHQAp4w/IbnuY8ZIkUMf1sBc3xVw12S9OAw7DEJgLlVO5ShRIKv3CmTeNbIWYQdnH7+7k76pI/JY8JywtHLWCGfyAR4eEznudkleDxBrDdDDDC6wTXzwOl0yPwBvRKOiNRmv31JVE1inKNaKYBtjPMVzxck6Dff036JXctCcFK1Qw/2hffoVLOSWxQXbYsENFwTW8kPL6DN4WOTPaZXsEY/6umFHiydLZkarX3lvYmMw9DGYWi2yiG3n+dunM9c1tFlF10unNZYJjDSNVZOIqLw550LIwVDIqzwuWq4zSkxVtOftKprWMnFPbDn2pX1WlULjs31MnYkCS7X/kehMl6TftNlmr6ddtHrOkQXpnb/l/2DMTrE19IBRSAoyoCnLJfCf9JMQgrvKQuWcnWFV/EGq3eq1EoodwgCoDHhvKLHklUodAKvw1uVoAlSvpvB6ddDJ3vUDIvU0hswQh56fFxmN3Qbmuf2huR336WxcoP/NcIZi7VQzltUBIvIDpFvdC/tVurBXw=="
end Pack
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Control the requested coefficient by the sum of all coefficients.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
namespace Pack
def Records (q a m v : ℕ) : Prop :=
  ∃ h, h*base^(q+1) + v*base^q ≤ a ∧ a ≤ h*base^(q+1) + m*base^q
namespace Records
variable {q a m v b n w : ℕ}
proof_archive 1469 "jVRNj9MwEL33V7wLUtJEZbmuFhCX1Z564LrajZzEqV2SuE3c1OFD4oDQwg0kzishDvALuPNT8ksYO0m3RV20qmrXM2/mzTyPqwVXFS/ADUt0xDS8BmucovvwzaftJU9UldZk8pppzGp+vfbR0Of0KeJ2gj4O3e3PkzBuUcti1d3+mughK0tTePwgD0OBxoeXHVhjlNj+Q8iCmHBFUNLaBNY7cKpYM1laUhMKEy4NUVonP/C1oWjDZTv4MvJVPJMld3FBG+J5ZL+2XODPb+TkY1WUqCKWJdNSlRAmEO293qUJlu2u1WKTw0tG5Y43fdBeMmW+XQu3Ng9r766FZGoe0kIyFeY/zqXZNVBvCrxxhfZNoPv41e7v4M2HtigR4Al7unkPGUKezR1s/9Yg7a25taGV+nJhe5Du5gskpbhBxcoFxzxEH3XEUdznsLl3ksky3SSupTm2UgsyvcVrXik8feaGkmFTy3JxN+YnWDtQvUkSvIIUhHR1WjRUmbe4JEUixxdZ1JVz9/PuEd7LNiUVJaTlEPTLowegCr5gvu/P3OQLyrxn3UnNja5cmuNPQxRkLnAG++BG/Rp0n34Q5JGzXnvr4ImPx/1h/aDZEazheEGpzXQvRZ+VIN6c6VnOI6o8quRCaESI/BlVWtZwQ3SXvAohqiG1DeNG1rqO+NpFqyzKicmO6xaXoroCCS4MPRh0n7+PlVyMwcRJETZwYM95pgk8As+p5GpQYyiaIi/6yqJcW4mdRJZtpbZ7t2UtloIepx18eqX7tzh6ch3ZjYpYqbpnpyvwbCoyICOsqkgLf3IkownHoy29UGl/VqlVwyqhcX61+6McRU5lE8ksc7yk1RGuWbGqdvAj+gjjT/4C"
end Records
end Pack
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Read a single reversed coefficient before summing the background draws.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
namespace Pack
proof_archive 1383 "fVQ9b9swEN37K94o2bKRrAbUTmkzdSiQKUgJRqYkApJoUbJsCx2LIN3aAp2zdGh/Qff+FP2SHj9kWw0QA4aP5N3j47t3bnOhtCjBW1Ui6FCjh8QKw+cfIYKcIonhy0/UIVavQJ8PIlF63VBicM8b8bHHzNTNYFdBvZBhGKJDIFP0sUSbi4qWomgELggkxv2BgPQOt+95uyy3BStE2rJElWU0PHzFRu0YX6/vTFJCmA2KlrVaJrkijgfLbyfbHNf45L6U+fePRZQpq0RGzA5Qpch4eGc5a5HKSmB4+nUR0fVoZLmJ8IYNT7/dOZX2QitGbCIbeAKA2POkxYkpGwmDITDbhi5tmx8ts7xFSgVKn3EIJ/w2qsF11ORqh35u5YprjLnnd3qhl3bFuLmQeeGePXOChxhBv5CLy5DW88vwiB55aa3M45N406jE3OtuJY26mWulw4i8Xkar1ptFC75GYKxSnazSU9hbr1RmaU6q0TpB6vIwPHx3+S+YaXj8Zkz3+AjNq0wgqOgREVLanLrMQuClAntzP3WdeXSzLc2Tc94JXJnTUWw6oIet4tqBB3wVp9uK0OPXODF8TgVBSZm+qDsrOp8CUzbOgeXo0l1ubtPdGFrmbhKnNjKN4FBVccAtUWWyFUzUEbyvAmeD/6VAqgm1FCWzm8tyM7HnHbaNrDJcTfpLpiZ1GtfmG+xphpPJ/8J+3s2TeX9scUZ777Tabl5qrgc1awKtkTlgKvcnl5PtscN+TUzmqGctzxrcnLpqVPGiOJTordyL9VKrojDyjFb3IU3AGJqBoFBVdoAjk0TxaRqs0Y0A1Ob9olsYokfhJuGx4SNVeU711T8="
end Pack
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Transport a coefficient through one draw and through the whole suffix.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
namespace Pack
proof_archive 1912 "jVVNb9NAEL33V8yNtRNZBBCHQos4BC6IQ6WeqsbarNcf6trrrO24jTgiJK5InHvhAH8rv4SZXdtx0oYiH7Kejzez8944kYyhTaVUFbAlXMIKTmH79acHLMHTR6ObEs+3sAbVe07PTgA+8zowUgDLdZ2tJRohbgoI4eycomD77UeHoyRfywoceAII5WE+AHPxMWVEhjCYkdzApYexsQfqpE6lNjKH2vCiKrWpgZXYxAWvM43AGxCImA8Nc2jdeVQ8Rsv7XDdF3RWVBCCFNlGFyWzJK7nY+ByYmMw8TGiHU+xOsIEJ5F6Xnj6SzjYYhhDCpgubioMh6zi1OlJ5P62rBqc26UE8+N2sSiADuPTeNAMCsplYsAzKpkqhR2Wz1z7a+KQMlp7n50QkLO8wOkWCYE6vTAZ5owCjvIBHETCWWgN76VPmK9/mOlflPLMXI1R71yrLS9CFuoMr29jUEmabmX7C9+CCR9ltEGsjZChXU5ISIvZHRMXjNQKZFq5K3YZVI8Q18BrmaBS6WEuUwhyaKisSvPPbN+dg8DjoxWiFjZHcnG7p/o+pmsi8nawnaiImG9h+/wWrfw2+WxM790HLBE8EOt/swNFT0Ss7SEwWURO0BV1nHTNDCJ8MR5zoQvls5dc8qdCwoywrokbgVAsESWQhDVfZhsZBiG1WpxjzBTbSaFwv20U/TLJNdSFDnPO19chbLmrAmlHY7eoKQS7tJVDHyzvQuUy4B4kFJTawapYeIpPj2UAhryotxgVGW9zvudvg0D7HZjTMEAv2C7nrybP2ftse2vdiB4EII6MM+1jh/uR4y3aQx/5+W6/nPhqtFQi+HQa0Ayl6WfOsgO3975vpfPphe/+HXESFm4B1KBnaSQDrdY8W9xPXzkjjU5ag0GRJWuN0pAehBw50uEak2yLUN2OpPyX0/5A5oY5FrhwRzNpne8an5P3cytuJ1zeyqjFb7URsZJwVsmcjHB5mF3h3KYJJ9sl9bHbvMNfrPhtUbEoDRGGSCAVXwnaLf1C0bwuFNz2ycwtsEZ2q3zrXr/vEOAiaYUjmA7ZsG+FREsdS/As="
end Pack
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Multiply the packed coefficients from both active populations.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
namespace Pack
proof_archive 1430 "fVTBbtpAEL3zFXP0YgfFlx4iUSkH2lsVReJUJWjBC15ivLC2sc2ph6pqr5X6B/2yfEnf7GJiECkXZoeZeTNv3pCoJRUqU4uSgjlNSdMdvX7/IyhYeotef/z2nrvxgOiTblQysibLKNBhLGhZ5dTQ+CNVuUaNTOeKfKHGFWnEoEyVsWpDpXxRM2tqCqa0Q8DhhCWpvkRz+PcbU+WlAC5RkHLIz29AayNqwpZef/1FFc54VAtjkwJVg7ks1HNwCFtBQ5KuibprhVqBMVy1y4wDoo888NsNIJF19MXOUftO0EuRGlvCExQ64eClzJCkQQfzRPMWgYXebMnkWUtffZXIZc3ULkpMGT1itARcSqtkxLRFb9xyDPPJ319kOdpUzuXQ+b01Nb9NrmYwI/4ZdlRUmxls94b9hHi53aKB47QjOOHTeWkN2EgbPGyN9lIsBdu8acb6pglj9E9mo1by/xVaSnnOhcn3CmxgQWAYfB6TheC+LylyW6Cq0PmK4iM+jyOThNEs/CfBLBSoMC+dXtaUnRSzgvXZmmorvDB0uA6z8e7Kerey7Va6o5UvI7w7vvCp5VIvtMpL5w9KuSpoKt4Cus2mcq9ows+TpH2Ht16pp5s4V9SagsTUeb+bDNIU15PiXkb8XnjrEpwY1xdMrwVLO0/gyPqzuCs4r5E63LNZUO0WN9Tp/VrfV3p7H7ErxJB7spTuGdKx6T+sg4OyphOC/6hGggrGYR0wUIN0VG9Dy6V7YhM9MXEhdx0Q4BPJkibd1h54a8HEKzP+8Iw/sTVyR0CloBO5Q50h7TjEkCN3w1UlbeL+CFgNgnbi/Mohqegkoah3p70TZhNYV66Xh/bjPgz+AQ=="
end Pack
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Check the requested root charge with a single coefficient and a mass bound.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
open Invoice.Fast (Sheet)
namespace Pack
proof_archive 1231 "jVTLbtswELz7K+ZIxYFQG4WBBnAPLdKe2kMaXxokAk2tJTqUqAdV20GPvfQD+gf9snxJl3q4chq0tQCL5M7ODjlLuZRsRRkKqe4pjpStHcQKJS7w+O1HAJHw6H1lmyLAxQT8uyJlq7hmiPBJ8OAEa1lTcLIy42mtZA5Bm41WmnLXRoSTSY1VgCTg2Qv/MPUS6wPTp/IL4RIih8YW5qgi5ZGebqdmmi/LQcmJlq5UIQ+tlE5DgJ4nGMdnT4M9Gf6t90g36AV0HjfKaZtzMKGcKmn0g86TfgM77dIW9xUPVFksX4P2UjkoMiay3WF10AQDsm6U8rVShvfiqh1uvLrIx86fGd32wI5dCE4WesomeGqxPsBmlMggCGUcw0c1xNbHT6Jt+Pd5tLAthPHAEWwy1LkcLBxFJ67vqaYoqOq6af1cPwnicSHrGh0kwRKuamjwN2uM04VhL9yBIWf4z3Zi5Pxu9mqBx+8/+72I2eKu7BgM85+xXP/nScXiZRt6p/cUh25n+RSO/tY6K2Bzc8CNF3r+xloTyjyOqIy81POYlI5pmPL7FtKBjgdkiAMyryE+ShfyjiJe8a9KJ6lD9Me6oQ0vt7KFGN/KrmlD2jMfE1M480IpnB/PW6XEt+/k9n7GBx5/Sokcz655/NZmReN4p7yVe29qj+0qPnFEKJutdU4xz0XZWM7j9RWYlmufupV4U9u8OUTGBf0l4LQr6asZXY+Scc1mBWOf8Dc/2A4uUTa6/7i0DF5e12FR/1Aw+QU="
end Pack
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Propose the two weighted tables for the small common populations.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
section
set_option Elab.async false
set_option maxHeartbeats 38000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
namespace Plan
open Lean
open Rated.Plan (Coefficients two)
open Invoice.Fast.Draft (Grid Mat up)
proof_archive 1626 "lVRBbtswELznFXupQUqRajKOgwqwD3VRIIcCRYGgh6IBGImMmSqUI1G2dO8X+sG+pEtRkp3EadMLRc1qh7uzI2ZSwb2w6VpmQFaQwKqQSulUS2MrCuQKDDTQQgoZBn///IVYBRb374sipx6DZAGXWVzWBrLiBCCXFnYO/OSZY1zSHzL7WpRZBVfgCBwpMVETtbTPuK8t2MKK3GVOEVRFCRq0gW/J7N13T+0/FftzyQ6WyyUQNp0FmlKYTCZA+DW+Rox2CVqBWE7BrqXZ83ebUARfhMX6PufCxBtRVXorYRWrOs+xY5KF+u0FNqzf4OoqKqWtSwOXZlvoVMYfRWXjD6VQNs6LnSx7esLm1wYCOGf8mvCwCVtKTzIUWokSqyiPCu1kdiLXg8zJAg+0uwJWiLmoQnk13MFiOepw61o53oIoOzpM6L5+sWSCyvFZgKPQ0R0N2YwGt8EtBQ/rkPnSjRTlXypv+9q3Y/Uv+WLtwH0rUG+AHO0gzYtKDj28xiMmZKNJHHw3wpEeA55GufQnJyspR6ldbQE8C24x2Dpe2nOhtRQs4ai5IAQVrB0Vrpjzevugey/mXvZNUQ0Cj7Zwvw2nAT8PSYMeD/DZRv2YqjWOqfrHmA4NNqrhRuLm17truBNW6H4F9YL7Fs84yBzHwub04GIg9WLB8Iht9wh7cUjvmRU8dkjYKT/8Cz7qYwEcoj5jS53YZDYNFOo8Dc/8hvkNQ4TxbsNOFXDgXofMqQrkYbyznguSuNvpmEOdx4rah55PCoUpdYMnMX7e+890RuPJxSP7NR3KEnPgPYe3Ax41B4Ydoqk37UNkngR9bUSc3nQe6Ae915ZgSpTSg+9f7mHTdzgF4gzWUVDkEP+VzZ5k3+wdjuGTPw=="
elab "commonBook " src:ident dst:ident q:num : command => do
  let name := `ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Invoice.Fast ++ src.getId
  let M : Grid := ⟨q.getNat,false,false,false,← Invoice.Fast.Draft.loadGrid name⟩
  let C ← Rated.Plan.build M
  Pair54.Split.proofTable dst.getId ((draft M.q C).toList.map Array.toList)
theorem position_range : pos 6 5 1 < 125 ∧ pos 6 1 5 < 125 := by decide +kernel
end Plan
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Certify the entries against the original small-population expressions.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
open Invoice.Fast (Sheet)
namespace Plan
proof_archive 951 "hVNNa9tAFLz7V8xRwraIW/AhRLnFUGJ6aJELLsXIq6dowdqNPuyuHAI9lJJeA/0HPfR36Zf07SoytknpSas3mjfzZp8SSrGWmw28BS7xMSOqfXgRDBrsIbjWfv/l4zIcADKFCS/QPv1Bw886I4UL0KYiBoF3aqeloGAWV3VApi5jUWMBj2lROJkef48Ji9zrCp4ZNsO9b+V8iEHCbsqtuoNX9MreEqfO1ImnmTSUBLEdQA25a7pV3Cy8PgPGpoMahpzZVJeCGBqbcdNB+zNWwSzVQaJnAe/jOlhTAc+FtsAhKfYmdL6WihIu2nOuFQo+L/3DN27AT7JWVFX/nNHN1T59QzTqgrOBR+HbN2h/PDtAjaDan7+nruDyKrB0ZhRC1OWWBhy2LimH0CqVZY6HAmeX+oiHI9lHeDd87r25fr6b2cu2DJwYYccZ19zdgY1gyhXqK0PhagVP4hqcJ8UW/5sUh4B1w/Qs3hFu7evhalZ2QGs3AltbIWPxKtNfYa46/QlToXO6i/2+w/yVDrcvtKanjc0JsZL5PbTaNPg8lzsKPsSJNIFbnBUVo07SMu0OhfsD9wviGvNeefaK8vxFWeAKds36v+BYnYz9fey6UbHS6YqXjlU7/mzwFw=="
end Plan
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
-- 2026-12-19, Kasimir. Substitute the verified small table only on its certified domain.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
open Mean Pair54.Row Finset
open Pair54.Flow (force)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000
set_option exponentiation.threshold 4096
namespace Y
open Invoice.Fast (Sheet)
namespace Plan
proof_archive 2368 "tVbNbtpAEL7nKeZoN8hSSIrUtOTQKE0PQarSkEhUBC32gjcYL9hLgNDcemgfoG9QqY/Qex8lT9KZXa9twGkiVU2E2Z/Zme/b+WZMwAfgMz/kAThTaMMhPHz57oLTgRZc4uxjyLlycXCayNkEDpswmMWwgCXcgQ/Nox0AMYDF7nL3Dh6+/YAGPHz9aea7vl6Zggp5DH0RReixbc/iQR6lHHw57osYw7cRwEwqHBEOjO/mpuhAJnwMer8Xyfk21hypk4LC2VspI5xYoNaU46gEFokhDoD1wEAucoqEcCzjbLO8hZfRX+L5VIwnIONoCZ+Mo9qQIeSkx6c1MehNZAq8m5PoJ5IFvYTFIwNPwI2FZ8DQ1rFMFezXYcDojlQy41AHa90sTBoH1SYWWshuOZyg/zNxy733Yhh6x5Rtb5iIgALYEM1qC/RvLdBlMojW6VocNRqc4gHiS1BqJxuEKWObyeiU9KWZ5zeNwDpZWPOsyAZCq7bZ4t5iigTu4cMf8eBKJkFKIZrVO+i4iqsJXBPxrRQ+EqydM0y1xyYsUdn4RopY0TCbD1hiZnIWBzhPR3xeK/JfXJEfSpk+qezN+wurxVyuqLJ23fVbfKrqquRtj3VpeRIJBW9eH5UN+kg04rU5Rx1RIRQV26v4DzdEgjf/TJkY8JhDZ00zlRTJ65pqHqGIRvFADGlxFXBfBFrzpOZ7d4M/yVyLzmSzoJGyMYdVnsJ7WHWKNnoPDsnxSqiYpymCwT1XM3LCGW58YCJ5eeCdsZh7KBnFoY30W1v0Tbu2zeryiXRajti3+UKV2m8yR0LaV55O/NZGoensaOOzlKeA8OZChVQUn7OP3v79y3ihi0vGWGyOJ+KIzFwIvT381LvaEJv9gvmqLPQtMXh7j/tM/tmn7gbneJfZiwiFUGglW9uvbynD/D1XH+Qn18Y6ynNPYc2n4Dh/Y+Yaqzyw49jCKOqi41pXJeZZP2zlVujQdUldlCsrz0mCrQtWbTT/H/p0LnB8LMeTGXU/fAWPcK2fFbJxxLUff+RNGIYgIH3ksaFoF8y9WsUP9W8PMsaCH2MoEQ9J6qbLRiItv7wvXJi68ALq13uvGroz9nHmtOnROLie4vc7scBzai7dojxIc7p6T0jtrS4wBXzHZk9D1m8JDUPHQb985w8="
end Plan
end Y
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening.First.Parts
