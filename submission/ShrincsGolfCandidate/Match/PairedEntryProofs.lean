import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.PairedEntryTheory
import ShrincsGolfCandidate.Match.PairedCard
import ShrincsGolfCandidate.Match.PairedEntryProposals
import ShrincsGolfCandidate.Match.PairedEntryAtlas
import ShrincsGolfCandidate.Match.PairedEntryCounts
import ShrincsGolfCandidate.Match.PairedGrossInvoice
set_option debug.skipKernelTC true
-- 2026-12-19, Kasimir. Measure a single target by the existing rank step, including equal diagonal leaves.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 625000
attribute [local instance 10] Classical.propDecidable
namespace Opening
open Live (population Pop)
variable {q k U : ℕ} {a : Marks q} {r s : Bool}
proof_archive 2111 "nVS9btswEN7zFDdKgWGkGQOkRQu4yNCfoEXQIXAJWj5ZgiVSIilZ3joUQbsVBbJ07jt076P4SXokZVl27DSJNfh45P183/2YBKXCHHSSxoZpww1CoOAMXkmZhRA0JH4spCGRk/iWq7mGkk41nT7IhZXPjoB+AhsDCjg0EBjFhc6srwZKqEM431yfAJmew2RJVgmvEUb2mMiCaZ5TcJ2lU2SpliQaPkNQITShMwwWCSp8L8gjGasFXPvHUqWzVIyBGxjRBTY8spJpsUmBLEcutoBdkbj6ekuS3ii3Ic7bJw5eENPpUhawuvlJ2l9r2EHlXbdcxBVlB+fP3R2ASaM5WtxXoFvsn2EOxxBDUMiiIo5SSdZ9dsKQ+Grt36Q1Di/SWTLUBgvnZU70Vkq8k5aYvhNO0e8w+3gP69AtMFt8h6ohVHAv2Dtwm//CbTzcddYAEdeoQTn57x9XY5/rIJJiymKeaRxsY2JYQjBZwhQjaoZwsLr5AdRKRYYndDVwKbNCyem4zVNhnAr0WBi5nakdgD2lhQcv2NrSpuMwDiqNL00/KRs25hFSzC5QnB11Zj0URlUPB/FsH4inQtgPwOVjI2bI4y5/n721GFlFG3JUDt10t/1h42jju4SFQ73Mcx/rvgzdA9LVTCXaKmwQG9+/xrJK650lEo67wd6Lj6jbYGO5rHHQW2njbhfMyKlpN83jtoGzoRWgZHFoIwQX1s23LzDZWA4gSriya8wNhaa7CThfq++/d+ZiEq63ikuzM+H0OZMTZ7RnpE8ftBQsQ54AainL93ozjncLlkshd5pHp3lBBtkSrnm/Z3S5KU1eZSwjl/QnYyakEDgjRWwsNcySWLZaOnU18QQxXR4siekXZdIvi6dri2ID9s1rO5S0fU4tZe087lTC0uqfHfevDH2TzsOau81iorXk0X5CqoHB6ZDGpkZtAXTxO0oWPJuzSLc3lzxVZEBNqfyzHQ6EeDIHvjcOMvEIHJTEARx0w/rf0T8="
end Opening
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Reverse the two targets while preserving the joint event.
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
proof_archive 950 "nVI9T8MwEN37Kx5bIkWowFYoA1JHBAJ1QlVk2qtiSGLXNkkDYkPMLPwWdn5KfwnnpCltgIXB8Xvnu3dfmdEcmTRGGQQaA1wqHTYXBkPs3WgcRhpHfPp8DiY9l5AylK2DYlfKKe2Etmrrm21D1GK3VQ+YP+S0dLjzUObxVFiyuMPJ8SnMPO2q20ykKZ7W6s8IEg8ba52sgVu52jwyd0Z10zD7/AAtxdSBlQ47/KjD+8w35KBbm1ZWOqlyBIYLOVMqDREIhufC3FssmFXMrrVyDAuGV6r05gHLAqm0jnIyMKggEJQJGbpgNWdEblPhiO0LFKGfXzvTv4K8V9t5IgrCyFNbCh1bOSN2D7gNyQ8i5MgKBTuaEje1yyMZNYFwGK2tbZqYFtE2TqSzsdJ159QwS+k8GkU+S40nXmJrkZtu2j/lj5lgt+0fU+AhsPuQ1Xefwn1bZVkstE6r5ov4O7mc3pOLFXOzs6Yxw9XLOyP7n901ujzVMSyvof9ruR2nqq6/WZGf8er1ra0vUwVt+f0QizpDnPS+AA=="
namespace Book
theorem gate_zero {l : Bool} (a : Marks q) (h : scope r (population a 0) (population a 1))
    {y : Spot} (hy : y ∈ zone r l) (v : Row q)
    (g : gated (gate r (label l)) (levels (direct a) (whereOn v)) = true) :
    ticket r U s a y v = 0 := by
  cases r
  · simp [gate,gated] at g
  cases l
  · simp [gate,gated,label] at g
  rw [only_low,mem_singleton] at hy
  subst y
  exact no_eight a v h (by simpa [gate,gated,label,Nat.beq_eq] using g)
end Book
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Condition the joint rank product and apply Cauchy inside each occupancy.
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
namespace Book
proof_archive 2010 "xVXNbtNAEL7nKeboraKq9BhkpCJFOSQVqCinKlgbZxNb3ew6u7aDW3FDqNy48Aa8A3ceJU/CzHpdB6eNQCoiPmQ8OzvzzTc/XoglZDw1FzkEBgbwWmvJIJiiuPv0DSXbKjmKl9zcWNjgW4Vv7zKdo5ih+FZnKJUoXektGQzCHkC6BJnaXChhwEAFHIJtIox4o6BkEEIGeSIU5Gl8I3K0mIJFmzMo4aSrrFAppBVw1lt40JeCq+eA7aAWa+fNow88KW30jPUQqzZi7WJHdlNwI+BO+kgfu5ESfLOxzgQ6CTKdFZLnqVaUH+soXjCGCADuGnToLCG5gt39PdxqRU7kk1S7y4eIkbH3cA6hOwaYp1L643OqxIrnDpvkcyHRO/N3Tv7CPlinxmgDhCg3XFlJRhVsqL6DEOYVOptXUcytsDBBzMf7Aa1//oCElwKujhgfxKLLDZS6nvTz6KJM29RRHdUPO3X3IYi1WpkLs2ruTuo62HSdgVayguua1T5x0U+X5AkmjXDVr3s00tgZpr8uJKq3M+fiIecRpkHMLR4jMJCixKaGYJEaEefA2T4hlFRuCuEcIi1mC9c+9KhPzqJbYTTykkBC4zGa+bwJvxP9DSVWzeEDrvERXN4NHMV3WIMuXlfGIbVBCzaYDsIpDeggtKyBftg6Yw+BEvAkr3UpZsBzGO5lCdfDWTfTMWnqw/3qTWZucdh0IZrFIf/J6vijOWu3CQGK1HPhcWScwe7L9zZTctwuBSyHAxwprYguh5cARL8/nX0X8yLGUv2vfdfuOJ9SmxDtuCP5njx+sLe5mj1VqKWWiwdz1OB+KCOTWAhfAf69dG22+/zVMyg2RVp2updR94kPHKfF2dTfCetZfZJsCJYFaTHQEyZUETeTZFiSYbD/IfKjhAucnUrBer8A"
end Book
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Bound each paired low-population coefficient by its two directed means.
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
def within (n : ℕ) (p : Pop) := ∀ j, p j ≤ n
theorem within_small {n : ℕ} (e : n ≤ 7) {p : Pop} (hp : within n p) : small p :=
  fun i => Nat.lt_succ_of_le ((hp i).trans e)
theorem within_mirror {n : ℕ} {p : Pop} (hp : within n p) : within n (mirror p) := by
  intro i
  fin_cases i
  · exact hp 2
  · exact hp 3
  · exact hp 0
  exact hp 1
namespace Book
variable {T : Data} {L : BatchRows} {l : Bool}
proof_archive 1623 "3VTNjtMwEL73KeaYQBWVPVaUA6BV0XYRWrEntLKcxCXWOrZrO/3hzGE5cuANeLI+CTNOmv7srorEjVZq6pn5Zr4Zz5dQCeNEDV6WgikBSRVgDHMZPHyGW/Dg4CKFZIrGJVeyvDEr8szQniieCwUqTQeAn4RjzDV39x4WiBB4GsFrsMY2igdpNHAYoaNChy+MFZTikffI8GqX2iLmk7GEpr8rGSqpT9EvT7CA8eOI3z78hA3+PsA3o6muGsaGrwXXdIqNcgyxsP3xO0IALuValBk2DYkzq/dCw8Xf8o2cEdmIdlDnUPtRRs4TyDeYx63gC1Zm5h6mIKBCdtT+KB0qU0SwZ9TPsGc6/MhDVnAfmG9qNGsvQoZ/WSmXd5hRrHkRgAxKUAjMG41dM5i8gVwqRQuA949ON1dopqIsBiTtyJmvucKBxPuL0SlUNh2UYg6WS/fO+ADJDK/oLQ9FRcuCzdGE0WIM9pesIcfD9vuv9OBaxxNk90EvjSxEdokNZM6YcDhDgh1MCV7Ac76kls4Zh5Pc87rhQZzwuO1Z+L3xeIWP6T21RJS7W6J+hQahk1Rh6lxqUf63suonu5dQFNC/SSfpF2kWE59Xz4lmdvjho4ViYkEy4NaqTUcymq3DMHRUfCngipLVDYmB4QP3o3s14hVOsWCrRNr6yPYJ734De910lsruRk8i1EZr8TWKkLUijMl0e+y/mKXl2jrSrs3WhgzvgAe46uUdU/tFw53wfZKkLfJsiZbUmaDudVFtKISmzAreFHjk2DQ+bJoFx7VHMn8A"
end Book
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Sum active pair costs on the finite domain of visitor counts.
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
proof_archive 585 "ZVE9T8MwEN37K97oqFEEElOkMjAw8SX4AZYbHOKS2MZxUroj1BnB3BV+ATs/Jb+Ec9LSoE6+O797793dvcxhjdK+BtNI0b18RPScK11Ljxtjkc4mQKNVm6hKPEiwvNFwAwYn6F7f+ojp6XGE2SnC9yIEzGERJa0oo4kvpHGyQiUrfqDGSCMoBV2Lbr3eGdJE/o6l8gXxawQrmK/ITWZ07V2TeeMo+/kGwZ1BQQlg5l4Qvtt8upjHLi+7zVfoDNr9BEllt1D5LDK/N3wlfFJ6XjdZxlWeB9wwg6ovPDXsVYbGMaMLgn9MFFss4kNCB1YQI1mKQ3dYK3Ymx1uaSxe0U5wZU9KKBIWXwj3WeKJsRdmdNZ7ClsJbswzltJ+pVLWXmtodVhBgy0I6ea3RRuPVMmtsUwqvjCbQEab4V6BL9mdno4Nx8GiYYCfBSxmq/c/kFw=="
namespace Book
proof_archive 753 "pVE9T91AEOz5FVPaiYWS9kkvUVLQQSIiKoROxuw9n7gv7s48mRqhVyaR0uSPpM9P8S/J3hnnAS2Vz7OzszuzVyTRdh35RFeoAlb47JyuUZ3xc7r/xa+4B1t+HrfhOuKG/yT/fXUe08NPpv5mZGTkm3epxmp9AAyGWovq1G0zXw4Wt1h/4AKQVHdNCQFniGjxjitvXoJjASUqrWIiS4ErI+PVtqdAX1itrg9STy6Q+W9CxMFkI/p1VlZly2n3gydOux3unCUer5t9WsuakinrQp8bfGnwTtkUUXnnB90m5Wyx+RbPgPd1A9+qcNqmIv8o6YtvzynicmTpqIyHs3rE+TK+WdqaI2UjpUP2LcygL5jeOXsrQh85bIQtznOpc8bkWiCp2MoM2Q1nKnU5zQiR+R/F83l5zDGfsZkevs8HzVNEUJs+PcFY74n6jM36y9ln5WUduhFR2Y0m4aQwfD+Bij+X5cjl9HXW+/undOQlPqVGSeFdzBvnGucbHIck0D8K72mWNqhO6DCOxqCvmzsKbk7nHw=="
end Book
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Read the support of a verified sparse row without carry assumptions.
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
namespace Book
proof_archive 1499 "jVTNTttAEL7zFHOpZINlIFIrFCWtQqGKRNpDxS0Kq429thfWa9deh6SUQ3+E6K2t1DM99NC+lp+kM+tgCKWoiRLtzM7PN9/MrElEVogUypwXpWBlypWCs0Powh43/BzORnjc5SZIXmenJcpzSOAEKtTWn76fgzPE04wrGdI9HMIICjhx1wA/jsC7LejB3AUnqT+8R7EMslygCYYhJcWpoP78E+YbqOg2fg0YG2qZzvXLKrV2naPtzhPo9mG6QOOEzwTskziSpfERPBNvmCkq4ac5gSN/AZTcxUSOtUpFygquY7IpwJkuIEtFzF1CXUr0y7RawHg3y5TPdXgd0XvFjT9VAuUJcAP7aC7mPMCT31kzSyJTnuciZAT3bIDVHS5ycQ7jQRg+z9L0ZaYzGcJgAo7CS4JDPCIVccMo1BffYNAyoXyMB3FTfh/qy68g0fCF1KB8JXRsEg9isouFAem2xEgdVoGRGdrBqTQJqt6Blgr6T22NVg4yXQJHC5mg3mYsTmHckMRzRveelTB9I8lkYu0sT2PEYa8qLWdYchBMWh7EPCfuCPedUpvSmnvM/a+qHOr0jnt0XRs8gsfbHXe9lTet/N8Vw7hJOXmo9MakrTJIaEzAcfimzdXr9cBBVOsOX8JxXdgAhkWwNgaNSZnIyIxEZGhYHiLMy7NTllbKwx8ynKY3DC5XUmf6rSiyvwYmQVGtrgVqj5sxurWAIzkT/r4O/UgKFQKiR/2SfBeO0fsHbLnkdvnxnjassI91Hq/u3gE6OPc38E6fehbjTuuOZIlIagHKsCxiuFf0b3D7kR+U7OTE3X5UaQyCTWxnvNEw0hHXIVJJ9kJFqGQuPGt6YfENKd+tncSGhzf9aBa9nXcZMoztyfB6xYdtU+uLLzCcLCeXdj7xDb4hpUWML0goAhkKov1mjCiht0q/xcCW3wObQ6DPdEHbhQFhDyVEi7BE+7wQIfgG2Sm4VbuMmBa4+6RKLEN7UF/9kl4i66vf7tof"
end Book
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Bound finite sums by positive contributions from the listed cells.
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
namespace Book
proof_archive 2134 "lVXBbtw2EL37K6YHAySycG23CQwnTuHEKALHDYLAQA6GIdBaSmItkYxErdfZGkiCIHCPLdBLLrn00HxB7v0UfUlnSGpXu4aLxAZ2SQ5n5vG9mdmxzKDVVqTnwFqYwC507//i+PXcWNjdWwP47qQdTdZ3RpPvd/znvR/Xd07XXCFNLavom8hXMLPB6wpYQcumEmUJlsMsRkWDxNVk/e7WNuyBNY1yymi6sot5YI7DwiZHKHgFEcDZJRoLMZG0wchby9vt5e0PaxQnM+V4kUA4kHictVpOHfxKS6WTVDSy8bt/v0CdlWGRFkLnEkHu+PxbHpipZC6W7USGv7G9dGNuJpa8nQAF6xipblKhYbaPNBxfWnkFJ/vj8WNTVb8YbdQY9k+BHaHxkXBp8cJcNBxYTXtjSu4TsSkUcN7LxPKoVPfhT9jnQbDu+g9o8fMaag+GTe8Ud7b4CBhrrKgbCUdQQ4jT8o1KWKKGCH8IOVZBUAGLgfONpq3mUhP2pJQwO8akB8KJK5gtgcX9AB3K/YTkFqUakxWOfd7z+A4qhU14AFN8RdG9e0sVkxorA7SVp3XvP9I1Ouqu34AdoWv3+98I18ZwxeuFDVO2w0daFGLTx8nDui84Ysp6pqxR2jWeKiSKrlF4r9YiTj4vx1I6qM0F7VcpjdaM2qlXSeHqZ6VRS/RBykupc1eQXDBnm/XGHL0Vj2EK5agfPBP860L6l6kMEbSgfAmigNq/SZaIdLNvGK2/MXQknTBZH7xP5mSijdYy9xphtFImoaN8oiM7TOSHw03We01gzv6tdUwGNVrCEWSJ+Q7ogFWySmKCBBKsc4vzwV86u4zNfxjq82ax+Gs0Fi7gBCvLwuFpBCenInWAbdG/mFqnxQzYPCunKpwizQn9L/C9XNRNEqbkE5Dgm4AdYHWGiXLmBIrQffpHjQrVffo8cMIkr2VtMOpLZHYwRw8XSZ7i27I4S1U/SxfTml0oV+AUDPmZbz1qbkLB4YAjuz5WLXFWShLUoQoN/JTgZaXzkm4n+GJg2e5eIAEfuyoNj7Sxr6Fp2YP088KjcjWwZ8JtlA4zpmmisiwcElv49w1IAzJPCw+oVmTiIXOr1QTBhNCNwuI5QdfRU6qDmInRQ2LoI8s3+rR0A+uGrCmO9hFNkYHbwGtAyk03nMtWjune7c5q4Bx/em6baez/RgKP05RlvQQ9FOpt+YoQNLZE7h7cf4i/nnXj4LfYC6HX51scAMnafw=="
end Book
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Sum the common opening prices from the verified coefficient support.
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
namespace Book
variable {T : Data} {L : BatchRows} {l : Bool}
proof_archive 1563 "hVSxbtswEN39FbdFagUhzRg0DdAWQQqkRRE0U2AIjERZhCmSoWg7ydShCJwtLdClc/6hez9FX9I7UrItJ0HsQeTx+O7evTu6imvLa2hyJnmR4UdBdAL78J65vDrViyaGyNJeaxmPAH/RFVQwhQKN7Y/feDzB1VdtoL39FSz73s9jnYCF4B+VMwUGDt7BkbjiRTpnEjHwsoljOPA3YHi0BTBB4AO4uEbXRtQGtJLXcE5OSc2MoexndbJCSL4wl+ascZ1ZNdyluMwKMR+PXMfbMGEzpYij7FlCdLbi1qyNDJefmZ02cIk7E0j3ZHehvXvwaKfMcSC0M2iAIeM+aX7FcgeUgdJK8QlQQa4ho5LMas7Upn2OVg8sHO/tUT2Tq7UT+ZQ7Sj1b/+Pn7DFIntlSjgpe+ix58ZTMGyWgmj8vMOk1kCeS7IJLoJsrnSnOB9047yS9m4FXQIoP6o/KSQ5R5TBMKVwD33ztLOwh2jEaUU1RUJJ4QlirYF1DDpXhuNuFt2C0mUnmhFYowy4eEKEm14bkiR6dDgxveuhyQP0P+j3f9+FGReZ2+R1MAgvhKqG2g73eCgUBoqQvNtET4xF6rF3+xH5pl0u40cr3WAIsz7lxqKbt+q0kl7uHR/MUWb34yBXsvUwdNSriDgAJde0SRHz58saY2gWc9wn6KQxQSXt7v/ngjMmVlwI5YZc6y1QDh1mYf+qMY+DYOlnorGz9goQej9GXsv33twehEUMg/EDoxcq342HmOVVsjnBmh7KMal5nRguFTUdQaU3O3o1ypzxDKJy8sTeHIfaTiCHoo8tuJtFQOq8/gezEoXLDSUQxU0+wK+/TQFZMcBiiXNcXyMdPB+6Psb7cz1BAHxSBKoA0rIaOgX8iz/sRTCqTfFJzLXKeHuGbmFqtXcYvu+fS72641evnczz6Dw=="
end Book
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Discharge the small shared opening tariff by two projected factors.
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
namespace Book
variable {T : Data} {L : BatchRows} {l : Bool}
proof_archive 1110 "hVPNbtNAEL7nKeZoVxFqy60iIBBCPRSpAnKqKmtjj+2F9e52d9MknDigKtwAiTfgyfwkzKyd2CmgZBVlZmfnm5/vS4ElLEyoISnhAl46FCkklsxrY1O4mEHJ7mm8PEvhpPPPo/80nYQajcMGcme8zzwqCjvKfmWMojdzMtuvv8jyw6Ug861wnzzcpQdlN2S+tyZQ3QnQJ4KCgw0VLWEOno6gMwOR52gDFhScx8skzlCm9JZ6Xmwo32EpNcKyQaGz3OjKQbnUcA+z5/AiowdeNhaMVhu4WaGsasKbMsxUSR9Qo8vw7pbe4VrkAZqlynbf3DQNZN2ZFP0Gr53MEZIrHlSEvH5nVj7lbahh9DXU+41UnQXtw8/xLy+dilohHc13BZzPaQk3b7n56hEj1ZiRf1GSKeqrDlSvlMHDh7gzF1Mu6fJeKFlwtxTheokSC1SgCItZeMQXkncKz8Aau1QiSKNp/dwNT+ZzY5Eh/ooeXJztoEfkF8cXk9SaQ9svIOHjlLpov/0mYZDTw9XVOB4j8c0bucbiCc0JBcNzwk5j7fYHaabdbuGz0dy6mv5XdwQVc2AEmDizeo0azo/PTFQlxUnRzx4bHnTTEX0co0r3Ah/pd+D6dlB+JyEmn7i/pHQyetV2Wsr2fwW3gpv24Xs/F0n8UPcKWfZxv5Sdjg3dG12m7tzJHw=="
end Book
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Use the shared passive transfers for both second-opening tariffs.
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
abbrev Amount := ℕ → ℕ → ℕ
namespace Rounded
open Invoice.Fast (Sheet)
proof_archive 1156 "nVSxbtswEN39FW+UAMEI2i1AahQoAnQo0DZbgpagpVNMWyYtknLszl36AZ2zdGh/y1/SO8mS6yRukULLkXd87949UgWVsKT9VbNEUuMcu6/fUyTXHF3NiCLHOQpsMO9z5xcj4K1dO5PT+FKHOPbORSRvTJg7Y+N4qvMFkrKxMFjg4hXyygV677keNa4ZS/Y/40UKgT7DPB0V3Eb57C4eUmr/B8uA3oKLxg+Ni/Q3/B4brz3pjqKTMRcZl2ZDxXitq33kLIP1sxNKgTCiJs7IeVoid2vySkpOsTIL3mm/CKiZl/nAh2z0rgqIvmGCdngfdWxVpdAdZSdFSJOVWzWVjsZZTvJMjzdepjIrTLeMbQS4VaN45ak0rGB3/7OTYy0UVDZRu/tfkr7DzcCU7WVmj3xXVGehzjqIwjXTij4dwCtS0WsbMFFIupqlsw7DqoUINVSaHk4d2arcQvoaPjFkg60YMhEZwSxXcLba4ibMTBmzYWDZF/JO6aJ4qkHa6DxKf76sHvhVnrZr7/BwUVrDwh3Rau8Wnz141Vfvvv14+vKUj+/OYNb/zEI860WfFMmkir1+jsKzVsI/dR6/yVvNjJ4K1V2s7o8gwfCUukQ6+g0="
end Rounded
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Form integer conditional means and both hit-weight ratios from the opening laws.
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
namespace Rounded
proof_archive 1833 "rVPNbhMxEL7nKea4btKoKT1VBEShHBFC6qmKVk48m/X+2MG726atKnFAFdwQEhfOHHiuPAlje+PdlBY4oBxirz3fzPdjgQlwgxwiBcew+fiNQbSk1YtSN6pmcDwdALyWaxRjo4uCrg0nDJJGgYTps/sn+9KVSzaoU9QGS4cdFwg3CoRvcAs3iW1AB7Tset1SI4Aotbc+fSD4bARymMHm8w9QsLn7Con96Pa+7QUvCNT2g4zRqA6gNpKrJXVUdP+3u46qgqUlBvMrqjCYSIXtrWa1QhM7Op5i2mN57zCDNLOHz2NCwTVf1JC6AaP5FegSl5wNBKlb6AUvTqRV6CxIXIGh9YnWBW1yWMP8b+ovjF6B4Sp/harlEa2H860XbhR7/FJXNZyBbeBx7dkeeJGCLWGoWOePzXWTbw2LUrvMpxNy5if9HzLvlYUX29qeq30Of3CVxv93X6umfEf0dqg9YHCndv9iz+9GJboQnQBdBAqMa1KwIkch2ga7UQIJtkr1JRzA0+AAeSxwIQUy6hpbluYSztshZ/8tVym/QEASr6+Zo+Ij1vbd3H1pwcqmmIU8RrSjxxfbP53ESiuFS/qQ1NYRKzqNH1lKb42ex0pBvPtjbOwk8SY+iGbkMq09iI2ezZNXnjJj0f1YHpr5F1HJa6QKKELUiJGklwIUTwo3LY1fTgCLCuHJNmNu1zs+8l8mhw5XNSUaXmuzCx7599FCuCc1OTg82ou6lpnHUftyP2Mw9BMShoMVqHQplQeWHY5HkcNJeFW2LMb3bdapfhSQYArRtVZuzcYLbkRIpPP49LEi4pCPbVprqZXVtf3C51gQVB+rTSQMczQKbbKlqo12REJOdvFiO9PodBYoBA0tjz/J6CPRSW6vdje+M5o90/QCRP+kZVzJcgVaFVdwHgBGb3hNXChBXIhuQ2EbtbKOPJ6Nt9KmjKk0jN3zyA3e2QRR3z/ZTXeJLrkyTLUFhfNexchfmw1+AQ=="
end Rounded
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Normalize both existing diagonal opening tables to the common cost denominator.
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
namespace Rounded
open Live.High
open Live.High.Up (Table)
proof_archive 2356 "lVXNjtRGEL7zFHW0JcvZsRIiDRgk0KI9EISiTPaAFqvH7plprd3t7W57dm45oCi5ceHChQsHeALuPMo8CVXtHo89WAm7q133X1V99dVX3VLJXFV1Y9my5FDwFbBbYSDQMIcnSpUhBAu4wcn+zTscm+Nyi8M/yCqEeXoPQKxAg91wCU9ZvuExK1omc47GMwi6pbUWBSwgARNCiya8NPy702d+xVimbYLnCFQjhR2FDGocv1Q1BYdn4pYXcctKP7JbRYfxzJk7OXP/kzC8h/iU5pVLMuM3d80TMUNHkAY6bqCFFJ6rnJWxVlu3htlBYBstXyjQmCcBXO7QMmeGoyGOvn4BvYVX5CgSq0zytQsWrxgSgtPM6oZHnY8oV7LI3E7kwtPPiDOXx3KHxctFwRFtcIb/ngkJs19Cx8pDmP0cjmjN1PXRW4/fefqTAC8wcUsDrBRxlDomYyFL0KsyvELbDWs5nGOkzm/FLH7M78jCRLUDVMcCqZrd7ySCX1f8+4gr8UBOz5juiEs9RBGlQLT0dAJ+so7TDaLoLN060mtEVYOS5Q5eHcFEG2KbnFz5kJ258TN+y3JrDhaabR1NnradpNnVDwRwgK+GPj1FS61YQV5wb1j/WhlidVRwp4D/q/Nsss7nFHuamzHwER0TW4NECO4PyWTWyUTD/sOnHmu02X/4jKI5dJ9BR7zIjOX1SQdO9B/D4W9MXxu4wdnlaTc+Fy2PL8R6Ezt3C5RNMuy/oFZ1UzIrlASGU3eTXIaQ+gLd1X5Rx5qzglz8BMnrX5NekH1DHK37qnSHDlcAPHzwyFPjpTBGQQSfR1NrhWhxkFVNmQnZRvu/30JTcSbdisazluql+UpI7ndQTmsNq0ZCAekjeJz5kGTBjFE5WQxKTwRF/Y0a9Tdq5DOnL50x3QVCEE5Q0RT/ohfMxpixRYFvjxO1wiHFlEpXmWyq8aWsru8qCcMq6oaXGl8DB2kokuCCHPzzFyyPNhHkG6bX3F3i2P64twTnZf/vx+6puRzVfRke1LbWTNrejuGvszsjSy+oycdo9GaMnbPukRouzE4XkjDsZeaLGzgomQvf4fFYMrgIY4ubpqu1k2VJ5scGJpIX85Ta18xTat7reZpQD8/TgfQnFes5dk1ObwEGDJxUj4izEi866pZLr7VBw0f+6R3oNCDBlJw0g+rIpJL4InZqRuCEAm9IYUUr7A6r6MiGIJnv37wPsQFDny51iMt4IObvNDsl7P/Q6UHLI71+Aw=="
end Rounded
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Certify weighted Cauchy costs by separate single-side tables.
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
namespace Rounded
proof_archive 2205 "lVXLbtNAFN3nK+7SU6JQuqwIiC6Sogp2XaFijZ3xo7VnHD9Sm6oSC4TCDhZsWPNl+RLunfE7aQBZlmfmPubcM+eOV8KDexH6QS5WYKUQwTlcKBUxsCSEcAslLuy+/GRwPp8ALMJSrGZuqhKwVkKqOJQ8VymE5F/EItUzSmOiT8AqT0rGJnkgVCridi9b3R3f7qHSo1+PuCuAleDsFHbffkOFvgHOKj0zgDY8qkdKCigRrI6qPp4hglsVSiyuA/W8RoGTQynyewVWy0kXRmnn4FSYOuAbAVca0ksY8EAu73k+ywrXtROVgY3u6T182H39Di1DtlhPaaEXSkvZ+oa8hYeAIRJ2nnKZIdHhxsYZfZRnSyWl8O2U8Blu4iIiO31G9r4NAnzw2EyRUoINNkMuCa3Ls7wOpEWT9oABXjflmCwrVTiRmNImrorjJjlxSdmnZpq5HJ0aRg+WiCOELta4AWuypKqQKzyBK51rsC9uMO1GRAy+0xYwVTuS5x5GPOVzlBe7maywBUSWhzHPBVjXjQCtDAb6LMFpTT6O3sSIL6/7IlJY40UYRXANFHcG5G55hZHO/BUMBGWVzxymLZgKP70GaZDoBvkHMPqsHjwClAr+OMRmBZLctp9pk2ndQJ7e0Zxx0Ddrw5Nd1SCteyswLUSoqGQC5D3dTi2/hp5I+/tj8qhm42DNQon3iIe1kicKAIhLWz89NinC7j1UMKmFKtOq2aMVhT+8d/oct4sch+94epfBGmcNu03thscRA1aikiLieagkcDhlo4UXDPlp7o/6QjAZUPbUE6Lkbg5ZETf9RgVXptxsXfBUY+8Vu19bwkOk7hLRYqoQrygO82aIerPaqhvR+J1sFrAcCMd7Sjho8/dtfl9Ui/9Q1aLWv4lc9iP945HLgR532x/0S9hu4RNZ8VSmgP+pjNRUAZVKh5QjJQ6l1DFwWKxv5UaFrpgt8C7BW0jltTMc0PHfT30BJ208QC9BvpfAGSdwKMGSsYFw9uDVAuJJElXQ3J24nKTo1qnNWPAe7NRmaYbsWsmXCAeJYrP6Uu7+HZNB8eOmswHVEizYUQ8fgiUb5enp2YHu4m/+TZM/"
end Rounded
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Certify the common low residue at the second opening by exchanging the two hit counts.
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
namespace Rounded
open Invoice.Fast (Sheet)
proof_archive 1644 "rVRLbtswEN37FLOkYsNougqMugXaInB3LYJsEgQEZY0j2hIpU5Q/KborCnTXTW7Qk+UkHZL6WQmQTSHApobzeTPznhJcQbnBPbBrmMHTz8cIWAmWzh+1zujlAEeIQYGEdeMwm48AvqidlkucXorSTo3WFpgRavNJlxaugVKYCuEtuHAXega9W9vcusRrkNHIpqgN5h4K1xtgCyomllbuEATMm2NMgDoghAKAIb3J8Rqefv+FQhdVJqzUiqLewPjUcE7QfcxaS2WzY8BJF7GH6BJcygMm053IPNzPqLw/VfEzCv7stEo0MJyfGuKhR+w8qJ6bI8RHKmD2cOvyT57NlOP2jhxSQb2n1Od6LId9xsM+KX+bOeQWScKXOs8nT7/+1JPkpXxA/76Y9Cx3PgYPZAKksygKGlMYisdTGMJXQ6bocJNXmQsMYaweLi+3sPBzxWhqaZolMHLkGXL6C6trKOE23nKGTaUyYFZEPoyGPvaZTxp1ub4aHXOlgNPj/XjzUKKANdxG0Sgh4qO8T63nJNu27L+h01WKaKNXNbGE5EQTocTS6KKhDzBhUFDE+BjBqgoymr/3kHuU6ovsDJhCYa6qHLZw42sE89DqhNMpx/fyinT6rfWxezgEu6xXcBEgfKu0xaZc9KKtUxDRstZKp6FwsntNKm1H7WJ9WO0O/0VQHk1fUILE42oSwdvajqUGV1IhEA0DKT/whhpGVyrBhHad6j2p6l27xPgICS5lQnzsWuJRl80tmZjdbhhpx5S5htLObdKdQp5EV3HmdfiCkjq1cL3iSiuF99z4nljznWwUNqB3y4oHrbCew8y/hAX7nzl8v/jRzgwPFprZ+agc8xjNhP7o06DuM7RaOXClzAvQir4Lt3LFC106HU6s3guThAHv0IRcYWgw3qBRmI3+AQ=="
end Rounded
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Choose the verified second-opening table according to the owner tag.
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
namespace Rounded
open Invoice.Fast (Sheet)
open Book
proof_archive 1958 "nVXNbtNAEL73KeZoi6hqjeAQESGgQpUQEiSNKrWqVmt7jJdsvOnupmm4wqEcOXDuBQl4Au48Sp6E2V3bqdtQSmUpWc/OzPfNr3MsICuVyBCiMfRh9elrDJGh03OlZAz9wRaAKGAMA9h9DLbECjJV5WCAW8nNKAn/wwRQGgwvh8lWTn4LnlmlDUSnreMjOo1KREtn2YJEGeSNSh+eTdW8sgHZQ0mIKuR6NJ/CKRwBKZNJ0RUEQMT/R9PIb2K9nSuLV9DMAnEGVs/RIw95uI0DNmVFaZx6fFZVd6Qg4H1Lg+ABdmD1+VsIwiFLaLUGkC4dQ27oTtLp9y/Ac0ov5Vg7xJqp06bbcPVSnGO+TZcMWJeimtyX4gZyjnOAOuOyPqnK5ymUv6Me3xZMps5QMwppYzwSmS5kG0noWkagIu/27jqIQHp18REOgmyyvcct70EhrCHZmNrYFzUhpe/gfQ3Vwl1F9VSQSlwX3ttLnqIEuY4jXbIQSkkQYUxCTGaeGgtjTyFoGH9uw11d/mA9j8k8HwpeFALzYdLLSswm7gRydfnTm91uM2ptRq2NXsBxiKInClbhOyhPtjqOFiLH4Cea9AdJ7BNSQpQuIceMLuMW4LAFOKwB3MQZPsUXKOVfx25zXaJzSOHqGLr5C62TaTWDSKvFHm2aBEiR1FNlyzfaL6kbZZFOZ0O3xeu5bFn6zr8DPdoI8JrrCbmLffIjJMkOPIGZms0lt0JVwGGHVF3Vu8IHndddPyCP1r34BZb0ewEf3JCECHpAUZu6FZdejyCvzFrUcUl16goexvG9jHy5aZHTQyS9i+uTbBeKctNW2Xl2RrLBu5GPbvDxXVg0k6RSy0XlOvOgV9rePjWZu+sMegNe8jOEV5R7k6lZncd/k/FIYMR0xuHYW57A3IiKJsPNCxbCLS5fDGZQFkwilBb2ydqhMf9EzZpnzRPXMuqutSzetppXBp6yehTb1cjM6cm1La3pk5dj3jQ+mynTuHbb+w8="
end Rounded
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Use sparse joint prices for small common populations and factored Cauchy bounds above them.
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
namespace Rounded
open Invoice.Fast (Sheet)
proof_archive 2008 "rVTNjtMwEL73KeaY0KpqqbhUFAQrrcoBCVjtpatV5DbuxtrEbmP3j+Muh+6RA2+AxHvlSZhx6vxRukXikMQZfzPzeebzhHwOodCGSQPeEoaQffvhgzfB1VXEucH1dWHVuHqvVIzLLUxhBqHbGo5aAFwbkTDD4Ro0mHTFYc5izYGw3pylV6sEljAhP78Vlok/MZGek9xU0+8wqPyDwge5VmLGu5dMm26qFB7KnY4yEzFyJbcXUN8xLmDOjW3Y7j+R4uIuMhdKlxwMVLHtWiGOYiylqTLRREmuz2LD0HcIH1l6r2F5YOJl++8YNNvv4SsGyptErw7MUqUPXdshErGSs/TzSmE/iZK3UItVzIxQEhi89BuGge8/5zVtek3J63BWZOtDG0McY2hlVKcIXsKZzH9IW19YntEH5v99b1pJ1zIRVylPbKcDdX9GUfMTjvGXzYxYcwwzcksM7UXZwwNu1s+MkEbp8jAIfmyCB03wABtn4WXvJ+URIHv6CZdiy8PumsWHldko64EprIZLPdU71mu2sN/sTq9p6PuHyHCGHFBxMCUppRu4Keh3iFMnZ8rCsENNDuwF6ehVEmgh72JulOxQLen1eEsh+FygGNAhiHmAH/CsD7VtjOcLIPDhbYBILZIFKBnv4IZEUA/Dt9isYkwFC7pu48OQqg4oG65pyLuGxkBKMpSoumGm1jwN0HzSZi+0Zgl/d+acOTl5xRx68BoHRrb/Bdt2LoxXgAqXNskFj2NdKoEuhgvTPgIoxzaNHqwb/dbEpO2uQ7ib5M5z8jZVBlR1PB1VuUYpsedUXlTRkfs3nZ+hXpeBNKQXsTD4lXxrIILRG0uDUIWob60pF1tVskWhqT6VVjCIun18iMcRTN6NElQI2Q0uV6t0Hrun9Rs="
end Rounded
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. A missing direct target contributes zero below sixteen active visitors.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross
open Mean Pair54.Row Finset
noncomputable section
set_option Elab.async false
set_option exponentiation.threshold 4096
set_option maxHeartbeats 430000
attribute [local instance 10] Classical.propDecidable
namespace Opening
open Live (population portion accepts)
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
proof_archive 949 "hVI9b9swEN39K94oA4IRF22HNE7QIYWHFCgadAoMgRZPFh2JlElKsvuxFh37L9Khe/f8lPySnijZcQIUFUCIfLx7fPfuJGUolXNKrxAJnOK9sLcOmzFOZ6hMVRfCK6MhcIIZr4cfd0/hKc4wfT3yORlLJcTSkfb4smaqd0pj+uoborw7rSeNKLrgl2NGWkasqbW8Gi5mCDjDezliPAJ/kWTsSjU0uRZlVRA2WLM6VmGDhE9wWLMQGfSx6uWO83LREC4Rde9cF8b3Ofe/RZpS5d1RVnvIAZT21qA9CYdAMe9uw+tztconpiJNMhFFAS4qn0z3wbbFTd7GjMSfyZpESLmA8JiHW9qK1HP4i4k2PllRgJ0qKxhd7HAz1BLXJQkdX8YqSzJROIpdXSap0c4nHWtPLVWzOPitTeJVekv+uXeItl3plfG8bXj70bShrUHQkGODDwJbNE/cS4UjB8u7+z+htD4+rh299TELkoO+h+8/kYmUEtosjiodpiBa7iApVZLGsBlbhmSEf/B5W/d0BYlsoPsv2ZELlVXGPjOBp/XX4bRkH5woiQM+WFPtnejzeiP4LSwRgo7d6ASHsEGWpUxpQtcb2oTGIKs1dkgwO8fFvsaVFdrvU3pHc7TK5/z7yuvszfnxDDx2Mu/7XNZFzKvvfJiMfhQWo78="
end Opening
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross
-- 2026-12-19, Kasimir. Certify both second-opening costs for a common parent.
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
namespace Rounded
open Invoice.Fast (Card Sheet)
open Live.High.Up (Table)
proof_archive 2096 "vVXNbtNAEL73KeZoq62VAuJQESSoWoFUpEjQS6potbbXsVV7N9ldpymIGwd4AM69IAGvlSfh27Wd4PQHkFCVg3dm52fnm28mqcjI8piCOR3S6tPXkIIxTm9zISzOWcmnEF8qVYb4vuNxKehwSFktaUkxJTR8vkMUHHGdRhUvJM1pHEZJrpQR5L1X1z+We4PV9U9nvmNzobSoXE6mLvrJXuFsLJdpIaeIc0YjXmiRRtBpeyOHyjKhQyRHerN+Y//FAcfxDdcXhuZ4vzdOcq6ngqyuBVIY/Dh+3m/olCGtvnyjWhZI6ZBBMl8Ios3UrC65LZQkHjoY4iuEzPlC0LETUQHihVGsbI6IwIgBHxqE/QTw0Zd0/louVJGIFiwm5hPilo5xK5Y8cacOLBdvrKQw/xGyETxHWs2EvsOMPqQwOYHyyUcKcpy1aItPUU/s8IAy9XAdrBthN+AbXok2Swf+TBdKb7C3LhB5O0TxFkRTzaW91WZAuxss0JbN9eEQzomqKiWZVZaXlNOscQoyrlmiFih0TK5BDjfYKYYLGvWFpoqkdA3Z9vEykwKGjhP8pioOd6SSeMastn5SUkyXEWV2pIy9a8TO1lpDfzluRQZpCDhWn79D+4wOnhK4IqERpRG+CL4sTAfiHBVscbmJtushenHJr/yVw7O5COb7y/14PwnXHHRlPCj9tuG4bZZLgdkzfxzjdQu6Iu+dZywIiQWxRdXb47N2ll2evS7NBEozKwuLrxRLS6JpW2MKrjWhg6iQJYlw76RYArP3QqtJt0564zbwqVsaFG6jeE8sVp2V8Jbel4EqDGu2C3HqPE6LhYg2ZbJScQxv+2h/6TQ+hqkrhjIWLFO19qvotLUzubqk+f7vaNGgLx70xUdgZ0/xGNCSqsSUt9XyNJ2sN13QW3Bu4kZAIIBLKpIiBdYOfxZGFqsBVIYzqmX4NGRyXHee62ZxLF7mKd8FbHvebiXH+ObGW4dbNM/qsnxQov8Tx084ZvxedjuDO+ltimrGScnyis5d1sib4++HOfgmVBtXYzfuTTPamGDOLw=="
end Rounded
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Combine exact coincident leaves with the separate common-population bounds.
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
namespace Rounded
open Invoice.Fast (Card Sheet)
proof_archive 900 "dVNNj9MwEL33V7xjrJaoBYlDRTmAtNoLUiXUS9EqcpLpOpDaWcdtkx53EYIbF857QWL5W/kljBuX1UZwsScz7735crTRmdlWOyfTkpDTBrWSlnJEN5ij+/xDIFqz9V4RObZXf701HNtvjCn5o0GLIzLk5/B8MQKKDUcWU3Rff6EdH1/NXgq2HxC1wdkEp1OkMQWVNTENeCddpiiPt/2NFXy2NR7TjCEPssUNO/tgw6rjo2BA1PibQSOWNZa2oaXEfHrayyXbtZM6L/Q1K62wlAXjYvZZh+ittL6CQvssIjabDVlxKi9aMnNpTUX2PzBEiiGWSukKozGDRDqY2fwkVZLcUx16YBAuJA8B3befuCgaLmYvy2C5gzlROH/Y0WP3UWWqXUgmMRVPHOnQIbmgZxgggjYGyOdD6gvht4u0ZUKmpL4mVLYwFs7u6J+NJIw0qfMj6u4fVDlRdqK621t/3HX3v73ceeMfTaG5M8UUe8CHvtFJ9+U70/xprzhSV2Xh+NbUOBAWr0+1e7w2SV8MTfqhHcmaqyDWe2Seewc1MuO5pcaptdFU+9exxiWWULyUxG7KUyeJiJ2VukbEvIQDfCE6V5uZPT8BT1MeHV6Hf5m9XFgO/2Fbnt1ZWMQz+P79cSfE6A8="
end Rounded
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Compensate uncommon high first-residue populations with a scaled Cauchy estimate.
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
namespace Rounded
open Invoice.Fast (Card Sheet)
open Live.High.Up (Table)
proof_archive 2074 "xVVNb9NAEL33V8zRjiyL9tBDICBRtSoHUARUSK2KtXbWiRV7195dp4kQN4TgxoVzL0iAxJ17f0p+CTO7tvPVKkeUw+565+PN2zcTIUUii7I2LM45jHgKgjP11p68Cvqw/PTdB+8Sd28mnBvcX3RfNe6eS5n7uDqX/gDSWsAcYkhg8PQA4IWYySzh4RnTJlRSGnTjeXoitYEKLuECNKQs19w5+QeEQXE2ajDM2tiU5DUzOzngLJvzUThjebOTwro14cyES8WLVVmRnG7Wc457bZgYZWKMkC5gyDKFcfCbQrQnTI3CgmWC4PqhTFOufCwMwBui51DJkqsHzIgi05HkMYTUh5dMTTVUWI+NknM249ryYIAsziwby68/7DVYMsBbo2T1Qg2Bvo+Ovf2GBg1j4i9eYOwJ5oVT8OoVwPkuvDWANf7m+OsA7s9YY8Y5vIejLivVk2b0RCSDKK3zHC3PYUjB/dAoJjQ8i5zlDVzpKqD4QZck6HIEO9qKeBU4EYxkjRbXNgyfs8Q04iikkBCB507WR1cQ0YOysswXQAJJ8VuEG7oBr6jzSEgh+Lh1EwK/R/7WkWIQYrIv5Q3ldpm9dzwbTwxaOiopbvfcbck2DebEBbxTvGU+rQYtnNi2g7is7kdCq1qQhKRVPXZWHrPkfyneSUjzkinqXNfnrvQKjhp97ZP2PkX3BxiIJgI1T0QTYaPXnbgatu10oYHHhSZEXi5vVvIXkLazzQbNUqB7JFNAweZ427x4ghTA4TEIHziVdHjcEx3nJVvoqEBasN/vDW3rFraBMEZvHQ8Da9j0SsI0Nh7D3d1f0FlRghQo0auVQ5ClEb05ZQktvXiMjKob6cuCj1mjy02vUmpQab6m0qY0nuVOhPEC/w+SbIQTFx7BE8TqY8GtXF8xE64ki0tqqFnoyOaRIq02XbHBC+oRPrg5SJg/gjfF7d0fjw0INSy//ITYbv2GtQLGW8z1CsvdDm0bTMbOsWEyXkSOzAnGcqkcq4kUs0hNNMkGl8f3MGUbn/TFyWgKy9tfk4Avb3/7192UWn7+BkQD01omAe0wRkGEHB73Cfv6JNqiruXK64TjepoEsIYufxjd5Hpt9NjEbdqgA7V66Adebjv7Pw=="
end Rounded
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Trim the far-residue lookup and preserve monotonicity on all feasible passive labels.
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
namespace Rounded
open Invoice.Fast (Card Sheet)
open Live.High.Up (Table)
variable {Z : Sheet} {T : Computed.Book}
proof_archive 2332 "tVXNThsxEL7zFHPcVcMK6A2VIhWBkGgREpADCFne3VlixWtvbC9N7j20D9A3qNRH6L2PwpN07P1JNk2oVLWKknjt8cw333wzm2MB2QR5BdEM5pDCITx/+hrD4RHkmIkcIdqDN3Ty/Pk7zF+l8PzlG5zosqod5okUpXAwi3dyclOJbIq599P6iG5o1du+03pKe7f9qaUVbUpa+sDZMvQOLK/ZCaK7FupRItzALVhojKPZ7nw33c2a2JkuU6H+MvolLW94KjHuFg2GolZtsKO3PkKFynJHjDSEBb7C9WBEq5aB2SrQBp8ttXaTIb7xprBtUAp4jRU3FC6Z1FJ663kcko53yJE2WPZOmZ4OvEWc1h+4mVoqDRxSJgAGOQX3v02kcQw81HL9IOqhzsjIWxGodEFOJvwJ4dQ/vhdPmFS6qiV3QismNfngZGI+wn049DujM6ESW5esVuKJFbo2D8AdnJIdznnm4EzMqTKlVhoYRIN8WaprlfvtdAG6xEceg0RmCtn+bWAhONrCb+DAGzit8KV0+8Kz/jMB9PV4CW27G2y7gnMpr0P/DKtxBJ16oiWDxPJevLaxH8MROFPjSqatz77gvbzHXAqfwh3cDAQd8t6s+gGsiLS3gpkPZdMn63+CtCnSVgH1vdj1weX/klGtCi3zVdwOsAsx9SF0wZoxxnDGPJnh3IqyAq3kAu497lEPftRhHy3bfSQKVmkLOGra+6EFOCCF3K8ohg2EOwpMjhOctWNssxlMk336Hjxs6Q/SfcnnTGLh/M1GZkantXX/dOqtNMSmUvZqNGgz4jM698pxXOWUHNndwhUXxg9uxw0hO+GGcuBCBc0kuijQtLK8optXRldotpi9KHILrk+mEattKwIFl7bRKb2c4HU4hIFGW966tCKF3DRH3j1txXH8p2vu92suDiOkEbpQzmgSfgoTLxksiEk/vZzhysIxlbSsJfNlreVyDvneZr4B13b8m6YRhArDaf3Rw00XLOMWLVwMuzm8vJfPKZn+/NGKbNncmX6iStzBOVwF5gLyOGngrmDteBmMozGB8ExyuEj2442HjvxdJAc9r3/KpmVsSbJ3NYDXgTtmLzZ14znXNT1s666KLywjyERd25rxzi8="
end Rounded
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Restrict the disjoint estimate to the verified finite feasible domain.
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
namespace Rounded
open Invoice.Fast (Card Sheet)
open Live.High.Up (Table)
variable {Z : Sheet} {T : Computed.Book}
proof_archive 1877 "rVXNbtNAEL73Kb6jTeyIUCGh0nLgJyB+qh7aHqgqa11vukvsXWe9cZ07B3gAzlyQgNfKkzC7cdzYVQ8gUimZn29mZ76Z3WZ8hoxbvTQIFjjA+vO3EMEpSS90US4tz8bPtZ6T7azzVrAkkzkn5RgfSDllac5Ja7CCQgGxBR8c7QE5t6hJxDEcIFCjYiRCPKBQBw6a0Yp0AsoZHuKQQOsvP72kvER+rL/+wGOvUfSO5mK3lifOQmncp/GW/U3EjtyM1E608HLXasZLK7CAFVz5PIVUVHnQASrBuX2rpbI4xRkcE7ctB4u4iVexiotYhK4dnlcc9R5l04YXLc+JniN4Q/xUlqlMqms67wwnTBqX3zJj6TxmsnHB6PAFPoZjPZtxE/qCghOKPDG65OYeGILz3emds1xmzo/TNoObjeE5s1IrPAJDOpjpgcflnNW8apskEKbMteP4msqGMtcsbyV7o1vWg3aXFh09geLM+PXwRZAxvGuzYRtPGUpdLtviGB6GA8Okb0iHiJQQ9+R6hBj90KFhErqFRbqiDIK6xyunvpTVJzfx8ZVeKpvwBcTW/9r538uaj2/zJLlmGdgW8u5eSEoQc4ML73SWaCrVuFoWyVLJOpkRj5dglg55t03GaUa9nvZx1G9hv2sAWKqZzrPh4d51pdW1wcTLrCzzFWYyt9wk3uHN1LHRkEi85o+n1AJyNzct17XimSvTCll5ly74ddf+1AV143a7/xFvcLJdKoJVsiihFZVwYTiR4L48ONosV6aXpHgmpn34ZtcuWxoroW+G8x0N5kuGv9+Jbp2OMIhNV5tmoxYyLIENS2D/tYR0pwTHQlXm0tKv4o17b4+ebcaRWvdCrL//Ek0kVCRYJNJIzCNRRsJEoo6EWH//7eZU+4COzEXc76WvTuJ+1X11Eu/96x0c8rx/h+fzMV9sHuHkzt8riAZC0fZBpBBziBLCQNQQ4vJ2lV8ObnZN7+lmM4XfzTbJvGOE/hMkGZ9tUnimcfj0GVhFF7Zs7xVv2JXb0j8="
end Rounded
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Allow a direct first-stage visitor in place of each first-stage partner.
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
proof_archive 2455 "nVbNihw3EL7PU9SxFTfDTvDJyXhxYJc9OBASTA5mEZpu9bR21FKvWj0/dgw5BOPcQrDPvgSSQO65+1HmSVKSWv0zHgcSFqalqlJ9VaWvSpvzAmqjK205JBt4BNdCwUMSF/BoCaKAzfHn3xZgS67gArhsOGxmOZ4sJLOQMLT+mplNA/dkWLqjRatAwPLxAMFAkBk60oZXIEVhKcus2PITL4noIvAePQxznhD++PqtX2NIsHAgq8MMoBFVDVrJAzx31mkHeOtUtRQWvvziMeiKr9kUXeqMSXgp4SniHH969wpethEaoX7tZDnKvtcmv1a42U0MOjECASQ3qPIun1j0yEBCCznsyESchHxI1PZJlAwLcYXJYwFKPNKnOSlCn3iSjAtIgZJ5VRsoyVzyuTVMNZCsDpDzTOScoH/DC6E4HN//cUnTS3p8/ycKP/wNJmMNb+BmvoCdsKUzEGkpUA8/xE26Deb+AN8jKMyFkkF9PhAH7ktO4tH+nAnnrjCdwbVQ1mi4g/LOxRpj+txLJoGlbQjtZva/ovHHHYRYl7bH3QOHGkrc65VleL3el0yNw8Jq34wsAmKXAoVg1BPLimzDLQ3N8SzwCm+0wdVXWktyyvU97r6rtcXlFpff6p2nva9Y8AUFc033DBpkwB62ngMfqXpeOYszjREOpG3Dn9g00yqn/mxasIynNTukFWua24EnbcWZopVW2jfynWvkSxo7Cr+K7y2UTmx28FwUtNYYxaivSjJtQKVNRVVb9aVyEVPv5j/UxNuHtCcpL8caNqlC11l4FW9+hDhbHqZ+u4dDB5aCsjhhkjitsA/38y3mcfC/y6AWE2FEgK7P4MGGG8VlzxIsnY8qjsKrMAQRFjMTZL7oi7HGlj1HGzsmzmpSpoZVHAXfGF3jLuZBwjBymg9/BZvjm98xTZyfJFbRo43Y44bLCrzxwfPrY4O+2mGxInDttYe+Co4HIQ1+n8bFpym1HSg1nd+eE2lT4rWP4l9eEEwhYBZ4R8DvA4XBkRi/lKn8tq981UoqOXUfXVClleJr6psekkEHybhfafwjn5KH2nY6pQbN+MyJHBVZycyanyqmjWA4/gqtwnvjKfoqvAS9Jne3FK+wl/aMzcmZS4qXE+ac8B2JXGVSvODYvk7QqkLLPLwx0Rfq14ojoIXPYhdTUTRnnlIf/QuO3k//Gah13cYgY2AL/46PKfMUJ/V8ME0zZnIkjneZFkJabtyWV7U9YAjF7ZAN0PPh/8vD76NtXPIn0fqinov4AiMeyRlcPJhsF5Nsjq9/gfD6eJR0MEUeDvS02jJJcQ6vDUyeLEZm/wA="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Separate both active root classes from the two residual populations.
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
namespace First
variable {d : Fin 4}
proof_archive 2481 "5VXNbtNAEL73KeZol1C1ya0QkCD0xgXUE4osJx7HSzbexF7HTc6o4sgBngEOPAWP0ifh25/YTZq0ReKAhJI4u7Mz33zzt044pbkqNQWXdE43n76FFJSksX6llMQmphE2b+NiWtIC+xV27+dKY7mkmtbYvlO1OTrvHxFJ1lRhSQnHkozxkgJdxHkpY820ogXVIa2tZrzkki7JuAtyvtKUxrJkGJ1SFW6JRjCE6MJsjnTGquAZTYCqI+snyECjYLgQKqfE+AVAlkB6Rs8pCQ+G14ZzDk7kQL1XR83EYB2DQ9/qEFUzjnMKfOBplSPK/os94hpib0OkxXjKt8FNpEs63j3Q8HgK0+MdwMAWqmW1gnFt8k6jFZwUNX1wOeFFx6QlstbQHJpTTkXODjEaq3xStLxfRlCAbBnJrDQCA3Vz/cVr86ISu1UM78GsG8xtnFklI8mpvsd0vWVqlH2BXYqiqkTLRPaD5IUdm9tCTDKvlxGKvkcZyQo7XjxTS3aGZYbEBq64N5+/mwIDFA8nGq2oFLO5pZvKowSjItU4lq/vToXA7kLkbgygVYOesJgFlyKp/CyIFmTwEIiqNCz5ENBmCixYlIjyoxLo3Lug+DEknrk1Bj79+ulpWIkbXlOBqalAA2ec88kZTU/OGo9jGZcms48YOrEZq6BJyfVXcBxrsWTr10SWIOPdEMsfOyxx6Ky3cnEAoXcLYdDE6WejnPNYxFKsGS0iIKjyVElwlmKSM/41Za3Us/BQhnpDwPnd1AImasaTuMlNCQ+PyYzLilba9HYbtOm9uZpX3jKmLj1FFlNK+l2Cj3xjsok/JDadetrm6jbmYC9mr8HsPYC5yV6Gm5regP0Ot/4juT3ZF+kG3I16ixypdOimcy6Ftiv7JuD2KvXXigWNrJod8gADi6YtFLoiw7d6RnwFNliddPHJlY4maAARDj2QO3Y47SUkzAj44Y9J5XKFq0jVHd8EHe7EeRLpouIhVaXIJxRsZsLePyLEtBziveZCRXGS/A0K9oXRsc9IFfeSsSW82C1hrylh749KOPgPStj9l0rYbW6a3w=="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Track the next three population counts under a disjoint initial pair.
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
namespace First
variable {d : Fin 4}
proof_archive 2380 "pVVNT9tAEL3nV8wxFlZE0p4CAVUBFCEOqBwRsjb2Ol7F8Rp7Q5KiSj1UiN4q1J7prVTqvXd+Sn5JZ3b9hYkRVQly4vW8eW9234xVwGXCZ5DGoVCOx1kI7QD6kPCQKSEj8IDB2MJFD1e7sAueBdenMMS7IxHBJaxv7uA0kfFHuI5x0fw8P+Cu8Ng45BBftAD/2iE+XN9+AmHDKQiEfYM2c5W44jCm+9ufEFv49YC5hWUwSYkZaswdCkuFN0eZjGBZnI9xZ7FUhRgUfAUL+IDr7+UCLi3om0glFWL9eYTpBntGCTL70Na1U1IDFFana8FAoxAnfIhBBTyCWoZaCZhoobHAw5TDtgVbeYoacFgicrb+AMYrDA8YZjxE7f9Bmyuv4TZueRWfawD8clyW8hRGqCTWS49/IBWzGM5H5lCzG1uT0FKygPNDe33zVa842lXg4Kc9XoGIVCKRN8D/+Q7wJWqhM6ZbLL/T60RSOROOAZ0uLuiE3BcRN1U4rowmSVnLvpMxhiAothA8RcFlnS2tW+/pBB88/qadxzIpD9d7QhJ4hX+qi6PM6YLFpisCCLxq0ROblm03kDLl75Q9faKAI9EwpzaAqc01xCkcnBkt56cERehFy+M+SDz6ZIRb2PayfnuLzl5SV3z+rv2CBvEGPWORZXb4JfRMeLyOXTWgVwa93Fq1VDYU3IAlE+6E3FevmApaF3VhU/OFXMGMaCO+VOAzomOoutZ6pqdjGc8zshlswwBNodLCvsxC3BVZ93lwF4OLjfNQYxU4JuACuzLLF0qXhUNTzRIlb8zYw4wpbaXRXBOxVdnrBrp8BGxIUgp68rSuawtCuRhR6mrAQRFQDg9Pe0hG4SrrDhS0beOlS5feRT5fhoSojH0yOE7SYlC4IUvJynrdzKfsqW4a3ulZeaqDf0zVa05FU+/5Sdcd0mCHvhl6sXCnjn7uFB/N5xCb8AqyIyRrOtcNlM0WqBLrKOcF6mykre8fDu0htHFADGBpGRp731nf/8oO7qg4q+OaUPRCk8rKC6to7UbblS8peMl8WXlDU4qiUiLOkix8iSv0DsHrlx9FJbn0E5Res66cK832mgremApqGZqKeLlH8joOoF2VXwqmTT+2T+j9RQKdOJyndAbzyJehV7Y5DWrtduGnsLuzB3LGJ6z1Fw=="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Use one first-opening coefficient on each orbit of target leaves.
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
namespace Book
proof_archive 2104 "pVQ9b9swEN3zK26UGiGwgyRI0jgFiibI0g+kyBQYBCOdLMKUqIi0HRUdOhSBu7UFunTu0H/QvT/Fv6RHSv6MkAioPYg6Hh/f3Xsnk6AqMIUwwXCI0XkXvBKO4X2ujE/PMZciulQTDRE3nHa5kVzTM+ZSI3gF5gVqzAw3Yox1tPR36Bwc9+Cm3AJIOO2cEdhs+gnm4MHjZ3vQofTfdNr+nkjt2tSnknbb4+21wdtvj3fQBu+wPd5RG7xupxIAIgxFhLA9xCJDSTcUIdeoSZESJsIkcPFx4w8nz0+hmMD1RZ/S//4BvOOhWVqEdZrD3ebwbnN4rzm83xw+aA4fNoePKPyAXWcrwhi0yAYSL7kh915ZU37+4YOnafVSKUlLTsvXvBhquPVXh8HLaflO5TQWPYIfpcgz8Gg2XN6NkLKW4Ao0WZLPBYHc3zL1lFWXM9l8t1N/436ktw6cQK7ykSShVUbIHdpIaEOHKp8L7z3IWAt0/Rq+qSAvsUtrBpFtAm1vwIBtgINa6aQtmdtSYfblF5yLO4ycDb1CTV5hRu1oSY8I0rkRbn5nnjr9+DQ4zdY/RvRKijklYlFow2JhNHjD4x6B2XK8xej4MMZCxMK6yF+Lc0BIljpXDa7ayHTKyRGek8hek/iQ5LZIO1jUFqaG4C2/uqXvsHKnRccPpApddZpVbQ70KK2XRmX9GkfiuAyImYyCnFskxs2cT596CGeLQThz7udSZe2MH1fmgNn9d0r9uTYKDQMQjzIYQ+/U9cAI4mJWxoE0o91nEIMnhTaYYbFoG6eWJVjgWwLwl6PimDKq+v/ZOk5V5RWZmK7t1X6bTb9Z206nNGIisx5Y9xpsw4bXgmbn2+ryhc+0SHNQmSzh2t0cLM8Es/uvVfdYOpKsEIPErMSoZCcvxoIIV7FQZYNi0WN4wWr9rSnwtvYFUzFLqXMMPHrcLFps6Y39+lPueF1b7wcD4hLZMJVdKOLOIKlx3b6IWYYD8N7gji7TlBwcfMBCWdL9rX8="
end Book
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Sum any nonnegative first-opening tariff against the sparse projected coefficients.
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
namespace Book
proof_archive 1097 "lVJNb9QwEL3vr5hbY1ituteKUgmhXgoSAvVUrSw3mXyojm1ip7u5cUAV3BASF878B+78lP0lzNjJsrsgVSiH2DN+M2/evAJLsAZfoSoh20ANZ7D9+E1ANtDpnbOBjhUd31gH24evKXl2PgPwuTKgglb+cgml0h6B8VmHrkOPJqjQ3OOYGcTiXmlCAWRlb8DB+XOgSI//WYKQT6ACJ2ahRtthO7GXGiG73tH3dHphrRapp6Lra9XdeXhPSaTbKTwDZ12vqYelQeCUEjy+z62bemZ/vTgILMVYfk+s8kCs7xQpdqSOhUzgmsPbTx/AzWHdhLoxx32fHnWFVKLk/+cfcNlssIjiFNzDCdpQLK00iQPX4AlVwsCPYxz2IFln1y/RwPLxYUn5QowFiPfONo/iBqjYNHA7ELpbw00kJn3fzsci8+3DF3aUxkKysVb8EMuG6GuUoVPGw4WktVIubjqvMb/DgnwzCEAyjUzGkmysNJ3hmxSEY9K/fk4FqS2V4O6QrFhHN17IOFqtyHG1O2G+WYutdLYxwcdSi5Yfx2c8BXNOrdper/6gr6K9eDO+MZXGtypMWxioHRXuW6Q5jDUGK8huG61lYrv/Jalxo/JATHrNpPlnyxFJgTJE/zCtEwFXYhGlGnf0b1DXVDWhEjXWMjFjDYepUHagIBMhDToL4/i+ISFuajff2Wg1+w0="
end Book
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Integrate two disjoint first-stage histories against the verified orbit tables.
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
namespace First
variable {d : Fin 4}
proof_archive 2875 "zVZLj+NEEL7nV9Sxe8caZQAJaUVAMzvJzgEEyorTamW14/Zj43R77HY8mRUSh9UKbghpL1z2ggT8rfwSqrr9iDN5iBvzSOyuqq9eX5UdyghWoliWwAQ8h+/s5T0HtsG7V7k2eLnGy7mu6fj5BLK0NFLJAiKRlRI2IIDViSzk9wrWfGQSqQu5gjLPUuPHhVAGWIIIhcyESbWCEC0ChE1CPL2CryDk8K519xOwCC9/0DlsP/zefW/f/8FHgD/sDqXbX36GNdQeVCspFLAmOJbr0sCPUIIhFxgaKnHY/vonRMBcloJOeXtHOjXHtCy2C9al1aPMmjQJ5kbr5aXItHIKmHlUKchh8vVQZNAO88g5bPCPqhZs0EVRw2vrxA+lyCCBJHyDx2W6ykGrbAOvexQSFDJKEc9m6a+00kDu1uTuG7/B2374rZFXmZ/JyBw3rPcNyUSUpV6QjXwQCwMOxYLpyFdaKRlbWKo8ldN1geROCMyki6U0vlLg97/82DkfhUg5U6cLCUzBitr5/uOQcPFBBnwk+qF7WyOs0LdSRKBgjAXea0MrXDlhjI3YJ+aCqPJfeOnyVjQkY5TlOq8aOwFjtFLBU0mAEmeXkJ2NrVzoXDYkY09QBgdXvLUOzlkH+9ZBb31snoAtu+Ifq7hDmDYzl0Pl4Sjhl52GWfogw8s1MnlpiwwV/z8MaReW1cdobOUKXd9KhX19UvTxsxMagdNYNpkhWkPdU62zRhuIeT/5biDZ7lak8cec7/ilwfvSTWYi1hLmZLfLZJzAZuEgARPxlPGHFs/oTPIHOQPPYNny5uBMnUfoJm4Hxd/HcRlRuDg4CbXYLQirXzn9aUcpW5VrJNVwPmCCE4elYmWC5BrKJmNk4F97c4r0+BKiQq8QkV9etcg3Q+TgBHJwCDkYIAcOmXbstXfzBoSBebdf53b96SgqpcFnLq2aWargC+7mdC6MpJJiCexAIoPgupDCbT6qTQpvqTbUCFt9jXutuEsNri9WwWf8IrX2VxdW8CoNZSuhz8/5xdt+FcoHHEYZnt+D7SKJ+xAH7wc1PO68I1jtTBpKYgL2UUczusbZIaKjGxrVexr7R6uLCdIkMCUf2tHGZmHvYdJMXVBFUffKwTK9ENmLJkx7c+tuxliPprThuXXySF3s3ccD96R0zn0Aondvbza77uOhw2Ew5L7dDWH3/G/5OCVZWYvcL6l/jVukT4rCgPwgYkMxq/YoC22JNsVTHRiBlNp++hvp573YfvqH4BaJKGLpHuV284yPNqQHuPVm3ssDACzK0hwSTjibAyhri9OFZymwY+MlqSn9UmaRDfr2lK7VmJ1EoyL1aC8bXeqqZz9sGTybi/Osc+R9aqQ39WxTms/2zdaX97vX/csRVqSIMg//sSajfwE="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Certify shifted passive means at width four using the two existing transfer recurrences.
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
namespace First
open Live.High
open Live (addClass average traffic)
open Function
proof_archive 1753 "lVRRb9MwEH7vr7jHWIuidBs8VAwJwapKm6ZpwF6mEnmx3XhL7ZC4XcuExANC8MYL/4Bftl/Cnd1kzZjQqKUmse/O333f3Qmp4JLn1xDNYASv5nZhHIOoAAEarnDr7usvBqODAcBrnhcysQvXaCFhH4bPIQp7pb2BPf+tFgYyWMEaDl7CjF4YFAyDpRRu4Appazn3N2YWLxXSwIO7bhUBqSX/3MOEAACiCVl9/0KBY1D+orsfv2GsV1IkS14CBUS3SO+sMI2rnTVjCN87zzheX0sBipeN9Neqx7w9HbMWFiUPl2uMUEoH53j/+yp5xy9LSQd/54uGBV9KOETLfiQ4IFe/l2KgomWluwBgYZQtRfDb2Pr9+gYu7r797EuQyY8Ido2gcxJkBFE6GmsDw2fMJ/MChvss9v70u/dHuZ7kOw13q3IQEBzGLYVxjRhk7Ba1ObFxbo3IPKkxgubLGUbvv1Ei05aZ8UbDCp+ntiIdowqGjP53mVfkjW6urDYuaQqtHEpGwhBV5+QVaK+I8gmyn7WBj+ioc61tWWoz61wjV3OldI6k7zGffGUb7fRSuzUiSTHnXfgAmJkRx5AyjCxC0T0l5O6TQpLqYwYpxm30vAJryjVcPMw27jasUo108alOPsnaZryqynXMhcjocwrcwRGGkiue01uvu4zpdVKx3TipJ1mF9oy2+9wnHI4ftAtZqa5UqRz6xTDtgBzrpUwmelYkSI9plKwJTOZX9M/D0E0oa0Hf2LhZl9PcGuuskVmgpIFbmg1n3MlNcq0BzDAlgRtUzvu+qBah0Nr0tMmRk4aEjNpoAtsUDdl9T4cl4brDE9amn6IT7hJSopRZeCiH1hl7/OQaTwYCZ61ubMmponsYx1tjBT9zkK0iPfg0hcOwHtNBigyRaWRJiIl2mEa0wFL0bsMdv/2W+nuzT/97jHWktmDCKP5/PI+N1QCoozU6o+LH8YqUizA2sQE81VhkPsD9+A1vJGLU8SRwXlDMjTobBghxtrVazVArpJ1G1h8="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Price each disjoint first-stage residue through conditional independent rank tables.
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
namespace First
open Rounded (readTable)
open Live.High.Up (Table)
variable {d : Fin 4} {F G : Table}
proof_archive 2286 "1VY9b9xGEO31K6ZcCgdBglPJdozYvpMAAy6kuAgMgViSyzvqyF1quafTKXBjGAHSpUntFCkSIL16/ZT7JX7DXVKi5JPURirEnY83szNvZuVmylhVUW3NqUqdykjMaJ+sKqUrjKaMJCURhBmke/SCsmiL8CMOcW5ULa10inJZNoo+UEOOzugZCatk9rNMSkWT6PbpIArusxz+ldHGGa2G9hxtukHb+f+6gsFxbdwnEjU+r/9zZiltFjJZAeOcllAcmSWdRbTfei0qJTWJIBO1aVxIGpekFcElovXvf7fGRJPiQmU757IMX25pgkYUjUGBUK2MJiSccTASpUll+aYtWDQUvu2ElbTzBgfE6k8cGXG3Azbdwj64i52QvI8dhAO0QSTc/yUlKwQolaOcTybPG+UaxLjTq80ZBvfpRveDB5OA+0yeK1Jtu7SSNjRrF+o2P2qKqpZkdLmij76fI7YbTQrNbYgvlTWj99Lt8EdcmeyEFk2hp1R34O8YSYKVDnF8feKsaE5NoV1g8h0hF89TspmBF4VOcaEWNKfcmqqnYdzdGdSN+XeD23ST2/TGzS7p4/q3PzytMrNA9U5YrPICfC9V7KzUDb2KSbzb8d+iWpQxNPhzQ7/YzD1ogN6s8bkmMp3HGiOQL3SrePlj4LbWHsCjDGTtyIXU2gmK+W7EEJcM8Cruqv8LWrvCAP2FnvqOosLW0Pg5elKjq/Xztsd9d8cnneu4bVzulKUZcDwzRKZAc57Nc3Cey8B3Q4gzZtdlV8lKob6jIo+1AhVOSDoaQ2USJwtN66//HI2O11//5QjqAkOP0ZrRLHtoS/llQJeAURcydbzvuF7jyLcjVmckUqOn9ic7XX/+TOL6irbp+iqiIzqOtjKVexq+4R0jeHmCxPQD1xZTvU9tIJw0VZSCq5bmkK6//AlZt9t4bJGAWxapIjZc+cbVtOC6D3YQY7B8e7g+GHZBdbTlwp7vk2KC/C9WvdASFrvIpzb1IuQqaZeLl9zXJNCEuOz32pj5TpOaustc3EMZCPb6rJPHvJO73knv/fjz5B+kKbjkBiVlsk+80XdfItGmZM3yrdJo0r3b7G4/YJF4i/41C9nitjdcZTIdPFylvsSt69Mfvyc/ZavA/KYuCxennFY7sGACWo6+ojl+sd1eZFiONi851f5/mdbrkDc2aIYp+AY="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Price high root populations by two one-sided second moments.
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
namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)
proof_archive 1274 "pVTBjtMwEL33K+aYrKII9YIUqSAhbYXEsoeF9rIqlps4W6uJJ7GdtL2vkLhx4cKZL+uXMOOkLV1xgkPiV2c8896bcQ2aHOum83JdKShUCa7tpFUQtbCADI7PP2KIHKF3iBXBOcHPHBxDNpsAyL12UMrKKYpvgXBnYA9ryGH2BuYjvDmhCZeo1BNEf80uCX6Uduugva4V7Ql/atAT7Ak+4I5DAgWv863yZxIOJNXqqaZVsoCI3yELzOmwUftTaAiLJ36j0KqaWQnX/gexjLgAdLWSBqKRYMR29GwFix7IzUd6L3ZiOH77FVJQEqM91R9a0YYoJt9g01XSazQgWTysD3SgIvHLEyPe5ZrdpQUB3owrxW9kr+ADB97pXqXv9dMmvcNcVqnFncAtWZDNFqw/mzlattlsSovNZr6z5h4H+2hnfaCJyXWh4kA7SrWxYEvyS0AUcl8IiwqpGcR6eWJwS5QvBJxXTdA5hehFmWvVUfBm+c9uAdgdPD5gZwpVpI5kq0Jw9WRIkJw+8WQL1a6GM6rUhm5FoXtRKcELlsKgMTQ1lgR4cpQNadBpr3vtDyTvFZOEaJodn3/GX15P4zj1VhpOC29FSOx03QCa6gCPFzMWTcpTm1ztsEqX8DtZJnO9J4q9rEbkd5iMbtxLn+bSedHgLjn/wJJgwrzpGTQZtLUwXT0ZLDl+/Y5GCR7fFUgPt7SfoyG9G8eDNMaE+SYBne6pU6yGPFY0wG3MaUejyKPwDSJC5FQQHIecY8SQhwo8WThfkmDKH5bQFUmG6y1q7FXiNrr01C2qSO1Kgknn+z16sxr11F0lTg/9x9WjUwV2FLua/AY="
variable {d u : Fin 4} {F G : Table}
proof_archive 1032 "dVNNj9MwEL3vr3hHe4WqLseVCreWvfJxQlXktNM0IrET20k3QlwR3PgRSPwE7vyU/hLGjtMNRZukajx+8zxv3sQfyViqUVGRNdbsu52HOOIelirlS6Oxh0Iu8Xng4LvG+C8QDb9qjyXvLTEselVhhU7egC/xhjcdNcoqTzioyhE+wMGjRQdhSe3fq7wirOV8tZES95GgsIq554l8PtZxPeD8/WdEAevykfbx7PHNnwzEg+5NuaPFWjm/sMb4BOa6XNspS1xFIF2zCNN0SaLCUl4F7q4DLyVuL2SYkXls/oHm12T5NVnOZEHuCvnAlPaEj1F0Ru2L/wRwcMugirgnIYWNigoUa1imjeJpwzP7BpGWDqUmDmeeyR1EHlBdTUpDvDUntFzVodPosXrF3P1tgZ7Lep3xw/l/fk8UMSerjTa44CMEOKqeQPF4ttviyAMxjUQkLwNY9Cjl4i5ExyEJkpstlAdd1u7INYnR5/O3X+z1KnRylazPB7iybrYRT48qzGndVRnrC3/mkGmjNU9xRQcfpjDjm2SyLEJHAIQvd5/IZ1pHTLrlc3EpF7GBbMScbPrtTF1fsAxQTVMNaSSjf41lP5PN568/xh3ODEomHaG/O8cmFOmwuTaI8HG69sl2OQslw9PHN1qVhIb+Z6H/gctRNbUoih3rGLVKefMX"
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Sum the six disjoint low-residue representatives at the first opening.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)
proof_archive 1436 "hVTNattAEL77KeYoRYuxHNshAV/aJg20lNLmFoxYa0fOYmnXXa3tyKXQQym5ttAXzJN0dmXLP3UdgUaa0c7f981IYAYZN++wgiCDK/g80xaef/6G5x9/QrgaQgZx1D3LoBtl0PdvAy8vox7JuNOyD6gNFrDSChMKRUHcK0XNy40cwteYddk567MBu2CXLO6wOGbxOYt7LO5/c4nGVQsAHy24p1nCvQ9YYDFGw2SWKJzAK63ztg9JamLNHEd0eK4ynQuwesmNcM64QFPHEZhKgRBN0SjMm1qpzKScF8daDm7J9Pz0HSSj3iU4BALKO20bnBksUVlu5WLTmQzJZepcPF6UEsj7F1Qkn/4BgsGNfETRXvAcpi57FVKCfVtNRhY2mDRY0CfXbimLGQRClumDO1O3GIJWeQX31FUiVUn9M/daSjXJ0Wo1Wge6hXN2Cxd0E/4knEYckOi7Iw+cOvu0RoDDGFIQgDCpG2S+PdgrmEMEwa5h/KIhPTQIiNaRD837Bjw0TF404PHQ7tyeHjYXDI90GXAa+nGUkhR0Iw3/ZMsQgFTW6F3AvNUzVfPSBGMfuG2nvLQJF2KrFPN85H2UNkWi5oVXDNHnt4KnlmihgYlDJ7te9r0ceHnpZdwJmxm3S5ligl8gUFBsBjRwTH7UMz/vm2f9pVqvwmaKvT8434rgGu7oJ9aB5nnSwOKH6Xo9TCsG/3c7EXG1JeTEoTrn4brvMeDrZz4GLdN75Bm7HrVE/f+705Z4DgQVeyMV9AiPG3hL2h0f57RcHsOUiDWwXXZXV81ragjKdRN6+QYVxIRU52zfUgDR40dx88flM27sa11aGhqXbydLGLb+Ag=="
variable {d : Fin 4} {F G : Table}
proof_archive 953 "hVJLbtRAEN3nFG9pS6NRInYRAYmJJlmxCqsosrrt8thKu8vpbuOYA6Cwgzuw5BQcJSehuuOZMEwAW2q7Pq/rVb0KDbGjDrVyVxyUKfgWWYNTODIqtGxRQUHn4qzEe4LXqPIjyJNdiu2pV04FErzxhA/wCLjDK2SOVHWltCGs89+ti3yGN7XgO7Yc2NJ+fqy2+Ut0h7dKMo6FT8/9MHNVOBas1YcRLZG5bsS9Y75d+pL7LfPs4JY9x8mOtf4fWv+J1hGN04R/fPiGSc4HfIp9PaHTucDGKRv2BimDxzrZgvnyPd0ArNt7qpYflZn/wsjItvqJXGtc/Lud3SxSRyHBMsOlMqukdb7vPH/JuZJb1GFmckqzZ9CTlHBUt9KmoSJIcx6ZH7pCLPmgHqy01Uw4ewMlWxRW7ENcvwayapeQ/ZAlEJVFTtGs0U8C+IZH/PwReFSumqc1STX4tusV2JoJ13G4RUedJrdo68LSJmpmlildTKEz0A0G39qNUBDGb4tId8S1DDLRy3ac5pEWz6+0Hdm3kXoY25IKuptjbb54/Py1G0yhvOfyRm6le1WGWSvHg62oQvZehWXM6lmmkvbJ8XhONjm2RV725/E8+gU="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Price the common root at distinct first low residues, including the weighted upper tail.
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
namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)
proof_archive 2267 "jVXNiuQ2EL7PU9TRhqaZzB4CQzohIWMWQmAJ2dMyGLVdamvbljyS+m+XQA45TI455LyXHBLIU+RR+klSJcnucc8ws+PBLUv1+9VXpRolSGHfiANkBVzDz2LZYg5ZBTXs4T3tHH/7M4frBSxFtWaZfQ58eAnvL3yDxmKXDJRm/diGemDjAujP7RB70mgdQmZR1EEaimiVxY+//wWF2mM934o2rYwm6RRnMUjGsA5k1qJUJMEhchTlg0dudPhdfA3flCy6g3cf0JpS1PUtfeNeVB5aLK1szxPS+vmECAQO9uWUrhfkKUTHJh+EFLPT4Tvn10VNBXHYykJYyN4OrjJHq++MafNpRPvgYiwSeVGS6sZRfQmUjU4eKmt6yMjAem7N7nvavyKxyzyUJO4vjW/eWFUhhE/hW+GKq5RWfJPGtAo5G0A++slsdE2O0HnVCY/wFtwLuiPanG7ZoFo13sFHSel8Syj+AtmKlx1Z9vkUi/aEhqDlj8KuHdylbBrNkve/MvKzVCIZ+ZI18uGZfJ5vq6A0EPd4/wcc6H0PH/g0ZtXOgKB1Q6oHMilD6g4EPWQ66MIjB35nIHsGtBay3vSbVnhlNFm6zM82vshh9agBiMbeCu2I6o+tn3dGCYRUIxk10fftgbWNLN1dSQt3B0+ZiEwdnjz1EwlnsX5TB/mpwQJKqchArRYFJhQgxnOIH0d+EwNe09phLyyjE5GJ6N7Bq7Nem3wNVOByd0YbHwo6kZhSBzIM/fwVnMGeDNHhFH5YcE2eoUZ4z2BF9fCT0JkYRaLLCwQZBgErFi8x4up841V+Ikgjtgg/UBYW0/llCITOeRwpHkZzpVs4fvqbyjMrlJ6HMUlglcdP/zzBscxtukCVTRdsHKA5sJnKdAR5Sb1ODrPlAWqsVI0JSdeYHfz3rzc7YeuxbUjKqa4XYDQR8R3DWHbYLdHOlCw1rkK7z4M4fVIEG7yFjVN6RV6j6ddEZv4P2OanaZ9AZC66vlWefjXuPWwp2KAYsLlhKMLki1QNQ4mSj8NRKut8KRUNqGx9vSCouSTx1ohaW7RKKqyLqzxVNGpWDVZr3o655oQ5JhTCuatMP1Am3FfWdFyEZrYl2EdbHQr95BUjwrUxjNaxQfNxZ+j6aIoBaWbjkKM+vwXh4SYcxla9maf6RikbZ8Dk9ih74wY/yfQJxMk4P438zyDrafyJIe/PSiskNeaRsrj4Hw=="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Certify the high common-root remainder in the shared low group.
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
namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)
proof_archive 1744 "nVU9b9swFNzzK24UAUFw0i2AG7RAhBRNi6JtpiAlaImKFEuiTdKJlaJbh2Ts0DlLh/Zv+Zf0kZJsKwnQJhAM80O8e+/ePSqVGWop9AfRIIixj89iUkqGIEGKJS5oZfX9J8P+eAd4U1+qIpFRLIyNtFIWwUQkUwTZosYEU4xfIqZTbvgFewwOZIQLtpP2NJrOPyTqSfBKS9FyOciC+B1ksZRpdCnKbqRqguiDjj1J4UhsLpWW1YaIq+mQi7DxTuipwZzYiAVIVG21Kg0yURrCpQBS/zpiBtHx+KhjBDM1W5TCFqqmLcpvuPCCOZ0waQi4cKg+AU4zLbOCgl7d/W4zqGtw8PCAr+7+uO0rnK55wi6z8IHaXM5DMw9biFQtKMizDXgpudWiNjjglLR/p1K1wnrmIcwcnLHNKVc/JxPfepz0SzRO+gMXvSmqGVRdNjg1eZHZcK1ReC214iJNH4tLLkViXVg6K70BrCjK95QcgpO+4oGh0WulSjYs1BLbtnB++KgWdUr40tiiElbiBH3NrF5ICnh0zxQbQ/TELtGva5pvCI5obORMaAfYgjlYsgf27llhMGPeOkM7BTnNBn7YxRij3mermx8k6ermBtfOv5vIQ5xT2eyAXtAT+zkduf3lAfCgD+yVQrAW1Z28b9ERe4pnc3Ep8Zay0LLbH/lIaL/tRjJEVNSl8zHVlApeR94ApEnnZA9xjKAhlE8zZZ0sbvxo5r00+LcCSLQyfb2b7hSe2p3PPbcVU69Vl6p0C4HLi1eymki9bcmGRdQ4efu66/Ei4zNlQNqdQVhIv9G2SaIq6lbu4qISBJMGqUyKlDSS0S799nC0FbUzcgzBHlvyqm0aPDCLigrE6Q/HLOqviL5Why4BI8uM57I4z63ZbqL/VMYnKzpxg2x//Kyq+I+Iu37WN357S7LBTnudsO7SzL2Oh+vL5nDnLw=="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Sum disjoint high-count terms and drop impossible starts before choosing a profile.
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
namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)
variable {d u : Fin 4} {F G : Table}
proof_archive 1854 "hVS9jttGEO71FFOKASHcyanuLAcIYNnBuUtSHQRiSY5ERuQuj7u8OzoOkCLFuXSR2ilSOE+QPo+iJ8k3u9RRki9OIWpndn6+mW9mtdGZqZvOqbRiynlNFW8sTW/oR7qg3W+/RzS15HD+1pgKwpJeQfhBzCFpqikj3pteLCZE3+lbU2Y8WyrrZq0xDhFuOtUySVBLS9J0Bq+v6EDtELaGmqOJK9i0XHsgidnStED4livlSqMpJ0UpMvcW2mWpLTv6vjEOqkZgPPxKPb4P1NuYtEPIHL9+dqsqWlAXASDR9DVMLTeqVY5prSrLHpoDlo6mLavcV0jL6FB6FQ3uhYJ/Y5puAKXoHMHPYFykxzfp/ubCe+4ePhzA27QKCA/TozZaehlW7//0PoQy7zn3FYSTuzPSgFmm2hxt9IzdDBHAz+AFnEcQBd4RshOFovmpxTwSTintEbLldakZyRIH2BgR29UJJPzRutMAXPS0eCFokqY1eZc5KoQUuYjodUTfJBLmjq7FMzPauljbuqsSvknwF4fibKYqjgsVF+kK9nyvEAh52nX1OBoqtaxdYsucw3gcc7GQyrafEeHVfGp9tjgDIZ+ObaEcqD4a/nEnepzC2F38D41gf+whivfWKFmKK9Qt0xVC1KW1pd7AUaDspVQceVbWTcAibW6kx7uPn5o47cnUvFG7j39FX7qTvJmybJHprnQFVe8qen75giwCk9FVT9faJK7MttilKhZG3nJrYvl4YrqalQ6MrSbyRqj8J5WBAZrmYQvp62H5yzX2bUFzAlWa3hq9Xy/XdkwsJ9nZVhZzenI9rv4+flh/yXFOzymP6Od933+BXs5hmR7x5PtF+2zz548kDE33z0VwP8WBiy/4DxFYFL6EpDJ3g3sfzdDTZrR6I0l8iN37P8IkCFOFMMWzOd7TUs/4HqsS5k0mRLu4XCeaN/Rm5ZVhB6BrjIXXOZSdXpsqHwtXiCDgbFOVo/TP34PvVZC1z4TcIVeYiprrJHAi2NFVPyRYt3fszRDEl/ISpeSLZ6EPYbyGl0ZAv1ztBezpCPqKeGQV762n9JBFfooF/32ShmfHNG5HEopyUxyxwJP/5gAFlNq1hopLwGqwAtvLsA/XmlUbF6vJk1w8MiGa7eRf"
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Combine the conditional profile with its high-count bound over all separated target leaves.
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
namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)
variable {d : Fin 4} {F G : Table}
proof_archive 2766 "nVbNbttGEL77KeZINoQgqQUK2FGKRIocI07hGOkpEIgluRQXWu7K5FK2fOqhCNye2gLtNUVRoOkTtOc+Cp+kM0tSJGULbWPDJnd2fr755keKeAyR2IiIR+BEcAxzoeAzFxwGAZ5esWyVw5ULxxMo774G4UE0+RTKdz8CAwHlt78Anu4+oHJ9OjIJ1xlPwSQii3JwEnSTccmM0AoiNAvQe0KhRvAYInvY4KlBUascHwH+GG2YBEfqkMkpBmEuTMARiHkyxghc7WlYUy5z3pPPrNxFoL/f8zr7V6+zA16ntVekJtii31Cr3GRFaHQGj0+egJOvpTD2NeOxULW1j3rLDOJCIWWTJ/CF75KOBYYmPBRMilsOxIo4ga6EzoWKtUSOpFgqZIsZSFBJpGvQSm7hbQXNq5Dj49rThcmRWS/j+CiYXJyATvmSuUcRFn+diZDPWdav/hxO8fSGBZLjSUEKIXCUlN/8RAkj2C5bMcveWGIiIMNGnf4sawfuUeNIaRXqdF0YCgUE6FYrfkGgwLmCr5qYTg4G359pLd2PgKomQ9umKT4t5CHKLTa6xM79DT6n9kDr6t0q7bjp4W4sR2P4BCRf4nwgTsLXKDkhPOr3U1qZDF23qnPvMqwuEf6elWqtmqnasePr1UfPlpMwFK71uqhNGYwmQ5IHfXlg5RXkF3iV8zXLmKGKErAq6ytcAU7GWWRrAHO3ezptMk5itE+10gYz6OtT4OWB21O3WQXl3Q+wxf93loMagf3vwTJjyvRA0fqa2/OWKmo9APbMDY8GG+zE6s1ca3DahmvqWJXb6RFE9PSYqXmxyT20FpwHNlC7LLJreLsLvECBXRb4VPzGYP9OqoXQGWwW5FwZn0YZsH5YKu7lRerbtePf8kx7VVL2VXIfl45c3POoA8Nwcsr3H556z8r3fxCielUnuHNo7VSRazy1/aqxBwy+4fCc7Jq5pl60xi8Ay4y1dIJtvWM6ry1deaKvaZRXgzzU66aWPv7GmU4JW8K81WCE8P6fVYBW444VsYxpLmhNPu/ImsFe1LI22TpdSZuZyGc1+yL21zoHuYAiF2q583ZQW/HlvrYl7oyIo61RkebsNzMyRh8NPiRb8spw4IxV3bpELxW+dTYlZ06OHw5V9dzBqL2cdS6dWIo1JG5Hh3go331/qQuFq2FAej6/slSdWYUwYWpJBNNGbCfHB8duPvzY2qnaeC8p3rnY8EE7J77UDJdOq3R+UCnYobLXJMOGVgPq8UKJjR/rIrPwXsL5TpeFBrV9Qu9h+VkU2VGwetOHtdhOy3tq9WZWL9j6IcuRK7swJ2Mr/PvPCvZld9GO7XbBPDZQ/vwXJN25uCA51UzxzMaDy+7163vXVWUuux3bQWvxXcDrpk/bdbDxsMnw60alMsVqn0H53a8dN3ZeHvh69Ki/4Yf43ae36cbQjKy3Gz4M/V+8sX1vQcdbM2z8BhOsG6eTUD0zm7Y6XzKD1Q86BcUsmxwpw6k3q5w2Lv8B"
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Describe the one-visitor law of the two exact hits and their shared low-residue count.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
open Live.ScoredOpening (Shape shape depth)
open Live.ScoredOpening.Collect (Series Frame Leaf unitAt point applyPrice apply_point point_add size)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1450000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
namespace Residue
open Function
variable {y : Spot}
proof_archive 1885 "nVTNbtNAEL7nKebGOtmEpIoQCqQHpKKeKkSPVWX5Zx1vsdfGu05qI26oKjdA6oUTNx6BO4+SJ2F213acKJUqcsl6Zr75ny9kERSlWAGRoGABb7IscYBE+HzvKeY0/7BYQlQK4HADCSxPBwBkdjKMGsEIyHxM5ERlF55abL/8dMbKfjiNDUlGMwdRgLaNHWoIR2mrRY3qNBzIjZYZjfN89mIQYqZcBIXOtMvzFmr8uMwz5egUeQQStve/oV7egoqZgBmwRDIgU8zqwTFOyhzIIUplG68IIfK0cX0UirKsYCkk2caNshLzWKMTXSssTGFke/+9S4c+5nVtvU4dWMJ8uNbx/QrxxQautnffZJm6EU8UK6h+BpmQigqZlonLPrr4d422sbdmcIaRSCn4emLtcWg4oDY+zuggvKMjfprSOX1JZyefu8AA7FZBbV46iZS1GVwbWSmiLAkbZ9aKrVnRQkIW8JDB6AMrBEuaQs6ojLMNkH44eMuFZMq2fRKgs+UcM2gc6FgiK1JXlGnXasnFKsEJ5IjeK6bC0eNOglyqomSwvfsBavestl9/Te2y9RaZ2FXVI3voRlamzBPwzuMFCyeXysOybBfNiuufWVKzdxKmUE/0Tt5YgYKqESQjXCr91D0256Svqb2O/ohNQDcvslBXLHmaQyaSqlWYeWtNgp3yzNVZJ43I34nai9LiwIr3zqlRhS2id0+7FeofwvGCD8rtisVKGwBgokgAj+y7P/a6jR91CG1dL6fWZI84hiQY+86jkKqBqD1I2IfsFtsUeX64PFNrYZt/ZVV21f3KDTzJJMS6LZifkf79A7L0ZbvwfbMKzarGrGdYdUlbOwmvX502b2XeNrZuKy1zek496tOAhtfgKRgO/gd7wSaySlPM6bAWU0p1vJSnxchpXJswh31aHfa2PoJGbExXGq/RQeyJFQN7eIapSHtxT149fWXukfOhZ4Y0vTB0Qy5VwX3asrVRcMWQRZ9RTXGaOSmPXM0a1FS141tNTtagz7wUCUxVOTPchRQpqL70bnR9AsNbR+oa/AM="
end Residue
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Iterate the shared low-residue law on an arbitrary subset of visitors.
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
namespace Residue
open Function
variable {y : Spot}
proof_archive 2056 "rZRLbtswEIb3PsVsCkiIYDjbtE6BAi2yKpRkGbgCI5EWAVmUSUqOjK4DdFf0BL1F9z1KTtIZirLkB1D3AS/CjMh//vlmyIwLSDXPpIXAwBW8U6oIIXjC5X2lLC5jXH6QJazh5fkbxFpVGGwweKc2sA7haj4BkAIM2JyXkEtrIIYnaIAXhsNskmEKIbWx52hBoTY3JCEYnY5hBs0EhZXmK280yTnLfuc2WF9chuMsW/wQM4kK03vLtD1IjDVAD8Kg+xiCqjY5bKEJYe6+7n0PRF2ChPk17pRTU6dpiBVfEAjy7FDIMtVu83Z66WFQhY8tyqXMcAMGVz9/gJGrCh469YhOLTCuN0NIJJUyoEUREd7IKssKh4E2PrZJp5ZTiZjjzetrL5lHXsEdo4K8fE/U9cUD/Sd0XYNPUvO9PwNYXZ1CRSCcRuRn40/q3z/oCNRVVHKmUWXD9L7CHSqgg2nDCngFG5nZ3A/ifKyryqKFhzvqi9U1p79u1+JgUg3iQMUukRdqkR7HoJnTUYfZDsv25cv3WejAnb4sgsAzy3vuQb3iDHvmm0GQG4IsINhN6wypYD/6gIXWB/qmNeHQrUDX5ZIuc/jpwXGGeIFqM/frWyLLrE6tVGRuyUuuWSG3Es8JhGZz3PEZtlwrdOJkc9ZwuIHg1pc0G5VEfCjNrWPsMvjuufjCCYywjyd6v7s3kbQ8MbwQkaOSpKrEzxjUSCwhQ5HMEr5eOIM0g+hf5r3Lglt0gQ66Ue3pj0bWbaN5fHn+2qXg61o2EODOKWV73/1LAsnedSKR8RUKvcVKqyxK1WpVW34w18eT7YL4XpAD/ybku/LIX8KqqmgjdIdV3Q69BBEufH81F7LksAO01MPQvE36hy5n5dJv2vPdlbY9NWHDzQ+9ChyM3GjHMHujIFKC3sFRwx2WaHiv+kcx7wvjTyxFLziFBYcKODbA/XY9wwMlXyKxj8xOWZa5gYCgm74k3FETneIZoP4Ppr+FdBai44rHd8NXKorJLw=="
end Residue
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Integrate two disjoint residual populations in either first-root parity.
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
namespace Residue
open Function
variable {y : Spot}
proof_archive 2024 "rVXBjtMwEL33K4YTthqtei4UtNsuR4TgsIdViNLEaby4cdZ2mmYBiQNawQ0hcecD+Ao+pV/C2E7SdLd7QKBIiT32zLyZeTNJWQaJrAqjgQiYwpmUggKZwwI3L3gB17C7/Q6vlCxR3KDwTSkNLjNcvo4Nw+XGLmUN1xSmsxFABiTnaHAOE9jQdkMSWaQgULig0Dh5xpU2KNjAGPx6gfJRipCW0uQHgBJIcbP7/OPAtXNHVFWswKiKgaBvL5MQiBdlsdAMyCNBUZyGkFEEhI/zYFRcaIFWgGwRz80x6+7bxlQVwOEKA5g9swFux9zmY3yF75uxoCOTM6nYGnTOMwNEg9mD71SPuEDTXQSogjgLhL/H5vUQ+AzuCskdrcymA5YNWuRFWiWGywIKqLnJUfQBbpiSFrzKhNvrKknwnOcodChUDZfcMIUuInsYxWUpmsfBUVkeOh1MC9sacBl0As3XJchCNHBp4QU96uBlbE7iNI1irWUS7vNl4qVg8P4Y4z4CcVX/8gl4gETh7uT3rwVw6hM3YMhD3KwH7HRKLd0dFRE3FjPJpdTs1HOxxmS7ezDkSKJYyo1n2cTeo71MoJH5IaEpZK0J6K95Nk7QZ73XteREdS/reqDeVzKPNwzOgViy5RiIjRw/h4AxLzP3Ri2eRQVbOboyW+0UIlzknalTVO5Q3g8b9h059Tkw0sQiwtZdqbYF0GZcpF4UKb7KjTvI3cmycSzqDAeIppQaD8MOwFkPYPEwgIUt2r8AOMeoB04v0KkbQrbeR7z2Z//NbRJrZin29MmzYUt46gWnwVlgx2Fk6eRXjh3BxaBfPEMCB8dS/KSQxiv0O6+ESXZi/PYCm3Vs9KClg9Nwh7j1t2072pEQYU/2vWkF3mPJk3eRy0vUP8QGHNl4eUr3HZxybRRfVm7gkBJzbWQdq7RlfEMP2hTnKYiZ6yPbzM3u68+Jb+a/HgH3B2m1ZjFiaNud3O10W2v3Z8Hp6SoMc9qt8K+U9W1ni7nmW5gH9nqwu/3mq6GhHGQB3c5tsRXLeMG88wFnNvbO82h0MBTbcZeGrZeBXT2duYxR78LOZSD3Kwc5PWGCr2ngfjXhof3789bWNBz9AQ=="
end Residue
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Certify integer scaling and rounding for the two residual populations.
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
namespace Residue
open Function
variable {y : Spot}
open Pair54.Flow (force)
open Live.Radix (force_eq)
proof_archive 1724 "jVS9btswEN79FNcpYsMESVF0SOIMTZCxKNoxcARZoiTGMqlQlB31B+hQBM1WFOjeoWOfoo/iJ+kdRUmOawSBBh3vj9/dd8doOjViAe8LbSs4GsPq609Y3f3Y9h8lIoU4qiwEMzgiDYMgQ8kFMxTeRVZQkrRWIOEaChifwoW8Fcn+IipgRu5Oz1yuuV4ICCqwGPpa62IzXQ9qPd8IINUmxsA3kd2PkgS1h8y51K0ZoLMED4R5jZ4vBgxsUAcv96p9q/G4Z9s/6/xqxphLCmvpYq0SqCDYQCI7JAsqPMMfxcNBlwB8pP0v8nojUqLgItnI5kIbMXfdCvVso2HbmXD3mVplQM6BI20GGYOxJ/Dw1fMZxjgGyAVN2OdpQ92tlbi1bY/wiP6iQp+T41MvW5LdDZWcl6BV0cAlXcYpN6ec3JUXihves899qaT0bSfRd4Y0FB2iB+8P6MOpYaE1tWilNCoqwan4lqfWtHZ2DpMeotJmHqp67vAbqbJ2ivNIqkdGbzxqIRkRU5OsXPRzHRJB3i9DHp0qJWXfzHQgzV30RNYC1Wlb/oKOQHZ1qSbbWbxSjse2HkckqIFKqZI6tlIrULCUNkfVJ/ggjCa4ZgmXpV6GdOZaCer25BhMWji3qo5jDJN5t1TkL60wuOMhGcOoLItmh8uc+9HklI5MO5zYjapKx5M2FpNS35dCZrkVuEHF0IwYkq1DTCS0hRHHuOa+TMcwBM8KIiBhEMMBfe4CqRZa0mI9Jb9/mmKjS9fLIN5N6FXoURZAsdlAp0/vCC0xldXLyCQeUcMeXIsTA8XYQacHtFnd//IPwcczOEfjBdZy42xvEcFnCBzMb19AcjjD/SPL3z/nIB9f83ouIpzld3oJN1StrhW+mgXQJc3a1DBY3f/26/bgTe56hg222qLujHXSOVt/GWgCEllZI6e1m6oSYwQkfKptzrtRH4TV3fd+DuhA44H7TSMhbqPYehgGESc0E9MGSl1J3DZpGyzzAE6AaPGoYBc6VAx3Lhz9Aw=="
end Residue
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Price a low-residue pair from its two exact hits and total passive count.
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
namespace First
open Residue (first counts Slots invoice)
variable {d : Fin 4} {y : Spot}
proof_archive 2673 "nVbNbhs3EL77Kea4G68E2+hJjRLYsY2gbQqhPgbCgtJytYypJc3lar1Keyv6AAV6zrV9LT9JZ8j9kyw5QQxYIofDj+Q338wo4SloZpiUXEKQwARuRQ4/hDCZQsKXIuFonV6EJzbjyvA1SLVkMi4qYZcZBBluMFwyK1QOCTBYhGgkmHN4DYmbbHCWiA1CJa3L5ATwz0G9gwXaprBUeQJBdxXa2qx7UDe5brZPYVEjRFrm/NGCwGGh8bJMii2H7JkBr0AmprWsQRulcRfOyzxVMumf35znTyIIsdagctzzkW4X84dYWB55WmhmTUnf8x4LD1zl+E5mIXOXkMLC6x/fDLGkqiJV2gJBIsPxq2Ry7pzUmq9Yx3TB1vwXVcHnGgm808r+gfzg0KqKmQRSJgsONVIza6L2AE9//Q0zfB8aifXfcPdDy3YmbAEzqGEDp0CHNwjeNIVUmMLibNPRayr4SI6xlmVBjzQ8FTnHC1iUAFKyMhQCEDB9AwwJcqbYiFVm3UJMC2/jnp6cM9PPmocgV7o5TUf4jvEG0bfcqOhXZsc0iNcqmfe81Os1t6Y+wsZAw8ECxx+YuS+IhqDap0QhpHmPEULlOXoCtrRiw0ljNVQhnDq3xvGOODvmGQwY3V+bNihNDAbLZ1DtBmNvrY1ExtB2Q9NWFHroWu0HC4LHyfQsHAize2r3lFaesUgLpz4vgN+BPyIyntaOAhcCliQQh2NrWF7AzUmCdcNTP2PC7LKuocTZzMlwhaOnP/9xyvyG75BC5HKCj++kQrYmU5/oqLJPIFFQvnRwi/+pJUqGUSzhIjwVnYuX4p6PJp9PzmdFs7PQQ+FmHPotaD4/LfFfjmht5Kx9EdSqsHGRMc2/pQQekKk7HXO0gm0vyu8gq3vpvS/YTNIFMIcDFyi8FZ6GhQFVuO18L8lXK102lw5cFfVXY6i7+7BzvXrBdYHIjSvyeEnk4ec5fl658ZUbX8LFCOcjN2szgaBTgh5ICCOzdqnKqCCF7Wzhc2jV7Ezb/Bs2hzPYhnt2bCqUfduwy73A63tn4xazb2hu+su2bzFJV7h307BiOj6W8nWfkORG6TOnKneDVrWwDNPk6cu/l9FV9O7py38Et8yYWfHYyTDDfoUvOhbCHuA6uo3iAwBBKoWGLCSc+gDKxuF013OiGeyJiMe44DJ1l75+ydd53DYe7kER3cohKI1ZQv3yJnKRbD6lKCzPucG+ORzPd/ttr4voA7NGPI6xtxRx1xn2jSrnz2y2UoTq+9Q5jTKWrzh1pUMll4WO9ZfKsW8HQVugjgjq0HIvrJHH+HrrgSM6/xqA0/3mGcAwIZyOf3Y6bnupRpyF061b/GnYa4Kamgl209qHqInOfO8n2rbvNrsUoEZekXLdr5v/AQ=="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Integrate the indexed disjoint near estimate over the two active first profiles.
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
namespace First
open Residue (first counts Slots invoice)
variable {d : Fin 4} {y : Spot}
proof_archive 2392 "nVXPj9tEFL7vX/GONkqj7IpTxVJBu1WFhFSBOFWVNbZfYje2x/FMnPUCEgdUtTeExLkckIC/gDt/Sv4SvjczibPZsIUqh3jevF/zve+bUWnacU9f6LLhnB5e0vbHX2j7+uf/8n+W85wy3XNnKFrRN/RQrDFFhiy+P9e6wmKBT58+Rv4zou2bH0hRCvOXqlsaWk2o40rZUjd04XYkf8WqZ4OkkkyMT1VlmLZvf6On5TXn015V4ctuNNKSlIpa3a5DLkWz+MhwftuQHnuk8HCp6Cjw4sHtsAdHQfGZLVh3XJPKX6mMG5tYvVFdTlEx4KQDTv1mv0cChasTnObubOL0OwqrTlUVV5Rf2m7NDo1h+/bXmeBH6YDAAtjQFVz3qW90wyGNBMH1VG6XZp8l5GExRJIgqblOuTvIQ0M8rVtqnXe3oRflPGm1oW5evSRlid0GX6sM31Mz1DUM62auq3w8LfwKqWfaqhxXf/8V4rbv/oiuYIun55P5uqGELj+lYLnYvvsTvg1fIwp230emDKiBZpOyMdxZaREwb0pbSGff+a5QwJTYebEDdFJMPCYvD7r21fm4OIfajuKVNvx1pS1oDo2AdQ19fMTsKBMcA/9bWuP7uW4D48um12XGh6ONSQIi389zVXaUk4QtRiaNZRO9BI+Qcq+TXCSBSoX0c06fSEIseqzysi9zaDm4fDt2+b1XyTMYgmpXQV+L+F95GvW0wcZXekOrHWvXNauGomCDUow9EOpACIlFqUFKJ/QKvEZQc1oIEhYOUaUzVT12rce3jU+8MeTEOWp3eyipF+9WUn0Tj0LRqVWYFobcThjzlI1jhTo2djwHRLh1EtupxtCjBOdjU+ZrnobxyRRaEIRDQ0lemlcA1nqgE0riMZGDKKl1o0lodSO0epSM0kUfGCW0VtAMv8HBE4lr6RiYM9aCZg8UpCPxxuFWAu0NleCrhLiKkOX+TOixkCM5dV5ht2JLSyl3f8axc/AjcnrztwBuUVrGt0wCMkxX8dTlSXjljyaNZHrdWDPZQQel2sn29U8eMAOFZgWOLC3mvcjQizDTzaL7rAMNTnAlMCwxhWrZB7dCMcBwrJbH4vfhYvH6aBQ2ZnC785Y06d0deUN8XKH8o7ecmky3u9v4vS/SLjp9X/TJ18pHH4r8/wrcS3qBSe7me/zmDie1HLlmO715wg1QvXPO2Uf3eKTeY5zx/tm1G39T3oOaCx7Gi+BDr5I4XM/uXUoyucUcu0AATBrjxEwS94v80+AeB1wReGPiw7JOdYHU9EwerrN/AA=="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Sum the common-residue disjoint targets at their three representatives.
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
namespace First
variable {d : Fin 4} {y : Spot}
proof_archive 1623 "hVTBTttAEL3nK97RCxZK0hwQJVQqCKFW6oX2hJC19q4TN85u8G4SAuqtQvTWVuof9MvyJZ3ddZy4CJAle3d2Zva9NzMWMkdWaiM/yhUigSOcFwoDhiin9eVMW6wffmP9/Q/D0bADFDnEsA87lgo5Bvv9vRyHkKWRtO3uN6YOeehKTnGnlUz8FZTQbZBz522rucQQ94P4MO71v1F2pCu6QN5auG+1xJWPncppKqu4yJOZNqjy8ppO5yrXpYDVS14J5y0XsgqBQmaFkNifyErJssHBxVeeSWUTU9zJFtUjRJtDCHaQUUYCtkv0TSA4aEA6cJuYeMvQITOzsrA4fnvyHBDvmZj59DW9owsy5ej1CQ0pSoYJGUIp6CJg/fgLK3o/Yos/poS3UhwseImJy7piFN6yNfUWyNlrlOKNd5ubKaYzwl+YbOwyBKoMWpUrXBG3pFCGChK7pSnUqJRWq/giboDEn7glqY1NuBCxp9NYpvOdY53T8tpfWlGijth07GdtiU9LwxGtP+hCSUEbBdIaspHMdW+4Pqs0gX+v9eSg0sszKnAPCt29tmWKLvO4dgWL8rkizYcnsMsik3CXrGqPy1JbQz4jdy1jrF1xDzfRpD8pRv1acltoRe4cKaEdOx49HEP4zYJ2oliQqKJ2CVAUp4Muuc30bF6n4ASUTtKnJ2lDYeziPD+T6dlmBqMnWVqGHttEp69Fp/9Hp030/bYq30JPZ5qG1eAGX2BgMXq5n0cVp0W4MgSQHDj3e/L+8dfHYqfHw8oudV2Y0CmuMC8SbtTynG1or1JnvDz1FWBt41kw7kyQzIkkSplYgmwQueYvw6iHthn7zvGYTrXr7QnGoMq7elNlqYRUJxL7gjwZ3iX1WG7/GE8bMKGn3YBJeDxc55LIm9rW67N4/fCTxivhxujs2v9ueWZrxSo9V67hIjd8zsv9cHfnxBtC9ufszL07/wA="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Track the common first active set and the two passive exact hits.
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
namespace First
open Residue (first counts Slots invoice)
variable {y : Spot}
proof_archive 1788 "rVVLbtswEN37FLMUa6mwvXTgFrZToOgHKJplYAiMRUmMZVKR6DjKMqveIsumJ8g+R/FJOkPKkpLGRYoUBigO5/HNcH6ORAx6q04ybUrwchjDN50z8BLcfdJSiYjh7rsoZbQRbx1sPOkBxBsFEs4hg8k7SOjqgOEBfkcMj/E77GeBDFAOzlnPpEIXYk22wlTn4HGk/cqLVQkXaK5C6STXBreXcE0W9ZYUY7QEkAkDKzQLy1TrUkwNXl8aeSmAM0B8A5oSKNf5JuNGagWeElcGYp6VCIUKVsxCpzCACaSSntwSVUi1+/ETtcNGm6EbVnVNqvryCNUYD1ETP6Hog9dVdhj6gMJH4q11emMs1OkZOX9WoZGolOsctMpIKLZwis4MfFyGtIz8XC5XoXUwbH4eJSSkZMiIOYTlDg9hFsidcvR7Dp7EuKcYdessSEr5gVBjiid2tUUAIONQCUz/WQUbFesschwG0qP9gbt/BHotEs72Vo9bq00YXmm54fmr9ULEWNawu70r4sw32vAsXGqVFC48ksLDVeTOwkImqXGalDRojRIyR1y6YMx/H+5ufyGrYxjiTlyhSSdPi2R3cwPewz3m/uHeFZ/XNXnQ4gGDr2A4rhm6nVimPBcv7cXHM+F/NuZg35gEnb2shzHzUxo5uA5xndn9zO6xQwOUAyu5YnHUMVG3025tn0yclwySGhdjTXZbf0CN6T2dBqxGYzJiWZSm0VGX1yed7j7U2/rMcKmoFqf+zJ9jKdUe2hlJgXFBbHHH/gc//ANX1TjKs2XyCWff52eyNEKJIhQX1PLLlKtEYPjasTDpSN7zg40c6ff+5b0BPA1jc/R4XgbwXHDbfrLT4jO9t+Rr8QVRXjWeULaxsG0wT43e8iJasNYrvFf3//6vyzmJo+ENxZOGQe83"
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Pay the common-root near term via the pooled first-opening second moments.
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
namespace First
open Residue (first counts Slots invoice)
variable {y : Spot} {g : Joined}
proof_archive 2137 "rVbBbuM2EL3nK+YoAobgTQ4FgrpFisYI6i2waFFgF0VAMBJpsZZILUXbcc5Fkd7aQ897KdD2t/wlfSQlW04T7B4KA7Y0It8M35t5cikV2a2RJWVLuqRvrMY1o6ygErf7n//AdYurN7ZldDk7I9JmY3Uhybu1pLAsw/7va+s7amnJznwlrZNNQOWtdLyWQlF2A4zCbqTr6D39QB0+S0ALhL8VboUo7iTudrR/fKQHayQpUXcpD1IjM9HSCeP7eAIR+MzjPTb++id9Ze0qF0UhW48zHVeKuJ8oU2uDOmdf0FzfyzLfiLq/8lsbj4JtS5zZtutaeG0NEpyzJ4ELRi1jSHk5o7sdoCuxkbRA+U72i6axNDwPCXVImGtT0/7D307Vk7k2+YN0FuwQ33/4Z4BQYUcWTs8b2dxJNyKBdixvWpJY67b0o1a8tR0B7ZYESOnDkSIu308afQ9+C68BK9jkhJjbsFgqaE3rRgrDG2tsrHQTKv2SD/W8xZG89SApq+0WODSjU2piwccQtyoSlne7phlQ3h1R7Np3upTPIF08i3RxinQVFn0nAbGWed+J3K5I5eeJo6gvD4dQ+SvIVuruJ/S0DwkPOsdeOLZt1sQOFNBzw0ILJybfTt5FZq+OZNWSe/DbgSHsWteQj4cfq7ixxsglAirtoLQghSnzulhJz40Z9ySaBAlfeBaKYUMt+19+64WKSZV/WcGHg4JhYwtsnhJMxtddBTmzNDn7x7+QbUbToEkK3e2o0017O/B+HXgXyqMhF4HZvtKsqKzt5JUfdRpa6GEou5HSd5O+U6FR5PN6AH0dFb+BXJyuWR6ZRecC1Zqlu3Kg7ZkhZVE53lWilYkmHHkZmZL3qIJe1uX1/6LJWZk8840LNnhqm4ZGxhntMtVdONtSFmfQ2e3X0mBwTCA8xVqhHXwnzaivRTc/Hw9+cJODNSEBO3HZWEcYgk8x2dSZwWin9PnpAIZqKjw4Cb5KfZGtnj6YRrv9bHDm/ePvz1v35OOm3VvzS4aceH7qyVP2cZNmB39+Or9Zt25Ck+AnDs2Oql2Ym5OX1g1Aqh0b2eEiAI4UC/adFFTadZ4rHexkdTlDMeGoyAB/Tjsgi1ZalvPzXoQYLSqJRkOwf88JAmIczvi4K2w7sBnGRDnbhHdINVnhrcEQ+a+pfdoLjA1WGc0yFTqMbRXndHGYqEXes5aSObs2ZfjHMOrnOOEBjLP4dfYv"
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Price every near disjoint target group, with a factored high-count fallback.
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
namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)
variable {d : Fin 4} {F G : Table} {g : Joined}
proof_archive 1798 "lVTLbtNAFN3zFXdpgxUlAQmpIkglUdpUCLVVWVWRNfaMH9SecT0Tt+maRWHHAraVEBLlC2DNp+RLuDNjx3bKAhqpue855z7CBQ9FXqwUCTIGlEVwIzh7La7AuYS3sAeb959dcCQolF8JkaFCUZynHJ6hPIcD1M50Nmoxykci5Yy6jwD/HA45hMCaOnsTNKcR8MkQNrf3kOO3ShiHIdpZJplxwubDN3iOAd8x28omKMyEZGdCkQwoxFDXbjIdTKWTsQ19am2I8DFkLJagyWgSGq9OdEJ40k/JbcrQraH3nKF1IsedLN5moS5KljcN9MUFOAkyL1lGVCo4giYQYJcS3cARvABqlAo1mlYpZbQNIWgsRLGqUwmMJkNtD/r2wNgt4EN0SVaQkigGEdGwLOdLGINTMkLNmGDudrUDF9UjTA1Fxcq2UTFOy9Td3H6CNf6/BULfkZBxBdSDuCQodF9B4DA3+loPzeQC7sk1o4MKR2YldSXAaVaseYuascTg9Bhrvj2qNVFDVpk1cDIRkmxqmub2jTNr1DsHwRoTyys4rx9eoiqLLFX4zdm1wgWdvDS1ZZoXIHi2hnMSSOTqS5wL4Diw88yTq9wPBZfKv2Gl8CwlI2bML1mULR9WrN+p7ReNHbf2moSqs9R6YRLA5dAr4QRrEDmLidsRW/oywfbhOV4MZCiKZtw+fqJS4NHc3SfEuxiMNnc//i8rwKyxzoIjk5eQisFCN1GfkYXotIuA6KIVxwLJGoltN8TEIZG1C4e2eaaYHsE2RKY3bAlEwcL4RKAI/qYghn3PRwD6SZWkJZXbprSAptrr6ArW6w5GrXPWcTpRlhaQuJ0YAyJUacUMBA8pE0rNQA2c6d+jyDbK2zdxMxMXrP2QSHzJXPFkbIy/f1okp93rH5sLQWgVbL78gqQeiwk81na8XMVZad6D06775IHb8jptZruD1uA7hpPa21nqyksjX5UrGzLFXi1g8/Frp4zZkYfXhb97/VuESf/3aQzNmnrbhcOn/6Ua2a0WdKote9ey2L1SpMNZDFU7nTdEDeQq6Ay0x1JznHozW7Yp+gc="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Certify each noncoincident first-leaf contribution at equal and twin roots.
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
namespace First
open Rounded (readTable unit axis)
open Live.High.Up (Table)
variable {F N : Table} {g : Joined}
proof_archive 1857 "xVSxbtswEN3zFW+UUMNI7aFAWidABiNIUCNDMwWBQFsnizBNuhQdx0HGDunYoX/Qf+jeT/GX9EhKjuWkRZGlEGAdj/funt7dOacCFaniVCqF5ApH2Hz5niKp2Do1RrE5xIgPn8RYEZ+mbJ8bqSnng8YEeYM5GhwAsoAeHMKVpHEIUhWxE0i8H5uvP/Au3pmVvrRyQpgiJvGhcEKqEQmLK1RcNdykeBMYDmv3MLoPcmaey8pJPXFt5u6Ju8CYDx+FnVX47C/FnNhxac2iJpxsHr9hjc3jI+6NJhQiELFL6mBqhXa1x5d28PlCjjXT8l/2Ijr8/h1+wCoYS/Ot+JmZITljbhUthBWOdoDMHX0klkQe2oBh2j6lUeSyYPzcaOM8l3YEkos/J+/tBo/S9qlOfs7wibkl6wEROA0K7+pb8mlhFkslnDSav/ctBjhkqUOObbsiXPAzDDx4MEIAMJR3lHdvhaottzLctWZAY/9HPDRJqwpXaDt6+45+6vuN8Zrr2BWuGyqdJvcNX1QLJR2/Nd05EAbHgVQl5wsYrda4FuOKtMsqmRNKfpKu1AqUdqrlPJsYXbnsnqzpiDyPRvyIYCrKLBWhTju/pxPjGHYTXVTwhsGnYRi/cJJFGXgL/KScgXstkIzXMHOaihRlbFPzCXWRGRcB3QnWvNk4Dz9H1sJiFiAxsFlCH3jBgeV2VhvRsoJ1feXOPR+EnbXwfxB7d0moxSSjMU7rkXmxmY3hVXyuYeK7xDa/UCw172259vqEPY3flO08axa9nv3XAX/9rBX1GN9uJP5PIlNm5ePSLs8VJ3o47vbw4QHU7R3gZUQpp+UuxPcujOU1gzqam3WTbrvk+WRhb1q72VrMrao93s/25rSUfbrKTNFpnXY0dsYJ5ed/agNz6ZmfZByw1IVReaCEhTVz46jZM3x4fxwHcI95aYn+iXt/n3v/P3D/DQ=="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Integrate the coincident first leaf at distinct direct groups of one parity.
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
namespace First
open Rounded
open Invoice.Fast (Card Sheet)
proof_archive 2276 "pVVNb+M2EL37V8xRRGQhSW8B0qKbbBpgu23Q3V6yMAhKoizGEilTlO2kKNBDUbTXAj3vpYf2b/mXdIaSbElwt4dCCMKPmeHMm/fGIo6t3MBX1jQVXF3D/uc/YP/L75/6P0tlBokpS6NvTO0gWMP3cEU3DIIaHK5fGVPgZolLH5lh6BnA/tefQECMp2+FXdWwDsHKQjhlNFz4G3qikGIja4xJsejwThS1hP1vf8Kd2sk02oiiW7mtwbBALwWVqZouloBzNjqIpwcCLuafvr9kbKaNxjqrxom4kEBlO7OULpeWiu5LfsTVu1xKh+vTQFwd8MVss0bDDp7hBRK4/hy+M41OsZQ6F1amsIbHrvLeJljPd/Pn+cs8YTN82lhZHtLgZjV+/x7XtRM6VXoJ1JcHoSxFd8Jip26ETaNSKE3vsMhkmbSsRfABPR+sqai2k2aTkrzXgAXrLu3gANGhFOo+xM/oobSzxvc0x12OfYY3dPm12sjoCD8vjEhBoIndwgd/SSfhndJR3ZS80WrDM9PYBQgHb/pQrylU8Fa4JMeSn4zSCGjOoosuUJ9ZWOdmC+v5mDETPsx9gfBfrBkHubwebT/DqsGUcikWGE3uROIm/aYGPsI9PEBOSHlpldjKVlgD/QQJpEiJJyRF0XOMUBXJiuyQLAzI5ByCp7PiyBQKxi2W+8Mh2I8tTU70bonv5Hh1EOUl9QoPN7BFLl5h8ohb3/yKXI8qPYfWCnXaQRc3RBzIvHyDwiSiuOkC+s1tu8GUSRMKVqiHzhVOSd3LXGmNMQVsWL+OYcvQO5A7Z0X3Gt6fDfdoc7ZijFEVHRc9Zd5jUWilayxYYiZrLOEa/3ojL1cMBMpv2haiTNKIDgMipF98I1y0M5a/SOQ3x3dsVnSsI5jC94sBSYdDL/DR+6QRilRiyYSnRxMjDS3ikxZ+rABQCRZ5dO6/DlOcMBMHUKgIApaEb2WGKiFCcPxes8iDweUavuB4bWJHU2D/8a8vw1fhzf7j34RMgtRdSl7IzOFzAXI8lYlKJes50Nd66wU5NA+yQlWoyYnXFv1ejkKtt6LiPutT9l70t52pzyu8JXhrVVZgdPEMHwzJ/F650C/eoVeoMu5sI0PqlEhTXjcxT4ROZOEzC1uyht9WUuPsjDy1Qk+hxVhMqNj/raWJkppSCg1BdxacEhYb6OrffgVxWB1mx5IGsSMEB7pj48NWf+wguZG2Jmoaqy2YaIsdR3zPKF8TR1RMm5UfQvfIFyqm41lLMmpjiz5vcfDJ8VTVNMI9BmxxjEwjj5rAB99xfhxDkhQ5dnox+wc="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Expose a bilinear first-rank cost with no rounding between the direct and hidden classes.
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
namespace First
open Rounded
proof_archive 1595 "hZTNbtswDMfvfQoe5W4o2h0DZMPWj/UyYCjQU1EYsk07qm3JleUkxbDbMGC3XfYGe7I+yUhZ/miWoMghEkmRf1E/OsMcOq3cV6tSBHELC3j+8ScC0dLqkzEVLbeQjOaCVh9r02kXwWJ5BCAtSgp5k0SQdxoUPMDyPVipy3PTOriFFnJZtQhnwHnYfwwF/x+5FRqL9VQ/NuUBCZKWX6QtW3ikXblfDqkBEF2NUoO4MRuOZU1rUuR9AE6lJbqgiLVJOCX/MVypLWYna1lByVmF0hoteddUBLfOynCGLVEEz7/+hozTQcGXvkB9XNKZqadcRTSm6SrplNFcMdoxnEVQcDsheaKsK7lGuOStTJ1aY8x5qS+L5S03ZbFsuQWLJZ0aNIlZ63duQtYooqytqhswunqCu8ZsYqPxHqSDS3LZDdxdvm27+oYK3bMBc6UxZOqaBm1sTVWFB16pqcyO8wFWXsOHOKR9/vm7D6y7ijPjlu4EtIkrjPnP5LE21OsitqpYub6JTA6zMMEjTpSuwObMQvIEpsZC0jOIPrnWEEMcHWUEc424D2Y3scTMfLamawLaGmpIIRuCPdUvn4+jZh2eO50/Lriq573wqbjpoxpCgh9zoGPEpNfuNiYaJ2EUz7f/Ngr9DuKa1qmpa6N9mUevyzE2YkUuiwGmd0RDMsxCQaXmsDt2wpXfnzLDM1gGpWJqYCgRQH+d4bkh2Y1IKGLI5IzjealMKqtzLzh6abzojdNMMEv+NnGGFLXyFGSYqgyjGbEEFY2qbgnA2QgOKMmekjHafyliaqkZPxOB3D3Z9jJbYe7+K+TorqEQ39V/ceIe0eHnJzLMR1Dh0+fu/qC8ze5g8RHZtiZ9ZbB6kfysrO+amreGTVDHkX3YIaWHb/AP"
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Normalize both large ownership families to one opening schedule.
namespace ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
open Mean Pair54.Row Finset
open Live (population Pop)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option exponentiation.threshold 4096
attribute [local instance 10] Classical.propDecidable
variable {q U : ℕ} {a b : Marks q} {r s t : Bool}
proof_archive 770 "jVK7asMwFN3zFWdMwATS1xBIhw4lYzF4CqEotlyJOFJjy3FbOpZC10L3flu+pFfyO6alGi73nvs6R5IRXKd8h4Il2/tCRhzjAHMc374mGGcw5N9onVCgGtgn71YqKBzfP0tsPgIdOwQBbJuCj/Ee8wX2EyzKzPkZYpZkvLK2hPKbZ+qVKspDI7UdWkgjCHrFC081FtdI48TFWR6GlJfCgQVWdqrnjBTrkamkJJzFlRRhtQQ4fnxjduUE1XJKwrbUEe5QdVhDtSYo2IFjSe13TKaXF1NfF9NIPkjj2mfUN0g0M2bNFCDOFX8yYIhcmMndI1anrR42Wm89iGBNVVapJeU5s+wJPfDsV6lmKJbKq/fpC7b4yevUlKvtdpHJU+V1/fbTBF5768Qk64em5Sw4i/5P2VUPGZfwH4TLLY5jx+3eV3W19LN+AA=="
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Retain both parity alternatives and twin exclusivity at root labels.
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
namespace First
variable {d : Fin 4}
proof_archive 1418 "nVRNj9MwEL3vr3gXpBSqKl3KHoCsxKFcilYIqReqKnJjp7FI7ZC6H9kTp9XCEXFfxIXlb+WXMPamTUM/QFxae/zmzfi9cUwidC5miFNmQi6XkgsOL8FzbDYcDJNWI+BZNFirWtjTAJPiDJDK5BoSgtbzTESSpfJaIKlCCxXrlLtiyHI90+YBmEoTyniOly8uoWdiys5M1ZdU0hBJ3doaBfXyWioMqf6yWn9EefPVrS561A2RYtuvF6XzK/goOkuWYm1/KXMiplK9MlhjubMr7O7QZaKEqalAReVRYdlyfI9sH44U5efveIry9v4YrKhhtRgOS3o8plC+wmie6BVmKfzgnNpAHqdjeyxQfvnREMvmHFAsYkorGZFmGZM5RlfivaBrDMdk64LkekvRZ73OG6ZE551eGOGE5JWQvZbTzktsgLteu+5Kw8Aqe1LwXJCvUis7IRtBPb92a1doL9fa0P8Q3B2Utz8bpv0Hxca2hC0F+nZbDU+DoZm1gQ924PWsnUqzVtGZdTS8JoHbDwBKnhuQ0BwJd8b1MSC4WLPIoLy777cH5d2vrVtmJVWY6ey0sgRYVNruy2JhdP0ugsO4qvOLHroO6G/F/if4Ud4/6vt7BlCdT/R8Nqi2q4nte/Rk9TIsgR/QmN18w6GzRks2Hvj1wBzh2885zu9bPtc8OH2yuMCTDyJXIrXPTc4yaJUWGNUihDoe73pqtKEpiLSa5ogXiu4cXMLrwz3/Vqfb/gvg3E7Ebw=="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Provide the first-opening prices from a verified middle sheet and disjoint tables.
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
namespace First
open Rounded (readTable unit axis)
open Invoice.Fast (Card Sheet)
open Live.High.Up (Table)
proof_archive 1795 "jVRNaxRBEL3nV9RxGoYQFDwE1oNhNQhC0N0IKzL07tRkx+3tmu2PSAgBDyJ6FTzn4kH/1v4Sq3smndk4JrKwVFe/elVdr2qsM37hvEE4MfUCLXxcosE9gMorBYfwjEjB9st3mMi5Cn6qqiF3Jc2QW+Ow/wPV2vUvkvGSb7BkiF1Kg+Ug5oUh3+zZ29JlXUK2gSmjt59/CMjestU+SESLmrsP2379BBYyyeYraVYWNiIHhfKcezDlGwuSf8+lsgjbbz/B69ox734MZ9asocYr6WrSIEVqzP/RTozfZQ3BQ6Rd/1pWl4PFRhrpkPsdCguMDjbwCDKDsozdDXQxzAox5HZCJL0e4n18h6AapK0Sa60XN6w5rEmTI43DHL0hSFUs6BwNt6zLz+AWwgfRn4hewJqzHJF1/aAOF6M0aQY13sX0JVbQ8DCQxTsDM2PrzRLRsT1h+ygGYbnPQ7cSaZrgcMSFKHSg2YTX5HXJoNDY9oEbmMGUIdvrX5XXXMPoaUJZVFVX6yxWG5udMxoexvKw/wNqaO4jcBKBGV+LiNR5i3V9dImOvElo1+LDvxO5ozN0vCdt1u317z0+kcE1NHHF7u9SyAnZMfutk7qs9VlUhbfThBc5aTjbkTTl/lrWOuQQYfDRdJEn3apy/mEYZKf9pKdScVGh1AkrFDnilyAkzZLM4RQRux+A0U6ri+icwTGcdKscFpVB84vIa+t1I4G0uoB3uClCSH6T4T14G966w0erlq1TDmRa5tvELL+ay8Uq5a127w3aBYcGltNuuYqdwtdErE9ZhE3jqyLtVNBVwhyWfXirfKgsMvIlw3prNYIb+VP1Sf75RWGD7nCZRuAKLv8agSvIxsEXxBtLo2P7n7CArcD/Vi9Lm3h4r4Zx/eIs8rGbkqrWUhXYphvDVHT+pj9KlSEdl0nAuGscHMCB4M7+AQ=="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Separate coincident first leaves from the two disjoint-root contributions.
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
namespace First
variable {d : Fin 4} {W : Prices}
proof_archive 2157 "rVXNTttAEL7nKeZoCwtR6CklHErgQishVcChiqy1dxwv2F7H3gTCuarCrT303kOfLE/S2fE6zo9oVeglmRnvfDPfzs9KTKBWEi9FZcCT0IdzVcBbH7wrkpdffpBUgyH5vdYZKQIiUj6K6q6GiQ/9QQ/AWy6+wxyWiwUIeStiLAzIAMaVICERWY1wBRbFOp+zPvdhjzyh83zUBbrD/PsX/16hi1jn5dSIKEOQxCNBBG8CXeI3JF1WKsZ6m8U60QJyiAFbL2Zkk/mg72HiAksC2y9QVGChnGhYvNWKsqyt1iIxM8bg6JsoyQokaTCcV8+kqCvMuRwhUfKubfpCSfa/IZeUDBVmwihdEBjdhjVaLm/gGCQrM9KkmhGGdEc4mQ36fTatyi7Xbnf59Isu5gHl/kxkTjL3mh0IxV4xZ9PyMdrQOU/ERs0QhO9vmyLfd86w+pTpWGSnnJy/aRw2RlsFiObkmArCONvk7SUkUiwnRN1pdx6twX4LV14pf63u4XNZ6VwbDFQSFjiGVO4X2oRjHAFhIR/DB0qeZYY7pfAu5d3QA+jYrOWRTAt8MKBYEWWZzYECl2Rjy7RIdCZb1wqpFlO6hIxajoFdkk2dykyZUCU1HL87AZ3jWLSZDdvMhs9nNnx5ZsMuMz01tl/+KbsLG1VISc0c0l/Th26yQn1HZU1dMcO2Y6l/HYPwESu94tNott2v3Rjy9F2vTZ/f4fPUvSJCshZAFTGPayM1YWwbsU+tHjHopNNgGCy/fmumhhhbpRmD5vumyg130WvbjS7J0MKraXK2rqye5lanP1s8WpchDE6a7RhyPXaWI3jRnOY7L9tbeRWET1m2yylFIevwcOcdeOa5aDYNO+2EGPxxwR/AXrehDtc+t50cp6IYI/Wi0tUzGAMIe+3Q06kQJ4Ftj5B71r0ybYygfbnsYih1DVWSjbZoH/0f2itaR6+htdqM3kH/U6mpW5eLp/VX1FRTbGC5jvCZueeYR1iNXnYvdmHavpAY22VAsY/67hldPv2EQz9odgJ1mypqJIpnge1mUdc6HvV+Aw=="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Certify equal owners and paired wide owners from the projected first profiles.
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
namespace First
open Rounded (readTable unit axis)
variable {d : Fin 4} {W : Prices}
proof_archive 1925 "zZTNahsxEMfvfoo57hJjkrb0EEhLDM4lFEqbOIdiFu1qtqtmLa0lbezkXAq99dJzLj20r+Un6Yz2I7ZjCC0Uig8ejWakv2Z+OxJzsFih8CghuoRjWH/+HkN0RdZbqzJ0tHC0GBtTkrmCFDKQXdzxyQDAYZmPVVnCJTjKHOXCAqddjTT25iejtKd9Xq0O0phPGfgCjcV5ryAx1xBN+WqhJCzowCsKL8hhsRReGU1XC0jZyRokrL/+gKNtiU7MMag3FQkkfQBSOa905oNCxydAiOLsM7VCOboRZWv5pQk5AFFfGNLBT6tMVbcyBBzGO46jXcezXcfzmCsG6S1dYDFXGiHqpCU5hUHy8ItH3grt4HVC0YW4QZhwMoclfTUKPmkJHypr5sbjUOVJZRwUcgZ02qTLPOfMrk1NkZsuhXZMRySgtZqOtYvNngV5ojWSO7SGVu3tweXUHQ6DRRVsjcIiBiXnbeT6yzdc1FTryYw8uBIZ72mjMzOvai/SEkESkkqi9iqjwIgp+BsqxUo5yEXpkA5YNGSaPOfHNOEHsNPf9pSeyl7Efiw37hdkvhH22sGiQ65AIV3Pm4ALWz/J28OrF/8CuawQ+iNCZZWxbWU2eAvikp4niklwMbwzGhNXlco3GcNe47CRL6ScdZhtfaiH4dlMbK1BwckrIMxKWN//tDkn6xFDlFDDk/X9r54GOo98Cf1B9M7UWvId1EruQddN19UzYUqbpsaDrU+Ww6ckKEpvCaiMVMeUxknxHtz8Uuk/o+uCMkZz4bOC5ybNvJrmX4+W3ITr5Yu9dPGdu2Bx6PbdWyU9CrOveegpbWyzACebjjTQMt6OSnejAlObwJKCbkKehWo/gWyo3P9JKkvbA2mYoqF9mblBu9m8yBVm2ey9r6vKWO/C5HB0Z04TFqZ9aAGnMH4Yaqf9vH1E8eQxlLRD3wAdG0ocD34D"
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Certify both disjoint root relations by their initial population counts.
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
namespace First
variable {W : Prices}
proof_archive 1833 "xVQ9U9tAEO35Fa88BdkDVipPSBEbCuzJpAkUGUZz0q3RDZJO6MM21JnMpEuTGooUyd/yL8meJGPLwAwZilS6Xb19+3H7LjVpaJKsKmUQExTNEJsF5RDX+IwhVl9/OhDnfPqU65AKNgqUbH4wJmZjiQAhUiSgNXp4tAfEVGLOR4Q9ke4nTutS1nXdW/aCXsiuE70k1Q9zk0HkMr0aU/qm/TJ3QlTWWbkSm1Sc94tI5qSs5cCmtonnUA72mQ2YEcHWfV7jB1zefsBEtgAL20sfNVtl2eub7ab1OmlD0F4ZkckpaSbrmyuIM5tDatWE7eaJ+JhTLEttUu5CgtmGdYMRSVW042A3TmRcEFbff7WjnMu4PZULU0cAornQTYEiM1nVskscODuOw13HwGmZ0PkR7IYGu6EBh9oRIbhhBhOUUqdY3f0euePV3R/7o9C3VCCCCG74OkKtyObKF/iiZ35mCuSz2JVhqefkW+wFZInRBpLS5VYsj00Mhiec5K2z+n7vOe5HWfaLKvBvKTd17JhjIzknHNv0U+btbwr2YyMVZEtf/7QelxmZJfGrVM/9manymup4TXVqqR6WtbnfzqZGa+Sk6VmRz+t39qhvnu+sSuHzeh29h3i6Mb7te3gOyOlTrHnDOEVb8dagtofm8rzriictjm3X1ssyc1fffiRV7MuiMGENOm1B9ar5A7fenovWWURmwfrtLlDXPOyaAxyh4/B4G2ASupRus6lSKUtPSy4ZbPBsfP5AnPZLfgwKiAaXmypVPNLOWA7wDo9eDh8+793kQXe1yP9Vd16jOxEpfseg9Fzb5N6r1di8OP9djfU+jqwpnhCh0z9cY8ZbGDGLdYbIeQY6raFlpHO1wweeYgMsdJLBpPHNM/r1ttd88ISCR1zR9CWCsjlfJA6WwHRHIc3ye5u9nOz9BQ=="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Certify a population-based model on all canonical ordered roots.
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
namespace First
variable {W : Prices} {d : Fin 4}
proof_archive 1543 "jVRNa9tAEL3nV7yjBLaJ3bSHgAOFJJgkLcXUCTgYsZJGsai8K0sr27mXQm+l0HMuPbS/oPf+FP+Szu5K/mhSUnzwrvbNmzdvdlYqGalZXmkRZoSYEsxUTBm8OUY4xvrjNx/eDa/eFWlEpc+roVK688aijvtIKokYJTT6JwdAmiDuH0JPScIzZyuEiBDYX/8EaUxSp5HIYBLccKADePP2qh22I99nEspKckzdfzPpZSqfJ+g5gkwtqdik1A2kyvO9z4xVBc2Qq1QyPyNu39KYCoXRBN60Mj6ItHh51LkSkjpDVWnCiB26diex4zISAI8asxYi46OR84nRCz44Z/VzrD99tatXR+ysjcpIQxhjQ7pL5WsN77BGc57FBhLuQQrOwv+cocFMScQlfzCNEYz2uCs+1p+/M9WKYiOpXumlshEs2IpNSEdTeO4aOGsa3bnKq0zoVEmI/W3o+1bQPVPFZTrLoWRmNirUgrWvH34MWqfrh58GFQmppLkDQc5mgm2NQZ2uVT4VC8KlQV2lC+psUwSZEjG8rSvHjSfG7WKJWxtgUC0+6ZTVLKhkuggSVRUTCI3Lhn7Ihs7Rxo7+J3lx+D+gLtq1f89Ce+g/D3rhjISa0Z1g5vA+iERJJcYsm7vIn37/QlmFpUZsM5vi15++0Lzipg5avGQ7e0x/zwMd8cT5rW1nW7axrTQJclWiSLLJhmPYKqdqCa+Wc+SbK9PH+6IiI8i01YFpJSK9HeVAfcC1Gcu6EY4ldtHnwgxaUqgZaB4kdjee7NZ1ZuvqPq7LNssMXd9cj05BpcoWFGSUaFucEeRGzUWN9txgBzIKuMAni5d0h/HTLuzWaB6ZprwBPLvlDnKf+L7ubXt18Y8zmMXZXsUXtuKeq9gE1TouJjvVxDsy7PO1sRmDOldNbsOsWVeW+O8btOVzbPbV22HD6cEf"
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
-- 2026-12-19, Kasimir. Certify every ordered root relation by an integer gross charge.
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
namespace First
variable {W : Prices} {d : Fin 4} [NeZero U]
proof_archive 1779 "lVXNattAEL77Kea4CsZ1QhqoiRtSSC4tpQTUQIMj1tqRtUTalaWVHbcUSgmF3nrppZdcemifoPc+ip+ks6s/J00CccCWdma/+eabn5gYdY4phFxpJUOeBFNdKgEsLmEEb7jMn+4OXnGFgxNdGgTfA/a2sgiYgw+nXg/ow5AOT7Q2gwVPyOSDgAKMByNnbuHJMK9MsP76E47lJQp7Bdje7vl8q3o3S12hEq7DzEvlLrJUC0zquG2EMUxX5J6ggQhYBo65zpylC9BC15gRmjC+gdgAEoINH/MFwpEFcf4FoghwDiQMG46OpXJa5GQ6NDZdy6d+DYQsjHUUgINtj1jNYQhDwixkmoFWyQrO3mOuAy7EBLiBI7LlGEmFlEZgcq4KYGWKXAWpVkQ501KZpSzQwr4F9Cg2eerIUjoILF+85CEhDerbjjQPwzItE26kVhB0f15PYASGz4g780mv9dV3Qizo6YXWiZNORuCPt/fAxKhIGEwoeMTpu2fqplE6TwOb8gbG2Wt8R5mBPwE2b4EFPVnJdl0Q04W5tzvG/52yiq4Phdc9b9R/ugpCXmABMcFb5nT2908l+Znz78eTmzVoQ/Rj5KIIllKQwJMenYY6zUrDpwmClWqJchabwubUyXVqGy2XIRKjuvtPa7/RmCJF1LZ1Ns/hwUa+J7c7iMxyXTxEo+7WUCcJhhaFNdTraW2KF2JuZETJ01Q/YtrrkmW5FmVIqDabW5Psb90eZoKpeDcYdcny5UYNquHqO8f++su3zTxQkGnSDcnGaFiRL63ARZkGNBL0485W1Od0ehA0o4ytOFyksiiklZQSv4SGStvPk3acbu9FN33r6180130b5cLGCLWa5Yf5rC0d5YuDHbjw1te/O8GpkLSjHqf2h2VV5o/VlrWtvaEkbMHO+fazPVeBJb3dpf29JWPL0frqh/ekgmhrUinMNvvDZu3Vi6UTNPbtpWreB5km4Mbyslu9RCEgG1l4ltHMMSEXtkz2R0bR+vMnYNMVkIs0ciHNijIcwj6wO1IZ2X53nOt/OnTR1UxRzUd2LVvbvsvH8wZpljd1pFYRdjvQVu79Aw=="
end First
end
end ShrincsGolfCandidate.CodeW.Paired.Line.Gross.Opening
