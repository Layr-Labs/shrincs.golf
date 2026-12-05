import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KernelFoldD180
import ShrincsGolfCandidate.RhoGlue.KFGeneric

/-!
# RHO-GLUE-KF · RHO-B2 `KernelFold tkD180 …` for the Fable T1 literal tables

The tables are RHO-B1's `KFold.litTab` (Fable T1 `fUbD180 / f2UbD180 / jUbD180 / f3UbD180` inside the
certified ranges, `2^96` outside: `f` v≤3, `f2` v≤4, `J` v1+v2≤4, `F3` v+x≤3, all with `n ≤ 10`).
`kernelFold_of_build` (`KFGeneric.lean`, generic reindexing) is fed RHO-B1's kernel evaluations
`eS1 eS2 eSJ eM1..eM10 eXrow eXL1..eXL10 eXA eXB` (`bK natOps litTab = tkD180.K`).  No new evaluation of big
literals happens here.

`fUbL f2UbL jUbL f3UbL` are the same clamped tables written over RHO-B1's literal readers
(`KFold.fLit`, `f2Lit`, `jLit`, `f3Lit`, which read the Fable lists directly / by `find?`); they are equal to
the `litTab` fields as functions (`litTab_*_eq`), so `KernelFold` holds for them too.
-/

namespace ShrincsGolfCandidate.RhoGlue

open ShrincsGolfCandidate.Fable.T1.PairDP
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
open ShrincsGolfCandidate.RhoB2 (KernelFold)

theorem bM_litTab : KFold.bM KFold.natOps KFold.litTab = tkD180.M := by
  unfold KFold.bM
  rw [KFold.eM1, KFold.eM2, KFold.eM3, KFold.eM4, KFold.eM5, KFold.eM6, KFold.eM7, KFold.eM8, KFold.eM9,
    KFold.eM10]
  rfl

theorem bX_litTab : KFold.bX KFold.natOps KFold.litTab = tkD180.X := by
  unfold KFold.bX
  rw [KFold.eXrow 1 (by omega) (by omega), KFold.eXrow 2 (by omega) (by omega), KFold.eXrow 3 (by omega) (by omega),
    KFold.eXrow 4 (by omega) (by omega), KFold.eXrow 5 (by omega) (by omega), KFold.eXrow 6 (by omega) (by omega),
    KFold.eXrow 7 (by omega) (by omega), KFold.eXrow 8 (by omega) (by omega), KFold.eXrow 9 (by omega) (by omega),
    KFold.eXrow 10 (by omega) (by omega), KFold.eXL1, KFold.eXL2, KFold.eXL3, KFold.eXL4, KFold.eXL5,
    KFold.eXL6, KFold.eXL7, KFold.eXL8, KFold.eXL9, KFold.eXL10]
  rfl

/-- **RHO-B2 obligation 2 for D180**: the `tkD180` kernel literals dominate (in fact equal) the
`pair_exact.py` fold of the clamped Fable T1 literal tables. -/
theorem kernelFold_tkD180 :
    KernelFold tkD180 KFold.litTab.f KFold.litTab.f2 KFold.litTab.j KFold.litTab.f3 :=
  kernelFold_of_build KFold.litTab tkD180 rfl KFold.eS1 KFold.eS2 KFold.eSJ bM_litTab bX_litTab KFold.eXA
    KFold.eXB

/-! ### The same tables over the literal readers -/

/-- `f` (scale `2^96`): `fUbD180[n][v]` for `1 ≤ v ≤ 3`, `v ≤ n ≤ 10`; else `2^96`. -/
def fUbL (n v : ℕ) : ℕ := if 1 ≤ v ∧ v ≤ 3 ∧ v ≤ n ∧ n ≤ 10 then KFold.fLit n v else 2 ^ 96

/-- `f2`: `f2UbD180[n][v]` for `1 ≤ v ≤ 4`, `v ≤ n ≤ 10`; else `2^96`. -/
def f2UbL (n v : ℕ) : ℕ := if 1 ≤ v ∧ v ≤ 4 ∧ v ≤ n ∧ n ≤ 10 then f2Lit n v else 2 ^ 96

/-- `J`: `jUbD180` entry for `v1, v2 ≥ 1`, `v1 + v2 ≤ 4`, `v1 + v2 ≤ n ≤ 10`, `d < 6`; else `2^96`. -/
def jUbL (n v1 v2 d : ℕ) : ℕ :=
  if 1 ≤ v1 ∧ 1 ≤ v2 ∧ v1 + v2 ≤ 4 ∧ v1 + v2 ≤ n ∧ n ≤ 10 ∧ d < 6 then jLit n v1 v2 d else 2 ^ 96

/-- `F3`: `f3UbD180` entry for `1 ≤ v`, `v + x ≤ 3`, `v + x ≤ n ≤ 10`, `d < 6`; else `2^96`. -/
def f3UbL (n v x d : ℕ) : ℕ :=
  if 1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n ∧ n ≤ 10 ∧ d < 6 then f3Lit n v x d else 2 ^ 96

theorem litTab_f_eq : KFold.litTab.f = fUbL := by
  funext n v
  rfl

theorem litTab_f2_eq : KFold.litTab.f2 = f2UbL := by
  funext n v
  rfl

theorem litTab_j_eq : KFold.litTab.j = jUbL := by
  funext n v1 v2 d
  show (if 1 ≤ v1 ∧ 1 ≤ v2 ∧ v1 + v2 ≤ 4 ∧ v1 + v2 ≤ n ∧ n ≤ 10 ∧ d < 6 then
      (((KFold.jA.getD n []).getD v1 []).getD v2 []).getD d 0 else 2 ^ 96) = jUbL n v1 v2 d
  unfold jUbL
  split_ifs with h
  · exact KFold.jA_get n v1 v2 d h
  · rfl

theorem litTab_f3_eq : KFold.litTab.f3 = f3UbL := by
  funext n v x d
  show (if 1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n ∧ n ≤ 10 ∧ d < 6 then
      (((KFold.f3A.getD n []).getD v []).getD x []).getD d 0 else 2 ^ 96) = f3UbL n v x d
  unfold f3UbL
  split_ifs with h
  · exact KFold.f3A_get n v x d h
  · rfl

/-- `KernelFold` for the clamped tables over the literal readers. -/
theorem kernelFold_tkD180_L : KernelFold tkD180 fUbL f2UbL jUbL f3UbL := by
  rw [← litTab_f_eq, ← litTab_f2_eq, ← litTab_j_eq, ← litTab_f3_eq]
  exact kernelFold_tkD180

end ShrincsGolfCandidate.RhoGlue
