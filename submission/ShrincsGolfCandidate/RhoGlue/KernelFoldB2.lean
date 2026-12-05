import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KernelFoldD180
import ShrincsGolfCandidate.RhoGlue.KFGeneric

/-!
# RHO-GLUE-KF · RHO-B2 `KernelFold` for the `9L5` Fable T1 literal tables

The tables are RHO-B1's `KFold.litTab` (Fable T1 `fUbD180 / f2UbD180 / jUbD180 / f3UbD180` inside the
certified ranges, `2^96` outside: `f` v≤3, `f2` v≤4, `J` v1+v2≤4, `F3` v+x≤3, all with `n ≤ 10`, `d < 5`).
`kernelFold_of_build` (`KFGeneric.lean`, generic reindexing) is fed RHO-B1's kernel evaluations
(`eS1_1`, `eS2_4`, `eSJts`, `eSJtd`, `eMtri`, `eXtsRow`, `eXtdRow`, `eXAs`, `eXAd`).  No new evaluation
of big literals happens here.

`fUbL f2UbL jUbL f3UbL` are the same clamped tables written over RHO-B1's literal readers
(`KFold.fLit`, `f2Lit`, `jLit`, `f3Lit`, which read the Fable lists directly / by `find?`); they are equal to
the `litTab` fields as functions (`litTab_*_eq`), so `KernelFold` holds for them too.
-/

namespace ShrincsGolfCandidate.RhoGlue

open ShrincsGolfCandidate.Fable.T1.RhoKernelsD180
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
open ShrincsGolfCandidate.RhoB2 (KernelFold)

private theorem tkXts_unfold :
    [tkD180_Xts_tri.getD 0 [], tkD180_Xts_tri.getD 1 [], tkD180_Xts_tri.getD 2 [], tkD180_Xts_tri.getD 3 [],
     tkD180_Xts_tri.getD 4 [], tkD180_Xts_tri.getD 5 [], tkD180_Xts_tri.getD 6 []] = tkD180_Xts_tri := rfl

private theorem tkXtd_unfold :
    [tkD180_Xtd_tri.getD 0 [], tkD180_Xtd_tri.getD 1 [], tkD180_Xtd_tri.getD 2 [], tkD180_Xtd_tri.getD 3 [],
     tkD180_Xtd_tri.getD 4 [], tkD180_Xtd_tri.getD 5 [], tkD180_Xtd_tri.getD 6 []] = tkD180_Xtd_tri := rfl

theorem bXtsTri_litTab : KFold.bXtsTri KFold.natOps KFold.litTab = tkD180_Xts_tri := by
  change (List.range' 1 7).map (fun n1 => KFold.bXtsRowL KFold.natOps (KFold.kXL KFold.natOps KFold.litTab) n1) =
    tkD180_Xts_tri
  rw [show List.range' 1 7 = [1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil]
  rw [KFold.eXtsRow 1 (by omega) (by omega), KFold.eXtsRow 2 (by omega) (by omega),
    KFold.eXtsRow 3 (by omega) (by omega), KFold.eXtsRow 4 (by omega) (by omega),
    KFold.eXtsRow 5 (by omega) (by omega), KFold.eXtsRow 6 (by omega) (by omega),
    KFold.eXtsRow 7 (by omega) (by omega),
    KFold.eXtsRow_1, KFold.eXtsRow_2, KFold.eXtsRow_3, KFold.eXtsRow_4,
    KFold.eXtsRow_5, KFold.eXtsRow_6, KFold.eXtsRow_7]
  exact tkXts_unfold

theorem bXtdTri_litTab : KFold.bXtdTri KFold.natOps KFold.litTab = tkD180_Xtd_tri := by
  change (List.range' 1 7).map (fun n1 => KFold.bXtdRowL KFold.natOps (KFold.kXL KFold.natOps KFold.litTab) n1) =
    tkD180_Xtd_tri
  rw [show List.range' 1 7 = [1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil]
  rw [KFold.eXtdRow 1 (by omega) (by omega), KFold.eXtdRow 2 (by omega) (by omega),
    KFold.eXtdRow 3 (by omega) (by omega), KFold.eXtdRow 4 (by omega) (by omega),
    KFold.eXtdRow 5 (by omega) (by omega), KFold.eXtdRow 6 (by omega) (by omega),
    KFold.eXtdRow 7 (by omega) (by omega),
    KFold.eXtdRow_1, KFold.eXtdRow_2, KFold.eXtdRow_3, KFold.eXtdRow_4,
    KFold.eXtdRow_5, KFold.eXtdRow_6, KFold.eXtdRow_7]
  exact tkXtd_unfold

/-- **RHO-B2 obligation 2 for D180**: the `9L5` Fable T1 kernel literals dominate (in fact equal)
the `Finset` fold of RHO-B1's clamped literal tables `KFold.litTab`. -/
theorem kernelFold_tkD180 :
    KernelFold KFold.litTab.f KFold.litTab.f2 KFold.litTab.j KFold.litTab.f3 :=
  kernelFold_of_build KFold.litTab KFold.eS1_1 KFold.eS2_4 KFold.eSJts KFold.eSJtd KFold.eMtri
    bXtsTri_litTab bXtdTri_litTab KFold.eXAs KFold.eXAd

/-! ### The same tables over the literal readers -/

/-- `f` (scale `2^96`): `fUbD180[n][v]` for `1 ≤ v ≤ 3`, `v ≤ n ≤ 10`; else `2^96`. -/
def fUbL (n v : ℕ) : ℕ := if 1 ≤ v ∧ v ≤ 3 ∧ v ≤ n ∧ n ≤ 10 then KFold.fLit n v else 2 ^ 96

/-- `f2`: `f2UbD180[n][v]` for `1 ≤ v ≤ 4`, `v ≤ n ≤ 10`; else `2^96`. -/
def f2UbL (n v : ℕ) : ℕ := if 1 ≤ v ∧ v ≤ 4 ∧ v ≤ n ∧ n ≤ 10 then KFold.f2Lit n v else 2 ^ 96

/-- `J`: `jUbD180` entry for `v1, v2 ≥ 1`, `v1 + v2 ≤ 4`, `v1 + v2 ≤ n ≤ 10`, `d < 5`; else `2^96`. -/
def jUbL (n v1 v2 d : ℕ) : ℕ :=
  if 1 ≤ v1 ∧ 1 ≤ v2 ∧ v1 + v2 ≤ 4 ∧ v1 + v2 ≤ n ∧ n ≤ 10 ∧ d < 5 then KFold.jLit n v1 v2 d else 2 ^ 96

/-- `F3`: `f3UbD180` entry for `1 ≤ v`, `v + x ≤ 3`, `v + x ≤ n ≤ 10`, `d < 5`; else `2^96`. -/
def f3UbL (n v x d : ℕ) : ℕ :=
  if 1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n ∧ n ≤ 10 ∧ d < 5 then KFold.f3Lit n v x d else 2 ^ 96

theorem litTab_f_eq : KFold.litTab.f = fUbL := by
  funext n v
  rfl

theorem litTab_f2_eq : KFold.litTab.f2 = f2UbL := by
  funext n v
  rfl

theorem litTab_j_eq : KFold.litTab.j = jUbL := by
  funext n v1 v2 d
  show (if 1 ≤ v1 ∧ 1 ≤ v2 ∧ v1 + v2 ≤ 4 ∧ v1 + v2 ≤ n ∧ n ≤ 10 ∧ d < 5 then
      (((KFold.jA.getD n []).getD v1 []).getD v2 []).getD d 0 else 2 ^ 96) = jUbL n v1 v2 d
  unfold jUbL
  split_ifs with h
  · exact KFold.jA_get n v1 v2 d h
  · rfl

theorem litTab_f3_eq : KFold.litTab.f3 = f3UbL := by
  funext n v x d
  show (if 1 ≤ v ∧ v + x ≤ 3 ∧ v + x ≤ n ∧ n ≤ 10 ∧ d < 5 then
      (((KFold.f3A.getD n []).getD v []).getD x []).getD d 0 else 2 ^ 96) = f3UbL n v x d
  unfold f3UbL
  split_ifs with h
  · exact KFold.f3A_get n v x d h
  · rfl

/-- `KernelFold` for the clamped tables over the literal readers. -/
theorem kernelFold_tkD180_L : KernelFold fUbL f2UbL jUbL f3UbL := by
  rw [← litTab_f_eq, ← litTab_f2_eq, ← litTab_j_eq, ← litTab_f3_eq]
  exact kernelFold_tkD180

end ShrincsGolfCandidate.RhoGlue
