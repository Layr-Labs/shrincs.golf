import ShrincsGolfCandidate.M167_2832.MergeProg
import ShrincsGolfCandidate.M167_2832.MergeData

/-! # Exact merge table: kernel checks of the one-owner sums (`MergeCertE.lean`) -/

namespace ShrincsGolfCandidate.M167_2832.MergeRun

open SplitLocal (get)

-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000

theorem ptsM : ((List.range 16).map fun i => ptL (decide (i / 8 % 2 = 0)) (decide (i / 4 % 2 = 0)) (decide (i / 2 % 2 = 0))
    (decide (i % 2 = 0))) = LPM := by decide +kernel

theorem u0 : chkU LPM (get [] UT0 0) (get [] UT0 1) 0 0 = true := by decide +kernel
theorem u1 : chkU LPM (get [] UT1 0) (get [] UT1 1) 0 1 = true := by decide +kernel
theorem u2 : chkU LPM (get [] UT2 0) (get [] UT2 1) 1 0 = true := by decide +kernel
theorem u3 : chkU LPM (get [] UT3 0) (get [] UT3 1) 0 2 = true := by decide +kernel
theorem u4 : chkU LPM (get [] UT4 0) (get [] UT4 1) 1 1 = true := by decide +kernel
theorem u5 : chkU LPM (get [] UT5 0) (get [] UT5 1) 2 0 = true := by decide +kernel
theorem u6 : chkU LPM (get [] UT6 0) (get [] UT6 1) 0 3 = true := by decide +kernel
theorem u7 : chkU LPM (get [] UT7 0) (get [] UT7 1) 1 2 = true := by decide +kernel
theorem u8 : chkU LPM (get [] UT8 0) (get [] UT8 1) 2 1 = true := by decide +kernel
theorem u9 : chkU LPM (get [] UT9 0) (get [] UT9 1) 3 0 = true := by decide +kernel
theorem u10 : chkU LPM (get [] UT10 0) (get [] UT10 1) 0 4 = true := by decide +kernel
theorem u11 : chkU LPM (get [] UT11 0) (get [] UT11 1) 1 3 = true := by decide +kernel
theorem u12 : chkU LPM (get [] UT12 0) (get [] UT12 1) 2 2 = true := by decide +kernel
theorem u13 : chkU LPM (get [] UT13 0) (get [] UT13 1) 3 1 = true := by decide +kernel
theorem u14 : chkU LPM (get [] UT14 0) (get [] UT14 1) 4 0 = true := by decide +kernel
theorem u15 : chkU LPM (get [] UT15 0) (get [] UT15 1) 0 5 = true := by decide +kernel
theorem u16 : chkU LPM (get [] UT16 0) (get [] UT16 1) 1 4 = true := by decide +kernel
theorem u17 : chkU LPM (get [] UT17 0) (get [] UT17 1) 2 3 = true := by decide +kernel
theorem u18 : chkU LPM (get [] UT18 0) (get [] UT18 1) 3 2 = true := by decide +kernel
theorem u19 : chkU LPM (get [] UT19 0) (get [] UT19 1) 4 1 = true := by decide +kernel
theorem u20 : chkU LPM (get [] UT20 0) (get [] UT20 1) 5 0 = true := by decide +kernel
theorem u21 : chkU LPM (get [] UT21 0) (get [] UT21 1) 0 6 = true := by decide +kernel
theorem u22 : chkU LPM (get [] UT22 0) (get [] UT22 1) 1 5 = true := by decide +kernel
theorem u23 : chkU LPM (get [] UT23 0) (get [] UT23 1) 2 4 = true := by decide +kernel
theorem u24 : chkU LPM (get [] UT24 0) (get [] UT24 1) 3 3 = true := by decide +kernel
theorem u25 : chkU LPM (get [] UT25 0) (get [] UT25 1) 4 2 = true := by decide +kernel
theorem u26 : chkU LPM (get [] UT26 0) (get [] UT26 1) 5 1 = true := by decide +kernel
theorem u27 : chkU LPM (get [] UT27 0) (get [] UT27 1) 6 0 = true := by decide +kernel
theorem e0 : chkE (get [] UT0 0) (get [] UT0 1) (get [] ET0 0) (get [] ET0 1) = true := by decide +kernel
theorem e1 : chkE (get [] UT1 0) (get [] UT1 1) (get [] ET1 0) (get [] ET1 1) = true := by decide +kernel
theorem e2 : chkE (get [] UT2 0) (get [] UT2 1) (get [] ET2 0) (get [] ET2 1) = true := by decide +kernel
theorem e3 : chkE (get [] UT3 0) (get [] UT3 1) (get [] ET3 0) (get [] ET3 1) = true := by decide +kernel
theorem e4 : chkE (get [] UT4 0) (get [] UT4 1) (get [] ET4 0) (get [] ET4 1) = true := by decide +kernel
theorem e5 : chkE (get [] UT5 0) (get [] UT5 1) (get [] ET5 0) (get [] ET5 1) = true := by decide +kernel
theorem e6 : chkE (get [] UT6 0) (get [] UT6 1) (get [] ET6 0) (get [] ET6 1) = true := by decide +kernel
theorem e7 : chkE (get [] UT7 0) (get [] UT7 1) (get [] ET7 0) (get [] ET7 1) = true := by decide +kernel
theorem e8 : chkE (get [] UT8 0) (get [] UT8 1) (get [] ET8 0) (get [] ET8 1) = true := by decide +kernel
theorem e9 : chkE (get [] UT9 0) (get [] UT9 1) (get [] ET9 0) (get [] ET9 1) = true := by decide +kernel
theorem e10 : chkE (get [] UT10 0) (get [] UT10 1) (get [] ET10 0) (get [] ET10 1) = true := by decide +kernel
theorem e11 : chkE (get [] UT11 0) (get [] UT11 1) (get [] ET11 0) (get [] ET11 1) = true := by decide +kernel
theorem e12 : chkE (get [] UT12 0) (get [] UT12 1) (get [] ET12 0) (get [] ET12 1) = true := by decide +kernel
theorem e13 : chkE (get [] UT13 0) (get [] UT13 1) (get [] ET13 0) (get [] ET13 1) = true := by decide +kernel
theorem e14 : chkE (get [] UT14 0) (get [] UT14 1) (get [] ET14 0) (get [] ET14 1) = true := by decide +kernel
theorem e15 : chkE (get [] UT15 0) (get [] UT15 1) (get [] ET15 0) (get [] ET15 1) = true := by decide +kernel
theorem e16 : chkE (get [] UT16 0) (get [] UT16 1) (get [] ET16 0) (get [] ET16 1) = true := by decide +kernel
theorem e17 : chkE (get [] UT17 0) (get [] UT17 1) (get [] ET17 0) (get [] ET17 1) = true := by decide +kernel
theorem e18 : chkE (get [] UT18 0) (get [] UT18 1) (get [] ET18 0) (get [] ET18 1) = true := by decide +kernel
theorem e19 : chkE (get [] UT19 0) (get [] UT19 1) (get [] ET19 0) (get [] ET19 1) = true := by decide +kernel
theorem e20 : chkE (get [] UT20 0) (get [] UT20 1) (get [] ET20 0) (get [] ET20 1) = true := by decide +kernel
theorem e21 : chkE (get [] UT21 0) (get [] UT21 1) (get [] ET21 0) (get [] ET21 1) = true := by decide +kernel
theorem e22 : chkE (get [] UT22 0) (get [] UT22 1) (get [] ET22 0) (get [] ET22 1) = true := by decide +kernel
theorem e23 : chkE (get [] UT23 0) (get [] UT23 1) (get [] ET23 0) (get [] ET23 1) = true := by decide +kernel
theorem e24 : chkE (get [] UT24 0) (get [] UT24 1) (get [] ET24 0) (get [] ET24 1) = true := by decide +kernel
theorem e25 : chkE (get [] UT25 0) (get [] UT25 1) (get [] ET25 0) (get [] ET25 1) = true := by decide +kernel
theorem e26 : chkE (get [] UT26 0) (get [] UT26 1) (get [] ET26 0) (get [] ET26 1) = true := by decide +kernel
theorem e27 : chkE (get [] UT27 0) (get [] UT27 1) (get [] ET27 0) (get [] ET27 1) = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeRun
