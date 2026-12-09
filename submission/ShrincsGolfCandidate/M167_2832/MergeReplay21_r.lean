import ShrincsGolfCandidate.M167_2832.MergeReplayDataG

/-! # Kernel checks of the pair recursion (`MergeReplay21_r.lean`), written by a script -/

namespace ShrincsGolfCandidate.M167_2832.MergeReplay
open ShrincsGolfCandidate.M167_2832.PairDPKernel
open ShrincsGolfCandidate.M167_2832.MergeFast
open ShrincsGolfCandidate.M167_2832.MergeReplayData
-- One kernel check at a time.
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem s21 : (step0SameOpt 21 (unpackCkpt 21 ck21_10) == 0x371dee269998e0cfcc4efe4fe4d42e5a8e07523a0c4c0000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d21_0 : (step0DiffSliceOpt 21 (unpackCkpt 21 ck21_10) 0 2 == 0x1ef2c136ec875783038e39925feb31c582d16e6ae0000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d21_1 : (step0DiffSliceOpt 21 (unpackCkpt 21 ck21_10) 2 2 == 0x7302db5f1b8c58bfcd747fa12aa8da94fb6a95c9880000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d21_2 : (step0DiffSliceOpt 21 (unpackCkpt 21 ck21_10) 4 2 == 0xf30d51bef43abaa69a3ae165445447618326da17e0000000000000000000000000000000000000000000) = true := by decide +kernel
theorem d21_3 : (step0DiffSliceOpt 21 (unpackCkpt 21 ck21_10) 6 5 == 0xb59c110b13ba299f3259a5432e8bcd0e4cef7440000000000000000000000000000000000000000000) = true := by decide +kernel

end ShrincsGolfCandidate.M167_2832.MergeReplay
