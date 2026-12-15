import ShrincsGolfCandidate.S2795.Machine.FieldRunPoly

/-! # Lane F address inequality helper -/

namespace ShrincsGolfCandidate.S2795.Machine.FieldRun

open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Base

theorem adr_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
  have := congrArg BitVec.toNat e; rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this)

end ShrincsGolfCandidate.S2795.Machine.FieldRun
