import ShrincsGolfCandidate.Bgs4.CarryVerifyOracle
import ShrincsGolfCandidate.Bgs4.CarryScheme

namespace ShrincsGolfCandidate.Bgs4.CarryVerifyTail
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4 Scheme Wire Codebook
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
attribute [local irreducible] bgsVerifyFtsM verifyHtLoop decodeSig decodeHMsg HMsgCarry.weak

irreducible_def body (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) : OracleComp HashSpec (Option Unit) := do
  let children ← bgsVerifyFtsM gd (bgsNodesOf p)
  let topRes ← verifyHtLoop p D_LAYERS gd.pos.toNat children
  match topRes with
  | none => pure none
  | some tr => if pkRootOf tr = pk then pure (some ()) else pure none

theorem only_body (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) :
    Budgets.OnlyQueries (fun q => queryTag q ≠ TAG_H_MSG) (body pk p gd) := by
  rw [body_def]
  apply Budgets.onlyQueries_bind (CarryVerifyOracle.only_fts gd (bgsNodesOf p))
  intro children
  apply Budgets.onlyQueries_bind (CarryVerifyOracle.only_ht p D_LAYERS gd.pos.toNat children)
  intro res
  cases res with
  | none => exact Budgets.onlyQueries_pure _ _
  | some tr => dsimp only; split <;> exact Budgets.onlyQueries_pure _ _

theorem old_shape (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    Scheme.verifyIdeal (msg,pk,sig) =
      (match decodeSig sig with
      | none => pure none
      | some p => do
        let ans ← hQuery (wireHMsg p.r msg)
        match decodeHMsg ans with
        | none => pure none
        | some gd => body pk p gd) := by
  unfold Scheme.verifyIdeal
  dsimp only
  cases decodeSig sig with
  | none => rfl
  | some p =>
    apply bind_congr
    intro ans
    cases decodeHMsg ans with
    | none => rfl
    | some gd => exact (body_def pk p gd).symm

theorem carry_shape (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    CarryScheme.verifyIdeal (msg,pk,sig) =
      (if CarryWire.carry sig ≠ 0 then pure none else
      match decodeSig sig with
      | none => pure none
      | some ps => do
        let ans ← hQuery (wireHMsg ps.r msg)
        match HMsgCarry.weak ans with
        | none => pure none
        | some gd => match decodeSig (CarryWire.restore (HMsgCarry.answerByte ans) sig) with
          | none => pure none
          | some p => body pk p gd) := by
  unfold CarryScheme.verifyIdeal
  dsimp only
  split
  · rfl
  · cases decodeSig sig with
    | none => rfl
    | some p =>
      apply bind_congr
      intro ans
      cases HMsgCarry.weak ans with
      | none => rfl
      | some gd =>
        cases decodeSig (CarryWire.restore (HMsgCarry.answerByte ans) sig) with
        | none => rfl
        | some p => exact (body_def pk p gd).symm

end ShrincsGolfCandidate.Bgs4.CarryVerifyTail
