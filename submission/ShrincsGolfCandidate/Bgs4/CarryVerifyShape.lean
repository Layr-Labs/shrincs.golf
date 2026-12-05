import ShrincsGolfCandidate.Bgs4.CarryRestore
import ShrincsGolfCandidate.Bgs4.CarryScheme

namespace ShrincsGolfCandidate.Bgs4.CarryVerifyShape
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4 Scheme Wire

theorem encodable_restore (p : ParsedSig) (hp : Encodable p) (c : BitVec 16) :
    Encodable (CarryRestore.parsed p c) :=
  decodeSig_encodable (CarryRestore.decode_restore (decodeSig_encodeSig p hp) c)

def afterHMsg (pk : PublicKey) (p : ParsedSig) (ans : BitVec 256) : OracleComp HashSpec (Option Unit) :=
  let p' := CarryRestore.parsed p (HMsgCarry.answerByte ans)
  match HMsgCarry.weak ans with
  | none => pure none
  | some gd => do
      let children ← bgsVerifyFtsM gd (bgsNodesOf p')
      let topRes ← verifyHtLoop p' D_LAYERS gd.pos.toNat children
      match topRes with
      | none => pure none
      | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none

theorem shape (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (hz : CarryWire.carry sig = 0) :
    CarryScheme.verifyIdeal (msg,pk,sig) =
      (match decodeSig sig with
      | none => pure none
      | some p => hQuery (wireHMsg p.r msg) >>= afterHMsg pk p) := by
  unfold CarryScheme.verifyIdeal
  dsimp only
  rw [if_neg (by exact not_not_intro hz)]
  cases hd : decodeSig sig with
  | none => rfl
  | some p =>
    apply bind_congr
    intro ans
    unfold afterHMsg
    cases h : HMsgCarry.weak ans with
    | none => rfl
    | some gd =>
      rw [CarryRestore.decode_restore hd]
      rfl

end ShrincsGolfCandidate.Bgs4.CarryVerifyShape
