import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyInterface
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyEval
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Wire Scheme Codebook OracleComp OracleSpec WidthVerifyInterface

def tail (sig : WidthWire.Short) (pk : PublicKey) (raw : BitVec 256) : OracleComp HashSpec (Option Unit) :=
  match decodeHMsg raw with
  | none => pure none
  | some gd => do
    let rt ← WidthProjected.run (bgsVerifyFtsM gd (WidthPublic.parsed (WidthFlags.forest gd) sig).nodes)
    htCheck sig pk gd rt

def first (sig : WidthWire.Short) (msg : Message) :=
  qQuery (wireHMsg (WidthPublic.parsed [] sig).ctrFts.toNat (WidthPublic.parsed [] sig).r msg)

theorem eval (sig : WidthWire.Short) (pk : PublicKey) (msg : Message)
    (fit : WidthCounter.rankField (WidthWire.short sig).2.2<1820) :
    WidthPublic.verify (msg,pk,sig)=(first sig msg >>= tail sig pk) := by
  unfold WidthPublic.verify WidthPublic.replay first
  simp only [Nat.not_le_of_lt fit,if_false,pure_bind,bind_assoc]
  apply bind_congr
  intro raw
  cases eq : decodeHMsg raw with
  | none => simp [tail,eq]
  | some gd =>
    simp only [tail,eq,bind_assoc]
    apply bind_congr
    intro rt
    unfold htCheck
    apply bind_congr
    intro v
    rw [pure_bind]
    cases v with
    | none => rfl
    | some t =>
      rcases t with ⟨root,fs⟩
      cases outcome : WidthWire.unpack fs sig <;> simp [outcome]

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyEval
