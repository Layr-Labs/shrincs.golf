import ShrincsGolfCandidate.V3.Compact2942.VerifyScan
import ShrincsGolfCandidate.V3.Compact2942.VerifyFirst

namespace ShrincsGolfCandidate.V3.Compact2942.VerifyPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
open Requests

def recoverOn (answer : Tape) (i : Nat) (m : Message) (s : Wire.Short) : Option Wire.Long × Nat :=
  let q := Wire.compactView s
  if Wire.usable q then
    let sel := VerifyScan.scanOn answer i m (Views.randomizer q.lowNodes) (8*q.group.toNat) 7 0
    (Wire.restore s (BitVec.ofNat 3 sel.1),sel.2)
  else (none,0)

def Post (m : Message) (pk : PublicKey) (t : MachineState) : Option Wire.Long → Prop
  | some raw => t=VerifyFirst.afterLui (initialState Images.submission .verify (m,pk,raw))
  | none => fetch VerifyImage.image t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧ t.getReg .x10=1

def Contract : Prop := ∀ (answer : Tape) (i : Nat) (m : Message) (pk : PublicKey) (s : Wire.Short),
  let out := recoverOn answer i m s
  ∃ (k c : Nat) (t : MachineState), k≤1100 ∧ c≤2400 ∧ out.2≤7 ∧
    Trace VerifyImage.image answer i (initialState VerifyImage.submission .verify (m,pk,s)) k c out.2 out.2 t ∧
    Post m pk t out.1

theorem constant (h : Hash) (i : Nat) (m : Message) (s : Wire.Short) :
    (recoverOn (fun _ => h) i m s).1=evalWithAnswerFn h (ScanFts.expandBase m s) ∧
    (recoverOn (fun _ => h) i m s).2=Table.calls h (ScanFts.expandBase m s) := by
  unfold recoverOn ScanFts.expandBase
  dsimp only
  by_cases usable : Wire.usable (Wire.compactView s)
  · simp only [if_pos usable, Table.calls_map,evalWithAnswerFn_map]
    obtain ⟨a,b⟩ := VerifyScan.constant h i m (Views.randomizer (Wire.compactView s).lowNodes)
      (8*(Wire.compactView s).group.toNat) 7 0
    exact ⟨congrArg (Wire.restore s) a,b⟩
  · simp [usable]
end ShrincsGolfCandidate.V3.Compact2942.VerifyPrefix
