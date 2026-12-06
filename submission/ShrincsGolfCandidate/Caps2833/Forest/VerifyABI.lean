import ShrincsGolfCandidate.Caps2833.Forest.Packing
import ShrincsGolfCandidate.Caps2833.Signer.ForestEval
import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.WireLimb
import ShrincsGolfCandidate.Caps2833.Forest.Fees
import ShrincsGolfCandidate.Caps2833.Forest.Properties

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf RiscvZkvm.Rv64 ShrincsGolf.Riscv OracleComp OracleSpec F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

structure Verified where
  decoded : Decoded
  material : Wire.Material
  claim : BitVec 256

def verifyForestM (raw : Wire.Raw) (msg : Message) : OracleComp HashSpec (Option Verified) := do
  let salt := Wire.readSalt (Wire.readPlane raw)
  let ans ← HashSpec.query (hmsgQuery salt msg)
  let some d := decode ans | return none
  let some m := Wire.decode d.route raw | return none
  let root ← verifyM d (Logical.forestNodes d.route m)
  return some ⟨d,m,root⟩

def verifyForest (h : Hash) (raw : Wire.Raw) (msg : Message) : Option Verified := do
  let salt ← Wire.saltOf raw
  let d ← decode (h (hmsgQuery salt msg))
  let m ← Wire.decode d.route raw
  return ⟨d,m,verify h d (Logical.forestNodes d.route m)⟩

theorem verifyForest_eval (h : Hash) (raw : Wire.Raw) (msg : Message) :
    evalWithAnswerFn h (verifyForestM raw msg) = verifyForest h raw msg := by
  have value (q : Query) : evalWithAnswerFn h (HashSpec.query q)=h q := rfl
  have some_bind {α β : Type} (x : α) (f : α→Option β) : (some x >>= f)=f x := rfl
  simp only [verifyForestM,verifyForest,Wire.saltOf,some_bind,evalWithAnswerFn_bind,value]
  cases hd : decode (h (hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg)) with
  | none => rfl
  | some d =>
    simp only [some_bind]
    cases hm : Wire.decode d.route raw with
    | none => rfl
    | some m => simp only [some_bind,evalWithAnswerFn_bind,evalWithAnswerFn_pure,Evaluation.verify_eval] <;> rfl

def verifyForestPost (entry : MachineState) (cycleBound : Nat) (s : MachineState)
    (out : Option Verified) (cost : ExecCost) : Prop :=
  s.pc=0x100c ∧ s.getReg .x1=0x100c ∧ s.getReg .x2=0xe00000 ∧
  s.getMem 0x20=entry.getMem 0x20 ∧ s.getMem 0x28=entry.getMem 0x28 ∧
  Wire.RV.constantsAt verifyImage s ∧ cost.steps≤cost.cycles ∧ cost.cycles≤cycleBound ∧ cost.calls=cost.blocks ∧
  match out with
  | none => s.getReg .x10≠0 ∧ cost.blocks=1
  | some v => s.getReg .x10=0 ∧ s.getMem 0x1100=.ofNat 64 (Address.flat v.decoded.position) ∧
    (∀ i : Fin 4, s.getMem (.ofNat 64 (0x1080+8*i.val))=v.claim.extractLsb' (64*i.val) 64) ∧
    Wire.RV.outputAt s v.decoded.route v.material ∧ cost.blocks=(if v.decoded.route then 526 else 524)

def ForestVerifyCall (stepBound cycleBound : Nat) : Prop :=
  ∀ (s : MachineState) (raw : Wire.Raw) (msg : Message), s.pc=0x29f0 → s.getReg .x1=0x100c →
    s.getReg .x2=0xe00000 → Wire.RV.constantsAt verifyImage s → Wire.RV.wireAt s raw → Physical.MsgAt s msg →
    SimRun verifyImage s (verifyForestM raw msg) stepBound (verifyForestPost s cycleBound)

#print axioms verifyForest_eval
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf F5Caps2833 OracleComp OracleSpec Signer
set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section

theorem verifyForest_blocks (h : Hash) (raw : Wire.Raw) (msg : Message) :
    blocks h (verifyForestM raw msg) =
      match verifyForest h raw msg with
      | none => 1
      | some v => if v.decoded.route then 526 else 524 := by
  have value (q : Query) : evalWithAnswerFn h (HashSpec.query q)=h q := rfl
  have fee (salt : Nat) (m : Message) : blocks h (HashSpec.query (hmsgQuery salt m))=1 := rfl
  have op {α β : Type} (x : α) (k : α→Option β) : (some x >>= k)=k x := rfl
  simp only [verifyForestM,verifyForest,Wire.saltOf,op,blocks_bind,fee,value]
  cases hit : decode (h (hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg)) with
  | none=>rfl
  | some d=>
    simp only [op]
    cases dec : Wire.decode d.route raw with
    | none=>rfl
    | some m=>
      simp only [op,blocks_bind,blocks_pure,Nat.add_zero]
      have hv:=verify_blocks h _ d hit (Logical.forestNodes d.route m)
      have exactCost (r : Bool) : Logical.Count.forestVerify r=(if r then 526 else 524) := by cases r <;> decide
      exact hv.trans (exactCost d.route)

#print axioms verifyForest_blocks
end
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
open ShrincsGolf RiscvZkvm.Rv64 ShrincsGolf.Riscv OracleComp OracleSpec F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 300000

def ValidOutput (raw : Wire.Raw) (v : Verified) : Prop :=
  v.decoded.route=decide (124≤v.decoded.position.1.val) ∧ Wire.decode v.decoded.route raw=some v.material

theorem verifyForest_valid (h : Hash) (raw : Wire.Raw) (msg : Message) (v : Verified)
    (accepted : verifyForest h raw msg=some v) : ValidOutput raw v := by
  have op {α β : Type} (x : α) (k : α→Option β) : (some x >>= k)=k x := rfl
  simp only [verifyForest,Wire.saltOf,op] at accepted
  cases hd : decode (h (hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg)) with
  | none => rw [hd] at accepted;contradiction
  | some d =>
    rw [hd,op] at accepted
    cases hm : Wire.decode d.route raw with
    | none => rw [hm] at accepted;contradiction
    | some m =>
      rw [hm,op] at accepted
      change some _=some v at accepted
      cases accepted
      exact ⟨decoded_route _ _ hd,hm⟩

def verifyForestPostExact (entry : MachineState) (raw : Wire.Raw) (cycleBound : Nat)
    (s : MachineState) (v : Option Verified) (cost : ExecCost) : Prop :=
  verifyForestPost entry cycleBound s v cost ∧ ∀ x, v=some x → ValidOutput raw x

def ForestVerifyCallExact (stepBound cycleBound : Nat) : Prop :=
  ∀ (s : MachineState) (raw : Wire.Raw) (msg : Message), s.pc=0x29f0 → s.getReg .x1=0x100c →
    s.getReg .x2=0xe00000 → Wire.RV.constantsAt verifyImage s → Wire.RV.wireAt s raw → Physical.MsgAt s msg →
    SimRun verifyImage s (verifyForestM raw msg) stepBound (verifyForestPostExact s raw cycleBound)

theorem ForestVerifyCallExact.weaken {stepBound cycleBound : Nat} (h : ForestVerifyCallExact stepBound cycleBound) :
    ForestVerifyCall stepBound cycleBound := by
  intro s raw msg pc ra sp ro wire message
  exact (h s raw msg pc ra sp ro wire message).conseq le_rfl (fun _ _ _ post _=>post.1)

#print axioms verifyForest_valid
end ShrincsGolfCandidate.Caps2833.Forest
end
