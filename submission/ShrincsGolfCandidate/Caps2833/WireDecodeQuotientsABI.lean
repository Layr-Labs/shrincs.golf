import ShrincsGolfCandidate.Caps2833.WireDecodeQuotaSimplexABI

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WireDecodeQuotients
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base WireLow WireHigh WireBank
open F5Caps2833.Wire F5Caps2833.Wire.RV WireDecodeReads
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 8192
def writes (p : Nat) : List (Nat×Nat) := [(p+40,p+120),(0x1c1020,0x1c1060)]
def under (r : Bool) (raw : Raw) : Prop := ∀ i : Fin 4,(assemble r (readPlane raw)).quotients i<qCap r i
instance (r : Bool) (raw : Raw) : Decidable (under r raw) := by unfold under;infer_instance
def pairs (s : MachineState) (m : Material) := ∀i:Fin 4,
  atWord s (0x1c0000+4128+16*i.val) (m.quotients i) ∧ atWord s (0x1c0000+4136+16*i.val) (m.quotients i/2^64)
def Run (budget : Nat) := ∀ (p : Nat) (r : Bool) (raw : Raw) (s : MachineState), WireQuota.Input p r raw s →
  ∃ (t : MachineState) (n c : Nat), Steps verifyImage s n c t ∧ c≤budget ∧
     (∀j∈[Reg.x2,.x3,.x4],t.getReg j=s.getReg j) ∧ MemEqOutside (writes p) s t ∧
     (if under r raw then WireDecodeBuckets.Input p (WireDecodeBuckets.baseValue raw r) r t ∧
        pairs t (assemble r (readPlane raw)) else t.pc=0x228c#64)
end ShrincsGolfCandidate.Caps2833.WireDecodeQuotients
