import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle
import ShrincsGolfCandidate.Caps2833.PacketZeroKeygen

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Signer.Block
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

abbrev sp : Word := 0xdffde0#64
abbrev src : Word := sp+40
abbrev dst : Word := sp+8

structure Input (s : MachineState) (sk : SecretKey) (l tree i : Nat) : Prop where
  ptr : s.getReg .x2=sp
  addr : s.getMem src=BitVec.ofNat 64 (46+256*l+4096*i)
  treeId : s.getMem (src+8)=BitVec.ofNat 64 tree
  key0 : s.getMem (src+16)=sk.extractLsb' 0 64
  key1 : s.getMem (src+24)=sk.extractLsb' 64 64
  z0 : s.getMem (src+32)=0
  z1 : s.getMem (src+40)=0
  z2 : s.getMem (src+48)=0
  z3 : s.getMem (src+56)=0

/-- The signer repeats exactly this direct packet request for every 32-byte block of every full group. -/
theorem query (s : MachineState) (pc : s.pc=0x10f8#64) (sk : SecretKey) (l tree i : Nat)
    (input : Input s sk l tree i) :
    SimRun signImage s (qQuery (Logical.privateQuery sk 46 l tree i)) 5 (fun t ans c=>
      t=writeHash (b10f8 s) ans ∧ t.pc=0x110c ∧ t.getReg .x2=sp ∧
      t.getMem dst=ans.extractLsb' 0 64 ∧ t.getMem (dst+8)=ans.extractLsb' 64 64 ∧
      t.getMem (dst+16)=ans.extractLsb' 128 64 ∧ t.getMem (dst+24)=ans.extractLsb' 192 64 ∧
      (∀ a, a≠dst→a≠dst+8→a≠dst+16→a≠dst+24→t.getMem a=s.getMem a) ∧
      c=⟨5,4+ORACLE_QUERY_RISCV_CYCLES,1,1⟩) := by
  let u:=b10f8 s
  have atSrc : u.getReg .x10=src := by change s.getReg .x2+40=src;rw [input.ptr]
  have atDst : u.getReg .x12=dst := by change s.getReg .x2+8=dst;rw [input.ptr]
  have valid := hashArgumentsValid_of u src dst 1 atSrc rfl atDst (by decide) (by decide) (by decide) (by decide) (by decide)
  have ident := PrivateQuery.physical u sk 46 l tree i src atSrc rfl (by decide) (by decide)
    input.addr input.treeId input.key0 input.key1 input.z0 input.z1 input.z2 input.z3
  have start:=b10f8_steps s pc (by trivial)
  have run := SimRun.steps_then start (SimRun.of_hash (b1108_fetch u rfl) rfl valid ident)
  refine run.conseq (by decide) ?_
  rintro t a c ⟨_,⟨rfl,rfl⟩,_,rfl⟩ _
  have hw:=writeHash_getMem_words u a;rw [atDst] at hw
  refine ⟨rfl,rfl,input.ptr,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2,?_,rfl⟩
  intro x h0 h1 h2 h3
  exact writeHash_getMem_ne u a x (atDst ▸ h0) (atDst ▸ h1) (atDst ▸ h2) (atDst ▸ h3)

#print axioms query
end ShrincsGolfCandidate.Caps2833.Forest.Physical.GuardFill
