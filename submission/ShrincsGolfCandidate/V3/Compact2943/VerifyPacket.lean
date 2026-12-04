import ShrincsGolfCandidate.V3.Compact2943.VerifyMixed
import ShrincsGolfCandidate.V3.Compact2943.VerifyDigest

namespace ShrincsGolfCandidate.V3.Compact2943.VerifyPacket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon Requests VerifyMixed
open VerifyBars (W)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

structure InputWords (s : MachineState) (m : Message) (r : Node) : Prop where
  r0 : s.getMem 0x80=r.1
  r1 : s.getMem 0x88=r.2
  m0 : s.getMem 0x30=m.extractLsb' 0 64
  m1 : s.getMem 0x38=m.extractLsb' 64 64
  m2 : s.getMem 0x40=m.extractLsb' 128 64
  m3 : s.getMem 0x48=m.extractLsb' 192 64

theorem InputWords.of_mem {s t : MachineState} {msg r} (h : InputWords s msg r)
    (keep : ∀ a,t.getMem a=s.getMem a) : InputWords t msg r :=
  ⟨(keep _).trans h.r0,(keep _).trans h.r1,(keep _).trans h.m0,
   (keep _).trans h.m1,(keep _).trans h.m2,(keep _).trans h.m3⟩

def buffer (a : Word) : Prop := a ∈ ([0x2008,0x2010,0x2018,0x2020,0x2028,0x2030,0x2038] : List Word)

theorem ready (s : MachineState) (m : Message) (r : Node) (base : Nat)
    (fit : (((s.getReg .x18 <<< 30) >>> 39) &&& 0xfffffffffffffff8#64) = W base)
    (inputs : InputWords s m r) :
    let t := VerifyBlocks.packet.res.toState s
    t.pc=0x217c ∧ VerifyDigest.Fixed t m r base 0 ∧
      (∀ g, g ∉ [.x5,.x24,.x25,.x26,.x28,.x29,.x30,.x31] → t.getReg g=s.getReg g) ∧
      ∀ a, ¬buffer a → t.getMem a=s.getMem a := by
  refine ⟨rfl,⟨fit,rfl,rfl,rfl,rfl,rfl,rfl,rfl,inputs.r0,inputs.r1,inputs.m0,inputs.m1,
    inputs.m2,inputs.m3⟩,?_,?_⟩
  · intro g hg
    cases g <;> first | rfl | simp at hg
  · intro a none
    apply Result.toState_getMem_frame
    intro p hp eq
    apply none
    simp only [VerifyBlocks.packet.res,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> subst a <;> simp [buffer,Addr.eval]

shrincs_block haltInvalid := pathRun {} VerifyImage.image 0 3 0x1f60 SymState.init

theorem noAccess (s : MachineState) (pc : s.pc=0x2304) :
    ∃ t, Steps VerifyImage.image s 3 3 t ∧ fetch VerifyImage.image t = some (.base .ECALL) ∧
      t.getReg .x5=1 ∧ t.getReg .x10=1 := by
  let a := VerifyBlocks.invalid.res.toState s
  have jump : Steps VerifyImage.image s 1 1 a := VerifyBlocks.invalid_steps s pc
  have ap : a.pc=0x1f60 := rfl
  have h := path_steps haltInvalid trivial (init_entry a ap)
  exact ⟨_,jump.trans h,path_ecall haltInvalid trivial rfl,rfl,rfl⟩
end ShrincsGolfCandidate.V3.Compact2943.VerifyPacket
