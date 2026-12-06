import ShrincsGolfCandidate.Caps2833.Signer.CopyTriple
import ShrincsGolfCandidate.Caps2833.Signer.ForestCanonicalDomain
import ShrincsGolfCandidate.Caps2833.Signer.DivideMiddle
import ShrincsGolfCandidate.Caps2833.PacketArith
import ShrincsGolfCandidate.Caps2833.Verify.Chain

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
open ShrincsGolf OracleComp OracleSpec ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.F5_2871.Requests ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- The noncapturing machine keeps only the endpoint; the transcript still supplies
all logical path entries in the result used by the common tree program. -/
theorem chainProgram_canonical (l site lf ch n i v : Nat) (s : MachineState)
    (pr : Invariant s (ChainModel.header l lf ch i) (.ofNat 64 site) (ChainModel.nodeOf v) n) (hi : n<2^64) (bound : v<Logical.ChainSize) :
    SimRun signImage s (chainProgram l site lf ch n i v) (26*n) (fun t ans c=>
      Post s t (.ofNat 64 site) n (ChainModel.nodeOf ans.last) c ∧ ans.last<Logical.ChainSize) := by
  induction n generalizing i v s with
  | zero=>
    rw [chainProgram]
    apply (SimRun.of_steps_val (⟨v,[v]⟩ : ChainResult) (Steps.refl (image:=signImage) s)).conseq (by decide)
    rintro t val c ⟨rfl,rfl,rfl⟩ _
    exact ⟨⟨pr.pc,pr.nodeAt,pr.toFrame,RegsPreserved.refl _ _,fun _ _=>rfl,rfl⟩,bound⟩
  | succ n ih=>
    have hp : s.pc=0x24c0#64:=by simpa using pr.pc
    have hash:=round_run s hp pr.stack pr.divisor pr.res pr.nocapture
    rw [invariant_query pr,ChainModel.logical_query] at hash
    let cont (ans : BitVec 256) := do
      let rest ← chainProgram l site lf ch n (i+1) (Logical.project 113 ans)
      pure (⟨rest.last,v::rest.path⟩ : ChainResult)
    have full:=hash.bind (m₂:=26*n) (ideal₂:=cont)
      (P₂:=fun t _ _ u val c=>Post t u (.ofNat 64 site) n (ChainModel.nodeOf val.last) c ∧ val.last<Logical.ChainSize) (fun t ans c h _=>by
        obtain ⟨rfl,rfl⟩:=h
        have step:=advance_invariant s ans pr hi
        rw [ChainModel.header_next,ChainModel.triple_node] at step
        have tail:=ih (i+1) (Logical.project 113 ans) (advance s ans) step (by omega) (Logical.project_lt 113 ans)
        have mapped:=tail.map (fun x : ChainResult=>(⟨x.last,v::x.path⟩ : ChainResult))
        rw [map_eq_bind_pure_comp] at mapped
        apply mapped.conseq (by omega)
        rintro u ans c ⟨z,post,rfl⟩ _
        exact post)
    rw [chainProgram]
    apply full.conseq (by omega)
    rintro t ans c ⟨u,a,c1,c2,⟨rfl,rfl⟩,_,⟨⟨pc',result,frame,regs,mem,rfl⟩,inside⟩,_,rfl⟩ _
    refine ⟨?_,inside⟩
    refine ⟨pc',result,frame,fun r h=>(regs r h).trans (advance_registers s a r h),
      fun z hz=>(mem z hz).trans (advance_frame s a pr.stack z hz),?_⟩
    simp [ExecCost.add,Nat.mul_succ,Nat.add_comm]

#print axioms chainProgram_canonical
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.SeedLoad
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev addr (i : Nat) : Word := .ofNat 64 (0x220000+24*i)
abbrev choose (s : MachineState) := b2428 (b2410 s)
abbrev caps (s : MachineState) := b243c (choose s)
abbrev finish (s : MachineState) := b2450 (caps s)
def capAddr (s : MachineState) := s.getReg .x13+(s.getReg .x30 <<< 2)

theorem span (i : Fin 23552) (k : Fin 3) : accessValid (addr i+BitVec.ofNat 64 (8*k.val)) 8=true := by
  have sm:=i.isLt
  have sk:=k.isLt
  have a:(addr i+BitVec.ofNat 64 (8*k.val)).toNat=0x220000+24*i.val+8*k.val := by
    simp only [addr,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  simp [accessValid,rangeValid,a,MEMORY_BYTES];omega

private theorem scale (i : Fin 23552) : rv64_mulhu ((BitVec.ofNat 64 i.val) <<< 32) 0x1800000000#64+
    0x220000#64=addr i := by
  have sm:=i.isLt
  have si : ((BitVec.ofNat 64 i.val) <<< 32).toNat=i.val*2^32 := by
    rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i.val<2^64),Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
  have scale : (rv64_mulhu ((BitVec.ofNat 64 i.val) <<< 32) 0x1800000000#64).toNat=24*i.val := by
    rw [PacketArith.mulhu_nat,si]
    change i.val*2^32*103079215104 / 2^64 = 24*i.val
    rw [show i.val*2^32*103079215104 = (24*i.val)*2^64 by omega]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,scale]
  change (24*i.val+2228224)%2^64=(2228224+24*i.val)%2^64
  rw [Nat.add_comm]

structure Source (s : MachineState) (i : Fin 23552) : Prop where
  privateMode : s.getReg .x17=0#64
  base : s.getReg .x18=0x220000#64
  stride : s.getReg .x9=0x1800000000#64
  selected : s.getReg .x29+s.getReg .x30=BitVec.ofNat 64 i.val
  cap : accessValid (capAddr s) 4=true

theorem fetch (s : MachineState) (pc:s.pc=0x2410#64) (i : Fin 23552) (p : Source s i) :
    Steps signImage s 12 15 (finish s) ∧ (finish s).pc=0x2454#64 ∧ (finish s).getReg .x5=0#64 ∧
    (finish s).getReg .x25=(s.getWord32 (capAddr s)).zeroExtend 64 ∧
    ((finish s).getReg .x10,(finish s).getReg .x12,(finish s).getReg .x11)=
    (s.getMem (addr i),s.getMem (addr i+8),s.getMem (addr i+16)) ∧ (∀x,(finish s).getMem x=s.getMem x) := by
  have take : (b2410 s).pc=0x2428#64:=by change (if s.getReg .x17==0#64 then _ else _)=_;rw [p.privateMode];rfl
  have front:=(b2410_steps s pc (by trivial)).trans (b2428_steps _ take (by trivial))
  have ptr:(choose s).getReg .x11=addr i:=by
    change rv64_mulhu ((s.getReg .x29+s.getReg .x30) <<< 32) (s.getReg .x9)+s.getReg .x18=_
    rw [p.selected,p.stride,p.base,scale]
  have z0:accessValid (addr i) 8=true:=by simpa using span i 0
  have z1:accessValid (addr i+8#64) 8=true:=span i 1
  have z2:accessValid (addr i+16#64) 8=true:=span i 2
  have read:=b243c_steps (choose s) rfl (by simp [Result.obligs,b243cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,z0,z1,z2])
  have ca:(caps s).getReg .x24=capAddr s:=rfl
  have limit:=b2450_steps (caps s) rfl (by rw [ca];simpa [signExtend12] using p.cap)
  refine ⟨(front.trans read).trans limit,rfl,rfl,?_,?_,fun _=>rfl⟩
  · change LoadKind.read (caps s) ((caps s).getReg .x24+signExtend12 0#12) .wu=_
    rw [ca,show signExtend12 0#12=0#64 from rfl,BitVec.add_zero]
    rfl
  · change ((choose s).getMem ((choose s).getReg .x11),(choose s).getMem ((choose s).getReg .x11+8#64),
      (choose s).getMem ((choose s).getReg .x11+16#64))=_
    rw [ptr]
    rfl

#print axioms fetch
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.SeedLoad
end
