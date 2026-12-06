import ShrincsGolfCandidate.Caps2833.Signer.SignLeafPathBound
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafDigitDispatch
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafPathBound

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain ChainModel
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Work (s : MachineState) (l lf tree ch : Nat) : Prop where
  stack : s.getReg .x2=Chain.sp
  last : s.getReg .x31=Chain.sp+480#64
  noCapture : s.getReg .x19=0#64
  radix : s.getReg .x21=36079#64
  factor : s.getReg .x7=22193#64
  stride : s.getReg .x22=0x100000000#64
  head : s.getReg .x8=.ofNat 64 (24+256*l+4096*lf)
  treeWord : s.getReg .x14=.ofNat 64 tree
  index : s.getReg .x30=.ofNat 64 ch

abbrev ready (s : MachineState) := enter (setup (SeedLoad.finish s))

private theorem first_header (l lf ch : Nat) :
    BitVec.ofNat 64 (24+256*l+4096*lf)+(BitVec.ofNat 64 ch <<< 24)+(0#64 <<< 32)=header l lf ch 0 := by
  apply BitVec.eq_of_toNat_eq
  simp only [header,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

/-- The signer and key generator read a fresh private chain start, then execute the complete chain.
The captured tree uses a different memory-writing chain path for its one selected leaf. -/
theorem chain_run (s : MachineState) (pc:s.pc=0x2410#64) (i : Fin 23552)
    (l lf tree ch n v : Nat) (w : Work s l lf tree ch) (src : SeedLoad.Source s i)
    (cap : (s.getWord32 (SeedLoad.capAddr s)).zeroExtend 64=BitVec.ofNat 64 n)
    (positive : 0<n) (small : n<70) (bound : v<Logical.ChainSize)
    (value : (s.getMem (SeedLoad.addr i),s.getMem (SeedLoad.addr i+8),s.getMem (SeedLoad.addr i+16))=nodeOf v) :
    SimRun signImage s (chainProgram l tree lf ch n 0 v) (33+26*n) (fun t ans fee=>
      t.pc=0x23c0#64 ∧ (t.getReg .x10,t.getReg .x12,t.getReg .x11)=nodeOf ans.last ∧
      ans.last<Logical.ChainSize ∧ Frame t (.ofNat 64 tree) ∧ RegsPreserved clobbered (ready s) t ∧
      (∀ a,Outside a→t.getMem a=(ready s).getMem a) ∧ fee=⟨33+26*n,42+167*n,n,n⟩) := by
  let u:=SeedLoad.finish s
  obtain ⟨fetch,atSetup,d0,c0,v0,_⟩:=SeedLoad.fetch s pc i src
  have capAt:u.getReg .x25=.ofNat 64 n:=c0.trans cap
  have vAt:(u.getReg .x10,u.getReg .x12,u.getReg .x11)=nodeOf v:=v0.trans value
  obtain ⟨init,atBranch⟩:=setup_exec u atSetup w.stack w.last w.noCapture
  have args:=setup_args u w.stack w.last w.noCapture w.radix w.factor w.stride 0 n d0 capAt
  have idx:u.getReg .x30=.ofNat 64 ch:=w.index
  have hd:u.getReg .x8=.ofNat 64 (24+256*l+4096*lf):=w.head
  have tr:u.getReg .x14=.ofNat 64 tree:=w.treeWord
  have headAt:queryHeader u=header l lf ch 0:=by rw [queryHeader,hd,idx,d0,first_header]
  rw [headAt,tr,vAt] at args
  have branch:=dispatch _ atBranch args (Nat.zero_le n) (by omega)
  rw [if_neg (by omega : n≠0)] at branch
  obtain ⟨prep,inv⟩:=branch
  rw [Nat.sub_zero] at inv
  have body:=chainProgram_canonical l tree lf ch n 0 v _ inv (by omega) bound
  apply (SimRun.steps_then ((fetch.trans init).trans prep) body).conseq (by omega)
  rintro t ans fee ⟨_,⟨⟨loc,node,fr,keep,mem,rfl⟩,size⟩,_,rfl⟩ _
  exact ⟨loc,node,size,fr,keep,mem,by simp [ExecCost.add]⟩

#check chain_run
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
