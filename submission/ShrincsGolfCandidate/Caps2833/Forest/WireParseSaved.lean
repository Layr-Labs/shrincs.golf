import ShrincsGolfCandidate.Caps2833.Forest.PrefixSupport

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.WireCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
theorem parse_saved (port : Wire.RV.DecodeSpec) (s : MachineState) (raw : Wire.Raw) (r : Bool)
    (pc : s.pc=0x2b04#64) (ptr : s.getReg .x9=0x1b00d8#64) (sp : s.getReg .x2=forestSp)
    (ra : s.getMem 0xdffff8#64=0x100c#64)
    (route : (s.getWord32 0x1b0008#64).signExtend 64=BitVec.ofNat 64 (Wire.RV.routeN r))
    (ro : Wire.RV.constantsAt verifyImage s) (wire : Wire.RV.wireAt s raw) :
    ∃ (t : MachineState) (k c : Nat), Steps verifyImage s k c t ∧ k≤c ∧ c≤38782 ∧ MemEqOutside writes s t ∧
      (match Wire.decode r raw with
       | none=> t.pc=0x100c#64 ∧ t.getReg .x1=0x100c#64 ∧ t.getReg .x2=0xe00000#64 ∧ t.getReg .x10=1#64
       | some m=> t.pc=0x2b1c#64 ∧ t.getReg .x2=forestSp ∧ t.getMem 0xdffff8#64=0x100c#64 ∧ Wire.RV.outputAt t r m ∧
          ∀reg,reg∈[Reg.x8,.x9,.x18] → t.getReg reg=s.getReg reg) := by
  obtain ⟨start,entry,back,mode,regs,ram⟩:=call s pc ptr r route
  let u:=loaded s
  have usp : u.getReg .x2=forestSp := (regs _ (by decide)).trans sp
  have stk : Wire.RV.stackOK u := by unfold Wire.RV.stackOK;rw [usp,back];decide
  have memory : MemEqOutside prefixRanges s u := fun a _=>ram a
  obtain ⟨v,k,c,work,cheap,cBound,ret,fr,result⟩:=port u r raw entry stk
    ((ro_iff u).mpr (ro_preserved memory ((ro_iff s).mp ro))) (wire_preserved memory wire) mode
  have vsp : v.getReg .x2=forestSp := (ret.2 _ (by decide)).trans usp
  obtain ⟨go,where',one,live,after⟩:=branch v (ret.1.trans back)
  have frame : MemEqOutside writes s (branched v) := by
    intro a out
    refine (after a).trans ((fr a ?_).trans (ram a))
    rw [usp]; exact out
  have link := (frame _ (by decide)).trans ra
  have stack := (live .x2 (by decide)).trans vsp
  cases decoded : Wire.decode r raw with
  | none=>
    rw [decoded] at result
    have epc : (branched v).pc=0x3158#64 := by rw [where',result];decide
    obtain ⟨leave,done,lr,ss,flag,mem⟩:=forest_return_steps (branched v) epc stack link
    exact ⟨_,_,_,((start.trans work).trans go).trans leave,by omega,by omega,
      fun a outside=>(mem a).trans (frame a outside),done,lr,ss,flag.trans one⟩
  | some m=>
    rw [decoded] at result
    have epc : (branched v).pc=0x2b1c#64 := by rw [where',result.1];decide
    refine ⟨_,_,_,(start.trans work).trans go,by omega,by omega,frame,epc,stack,link,result.2,?_⟩
    intro reg hr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|rfl|rfl <;>exact (live _ (by decide)).trans ((ret.2 _ (by decide)).trans (regs _ (by decide)))
#print axioms parse_saved
end ShrincsGolfCandidate.Caps2833.Forest.Physical.WireCaller
