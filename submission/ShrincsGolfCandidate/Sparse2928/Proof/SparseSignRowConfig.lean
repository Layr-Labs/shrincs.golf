import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsStart
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardGeometry
namespace ShrincsGolfCandidate.Sparse2928.SignRowConfig
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestRows
open VerifyWotsStart (pinWord pinWord_entry)
set_option maxHeartbeats 1200000
set_option maxRecDepth 25000
abbrev W:=BitVec.ofNat 64
def sp:Word:=0xffa9c0
def slot(n:Nat):Word:=W (0xffa9c0+n)
def cursor(r:Fin 11):Word:=if r.val=10 then -1 else W (baseSlot r.val)
def tag(r:Fin 11):Word:=W (1280+4096*r.val)
def inputs(r:Fin 11):Nat:=if r.val=10 then 1 else 2
def config(r:Fin 11):SymState:=
  pinWord (pinWord (pinWord (pin (pin (pin (pin (pin SymState.init .x2 sp) .x10 (W r.val)) .x15 (cursor r)) .x16 (tag r)) .x26 0xffe178)
    (slot 24) 0xffdffc) (slot 32) 0xffdfd0) (slot 40) 0xffdfa4

structure Seed(s:MachineState)(r:Fin 11):Prop where
  pc:s.pc=0x1840
  stack:s.getReg .x2=sp
  row:s.getReg .x10=W r.val
  layer:s.getReg .x15=cursor r
  header:s.getReg .x16=tag r
  sig:s.getReg .x26=0xffe178
  digitBase:s.getMem (slot 24)=0xffdffc
  edgeBase:s.getMem (slot 32)=0xffdfd0
  ownerBase:s.getMem (slot 40)=0xffdfa4

theorem enter(s:MachineState)(r:Fin 11)(h:Seed s r):(config r).toState s 0x1840=s:=
  pinWord_entry (pinWord_entry (pinWord_entry (pin_entry (pin_entry (pin_entry (pin_entry (pin_entry (init_entry s h.pc)
    h.stack) h.row) h.layer) h.header) h.sig) h.digitBase) h.edgeBase) h.ownerBase

shrincs_block c0 := pathRun {} Images.signImage 0x19a4 77 0x1840 (config 0)
shrincs_block c1 := pathRun {} Images.signImage 0x19a4 77 0x1840 (config 1)
shrincs_block c2 := pathRun {} Images.signImage 0x19a4 77 0x1840 (config 2)
shrincs_block c3 := pathRun {} Images.signImage 0x19a4 77 0x1840 (config 3)
shrincs_block c4 := pathRun {} Images.signImage 0x19a4 77 0x1840 (config 4)
shrincs_block c5 := pathRun {} Images.signImage 0x19a4 77 0x1840 (config 5)
shrincs_block c6 := pathRun {} Images.signImage 0x19a4 77 0x1840 (config 6)
shrincs_block c7 := pathRun {} Images.signImage 0x19a4 77 0x1840 (config 7)
shrincs_block c8 := pathRun {} Images.signImage 0x19a4 77 0x1840 (config 8)
shrincs_block c9 := pathRun {} Images.signImage 0x19a4 77 0x1840 (config 9)
shrincs_block c10 := pathRun {} Images.signImage 0x19a4 77 0x1840 (config 10)
def prog:Fin 11→Result:=![c0.res,c1.res,c2.res,c3.res,c4.res,c5.res,c6.res,c7.res,c8.res,c9.res,c10.res]
theorem checked(r:Fin 11):pathRun {} Images.signImage 0x19a4 77 0x1840 (config r)=some (prog r):=by
  fin_cases r
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10

def outside(a:Word):=a.toNat<0xffa9d8 ∨ 0xffaae8<a.toNat
def retained(r:Reg):Bool:=r∈[Reg.x1,.x2,.x21,.x22,.x23,.x24,.x25,.x26,.x27]

structure Output(s t:MachineState)(r:Fin 11):Prop where
  pc:t.pc=0x19a4
  inputCount:t.getReg .x8=W (inputs r)
  firstOwner:t.getReg .x18=0
  capture:t.getReg .x20=W (0xffe178+24*(baseSlot r.val+depth r.val))
  org:t.getMem (slot 56)=cursor r
  tagCopy:t.getMem (slot 48)=tag r
  par:t.getMem (slot 72)=W (1280+4096*r.val+2^28*(depth r.val-1))
  ownerPtr:t.getMem (slot 80)=W (0xffdfa4+4*r.val)
  ownerCount:t.getMem (slot 96)=W (if r.val=0 then 64 else 256)
  digitPtr:t.getMem (slot 104)=W (0xffdffc+20*r.val+4*depth r.val)
  baseSlot:t.getMem (slot 112)=W (VerifyForestRows.baseSlot r.val)
  guardTag:t.getMem (slot 120)=W (768+4096*r.val)
  firstDigit:t.getMem (slot 128)=W (0xffdffc+20*r.val)
  upper:t.getMem (slot 136)=W (depth r.val-1)
  clear:t.getMem (slot 152)=W (0xffdcc8+16*inputs r)
  vertex:t.getMem (slot 160)=W (1024+4096*r.val)
  leafTag:t.getMem (slot 168)=W (768+4096*r.val+2^28*depth r.val)
  tagByte:t.getMem (slot 176)=W (1+16*r.val)
  seedTag:t.getMem (slot 184)=W (257+4096*r.val)
  levels:t.getMem (slot 192)=W (depth r.val)
  tipCap:t.getMem (slot 272)=W (if r.val=10 then 11 else 6)
  edgePtr:t.getMem (slot 280)=W (0xffdfd0+4*r.val)
  row:t.getMem (slot 288)=W r.val
  fixed(k:Reg):retained k=true→t.getReg k=s.getReg k
  stable(a:Word):outside a→t.getMem a=s.getMem a
  also(k:Fin 7):t.getMem (slot ((![16,24,32,40,64,88,144]:Fin 7→Nat) k))=s.getMem (slot ((![16,24,32,40,64,88,144]:Fin 7→Nat) k))

theorem run (s:MachineState) (r:Fin 11) (h:Seed s r):∃k c t,Steps Images.signImage s k c t ∧ k≤74 ∧ c≤90 ∧ Output s t r:=by
  let t:=(prog r).toState s
  have pre:=enter s r h
  have obligations:(prog r).obligs s:=by fin_cases r <;> trivial
  have action:=path_steps (checked r) obligations pre
  have cycles:(prog r).cycles≤90:=by fin_cases r <;> decide +kernel
  have small:(prog r).steps≤74:=by fin_cases r <;> decide +kernel
  have original :∀ j,retained j=true→t.getReg j=s.getReg j:=by
    intro j hj;fin_cases r <;> cases j <;> first | rfl | exact h.stack.symm | exact h.sig.symm | cases (show false=true from hj)
  have mem(a:Word)(ha:outside a):t.getMem a=s.getMem a:=by
    apply result_frame_outside_constants (prog r) s 0xffa9d8 0xffaae9 a ha _
    fin_cases r <;> decide +kernel
  have also(k:Fin 7):t.getMem (slot ((![16,24,32,40,64,88,144]:Fin 7→Nat) k))=s.getMem (slot ((![16,24,32,40,64,88,144]:Fin 7→Nat) k)):=by
    fin_cases r <;> fin_cases k <;> first | rfl | exact h.digitBase.symm | exact h.edgeBase.symm | exact h.ownerBase.symm
  refine ⟨_,_,t,action,small,cycles,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,original,mem,also⟩
  all_goals fin_cases r <;> rfl
end ShrincsGolfCandidate.Sparse2928.SignRowConfig
#print axioms ShrincsGolfCandidate.Sparse2928.SignRowConfig.run
