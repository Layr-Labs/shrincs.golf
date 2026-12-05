import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestSiblingLoad
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestSibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestRows
open VerifyForestEdge (wn)
set_option maxRecDepth 18000
set_option maxHeartbeats 650000

structure Need (s:MachineState) (l:Fin 11) (j:Fin 4) (i:Fin 16) (cap d:Fin 12) (a:Word) (sib:Node129) : Prop extends Pointers s l j where
  index : s.getReg .x28=wn i.val
  ceiling : s.getReg .x15=wn cap.val
  stride : s.getReg .x17=0x200000000
  tag : s.getReg .x23=wn (768+4096*l.val)
  coord : s.getReg .x20=wn (2^28*j.val)
  addr : s.getReg .x1=a
  value : (s.getWord32 (localDigit j.val)).signExtend 64=wn d.val
  low : s.getMem (recordAddr l.val j.val)=sib.1
  high : s.getMem (recordAddr l.val j.val+8)=sib.2.1
  bit : s.getMem (recordAddr l.val j.val+16)=topBit64 sib.2.2

def got (j:Fin 4) (s:MachineState) := load3.res.toState ((pos j).toState s)
def cleared (j:Fin 4) (s:MachineState) := clear.res.toState (got j s)
def hot (j:Fin 4) (s:MachineState) :=warm.res.toState (cleared j s)
def keep (r:Reg) := !([Reg.x5,.x6,.x10,.x11,.x12,.x14,.x15].contains r)
def memOK (a:Word) := (a.toNat<dst ∨ dst+32≤a.toNat) ∧ (a.toNat<src ∨ src+64≤a.toNat)
structure Frame (s t:MachineState) : Prop where
  regs : ∀ r,keep r=true →t.getReg r=s.getReg r
  mem : ∀ a:Word,memOK a→t.getMem a=s.getMem a

theorem clear_frame (s:MachineState) (l:Fin 11) (j:Fin 4) (p:Pointers s l j) : Frame s (cleared j s) := by
  constructor
  · intro r ok
    fin_cases j <;> cases r <;> first | cases (show false=true from ok) | exact p.stack.symm | exact p.mask.symm | exact p.zeroBuffer.symm | exact p.slotNo.symm | exact p.source.symm | rfl
  · intro a o
    have f:=result_frame_outside_constants clear.res (got j s) src (src+64) a o.2 (by decide +kernel)
    have g:(got j s).getMem a=s.getMem a := by fin_cases j <;> rfl
    exact f.trans g

theorem source (s:MachineState) (l:Fin 11) (j:Fin 4) (i:Fin 16) (cap d:Fin 12) (a:Word) (sib:Node129)
    (h:Need s l j i cap d a sib) :
    let t:=cleared j s
    Steps Images.verifyImage s 19 19 t ∧ t.pc=(if d.val=0 then 0x1b5c else 0x1afc) ∧
      t.getReg .x6=wn d.val ∧ t.getReg .x11=sib.1 ∧ t.getReg .x10=sib.2.1 ∧ t.getReg .x12=topBit64 sib.2.2 ∧
      t.getReg .x15=wn cap.val ∧ t.getMem 0xffe850=a ∧ t.getMem 0xffe868=0 ∧ t.getMem 0xffe870=0 ∧
        t.getMem 0xffe878=0 ∧ t.getMem 0xffe880=0 := by
  intro t
  let m :=(pos j).toState s
  let u:=got j s
  obtain ⟨p,pc,addr,digit⟩:=located s l j h.toPointers
  obtain ⟨ld,up,lo,hi,bi⟩:=words m l j pc addr
  have spU:u.getReg .x2=sp :=by fin_cases j <;> exact h.stack
  have zeros:u.getReg .x9=0xffe868 :=by fin_cases j <;> exact h.zeroBuffer
  have bl:=block_steps clear (codeAt_drop Images.verifyImage 0x1ae4 697 rfl (by decide)) trivial
    (pin_entry (pin_entry (init_entry u up) spU) zeros)
  have check:t.pc=if CmpOp.eq.eval (u.getReg .x6) 0 then 0x1b5c else 0x1afc :=rfl
  have dig:u.getReg .x6=wn d.val := digit.trans h.value
  rw [dig,show CmpOp.eq.eval (wn d.val) 0=decide (d.val=0) from (by decide +kernel : ∀v:Fin 12,CmpOp.eq.eval (wn v.val) 0=decide (v.val=0)) d] at check
  have mem (x:Word):m.getMem x=s.getMem x :=by fin_cases j <;> rfl
  exact ⟨(p.trans ld).trans bl,by simpa only [decide_eq_true_eq] using check,dig,
    lo.trans ((mem _).trans h.low),hi.trans ((mem _).trans h.high),bi.trans ((mem _).trans h.bit),
    by fin_cases j <;> exact h.ceiling,by fin_cases j <;> exact h.addr,rfl,rfl,rfl,rfl⟩

end ShrincsGolfCandidate.Sparse2928.VerifyForestSibling
