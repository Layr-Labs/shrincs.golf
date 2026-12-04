import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafState
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestSeed
namespace ShrincsGolfCandidate.Sparse2928.SignLeafSelect
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignLeafClimb
set_option maxHeartbeats 750000
set_option maxRecDepth 15000
shrincs_block start := symRunAux {} (Images.signCode.drop 701) 0x1af4 5 (pin SymState.init .x2 sp)
shrincs_block edgeAddr := symRunAux {} (Images.signCode.drop 706) 0x1b08 1 (pin SymState.init .x2 sp)
shrincs_block edgeTest := symRunAux {} (Images.signCode.drop 708) 0x1b10 1 SymState.init
shrincs_block digitAddr := symRunAux {} (Images.signCode.drop 709) 0x1b14 1 (pin SymState.init .x2 sp)
shrincs_block compute := pathRun {} Images.signImage 0x1b24 2 0x1b1c (pin SymState.init .x2 sp)
def load32 (s:MachineState) (r:Reg) (signed:Bool) := (s.setReg r (if signed then (s.getWord32 (s.getReg r)).signExtend 64 else (s.getWord32 (s.getReg r)).zeroExtend 64)).setPC (s.pc+4)
private theorem edge_load (s:MachineState) (pc:s.pc=0x1b0c) (valid:accessValid (s.getReg .x14) 4=true):
    Steps Images.signImage s 1 1 (load32 s .x14 false):=by
  have f:fetch Images.signImage s=some (.base (.LWU .x14 .x14 0)):=by unfold fetch;rw [pc];rfl
  apply Steps.step f _ (Steps.refl _)
  have ok:memoryArgumentsValid s (.LWU .x14 .x14 0)=true:=by change accessValid (s.getReg .x14+0) 4=true;simpa using valid
  change (if memoryArgumentsValid s _ then _ else _)=_;rw [ok]
  exact congrArg (fun a:Word=>some ((s.setReg .x14 ((s.getWord32 a).zeroExtend 64)).setPC (s.pc+4))) (BitVec.add_zero _)
private theorem digit_load (s:MachineState) (pc:s.pc=0x1b18) (valid:accessValid (s.getReg .x13) 4=true):
    Steps Images.signImage s 1 1 (load32 s .x13 true):=by
  have f:fetch Images.signImage s=some (.base (.LW .x13 .x13 0)):=by unfold fetch;rw [pc];rfl
  apply Steps.step f _ (Steps.refl _)
  have ok:memoryArgumentsValid s (.LW .x13 .x13 0)=true:=by change accessValid (s.getReg .x13+0) 4=true;simpa using valid
  change (if memoryArgumentsValid s _ then _ else _)=_;rw [ok]
  exact congrArg (fun a:Word=>some ((s.setReg .x13 ((s.getWord32 a).signExtend 64)).setPC (s.pc+4))) (BitVec.add_zero _)
def mark (own selected:Word) (i edge cap digit:Nat):Nat :=
  if own=selected ∧ i=edge then cap-digit+1 else 0
def keep (r:Reg) := !([Reg.x10,.x11,.x12,.x13,.x14].contains r)
structure Input (s:MachineState) (i edge cap digit:Nat) (a:BitVec 256):Prop where
  pc:s.pc=0x1af4
  stack:s.getReg .x2=sp
  index:s.getReg .x23=W i
  edgeSafe:accessValid (s.getMem 0xffaad8) 4=true
  edgeValue:s.getWord32 (s.getMem 0xffaad8)=BitVec.ofNat 32 edge
  digitSafe:accessValid (s.getMem 0xffaa28) 4=true
  digitValue:s.getWord32 (s.getMem 0xffaa28)=BitVec.ofNat 32 digit
  capValue:s.getMem 0xffaad0=W cap
  lo:s.getMem 0xffaae8=a.extractLsb' 0 64
  hi:s.getMem 0xffaaf0=a.extractLsb' 64 64
  top:s.getMem 0xffaaf8=a.extractLsb' 128 64
structure Output (s t:MachineState) (mark:Nat) (a:BitVec 256):Prop where
  pc:t.pc=0x1b24
  low:t.getReg .x10=a.extractLsb' 0 64
  hi:t.getReg .x11=a.extractLsb' 64 64
  top:t.getReg .x12 &&& 1=topBit64 (a.extractLsb' 128 1)
  watch:t.getReg .x13=clock mark 0
  kept (r) : keep r=true→t.getReg r=s.getReg r
  mem:t.mem=s.mem
private theorem top_eq (a:BitVec 256):((extractByte (a.extractLsb' 128 64) 0).zeroExtend 64) &&& 1=topBit64 (a.extractLsb' 128 1) :=by
  rw [←SignLeafClimb.word_top]
  apply BitVec.eq_of_toNat_eq;simp [extractByte,BitVec.truncate,BitVec.zeroExtend,BitVec.toNat_and,BitVec.toNat_setWidth,Nat.and_one_is_mod,Nat.mod_mod_of_dvd]
private theorem subtract (cap digit:Fin 12) (ok:digit.val≤cap.val):
    BinOp.eval (.w .sub) (W cap.val) ((BitVec.ofNat 32 digit.val).signExtend 64)=clock (cap.val-digit.val+1) 0:=by revert cap digit;decide +kernel

theorem run (s:MachineState) (i e:Fin 16) (cap digit:Fin 12) (a:BitVec 256) (ok:digit.val≤cap.val) (h:Input s i e cap digit a) :
    ∃ k t,Steps Images.signImage s k k t ∧ k≤12 ∧ Output s t (mark (s.getReg .x18) (s.getReg .x19) i.val e.val cap.val digit.val) a :=by
  let u:=start.res.toState s
  have first:=block_steps start (codeAt_drop Images.signImage 0x1af4 701 rfl (by decide)) (s:=s) trivial (pin_entry (init_entry s h.pc) h.stack)
  have top:u.getReg .x12 &&& 1=topBit64 (a.extractLsb' 128 1):= (congrArg (fun w:Word=>((extractByte w 0).zeroExtend 64) &&& 1) h.top).trans (top_eq a)
  by_cases own:s.getReg .x18=s.getReg .x19
  · have same:u.pc=0x1b08:=by change (if !(s.getReg .x18==s.getReg .x19) then _ else _)=_;rw [own];simp;rfl
    let v:=edgeAddr.res.toState u
    have r:=block_steps edgeAddr (codeAt_drop Images.signImage 0x1b08 706 rfl (by decide)) (s:=u) trivial (pin_entry (init_entry u same) rfl)
    have r2:=edge_load v rfl h.edgeSafe
    let w:=load32 v .x14 false
    have r3:=block_steps edgeTest (codeAt_drop Images.signImage 0x1b10 708 rfl (by decide)) (s:=w) trivial (init_entry w rfl)
    let z:=edgeTest.res.toState w
    have pass:z.pc=if i.val=e.val then 0x1b14 else 0x1b24:=by
      change (if !(s.getReg .x23==(s.getWord32 (s.getMem 0xffaad8)).zeroExtend 64) then _ else _)=_
      rw [h.index,h.edgeValue]
      exact (by decide +kernel : ∀ i e:Fin 16,(if !(W i.val==(BitVec.ofNat 32 e.val).zeroExtend 64) then 0x1b24 else 0x1b14)=(if i.val=e.val then 0x1b14 else (0x1b24:Word))) i e
    by_cases yes:i.val=e.val
    · let a0:=digitAddr.res.toState z
      have p:=block_steps digitAddr (codeAt_drop Images.signImage 0x1b14 709 rfl (by decide)) (s:=z) trivial (pin_entry (init_entry z (pass.trans (if_pos yes))) rfl)
      have p2:=digit_load a0 rfl h.digitSafe
      let a1:=load32 a0 .x13 true
      have fin:=path_steps compute (s:=a1) trivial (pin_entry (init_entry a1 rfl) rfl)
      refine ⟨_,_,(((first.trans r).trans r2).trans r3).trans ((p.trans p2).trans fin),by decide,rfl,h.lo,h.hi,top,?_,?_,rfl⟩
      · change BinOp.eval (.w .sub) (s.getMem 0xffaad0) ((s.getWord32 (s.getMem 0xffaa28)).signExtend 64)=_
        rw [h.capValue,h.digitValue,mark,if_pos ⟨own,yes⟩];exact subtract cap digit ok
      · intro r keep;cases r <;> first | cases (show false=true from keep) | exact h.stack.symm | rfl
    · refine ⟨_,_,((first.trans r).trans r2).trans r3,by decide,pass.trans (if_neg yes),h.lo,h.hi,top,?_,?_,rfl⟩
      · rw [mark,if_neg (fun eq=>yes eq.2)];rfl
      · intro r keep;cases r <;> first | cases (show false=true from keep) | exact h.stack.symm | rfl
  · refine ⟨_,_,first,by decide,?_,h.lo,h.hi,top,?_,?_,rfl⟩
    · change (if !(s.getReg .x18==s.getReg .x19) then _ else _)=_;rw [beq_eq_false_iff_ne.mpr own];rfl
    · rw [mark,if_neg (fun eq=>own eq.1)];rfl
    · intro r keep;cases r <;> first | cases (show false=true from keep) | exact h.stack.symm | rfl
end ShrincsGolfCandidate.Sparse2928.SignLeafSelect
#print axioms ShrincsGolfCandidate.Sparse2928.SignLeafSelect.run
