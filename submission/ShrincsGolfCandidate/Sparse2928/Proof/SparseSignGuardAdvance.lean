import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardLevels
namespace ShrincsGolfCandidate.Sparse2928.SignGuardAdvance
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignGuardPair
set_option maxRecDepth 14000
set_option maxHeartbeats 550000
abbrev W (n:Nat):Word:=BitVec.ofNat 64 n
shrincs_block jumpEnd := pathRun {} Images.signImage 0x1ce0 1 0x1f20 SymState.init
shrincs_block prev := symRunAux {} (Images.signCode.drop 824) 0x1ce0 5 SymState.init
shrincs_block first := pathRun {} Images.signImage 0x1cf4 4 0x1cd0 (pin SymState.init .x2 sp)
def kept (r:Reg):Bool:= !([Reg.x10,.x11,.x13,.x14].contains r)
theorem openRow (s:MachineState) (row:Fin 11) (level:Fin 4) (pc:s.pc=0x1cd0) (hsp:s.getReg .x2=sp)
    (ht:s.getMem 0xffaa08=VerifyForestPairs.raw 5 row.val 0 level.val)
    (hl:s.getMem 0xffaa48=W level.val) (hs:s.getMem 0xffaa18=0xffe178):
    ∃ t,Steps Images.signImage s 4 4 t ∧ t.pc=0x1cf4 ∧ t.getReg .x1=0xffe178 ∧
      t.getReg .x13=VerifyForestPairs.raw 5 row.val 0 level.val ∧ t.getReg .x14=W level.val ∧
      (∀ r:Reg,r ≠ .x1 → r ≠ .x13 → r ≠ .x14 → t.getReg r=s.getReg r) ∧ t.mem=s.mem:=by
  refine ⟨_,path_steps first (s:=s) trivial (pin_entry (init_entry s pc) hsp),rfl,hs,ht,hl,?_,rfl⟩
  intro r a b c;cases r <;> first | contradiction | exact hsp.symm | rfl
private theorem prevTag (r:Fin 11) (l:Fin 4) (h:0<l.val):
    VerifyForestPairs.raw 5 r.val 0 l.val+0xfffffffff0000000=VerifyForestPairs.raw 5 r.val 0 (l.val-1):=by
  revert r l;decide +kernel
private theorem prevWord (l:Fin 4) (h:0<l.val):W l.val+(-1)=W (l.val-1):=by revert l;decide +kernel
private theorem endPc (l:Fin 4):
    (if !BitVec.slt (0:Word) (BinOp.eval (.w .add) (W l.val) 0) then (0x1978:Word) else 0x1cf4)=
      (if l.val=0 then 0x1978 else 0x1cf4):=by revert l;decide +kernel

theorem run (s:MachineState) (row:Fin 11) (level:Fin 4) (pc:s.pc=0x1f20)
    (tag:s.getReg .x13=VerifyForestPairs.raw 5 row.val 0 level.val) (lev:s.getReg .x14=W level.val):
    ∃ t,Steps Images.signImage s 6 6 t ∧ t.pc=(if level.val=0 then 0x1978 else 0x1cf4) ∧
      (0<level.val→t.getReg .x13=VerifyForestPairs.raw 5 row.val 0 (level.val-1) ∧ t.getReg .x14=W (level.val-1)) ∧
      (∀ r:Reg,kept r=true→t.getReg r=s.getReg r) ∧ t.mem=s.mem:=by
  have a:=path_steps jumpEnd (s:=s) trivial (init_entry s pc)
  let u:=jumpEnd.res.toState s
  have b:=block_steps prev (codeAt_drop Images.signImage 0x1ce0 824 rfl (by decide)) trivial (init_entry u (by rfl))
  refine ⟨_,a.trans b,?_,?_,?_,rfl⟩
  · change (if !BitVec.slt (0:Word) (BinOp.eval (.w .add) (s.getReg .x14) 0) then (0x1978:Word) else 0x1cf4)=_
    rw [lev,endPc]
  · intro more;constructor
    · change s.getReg .x13+0xfffffffff0000000=_;rw [tag,prevTag _ _ more]
    · change s.getReg .x14+(-1)=_;rw [lev,prevWord _ more]
  · intro r hr;cases r <;> first | cases (show false=true from hr) | rfl
end ShrincsGolfCandidate.Sparse2928.SignGuardAdvance
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardAdvance.run
