import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardParents
namespace ShrincsGolfCandidate.Sparse2928.SignGuardLevels
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignGuardPair
open SignGuardParents
set_option maxHeartbeats 600000
set_option maxRecDepth 15000
abbrev W (n:Nat):Word:=BitVec.ofNat 64 n
shrincs_block checkFront:=symRunAux {} (Images.signCode.drop 915) 0x1e4c 3 SymState.init
shrincs_block pairEntry:=pathRun {} Images.signImage 0x1e8c 13 0x1e58 (pin SymState.init .x2 sp)

structure FoldIn (s:MachineState) (row:Fin 11) (l:Fin 4) (addr:Word):Prop where
  pc:s.pc=0x1e4c
  stack:s.getReg .x2=sp
  args:s.getReg .x22=0xffdc98
  owner:s.getReg .x9=addr
  layer:s.getMem 0xffaae0=W row.val
  level:s.getReg .x14=W l.val
  leaves:s.getReg .x16=W (2*half l)
  tag:s.getReg .x13=VerifyForestPairs.raw 5 row.val 0 l.val
private theorem halfValue (l:Fin 4):BinOp.eval .sra (W (2*half l)) 1=W (half l):=by revert l;decide +kernel
private theorem positive (l:Fin 4):(!BitVec.slt (0:Word) (W (half l)))=false:=by revert l;decide +kernel
private theorem stop (l:Fin 4):(((W (half l) <<< (5:Nat))-(W (half l) <<< (3:Nat)))+0xffab28)=target (half l):=by
  revert l;decide +kernel
private theorem masked (r:Fin 11) (l:Fin 4):
    BinOp.eval .sltu (((W l.val ||| W r.val) <<< (32:Nat)) >>> (32:Nat)) 1+(-1)=SignGuardPairStore.mask r.val l.val:=by
  unfold SignGuardPairStore.mask;revert r l;decide +kernel
def kept (r:Reg):Bool:= !([Reg.x6,.x7,.x10,.x11,.x12,.x15,.x16,.x17,.x30].contains r)

theorem beginPairs (s:MachineState) (row:Fin 11) (l:Fin 4) (addr:Word) (v:FoldIn s row l addr):
    ∃ t,Steps Images.signImage s 16 16 t ∧ Cursor t row l 0 addr ∧
      (∀ r,kept r=true→t.getReg r=s.getReg r) ∧ t.mem=s.mem:=by
  have enter:=block_steps checkFront (codeAt_drop Images.signImage 0x1e4c 915 rfl (by decide)) trivial (init_entry s v.pc)
  let u:=checkFront.res.toState s
  have ch:u.getReg .x10=W (half l):=by
    change BinOp.eval .sra (s.getReg .x16) 1=_;rw [v.leaves,halfValue]
  have at':u.pc=0x1e58:=by
    change (if !BitVec.slt (0:Word) (BinOp.eval .sra (s.getReg .x16) 1) then (0x1ce0:Word) else 0x1e58)=_
    rw [v.leaves,halfValue,positive];rfl
  have more:=path_steps pairEntry (s:=u) trivial (pin_entry (init_entry u at') v.stack)
  let t:=pairEntry.res.toState u
  have neq:0≠half l:= (by decide +kernel : ∀ x:Fin 4,0≠half x) l
  refine ⟨t,enter.trans more,⟨?_,rfl,v.args,rfl,v.tag,v.owner,rfl,?_,rfl,?_⟩,?_,rfl⟩
  · unfold SignGuardPairStore.next;rw [if_neg neq];rfl
  · change ((u.getReg .x10 <<< 5)-(u.getReg .x10 <<< 3))+(0xffab28:Word)=_
    rw [ch,stop]
  · change BinOp.eval .sltu (((s.getReg .x14 ||| s.getMem 0xffaae0) <<< (32:Nat)) >>> (32:Nat)) 1+(-1)=_
    rw [v.level,v.layer,masked]
  · intro r hr;cases r <;> first | cases (show false=true from hr) | exact v.stack.symm | rfl
end ShrincsGolfCandidate.Sparse2928.SignGuardLevels
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardLevels.beginPairs
