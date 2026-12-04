import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardState
namespace ShrincsGolfCandidate.Sparse2928.SignGuardSelect
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignGuardClimb
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

shrincs_block owner := symRunAux {} (Images.signCode.drop 865) 0x1d84 2 SymState.init
shrincs_block sibling := symRunAux {} (Images.signCode.drop 867) 0x1d8c 4 SymState.init
shrincs_block subtract := pathRun {} Images.signImage 0x1da4 1 0x1da0 SymState.init
def load (s:MachineState) := (s.setReg .x10 ((s.getWord32 (s.getReg .x7)).signExtend 64)).setPC (s.pc+4)
private theorem load_one (s:MachineState) (pc:s.pc=0x1d9c) (valid:accessValid (s.getReg .x7) 4=true):
    Steps Images.signImage s 1 1 (load s) :=by
  have f:fetch Images.signImage s=some (.base (.LW .x10 .x7 0)):=by unfold fetch;rw [pc];rfl
  apply Steps.step f _ (Steps.refl _)
  have ok:memoryArgumentsValid s (.LW .x10 .x7 0)=true:=by change accessValid (s.getReg .x7+0) 4=true;simpa using valid
  change (if memoryArgumentsValid s _ then _ else _)=_
  rw [ok]
  change some ((s.setReg .x10 ((s.getWord32 (s.getReg .x7+0)).signExtend 64)).setPC (s.pc+4))=_
  exact congrArg (fun a:Word=>some ((s.setReg .x10 ((s.getWord32 a).signExtend 64)).setPC (s.pc+4))) (BitVec.add_zero _)

private theorem selector (a b:Fin 16):
    ((((W a.val ^^^ W b.val).truncate 32).signExtend 64)==1) = decide (b.val=(a.val^^^1)) :=by
  revert a b;decide +kernel
private theorem countdown (a d:Fin 12) (ok:d.val≤a.val):
    BinOp.eval (.w .sub) (W a.val) (((W d.val).truncate 32).signExtend 64)=clock (a.val-d.val+1) 0 :=by
  revert a d;decide +kernel
def mark (own selected:Word) (path node cap digit:Nat) : Nat :=
  if own=selected ∧ node=(path^^^1) then cap-digit+1 else 0
structure Output (s t:MachineState) (m:Nat):Prop where
  pc:t.pc=0x1da4
  watch:t.getReg .x30=clock m 0
  regs (r:Reg):r ≠ .x10 → r ≠ .x11 → r ≠ .x30 → t.getReg r=s.getReg r
  mem:t.mem=s.mem

theorem run (s:MachineState) (route node : Fin 16) (cap digit:Fin 12) (ok:digit.val≤cap.val)
    (pc:s.pc=0x1d84) (edge:s.getReg .x6=W route.val) (index:s.getReg .x17=W node.val)
    (len:s.getReg .x15=W cap.val) (addr:accessValid (s.getReg .x7) 4=true)
    (val:s.getWord32 (s.getReg .x7)=(W digit.val).truncate 32):
    ∃ t k,Steps Images.signImage s k k t ∧ k≤8 ∧ Output s t
      (mark (s.getReg .x18) (s.getReg .x19) route.val node.val cap.val digit.val) :=by
  let u:=owner.res.toState s
  have f:=block_steps owner (codeAt_drop Images.signImage 0x1d84 865 rfl (by decide)) trivial (init_entry s pc)
  by_cases hit:s.getReg .x18=s.getReg .x19
  · have upc:u.pc=0x1d8c:=by change (if !(s.getReg .x18==s.getReg .x19) then (0x1da4:Word) else 0x1d8c)=_;rw [hit];simp
    let v:=sibling.res.toState u
    have g:=block_steps sibling (codeAt_drop Images.signImage 0x1d8c 867 rfl (by decide)) trivial (init_entry u upc)
    have vpc:v.pc=(if node.val=(route.val^^^1) then (0x1d9c:Word) else 0x1da4):=by
      change (if !(BinOp.eval (.w .add) (s.getReg .x6 ^^^ s.getReg .x17) 0 == 1) then (0x1da4:Word) else 0x1d9c)=_
      rw [edge,index]
      have choose:(BinOp.eval (.w .add) (W route.val ^^^ W node.val) 0 == 1) = decide (node.val=(route.val^^^1)):=by
        exact (by decide +kernel : ∀ a b:Fin 16,(BinOp.eval (.w .add) (W a.val ^^^ W b.val) 0 == 1) = decide (b.val=(a.val^^^1))) route node
      rw [choose];by_cases same:node.val=(route.val^^^1) <;> simp [same]
    by_cases yes:node.val=(route.val^^^1)
    · have here:v.pc=0x1d9c:=by simpa only [if_pos yes] using vpc
      have ld:=load_one v here addr
      let w:=load v
      have fin:=path_steps subtract (s:=w) trivial (init_entry w (show w.pc=0x1da0 by change v.pc+4=_;rw [here];rfl))
      refine ⟨_,8,((f.trans g).trans ld).trans fin,by decide,rfl,?_,?_,rfl⟩
      · change BinOp.eval (.w .sub) (s.getReg .x15) ((s.getWord32 (s.getReg .x7)).signExtend 64)=_
        rw [len,val,mark,if_pos ⟨hit,yes⟩];exact countdown cap digit ok
      · intro r a b c;cases r <;> first | rfl | contradiction
    · refine ⟨_,6,f.trans g,by decide,?_,?_,?_,rfl⟩
      · simpa only [if_neg yes] using vpc
      · rw [mark,if_neg (fun h=>yes h.2)];rfl
      · intro r a b c;cases r <;> first | rfl | contradiction
  · refine ⟨_,2,f,by decide,?_,?_,?_,rfl⟩
    · change (if !(s.getReg .x18==s.getReg .x19) then (0x1da4:Word) else 0x1d8c)=_
      rw [beq_eq_false_iff_ne.mpr hit];rfl
    · rw [mark,if_neg (fun h=>hit h.1)];rfl
    · intro r a b c;cases r <;> first | rfl | contradiction
end ShrincsGolfCandidate.Sparse2928.SignGuardSelect
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardSelect.run
