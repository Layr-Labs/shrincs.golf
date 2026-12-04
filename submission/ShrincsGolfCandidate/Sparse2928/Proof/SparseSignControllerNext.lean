import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerHead
namespace ShrincsGolfCandidate.Sparse2928.SignController
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
def nextPC (l:Fin 4):Word:=if l.val+1=4 then 0x2ab4 else 0x29d4
def nextLayer (l:Fin 4):Fin 4:=⟨(l.val+1)%4,Nat.mod_lt _ (by decide)⟩
def after (t:MachineState)(pos:Position)(l:Fin 4):Prop:=if l.val+1=4 then t.pc=0x2ab4 ∧ t.getReg .x2=0xffdee0 else Header t pos (nextLayer l)
shrincs_block tail:=symRunAux {} (Images.signCode.drop 1704) 0x2aa0 5 SymState.init
shrincs_block restore:=pathRun {} Images.signImage 0x2aec 14 0x2ab4 (pin SymState.init .x2 0xffdee0)
shrincs_block back:=pathRun {} Images.signImage 0x2e84 1 0x2aec (pin SymState.init .x1 0x2e84)

theorem up (s:MachineState)(pos:Position)(l:Fin 4)(pc:s.pc=0x2aa0)(stack:s.getReg .x2=0xffdee0)(tree:s.getReg .x9=address pos l)
    (regs:BodyRegs s l)(one:s.getReg .x25=1):∃ t,Steps Images.signImage s 5 5 t ∧ after t pos l ∧ t.mem=s.mem:=by
  let t:=tail.res.toState s
  have p:=block_steps tail (codeAt_drop Images.signImage 0x2aa0 1704 rfl (by decide)) trivial (init_entry s pc)
  have next:t.pc=nextPC l:=by
    change (if !(s.getReg .x21+1==4) then (0x29d4:Word) else 0x2ab4)=_;rw [regs.layer];clear * - l;revert l;decide +kernel
  refine ⟨_,p,?_,rfl⟩;unfold after
  split
  next last=>exact ⟨next.trans (if_pos last),stack⟩
  next mid=>
    have idx:(nextLayer l).val=l.val+1:=by unfold nextLayer;dsimp;rw [Nat.mod_eq_of_lt (by have:=l.isLt;omega)]
    refine ⟨next.trans (if_neg mid),stack,?_,?_,tree.trans (nextPosition pos l _ idx),regs.layerTable,one,regs.widthTable⟩
    · change s.getReg .x21+1=_;rw [regs.layer,idx];clear * - l;revert l;decide +kernel
    · change BinOp.eval (.w .add) (s.getReg .x22+s.getReg .x24) (s.getReg .x8)=_
      rw [regs.height,regs.cursor,regs.len];clear * - l mid;revert l;decide +kernel

theorem returned (s:MachineState)(pc:s.pc=0x2ab4)(sp:s.getReg .x2=0xffdee0)(ra:s.getMem (SignPrep.address 0)=0x2e84)
    (out:s.getMem (SignPrep.address 1)=80):
    ∃ t,Steps Images.signImage s 15 15 t ∧ t.pc=0x2e84 ∧ t.getReg .x2=SignWireReturn.wrapperSP ∧ t.getReg .x8=80 ∧ t.mem=s.mem:=by
  let u:=restore.res.toState s
  have a:=path_steps restore (s:=s) trivial (pin_entry (init_entry s pc) sp)
  have b:=path_steps back (s:=u) trivial (pin_entry (init_entry u (by rfl)) (show u.getReg .x1=0x2e84 from ra))
  exact ⟨_,a.trans b,rfl,rfl,out,rfl⟩
end ShrincsGolfCandidate.Sparse2928.SignController
#print axioms ShrincsGolfCandidate.Sparse2928.SignController.up
