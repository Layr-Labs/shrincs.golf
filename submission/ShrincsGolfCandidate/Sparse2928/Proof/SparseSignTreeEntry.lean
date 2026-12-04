import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWotsAttempt
namespace ShrincsGolfCandidate.Sparse2928.SignTreeEntry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits SignWotsCall SignWotsAttempt
set_option maxRecDepth 14000
set_option maxHeartbeats 450000
def cursor (l:Fin 4):Nat := match l.val with | 0=>60 | 1=>90 | 2=>120 | _=>152
def savedSlots (l:Fin 4):Word:=W (0xffe178+24*cursor l)
structure Arguments (s:MachineState) (l:Fin 4) (lf:BitVec 12) (tree:Word) (ds:Fin (htL l)→Nat) : Prop where
  pc:s.pc=0x20e0
  ret:s.getReg .x1=0x2aa0
  stack:s.getReg .x2=0xffdee0
  root:s.getReg .x10=0xffe0d8
  key:s.getReg .x12=16
  layer:s.getReg .x13=(BitVec.ofNat 4 l.val).setWidth 64
  tree_:s.getReg .x14=tree
  leaf:s.getReg .x15=lf.setWidth 64
  digits:s.getReg .x16=0xffdf18
  proof:s.getReg .x17=savedSlots l
  word:slots s l ds
shrincs_block marshal := pathRun {} Images.signImage 0x20e0 14 0x2a6c (pin SymState.init .x2 0xffdee0)
theorem enter (s:MachineState) (l:Fin 4) (lf:BitVec 12) (tree:Word) (ds:Fin (htL l)→Nat)
    (pc:s.pc=0x2a6c) (regs:Registers s l lf tree) (word:slots s l ds)
    (cur:s.getReg .x24=W (cursor l)) (key:s.getMem 0xffdee8=16) (base:s.getMem 0xffdef8=0xffe178) :
    ∃ t,Steps Images.signImage s 13 13 t ∧ Arguments t l lf tree ds ∧ SignWotsExit.Saved s t ∧ t.mem=s.mem := by
  have e:=path_steps marshal (s:=s) trivial (pin_entry (init_entry s pc) regs.sp)
  refine ⟨_,e,⟨rfl,rfl,rfl,rfl,key,regs.layer,regs.treeReg,regs.leaf,rfl,?_,word⟩,?_,rfl⟩
  · change s.getMem 0xffdef8 + ((s.getReg .x24 <<< (5:Nat)) - (s.getReg .x24 <<< (3:Nat))) = _
    rw [base,cur];fin_cases l <;> decide
  · intro r hr;cases r <;> first | rfl | exact False.elim (absurd hr (by decide))
end ShrincsGolfCandidate.Sparse2928.SignTreeEntry
#print axioms ShrincsGolfCandidate.Sparse2928.SignTreeEntry.enter
