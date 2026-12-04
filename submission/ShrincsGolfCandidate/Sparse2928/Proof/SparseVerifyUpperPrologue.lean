import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperClear
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperBody
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperPrologue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyWotsDigitStep VerifyUpperBlocks VerifyUpperClimb
set_option maxRecDepth 18000
set_option maxHeartbeats 1000000

shrincs_block saveRegs := pathRun {} Images.verifyImage 0x1ce0 12 0x1cb0 (pin SymState.init .x2 0xffea70)
theorem save (s:MachineState) (pc:s.pc=0x1cb0) (stack:s.getReg .x2=0xffea70):
    let t:=saveRegs.res.toState s
    Steps Images.verifyImage s 12 12 t ∧ t.pc=0x1ce0 ∧ t.getReg .x2=sp ∧
    (∀ r:Reg,r≠.x2→ t.getReg r=s.getReg r) ∧ (∀ r n,saved r=some n→t.getMem (sp+W n)=s.getReg r) ∧
    ∀ a:Word,a.toNat<0xffea18 ∨ 0xffea70≤a.toNat→t.getMem a=s.getMem a := by
  intro t
  refine ⟨path_steps saveRegs trivial (pin_entry (init_entry s pc) stack),rfl,rfl,?_,?_,?_⟩
  · intro r hr;cases r <;> first | exact False.elim (hr rfl) | rfl
  · intro r n k;cases r <;> simp [saved] at k <;> subst n <;> rfl
  · intro a h;exact result_frame_outside_constants saveRegs.res s 0xffea18 0xffea70 a h (by decide +kernel)

open VerifyWotsStart (entryA entryB lengthWord radixWord pinWord pinWord_entry)
def selected (l:Fin 4):SymState:=pinWord (pinWord (pin (pin SymState.init .x2 sp) .x12 (W l.val))
  (entryA l) (lengthWord l)) (entryB l) (radixWord l)

shrincs_block conf0 := pathRun {} Images.verifyImage 0x2700 20 0x1ce0 (selected 0)
shrincs_block conf1 := pathRun {} Images.verifyImage 0x2700 20 0x1ce0 (selected 1)
shrincs_block conf2 := pathRun {} Images.verifyImage 0x2700 20 0x1ce0 (selected 2)
shrincs_block conf3 := pathRun {} Images.verifyImage 0x2700 20 0x1ce0 (selected 3)
def configure (l:Fin 4):Result:=![conf0.res,conf1.res,conf2.res,conf3.res] l
private theorem atEntry (l:Fin 4):pathRun {} Images.verifyImage 0x2700 20 0x1ce0 (selected l)=some (configure l):=by
  fin_cases l <;> first | exact conf0 | exact conf1 | exact conf2 | exact conf3

structure Info (s:MachineState) (l:Fin 4) (leaf:Nat) (tree:Word):Prop where
  stack:s.getReg .x2=sp
  out:s.getReg .x8=0xffeae8
  adr:s.getReg .x9=tree
  index:s.getReg .x18=W leaf
  node:s.getReg .x19=nodeBase l
  digits:s.getReg .x20=0xffea88
  layer:s.getReg .x21=W l.val
  height:s.getReg .x22=W (htH l)
  count:s.getReg .x23=W (htL l)
  ends:s.getReg .x24=VerifyUpperStore.arrayBase
  radix:s.getReg .x25=W (htW l)

theorem config (s:MachineState) (l:Fin 4) (leaf:Nat) (tree:Word) (pc:s.pc=0x1ce0) (stack:s.getReg .x2=sp)
    (layer:s.getReg .x12=W l.val) (height:s.getMem (entryA l)=lengthWord l) (radix:s.getMem (entryB l)=radixWord l)
    (out:s.getReg .x10=0xffeae8) (adr:s.getReg .x13=tree) (index:s.getReg .x14=W leaf)
    (digits:s.getReg .x15=0xffea88) (node:s.getReg .x16=nodeBase l):
    let t:=(configure l).toState s
    Steps Images.verifyImage s 20 20 t ∧ t.pc=0x2700 ∧ t.getReg .x1=0x1d30 ∧ t.getReg .x10=0xffe5f8 ∧
    t.getReg .x12=576 ∧ Info t l leaf tree ∧ ∀ a,t.getMem a=s.getMem a := by
  intro t
  have e:(selected l).toState s 0x1ce0=s:=pinWord_entry (pinWord_entry (pin_entry (pin_entry (init_entry s pc) stack) layer) height) radix
  have op:(configure l).obligs s:=by fin_cases l <;> trivial
  have hpath:=path_steps (atEntry l) op e
  have steps:(configure l).steps=20:=by fin_cases l <;> rfl
  have cyc:(configure l).cycles=20:=by fin_cases l <;> rfl
  refine ⟨hpath.of_eq steps cyc,?_,?_,?_,?_,?_,?_⟩
  all_goals try (fin_cases l <;> rfl)
  · fin_cases l <;> constructor <;> first | exact out | exact adr | exact index | exact digits | exact node | rfl
  · intro a
    have same: (configure l).st.mem=(selected l).mem:=by fin_cases l <;> rfl
    change memEval s (configure l).st.mem a=s.getMem a
    rw [same];exact congrArg (fun h:MachineState=>h.getMem a) e

end ShrincsGolfCandidate.Sparse2928.VerifyUpperPrologue
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperPrologue.config
