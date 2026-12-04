import ShrincsGolfCandidate.Bgs4.Machine.Base
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthProject
open ShrincsGolf Riscv RiscvZkvm.Rv64 Rv Base

deriving instance DecidableEq for Src
deriving instance DecidableEq for Micro

def atMicro (im : Image) (pc : Word) : Option (Micro × Nat) := do
  let i ← fetch im (initialMachine.setPC pc)
  let m ← classify i
  pure (m,instructionCycles i)
abbrev Op (im : Image) (pc : Word) (m : Micro) := atMicro im pc=some (m,1)

theorem step {im : Image} {pc : Word} {m : Micro} (op : Op im pc m) (s t : MachineState)
    (hp : s.pc=pc) (hv : m.exec s=some t) : Steps im s 1 1 t := by
  unfold Op atMicro at op
  cases fi : fetch im (initialMachine.setPC pc) with
  | none => rw [fi] at op;cases op
  | some i =>
    rw [fi] at op
    change (classify i >>= fun m => some (m,instructionCycles i)) = some (m,1) at op
    cases ci : classify i with
    | none => simp [ci] at op
    | some mm =>
      rw [ci] at op
      change some (mm,instructionCycles i) = some (m,1) at op
      simp only [Option.some.injEq,Prod.mk.injEq] at op
      obtain ⟨rfl,cycles⟩ := op
      have f : fetch im s=some i := by simpa only [fetch,hp,show (initialMachine.setPC pc).pc=pc from rfl] using fi
      have hv' : ordinaryStep s i=some t := (classify_sound ci s).trans hv
      simpa only [cycles,Nat.add_zero] using Steps.step f hv' (Steps.refl _)

def mark (s : MachineState) (pc x : Word) := (s.setReg .x5 x).setPC pc
@[simp] theorem mark_pc (s : MachineState) (p x : Word) : (mark s p x).pc=p := rfl
@[simp] theorem mark_reg (s : MachineState) (p x : Word) : (mark s p x).getReg .x5=x := by
  rfl
@[simp] theorem mark_reg10 (s : MachineState) (p x : Word) : (mark s p x).getReg .x10=s.getReg .x10 := rfl
@[simp] theorem mark_mem (s : MachineState) (p x a : Word) : (mark s p x).getMem a=s.getMem a := rfl
@[simp] theorem remark (s : MachineState) (p a q b : Word) : mark (mark s p a) q b = mark s q b := by
  unfold mark MachineState.setReg MachineState.setPC
  congr 1;funext r;by_cases he : (r==Reg.x5)=true <;> simp [he]
@[simp] theorem mark_setPC (s : MachineState) (p a q : Word) : (mark s p a).setPC q=mark s q a := rfl
theorem mark_identity (s : MachineState) (p : Word) : mark s p (s.getReg .x5)=s.setPC p := by
  unfold mark MachineState.setReg MachineState.setPC
  congr 1;funext r;by_cases he : r=Reg.x5
  · subst r;rfl
  · simp [he]

def TestCode (im : Image) (p : Word) (sh mask val yes no : Word) : Prop :=
  Op im p (.load .d .x5 .x10 0) ∧
  Op im (p+4) (.alu .x5 .srl (.reg .x5) (.imm sh)) ∧
  Op im (p+8) (.alu .x5 .and (.reg .x5) (.imm mask)) ∧
  Op im (p+12) (.alu .x5 .add (.reg .x5) (.imm (-val))) ∧
  Op im (p+16) (.branch .eq .x5 .x0 (yes-(p+16))) ∧
  Op im (p+20) (.jal .x0 (no-(p+20)))

instance (im : Image) (p sh mask val yes no : Word) : Decidable (TestCode im p sh mask val yes no) := by
  unfold TestCode;infer_instance

def testValue (w sh mask val : Word) : Word := ((w >>> (sh.toNat%64)) &&& mask) + (-val)

theorem row (im : Image) (p sh mask val yes no : Word) (code : TestCode im p sh mask val yes no)
    (s : MachineState) (ready : accessValid (s.getReg .x10) 8=true) (x : Word) :
    let u := testValue (s.getMem (s.getReg .x10)) sh mask val
    ∃ k, k≤6 ∧ Steps im (mark s p x) k k (mark s (if u=0 then yes else no) u) := by
  obtain ⟨hl,hs,hm,ha,hb,hj⟩ := code
  let w := s.getMem (s.getReg .x10)
  let z := w >>> (sh.toNat%64)
  let t := z &&& mask
  let u := t+(-val)
  have load : Steps im (mark s p x) 1 1 (mark s (p+4) w) := by
    apply step hl _ _ rfl
    simp only [Micro.exec,mark_reg10,show ∀ (a : Word), a+0=a from fun a => add_zero a,LoadKind.width,ready,if_true,LoadKind.read,mark_mem,mark_pc]
    exact congrArg some (remark ..)
  have shift : Steps im (mark s (p+4) w) 1 1 (mark s (p+8) z) := by
    apply step hs _ _ rfl
    simp only [Micro.exec,Src.eval,mark_reg,BinOp.eval,mark_pc,BitVec.add_assoc]
    exact congrArg some (remark ..)
  have maskStep : Steps im (mark s (p+8) z) 1 1 (mark s (p+12) t) := by
    apply step hm _ _ rfl
    simp only [Micro.exec,Src.eval,mark_reg,BinOp.eval,mark_pc,BitVec.add_assoc]
    exact congrArg some (remark ..)
  have add : Steps im (mark s (p+12) t) 1 1 (mark s (p+16) u) := by
    apply step ha _ _ rfl
    simp only [Micro.exec,Src.eval,mark_reg,BinOp.eval,mark_pc,BitVec.add_assoc]
    exact congrArg some (remark ..)
  have head := ((load.trans shift).trans maskStep).trans add
  change ∃ k, k≤6 ∧ Steps im (mark s p x) k k (mark s (if u=0 then yes else no) u)
  by_cases he : u=0
  · rw [if_pos he]
    refine ⟨5,by decide,head.trans (step hb _ _ rfl ?_)⟩
    change some (mark s (if (u==0#64) then (p+16)+(yes-(p+16)) else _) u)=_
    have ue : u=0#64 := he
    rw [ue];simp only [beq_self_eq_true,if_true]
    rw [add_comm (p+16) (yes-(p+16)),sub_add_cancel]
  · rw [if_neg he]
    have br : Steps im (mark s (p+16) u) 1 1 (mark s (p+20) u) := by
      apply step hb _ _ rfl
      change some ((mark s (p+16) u).setPC (if (u==0#64) then _ else (p+16)+4))=_
      have un : u≠0#64 := he
      simp [un,BitVec.add_assoc]
    refine ⟨6,by decide,(head.trans br).trans (step hj _ _ rfl ?_)⟩
    change some ((mark s (p+20) u).setPC ((p+20)+(no-(p+20))))=_
    rw [add_comm (p+20) (no-(p+20)),sub_add_cancel];rfl
end ShrincsGolfCandidate.Bgs4.Machine.WidthProject
