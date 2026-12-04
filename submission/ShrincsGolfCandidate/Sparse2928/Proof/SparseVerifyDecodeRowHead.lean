import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeChoose
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeDivBlocks
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeDivide
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodeRowHead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodeDivWord
set_option maxRecDepth 12000
set_option maxHeartbeats 550000

def den (j : Nat) := if j=10 then 442 else 1190
def amount (j : Nat) := if j=10 then 16 else 12
def start (j : Fin 11) := pin (pin SymState.init .x5 10) .x10 (W j.val)
def select (j : Fin 11) := pathRun {} Images.verifyImage 0x12dc 10 0x12c4 (start j)
def reg (j : Fin 11) (r : Reg) : E := if r=.x9 then .c (W (den j)) else if r=.x30 then .c (W (amount j)) else (start j).regs.get r
def valid (j : Fin 11) (r : Result) :=
  r.pc.beq (.c 0x12dc) && r.st.mem.isEmpty && r.st.obl.isEmpty && decide (r.steps≤6 ∧ r.cycles=r.steps) &&
    VerifyDecodeChoose.regs.all (fun g=>(r.st.regs.get g).beq (reg j g))
theorem checked : ∀ j : Fin 11,(select j).any (valid j)=true := by decide +kernel

theorem begin (s : MachineState) (j : Fin 11) (pc:s.pc=0x12c4) (x5:s.getReg .x5=10) (x10:s.getReg .x10=W j.val) :
    ∃ n t, Steps Images.verifyImage s n n t ∧ n≤6 ∧ t.pc=0x12dc ∧ t.mem=s.mem ∧ t.getReg .x9=W (den j) ∧
      t.getReg .x30=W (amount j) ∧ ∀ r : Reg,r∉[.x9,.x30] → t.getReg r=s.getReg r := by
  have ck:=checked j
  cases e : select j with
  | none => simp [e] at ck
  | some r =>
    have v : valid j r=true := by simpa [e] using ck
    simp only [valid,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at v
    obtain ⟨⟨⟨⟨p,mem⟩,obl⟩,si,cy⟩,all⟩:=v
    have entry : (start j).toState s 0x12c4=s := pin_entry (pin_entry (init_entry s pc) x5) x10
    have stp:=path_steps (s:=s) e (show r.obligs s by simp [Result.obligs,obl,Oblig.all]) entry
    have eq (g : Reg) : (r.toState s).getReg g=E.eval s (reg j g) :=
      (SymState.toState_getReg _ _ _ _).trans (congrArg (E.eval s) (E.beq_eq (all g (by cases g <;> decide))))
    refine ⟨r.steps,_,cy ▸ stp,si,congrArg (E.eval s) (E.beq_eq p),?_,?_,?_,?_⟩
    · change memEval s r.st.mem=s.mem
      rw [mem];rfl
    · rw [eq];rfl
    · rw [eq];rfl
    · intro g hg
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hg
      rw [eq,reg,if_neg hg.1,if_neg hg.2]
      exact (SymState.toState_getReg _ _ _ _).symm.trans (congrArg (fun t : MachineState=>t.getReg g) entry)

structure Fixed (s : MachineState) : Prop where
  x5 : s.getReg .x5=10
  x6 : s.getReg .x6=20
  x7 : s.getReg .x7=204
  x11 : s.getReg .x11=0xffeb6c
  x12 : s.getReg .x12=0xffffffff
  x28 : s.getReg .x28=3
  x29 : s.getReg .x29=11

def preserves (s t : MachineState) : Prop :=
  ∀ r : Reg,r∉[Reg.x8,.x9,.x10,.x13,.x14,.x15,.x16,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x30,.x31] →
    t.getReg r=s.getReg r

theorem keep_fixed {s t} (p : preserves s t) (f : Fixed s) : Fixed t :=
  ⟨(p .x5 (by decide)).trans f.x5,(p .x6 (by decide)).trans f.x6,(p .x7 (by decide)).trans f.x7,
   (p .x11 (by decide)).trans f.x11,(p .x12 (by decide)).trans f.x12,(p .x28 (by decide)).trans f.x28,
   (p .x29 (by decide)).trans f.x29⟩

end ShrincsGolfCandidate.Sparse2928.VerifyDecodeRowHead
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodeRowHead.begin
