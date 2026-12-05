import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsLoops
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodeData
namespace ShrincsGolfCandidate.Sparse2928.VerifyWotsStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open _root_.Sparse2928.Digits VerifyWotsDigitStep VerifyWotsBodies VerifyWotsLoops
set_option maxHeartbeats 1000000
set_option maxRecDepth 19000

def entryA (l : Fin 4) := W (0xfffe28 + 16*l.val)
def entryB (l : Fin 4) := W (0xfffe30 + 16*l.val)
def lengthWord (l : Fin 4) := W (htH l + 2^32*htL l)
def radixWord (l : Fin 4) := W (htW l + 2^32*htTargetSum l)

def pinWord (σ : SymState) (a v : Word) : SymState := {σ with mem := ((⟨none,a⟩:Addr),.c v) :: σ.mem}
theorem pinWord_entry {σ : SymState} {s : MachineState} {pc a v : Word}
    (e:σ.toState s pc=s) (h:s.getMem a=v) : (pinWord σ a v).toState s pc=s := by
  rw [pinWord,← SymState.toState_setMem,e]
  change s.setMem a v=s
  apply MachineState.ext' <;> try rfl
  funext b
  change (if b==a then v else s.mem b)=s.mem b
  by_cases eq:b=a
  · subst b;simp [←h,MachineState.getMem]
  · simp [eq]

theorem table (s : MachineState) (l : Fin 4) (p:VerifyDecodeData.Present s) :
    s.getMem (entryA l)=lengthWord l ∧ s.getMem (entryB l)=radixWord l := by
  have limits : ∀ x : Fin 4,0xfffe00≤(entryA x).toNat ∧ 0xfffe00≤(entryB x).toNat := by decide +kernel
  have values : ∀ x : Fin 4,VerifyDecodeData.embedded.getMem (entryA x)=lengthWord x ∧ VerifyDecodeData.embedded.getMem (entryB x)=radixWord x := by decide +kernel
  exact ⟨(p _ (limits l).1).trans (values l).1,(p _ (limits l).2).trans (values l).2⟩

def start (l : Fin 4) : SymState :=
  pinWord (pinWord (pin (pin (pin SymState.init .x2 VerifyWotsBlocks.sp) .x17 (W l.val)) .x16 (slot 0))
    (entryA l) (lengthWord l)) (entryB l) (radixWord l)

theorem start_entry (s : MachineState) (l : Fin 4) (pc:s.pc=0x1524) (sp:s.getReg .x2=VerifyWotsBlocks.sp)
    (ly:s.getReg .x17=W l.val) (base:s.getReg .x16=slot 0) (p:VerifyDecodeData.Present s) :
    (start l).toState s 0x1524 =s :=
  pinWord_entry (pinWord_entry (pin_entry (pin_entry (pin_entry (init_entry s pc) sp) ly) base)
    (table s l p).1) (table s l p).2

shrincs_block low0 := pathRun {} Images.verifyImage 0x15c0 42 0x1524 (start 0)
shrincs_block low1 := pathRun {} Images.verifyImage 0x15c0 42 0x1524 (start 1)
shrincs_block low2 := pathRun {} Images.verifyImage 0x15c0 42 0x1524 (start 2)
shrincs_block low3 := pathRun {} Images.verifyImage 0x15c0 42 0x1524 (start 3)

def prog : Fin 4 → Result := ![low0.res,low1.res,low2.res,low3.res]
theorem atEntry (l : Fin 4) : pathRun {} Images.verifyImage 0x15c0 42 0x1524 (start l)=some (prog l) := by
  fin_cases l
  · exact low0
  · exact low1
  · exact low2
  · exact low3
private def b (w : Word) (i : Nat) := LoadKind.bu.fromWord w i
private def low (w : Word) : Word :=
  (((((b w 7 <<< 16 ||| b w 6 <<< 8 ||| b w 5) <<< 16 ||| (b w 4 <<< 8 ||| b w 3))
     <<< 16 ||| (b w 2 <<< 8 ||| b w 1)) <<< 8) ||| b w 0)
theorem read_limb (w : Word) : low w = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have which : (0 ≤ i ∧ i<8) ∨ (8 ≤ i ∧ i<16) ∨ (16 ≤ i ∧ i<24) ∨ (24 ≤ i ∧ i<32) ∨ (32 ≤ i ∧ i<40) ∨ (40 ≤ i ∧ i<48) ∨ (48 ≤ i ∧ i<56) ∨ (56 ≤ i ∧ i<64) := by omega
  rcases which with ⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩|⟨l,h⟩
  all_goals simp (disch:=omega) only [low,b,LoadKind.fromWord,extractByte,BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_setWidth,BitVec.truncate,
    BitVec.zeroExtend,Nat.reduceMul,BitVec.getLsbD_of_ge,decide_eq_true,decide_eq_false,decide_true,
    decide_false,Bool.not_true,Bool.not_false,Bool.and_false,Bool.false_and,Bool.true_and,Bool.and_true,
    Bool.or_false,Bool.false_or,if_pos,if_neg]
  all_goals first | rfl | (congr 1 <;> omega)


theorem run (s : MachineState) (l : Fin 4) (pc:s.pc=0x1524) (sp:s.getReg .x2=VerifyWotsBlocks.sp)
    (ly:s.getReg .x17=W l.val) (base:s.getReg .x16=slot 0) (p:VerifyDecodeData.Present s) :
    let t:=(prog l).toState s
    Steps Images.verifyImage s 39 39 t ∧ t.pc=0x15c0 ∧
    t.getReg .x15=s.getMem 0xffea50 ∧ t.getReg .x11=0 ∧ t.getReg .x13=W (htLLo l) ∧
    t.getReg .x12=W (htL l) ∧ t.getReg .x14=entryA l ∧ posReg false t 0 ∧
    Fixed false t (htW l) (htLLo l) ∧ t.mem=s.mem ∧
    t.getReg .x1=s.getReg .x1 ∧ t.getReg .x2=VerifyWotsBlocks.sp := by
  intro t
  have e := start_entry s l pc sp ly base p
  have obl:(prog l).obligs s := by fin_cases l <;> trivial
  have result:=path_steps (atEntry l) obl e
  have mem:t.mem=s.mem := by
    have eq:t.mem=((start l).toState s 0x1524).mem := by fin_cases l <;> rfl
    exact eq.trans (congrArg MachineState.mem e)
  fin_cases l <;>
    exact ⟨result,rfl,read_limb _,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,mem,rfl,rfl⟩

end ShrincsGolfCandidate.Sparse2928.VerifyWotsStart
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsStart.run
