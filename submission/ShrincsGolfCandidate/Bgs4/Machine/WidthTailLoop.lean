import ShrincsGolfCandidate.Bgs4.Machine.WidthTailStep
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

private theorem primed_same (s : MachineState) (i : Nat) (pc : s.pc=0x2a54#64)
    (ptr : s.getReg .x8=3040) (flags : s.getReg .x9=0x2001d)
    (index : s.getReg .x18=BitVec.ofNat 64 (i+1)) : (primed i).toState s 0x2a54=s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact ptr.symm | exact flags.symm | exact index.symm
  · exact pc.symm

structure AfterCell (s t : MachineState) (i : Nat) : Prop where
  pc : t.pc=nextPcOf i
  ptr : t.getReg .x8=3040
  flags : t.getReg .x9=0x2001d
  index : t.getReg .x18=BitVec.ofNat 64 i
  low : t.getReg .x19=(lowOut i).eval s
  high : t.getReg .x20=(highOut i).eval s
  count : t.getReg .x21=(countOut i).eval s
  dirty : t.getReg .x22=(dirtOut i).eval s
  ra : t.getReg .x1=s.getReg .x1
  memory : ∀ a,t.getMem a=s.getMem a

theorem cell {img : Image} (loaded : CodeAt img 0x2a54 loopCode)
    (i : Fin 184) (s : MachineState) (pc : s.pc=0x2a54#64)
    (ptr : s.getReg .x8=3040) (flags : s.getReg .x9=0x2001d)
    (idx : s.getReg .x18=BitVec.ofNat 64 (i.val+1)) :
    ∃ t, Steps img s 21 21 t ∧ AfterCell s t i.val := by
  have h := matches_all i
  cases hr : probe i.val with
  | none => simp [hr] at h
  | some r =>
    simp only [hr,Option.any_some,stepChecks,Bool.and_eq_true,beq_iff_eq,
      List.isEmpty_iff, and_assoc] at h
    obtain ⟨steps,cycles,mem,obl,p,r8,r9,r18,r19,r20,r21,r22,r1⟩ := h
    have run := (symRunAux_sound {} img s loopCode 0x2a54 23 (primed i.val) r hr loaded
      (by simp [obl])).1
    rw [primed_same s i.val pc ptr flags idx,steps,cycles] at run
    refine ⟨r.toState s,run,?_⟩
    constructor
    · rw [Result.toState_pc,E.beq_eq p];rfl
    · rw [Result.toState_getReg,E.beq_eq r8];rfl
    · rw [Result.toState_getReg,E.beq_eq r9];rfl
    · rw [Result.toState_getReg,E.beq_eq r18];rfl
    · rw [Result.toState_getReg,E.beq_eq r19]
    · rw [Result.toState_getReg,E.beq_eq r20]
    · rw [Result.toState_getReg,E.beq_eq r21]
    · rw [Result.toState_getReg,E.beq_eq r22]
    · rw [Result.toState_getReg,E.beq_eq r1];rfl
    · exact SymState.memEq_of_nil mem s _

private def backCode : List (BitVec 32) := [0xfadff06f#32]
shrincs_block back := symRun {} backCode 0x2aa8 2

theorem rewind {img : Image} (loaded : CodeAt img 0x2a54 loopCode)
    (s : MachineState) (pc : s.pc=0x2aa8#64) :
    Steps img s 1 1 (s.setPC 0x2a54) := by
  have atBack : CodeAt img 0x2aa8 backCode := CodeAt.sub loaded 21 1 (by decide)
  have w := symRun_sound back atBack s pc trivial
  have eq : back.res.toState s=s.setPC 0x2a54 := by
    apply MachineState.ext' <;> try rfl
    funext r;cases r <;> rfl
  exact eq ▸ w
#print axioms cell
end ShrincsGolfCandidate.Bgs4.Machine.WidthTail
