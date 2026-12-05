import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDigestTail
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignDecodeReadbackWord
namespace ShrincsGolfCandidate.Sparse2928.SignDigestBranch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon SignDigestCommon SignDigestTail SignDecodeDivWord
set_option maxRecDepth 11000
set_option maxHeartbeats 650000
def okay (s : MachineState) := test.res.toState (yes.res.toState s)
def increment (s : MachineState) := bump.res.toState (no.res.toState s)
structure Frame (s t : MachineState) : Prop where
  regs : ∀ r, keep r → t.getReg r=s.getReg r
  mem : ∀ a, a≠ctrAddr → t.getMem a=s.getMem a

theorem positive (s : MachineState) (n : Nat) (pc:s.pc=0x2904) (reg:s.getReg .x23=ctrAddr)
    (pass:s.getReg .x10=1) (c:counter s n) (bound:n<2^25) :
    let t:=okay s
    Steps Images.signImage s 4 4 t ∧ t.pc=0x2924 ∧ t.getReg .x11=W n ∧
      (∀ r,keep r → t.getReg r=s.getReg r) ∧ t.mem=s.mem := by
  intro t
  have a:=yes_steps s pc reg pass
  have r:(yes.res.toState s).getReg .x11=W n:=read_eq s n c bound
  have p:=checked_pc (yes.res.toState s) n r (by omega)
  rw [if_neg (by omega)] at p
  refine ⟨a.trans (test_steps _ rfl),p,r,?_,rfl⟩
  intro rr hr;cases rr <;> first | rfl | exact reg.symm | exact False.elim (absurd hr (by decide))

private theorem bump_read (s : MachineState) (n : Nat) (e:s.getReg .x11=W n) (small:n<2^25) :
    counter (bump.res.toState s) (n+1) := by
  have incv:= (congrArg inc e).trans (inc_nat n small)
  change (replaceWord32 (s.getMem ctrAddr) 0 ((inc (s.getReg .x11)).truncate 32)).extractLsb' 0 32=_
  rw [incv]
  have algebra:=SignDecodeReadback.word_halves (s.getMem ctrAddr) ((W (n+1)).truncate 32) (0:Fin 2) (0:Fin 2)
  change ((replaceWord32 _ _ _).extractLsb' 0 32)=(if (0:Fin 2)=(0:Fin 2) then _ else _) at algebra
  rw [if_pos rfl] at algebra
  exact algebra.trans (by apply BitVec.eq_of_toNat_eq;simp [BitVec.truncate,BitVec.toNat_ofNat])

theorem negative (s : MachineState) (n : Nat) (pc:s.pc=0x2904) (reg:s.getReg .x23=ctrAddr)
    (miss:s.getReg .x10=0) (c:counter s n) (bound:n<2^25) :
    let t:=increment s
    Steps Images.signImage s 6 6 t ∧ t.pc=(if n+1<2^25 then 0x2868 else 0x291c) ∧ t.getReg .x11=W (n+1) ∧
      counter t (n+1) ∧ Frame s t := by
  intro t
  let a:=no.res.toState s
  have st:=no_steps s pc reg miss
  have r:a.getReg .x11=W n:=read_eq s n c bound
  refine ⟨st.trans (bump_steps _ rfl rfl),bumped_pc a n r bound,(congrArg inc r).trans (inc_nat _ bound),
    bump_read a n r bound,⟨?_,?_⟩⟩
  · intro rr hr;cases rr <;> first | rfl | exact reg.symm | exact False.elim (absurd hr (by decide))
  · intro x hx
    apply Result.toState_getMem_frame (r:=bump.res) (s:=a)
    intro p hp eq
    change p∈[(_, _)] at hp
    simp only [List.mem_singleton] at hp
    subst p;exact hx eq

theorem final (s : MachineState) (pc:s.pc=0x291c) (full:s.getReg .x11=W (2^25)) :
    let t:=test.res.toState s
    Steps Images.signImage s 2 2 t ∧ t.pc=0x2a7c ∧ (∀ r,keep r →t.getReg r=s.getReg r) ∧ t.mem=s.mem := by
  intro t
  have out:=checked_pc s (2^25) full (Nat.le_refl _)
  rw [if_pos rfl] at out
  refine ⟨test_steps s pc,out,?_,rfl⟩
  intro rr hr;cases rr <;> first | rfl | exact False.elim (absurd hr (by decide))
theorem yes_run (s : MachineState) (n : Nat) (pc:s.pc=0x2904) (reg:s.getReg .x23=ctrAddr)
    (pass:s.getReg .x10=1) (c:counter s n) (bound:n<2^25) :
    ∃ t, Steps Images.signImage s 4 4 t ∧ t.pc=0x2924 ∧ t.getReg .x11=W n ∧
      (∀ r,keep r → t.getReg r=s.getReg r) ∧ t.mem=s.mem := ⟨_,positive s n pc reg pass c bound⟩

theorem no_run (s : MachineState) (n : Nat) (pc:s.pc=0x2904) (reg:s.getReg .x23=ctrAddr)
    (miss:s.getReg .x10=0) (c:counter s n) (bound:n<2^25) :
    ∃ t, Steps Images.signImage s 6 6 t ∧ t.pc=(if n+1<2^25 then 0x2868 else 0x291c) ∧ t.getReg .x11=W (n+1) ∧
      counter t (n+1) ∧ Frame s t := ⟨_,negative s n pc reg miss c bound⟩

theorem exhausted (s : MachineState) (pc:s.pc=0x291c) (full:s.getReg .x11=W (2^25)) :
    ∃ t, Steps Images.signImage s 2 2 t ∧ t.pc=0x2a7c ∧ t.getReg .x11=W (2^25) ∧
      (∀ r,keep r →t.getReg r=s.getReg r) ∧ t.mem=s.mem := by
  obtain ⟨path,stop,regs,mem⟩:=final s pc full
  exact ⟨_,path,stop,full,regs,mem⟩

end ShrincsGolfCandidate.Sparse2928.SignDigestBranch
#print axioms ShrincsGolfCandidate.Sparse2928.SignDigestBranch.negative
