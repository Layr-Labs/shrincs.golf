import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.RvPath

namespace ShrincsGolfCandidate.Bgs4.Machine.IndexedPath

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base

/-- Bind an input register whose value is fixed by the wire-node index. -/
def pin (σ : SymState) (r : Reg) (v : Word) : SymState :=
  { σ with regs := σ.regs.set r (.c v) }

theorem entry {σ : SymState} {s : MachineState} {pc : Word} {r : Reg} {v : Word}
    (he : σ.toState s pc = s) (hr : s.getReg r = v) : (pin σ r v).toState s pc = s := by
  unfold pin
  rw [← SymState.toState_setReg, he]
  by_cases zero : r = .x0
  · subst r; rfl
  · rw [setReg_of_ne _ _ zero]
    apply MachineState.ext' <;> try rfl
    funext j
    by_cases h : j = r
    · subst j
      simp only [if_pos rfl]
      rw [← hr]
      cases r <;> simp_all [MachineState.getReg, E.eval]
    · simp [h]

/-- A successful path records the exact cost and proves all expected register expressions.
    These paths read memory with resolved addresses and have no pending access obligations. -/
def check (image : Image) (start stop : Word) (fuel : Nat) (input : SymState)
    (steps cycles : Nat) (clob : List Reg) (out : List (Reg × E)) : Bool :=
  match pathRun {} image stop fuel start input with
  | none => false
  | some r => r.st.obl.isEmpty && r.st.mem.isEmpty && r.pc.beq (.c stop) &&
      (r.steps == steps) && (r.cycles == cycles) && regFilePreserved clob r.st.regs &&
      out.all (fun (rd,e) => (r.st.regs.get rd).beq e)

theorem sound {image : Image} {start stop : Word} {fuel : Nat} {input : SymState}
    {steps cycles : Nat} {clob : List Reg} {out : List (Reg × E)}
    (hc : check image start stop fuel input steps cycles clob out = true)
    (s : MachineState) (he : input.toState s start = s) :
    ∃ v, Steps image s steps cycles v ∧ v.pc = stop ∧ RegsPreserved clob s v ∧
      (∀ a, v.getMem a = s.getMem a) ∧ ∀ rd e, (rd,e) ∈ out → v.getReg rd = e.eval s := by
  unfold check at hc
  cases hr : pathRun {} image stop fuel start input with
  | none => simp [hr] at hc
  | some r =>
    simp only [hr, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨ho, hm⟩, hp⟩, hs⟩, hcy⟩, hregs⟩, hout⟩ := hc
    have ho' : r.st.obl = [] := by cases h : r.st.obl <;> simp_all
    have hm' : r.st.mem = [] := by cases h : r.st.mem <;> simp_all
    have st := (pathRun_sound {} image stop s _ _ _ _ hr (by simp [ho'])).1
    rw [he] at st
    refine ⟨r.toState s, Steps.of_eq st hs hcy, ?_, SymState.regsPreserved hregs s _,
      SymState.memEq_of_nil hm' s _, ?_⟩
    · change r.pc.eval s = stop
      rw [E.beq_eq hp]; rfl
    · intro rd e h
      rw [Result.toState_getReg, E.beq_eq (hout (rd,e) h)]

end ShrincsGolfCandidate.Bgs4.Machine.IndexedPath
