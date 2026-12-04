import ShrincsGolfCandidate.Bgs4.Machine.WidthRoutePaths
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthRoute
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def Ready (k : Leg) (l : Layer) (s : MachineState) : Prop := match k with
  | .start => s.getReg .x3=BitVec.ofNat 64 l.val ∧ s.getReg .x10=1#64
  | .auth => s.getReg .x3=BitVec.ofNat 64 l.val
  | .invalid => s.getReg .x10=0#64
  | _ => True

private theorem init_eq (k : Leg) (l : Layer) (s : MachineState) (h : Ready k l s) :
    (prime k l).toState s s.pc=s := by
  cases k <;> first | exact SymState.init_toState _ | skip
  all_goals apply MachineState.ext' <;> try rfl
  all_goals funext r;cases r <;> first | rfl | exact h.symm | exact h.1.symm | exact h.2.symm

structure Path (sg : Bool) (k : Leg) (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc=dst sg k
  reg : ∀ r,r≠.x5 → r≠.x6 → t.getReg r=(expect sg k l r).eval s
  mem : ∀ a,t.getMem a=s.getMem a

theorem execute (sg : Bool) (k : Leg) (l : Layer) (s : MachineState) (pc : s.pc=src sg k)
    (h : Ready k l s) : ∃ n t,n≤12 ∧ Steps (image sg) s n n t ∧ Path sg k l s t := by
  have good := checked sg k l
  cases pr : probe sg k l with
  | none => simp [pr] at good
  | some r =>
    rw [pr] at good
    change check sg k l r=true at good
    simp only [check,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,beq_iff_eq] at good
    obtain ⟨⟨⟨⟨⟨hn,c⟩,mem⟩,obl⟩,pe⟩,rg⟩ := good
    have run := (pathRun_sound {} (image sg) (dst sg k) s 13 (src sg k) (prime k l) r pr (by simp [obl])).1
    rw [←pc,init_eq k l s h,c] at run
    refine ⟨r.steps,r.toState s,hn,run,⟨?_,?_,SymState.memEq_of_nil mem s _⟩⟩
    · change r.pc.eval s=dst sg k;rw [E.beq_eq pe];rfl
    · intro reg h5 h6
      have inside : reg∈regs := by cases reg <;> first | contradiction | decide
      have eq := E.beq_eq ((List.all_eq_true.mp rg) reg inside)
      simp only [Result.toState,SymState.toState_getReg,eq]

abbrev routeClob : List Reg := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x28,.x29,.x30,.x31]

theorem Path.frame {sg k l s t} (hp : Path sg k l s t) (ready : Ready k l s) : RegsPreserved routeClob s t := by
  intro r nr
  have rg := hp.reg r (by rintro rfl;contradiction) (by rintro rfl;contradiction)
  cases r <;> simp [routeClob] at nr
  all_goals cases k <;> first | exact rg | exact rg.trans ready.1.symm | exact rg.trans ready.symm

#print axioms execute
end ShrincsGolfCandidate.Bgs4.Machine.WidthRoute
