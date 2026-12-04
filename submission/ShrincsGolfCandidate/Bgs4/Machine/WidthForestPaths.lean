import ShrincsGolfCandidate.Bgs4.Machine.WidthRoutedWots
import ShrincsGolfCandidate.Bgs4.Machine.WidthForestCall

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthForestPaths
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base WidthForestCall
set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

abbrev Row := Fin 8
def side (sg : Bool) := if sg then Side.sign else Side.verify
inductive Leg | caller | gate | finish deriving DecidableEq
def src (sg : Bool) : Leg → Word
  | .caller => back (side sg)-4 | .gate => start (side sg)+148 | .finish => start (side sg)+164
def dst (sg : Bool) (l : Row) : Leg → Word
  | .caller => start (side sg) | .gate => if l.val=0 then emit (side sg) else back (side sg)
  | .finish => back (side sg)

def prime (k : Leg) (l : Row) : SymState :=
  {SymState.init with regs:= match k with
    | .gate => RegFile.init.set .x8 (.c (BitVec.ofNat 64 l.val))
    | _ => RegFile.init}

def expect (sg : Bool) (k : Leg) (l : Row) (r : Reg) : E :=
  match k,r with
  | .caller,.x1 | .finish,.x1 => .c (back (side sg))
  | .gate,.x1 => .c (if l.val=0 then start (side sg)+164#64 else back (side sg))
  | .gate,.x8 => .c (BitVec.ofNat 64 l.val)
  | .gate,.x12 => if l.val=0 then .c 21#64 else .reg .x12
  | .gate,.x29 => if l.val=0 then .c 6#64 else .reg .x29
  | _,.x0 => .c 0 | _,_ => .reg r

def check (sg : Bool) (k : Leg) (l : Row) (r : Result) : Bool :=
  (r.steps≤5) && (r.cycles==r.steps) && r.st.mem.isEmpty && r.st.obl.isEmpty &&
  r.pc.beq (.c (dst sg l k)) && WidthRoute.regs.all (fun g => (r.st.regs.get g).beq (expect sg k l g))

def probe (sg : Bool) (k : Leg) (l : Row) :=
  pathRun {} (WidthRoute.image sg) (dst sg l k) 6 (src sg k) (prime k l)

theorem checked : ∀ sg k l,(probe sg k l).any (check sg k l)=true := by
  intro sg k;cases sg <;> cases k <;> decide +kernel

theorem loaded : ∀ sg,Loaded (WidthRoute.image sg) (side sg) := by
  intro sg;cases sg <;> constructor <;> apply CodeAt.of_take <;> decide

def Ready (k : Leg) (l : Row) (s : MachineState) : Prop := match k with
  | .gate => s.getReg .x8=BitVec.ofNat 64 l.val
  | _ => True

private theorem init_eq (k : Leg) (l : Row) (s : MachineState) (h : Ready k l s) :
    (prime k l).toState s s.pc=s := by
  cases k <;> first | exact SymState.init_toState _ | skip
  apply MachineState.ext' <;> try rfl
  funext r;cases r <;> first | rfl | exact h.symm

structure Path (sg : Bool) (k : Leg) (l : Row) (s t : MachineState) : Prop where
  pc : t.pc=dst sg l k
  reg : ∀ r,r≠.x5 → r≠.x6 → t.getReg r=(expect sg k l r).eval s
  mem : ∀ a,t.getMem a=s.getMem a

theorem execute (sg : Bool) (k : Leg) (l : Row) (s : MachineState)
    (pc : s.pc=src sg k) (h : Ready k l s) :
    ∃ n t,n≤5 ∧ Steps (WidthRoute.image sg) s n n t ∧ Path sg k l s t := by
  have good := checked sg k l
  cases pr : probe sg k l with
  | none => simp [pr] at good
  | some r =>
    rw [pr] at good
    change check sg k l r=true at good
    simp only [check,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,beq_iff_eq] at good
    obtain ⟨⟨⟨⟨⟨hn,c⟩,mem⟩,obl⟩,pe⟩,rg⟩ := good
    have run := (pathRun_sound {} (WidthRoute.image sg) (dst sg l k) s 6 (src sg k) (prime k l) r pr (by simp [obl])).1
    rw [←pc,init_eq k l s h,c] at run
    refine ⟨r.steps,r.toState s,hn,run,⟨?_,?_,SymState.memEq_of_nil mem s _⟩⟩
    · change r.pc.eval s=dst sg l k;rw [E.beq_eq pe];rfl
    · intro reg h5 h6
      have inside : reg∈WidthRoute.regs := by cases reg <;> first | contradiction | decide
      have eq := E.beq_eq ((List.all_eq_true.mp rg) reg inside)
      simp only [Result.toState,SymState.toState_getReg,eq]

theorem Path.frame {sg k l s t} (hp : Path sg k l s t) (ready : Ready k l s) : RegsPreserved clob s t := by
  intro r nr
  have rg := hp.reg r (by rintro rfl;contradiction) (by rintro rfl;contradiction)
  cases r <;> simp [clob] at nr
  all_goals cases k <;> first | exact rg | exact rg.trans ready.symm

#print axioms loaded
#print axioms execute
end ShrincsGolfCandidate.Bgs4.Machine.WidthForestPaths
