-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Rules

/-! Link an annotated caller and its routines, then prove the target preserves
    the observed output and ordered oracle log of the source program. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
namespace A156.Shrink
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open A156.Sign

def emit : Instr → BitVec 32
  | .EBREAK => 0x00100073
  | .JALR _ _ _ => 0x00010067
  | op => Emit.instruction op

def decodes (cs : Code) := cs.all fun op ↦ decide (asBase (emit op) = some op)

theorem faithful {cs : Code} {data : List Byte} (v : decodes cs = true)
    (len : cs.length ≤ 2^18) : Located ⟨cs.map emit, data⟩ 0 cs := by
  apply Located.checked len
  change (cs.map emit).map asBase = cs.map some
  rw [List.map_map]
  apply List.map_congr_left
  intro op mem
  exact of_decide_eq_true (List.all_eq_true.mp v op mem)

def stocked (n : Nat) : List Routine → Bool
  | [] => true
  | r :: rs => (r.pc == n) && r.code.check [] r.pc false 0 &&
    stocked (n + r.code.finish.y + 1) rs

theorem linked {b : Image} {rs : List Routine} {n : Nat} (ok : stocked n rs = true)
    (found : Located b n (rs.flatMap Routine.words)) :
    ∀ t ∈ rs.map Routine.summary, Callable b t := by
  induction rs generalizing n with
  | nil => simp
  | cons r rs ih =>
    simp only [stocked, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨e, good⟩, more⟩ := ok
    rw [List.flatMap_cons, Located.append] at found
    obtain ⟨here, later⟩ := found
    rw [← e] at here
    have len : r.words.length = r.code.finish.y + 1 := by
      rw [Routine.words, List.length_append, (Graph.lengths good).2]
      rfl
    rw [len, ← Nat.add_assoc] at later
    intro t ht
    rw [List.map_cons, List.mem_cons] at ht
    rcases ht with eq | mem
    · subst t; exact Routine.sound good here
    · exact ih more later t mem

structure Bundle where
  main : Graph
  helpers : List Routine

def Bundle.oldCode (u : Bundle) : Code := program (u.main.source (u.helpers.map Routine.summary))

def Bundle.newCode (u : Bundle) : Code :=
  program (u.main.image (u.helpers.map Routine.summary) 2) ++ u.helpers.flatMap Routine.words

def Bundle.ready (d : Nat) (u : Bundle) : Bool :=
  u.main.check (u.helpers.map Routine.summary) 2 true d &&
  stocked (2 + u.main.finish.y + 2) u.helpers

theorem boot {a : Image} {h : Hash} {s : MachineState}
    (code : Located a 0 enter) (pc : s.pc = addr 0) (sp : s.setReg .x2 stack = s) :
    ∃ t, Step a h s t 1 ∧ Step a h t (stamp s 2 allowance stack) 1 := by
  let t := (s.setReg .x31 1023).setPC (addr 1)
  refine ⟨t, ?_, ?_⟩
  · apply stepOf code.head pc
    rw [show t = (s.setReg .x31 1023).setPC (s.pc+4) by rw [pc]; rfl]
    rfl
  · apply stepOf code.tail.head (s:=t) rfl
    have sh : (1023:Word) <<< (26:Nat) = BitVec.ofNat 64 allowance := by decide +kernel
    change some ((t.setReg .x31 ((1023:Word) <<< (26:Nat))).setPC (addr 2)) = _
    rw [sh, stamp, sp]
    unfold place t
    simp only [MachineState.setReg, MachineState.setPC]
    congr 2
    funext x
    split <;> simp_all only

theorem finish {a b : Image} {h : Hash} {s : MachineState} {i j g k d : Nat} {z : Word}
    (left : Located a i leave) (right : Located b j leave) :
    Refines a b h k d (stamp s i g stack) (stamp s j g z) := by
  have move {im : Image} {m : Nat} {u : Word} (code : Located im m leave) :
      Step im h (stamp s m g u) (((stamp s m g u).setReg .x5 1).setPC (addr (m+1))) 1 := by
    apply stepOf code.head rfl
    rw [addr_succ]; rfl
  refine Refines.mono (together (k:=k) (move left) (move right) le_rfl ?_) (by omega) le_rfl
  have ne (t : MachineState) (m : Nat) :
      ¬ (((t.setReg .x5 1).setPC (addr m)).getReg .x5 = 0 ∧
         hashArgumentsValid ((t.setReg .x5 1).setPC (addr m)) = true) :=
    fun bad ↦ absurd (show (1:Word) = 0 from bad.1) (by decide)
  exact matchedEnd (stopStep left.tail.head rfl (ne _ _)) (stopStep right.tail.head rfl (ne _ _))

theorem Bundle.sound {u : Bundle} {a b : Image} {h : Hash} {s : MachineState} {d k : Nat}
    (ok : u.ready d = true) (old : Located a 0 u.oldCode) (new : Located b 0 u.newCode)
    (pc : s.pc = addr 0) (sp : s.setReg .x2 stack = s) : Refines a b h k d s s := by
  rw [Bundle.ready, Bool.and_eq_true] at ok
  obtain ⟨checkedMain, ready⟩ := ok
  rw [Bundle.oldCode, program, Located.append, Located.append] at old
  rw [Bundle.newCode, Located.append, program, Located.append, Located.append] at new
  obtain ⟨beginA, oldBody, endA⟩ := old
  obtain ⟨⟨beginB, newBody, endB⟩, routines⟩ := new
  obtain ⟨xx, yy⟩ := Graph.lengths checkedMain
  rw [xx] at endA
  rw [yy] at endB
  have el : enter.length = 2 := rfl
  have ll : leave.length = 2 := rfl
  rw [List.length_append, List.length_append, el, ll, yy, Nat.zero_add,
    ← Nat.add_assoc] at routines
  let c : Context := ⟨a, b, h, 2, 2, 0, none⟩
  have done : At c u.main.finish k := fun _ _ _ _ _ ↦ finish endA endB
  have core := graphAt (c:=c) (linked ready routines) checkedMain oldBody newBody done
  have main := core s allowance stack (by decide) (.inl rfl)
  obtain ⟨_, p, q⟩ := boot (h:=h) beginA pc sp
  obtain ⟨_, r, v⟩ := boot (h:=h) beginB pc sp
  exact (together p r le_rfl (together q v le_rfl main)).mono (by omega) (by simp [c])

end A156.Shrink
