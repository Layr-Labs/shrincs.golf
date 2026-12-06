import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunRank

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunCounters

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Simplex (step step_pos)
open ShrincsGolfCandidate.F139_2846.Wire (Parts)
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry (limbsBase)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunFrame (limbRange)
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunRemainder (LoopArgs push_remainder_framed)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLoop (LimbsAt)
open ShrincsGolfCandidate.F139_2846.Machine.SignTailLimbs (value push base push_reconstruct)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

private abbrev word := BitVec.ofNat 64

def insert (p : Parts) (l : Fin 4) (acc : Nat) : Nat :=
  acc * step l + p.ctr l % step l

def remainders (p : Parts) (acc : Nat) : Nat :=
  insert p 0 (insert p 1 (insert p 2 (insert p 3 acc)))

private theorem le_insert (p : Parts) (l : Fin 4) (acc : Nat) : acc ≤ insert p l acc := by
  unfold insert
  calc
    acc ≤ acc * step l := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left acc (step_pos l)
    _ ≤ _ := Nat.le_add_right _ _

private def init (l : Fin 4) : SymState := { SymState.init with regs := { RegFile.init with
    r18 := .c (word l.val), r19 := .c (-1#64) } }

private def nextPC (l : Fin 4) : Word := if l.val = 0 then 0x2700#64 else 0x26c4#64

shrincs_block next0 := pathRun {} signImage (nextPC 0) 3 0x26f8#64 (init 0)
shrincs_block next1 := pathRun {} signImage (nextPC 1) 3 0x26f8#64 (init 1)
shrincs_block next2 := pathRun {} signImage (nextPC 2) 3 0x26f8#64 (init 2)
shrincs_block next3 := pathRun {} signImage (nextPC 3) 3 0x26f8#64 (init 3)

private def next (l : Fin 4) : Result := ![next0.res, next1.res, next2.res, next3.res] l
private theorem next_cert (l : Fin 4) :
    pathRun {} signImage (nextPC l) 3 0x26f8#64 (init l) = some (next l) := by
  fin_cases l
  · exact next0
  · exact next1
  · exact next2
  · exact next3

theorem rodata_of_frame {s t : MachineState} (hr : RodataAt signImage s)
    (hf : MemEqOutside limbRange s t) : RodataAt signImage t := by
  intro i hi
  rw [← hr i hi, dataBase_sign]
  apply hf.getByte (by simp [limbRange])
  intro r hrr
  simp only [limbRange, List.mem_singleton] at hrr
  subst r
  right
  change i < 2264 at hi
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

theorem slots_of_frame {s t : MachineState} {p : Parts} (hw : WireSlots.At s p)
    (hf : MemEqOutside limbRange s t) : WireSlots.At t p :=
  hw.of_frame hf (by simp [limbRange])

private theorem advance (s : MachineState) (p : Parts) (l : Fin 4) (xs : List (BitVec 32))
    (ha : LoopArgs s l) (hr : RodataAt signImage s) (hw : WireSlots.At s p)
    (hctr : p.ctr l < 2 ^ 32) (hx : LimbsAt s 0xfff4d0 xs) (hl : xs.length = 44)
    (hfit : insert p l (value xs) < base ^ 44) (h19 : s.getReg .x19 = -1#64) :
    ∃ t ys, Steps signImage s 374 509 t ∧ t.pc = nextPC l ∧
      (∀ h : 0 < l.val, LoopArgs t ⟨l.val - 1, by have := l.isLt; omega⟩) ∧
      LimbsAt t 0xfff4d0 ys ∧ ys.length = 44 ∧ value ys = insert p l (value xs) ∧
      t.getReg .x19 = -1#64 ∧ t.getReg .x2 = limbsBase ∧ t.getReg .x8 = 0xffffffff#64 ∧
      MemEqOutside limbRange s t := by
  obtain ⟨u, hs, hp, hu, hv, hregs, hmem⟩ :=
    push_remainder_framed s p l xs ha hr hw hctr hx hl hfit
  have h18u := (hregs .x18 (by decide)).trans ha.layer
  have h19u := (hregs .x19 (by decide)).trans h19
  have hin : (init l).toState u 0x26f8#64 = u := by
    refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
    funext r
    cases r <;> first | rfl | exact h18u.symm | exact h19u.symm
  let t := (next l).toState u
  have hnext := (pathRun_sound {} signImage (nextPC l) u 3 0x26f8#64 _ _
    (next_cert l) (by fin_cases l <;> simp [next, next0.res, next1.res, next2.res, next3.res])).1
  rw [hin] at hnext
  have hstep : Steps signImage u 2 2 t := by fin_cases l <;> exact hnext
  have hsp : t.getReg .x2 = limbsBase := (by
    fin_cases l <;> exact (hregs .x2 (by decide)).trans ha.sp)
  have h8 : t.getReg .x8 = 0xffffffff#64 := (by
    fin_cases l <;> exact (hregs .x8 (by decide)).trans ha.wordMask)
  have hpc : t.pc = nextPC l := by fin_cases l <;> rfl
  have hm : t.mem = u.mem := by fin_cases l <;> rfl
  refine ⟨t, _, hs.trans hstep, hpc, ?_, ?_, ?_, hv, ?_, hsp, h8, ?_⟩
  · intro hn
    refine ⟨?_, hsp, h8, ?_, ?_, ?_⟩
    · simpa only [nextPC, if_neg (by omega : l.val ≠ 0)] using hpc
    · fin_cases l <;> exact (hregs .x9 (by decide)).trans ha.steps
    · fin_cases l
      · change 0 < 0 at hn
        omega
      all_goals rfl
    · fin_cases l <;> exact (hregs .x20 (by decide)).trans ha.ctrBase
  · intro i
    simpa only [MachineState.getWord32, MachineState.getMem, hm] using hu i
  · rw [(push_reconstruct (step l) (p.ctr l % step l) xs (Nat.mod_lt _ (step_pos l))).2.1, hl]
  · fin_cases l <;> rfl
  · intro a ha'
    simpa only [MachineState.getMem, hm] using hmem a ha'

/-- Insert the four counter remainders from layer 3 down to layer 0. -/
theorem run (s : MachineState) (p : Parts) (xs : List (BitVec 32)) (h : SignPackRunRank.Bounded p)
    (ha : LoopArgs s 3) (hr : RodataAt signImage s) (hw : WireSlots.At s p)
    (hx : LimbsAt s 0xfff4d0 xs) (hl : xs.length = 44) (h19 : s.getReg .x19 = -1#64)
    (hfit : remainders p (value xs) < base ^ 44) :
    ∃ t ys, Steps signImage s 1496 2036 t ∧ t.pc = 0x2700#64 ∧
      LimbsAt t 0xfff4d0 ys ∧ ys.length = 44 ∧ value ys = remainders p (value xs) ∧
      t.getReg .x2 = limbsBase ∧ t.getReg .x8 = 0xffffffff#64 ∧ MemEqOutside limbRange s t := by
  let a₃ := insert p 3 (value xs)
  let a₂ := insert p 2 a₃
  let a₁ := insert p 1 a₂
  have b₁ : a₁ < base ^ 44 := (le_insert p 0 a₁).trans_lt hfit
  have b₂ : a₂ < base ^ 44 := (le_insert p 1 a₂).trans_lt b₁
  have b₃ : a₃ < base ^ 44 := (le_insert p 2 a₃).trans_lt b₂
  obtain ⟨s₃, xs₃, hs₃, _, ha₃, hx₃, hl₃, hv₃, h19₃, _, _, hf₃⟩ :=
    advance s p 3 xs ha hr hw (SignPackRunRank.counter_bound p h 3) hx hl b₃ h19
  obtain ⟨s₂, xs₂, hs₂, _, ha₂, hx₂, hl₂, hv₂, h19₂, _, _, hf₂⟩ :=
    advance s₃ p 2 xs₃ (ha₃ (by decide)) (rodata_of_frame hr hf₃) (slots_of_frame hw hf₃)
      (SignPackRunRank.counter_bound p h 2) hx₃ hl₃ (by rw [hv₃]; exact b₂) h19₃
  rw [hv₃] at hv₂
  have hf₂' := hf₃.trans hf₂
  obtain ⟨s₁, xs₁, hs₁, _, ha₁, hx₁, hl₁, hv₁, h19₁, _, _, hf₁⟩ :=
    advance s₂ p 1 xs₂ (ha₂ (by decide)) (rodata_of_frame hr hf₂') (slots_of_frame hw hf₂')
      (SignPackRunRank.counter_bound p h 1) hx₂ hl₂ (by rw [hv₂]; exact b₁) h19₂
  rw [hv₂] at hv₁
  have hf₁' := hf₂'.trans hf₁
  obtain ⟨t, ys, hs₀, hp, _, hy, hly, hv, _, hsp, h8, hf⟩ :=
    advance s₁ p 0 xs₁ (ha₁ (by decide)) (rodata_of_frame hr hf₁') (slots_of_frame hw hf₁')
      (SignPackRunRank.counter_bound p h 0) hx₁ hl₁ (by rw [hv₁]; exact hfit) h19₁
  rw [hv₁] at hv
  exact ⟨t, ys, ((hs₃.trans hs₂).trans hs₁).trans hs₀, hp, hy, hly, hv, hsp, h8, hf₁'.trans hf⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunCounters
