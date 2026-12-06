import ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry

namespace ShrincsGolfCandidate.F139_2846.Machine.SignPackRunInitLimbs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignPackRunEntry

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def address (i : Fin 43) : Word := BitVec.ofNat 64 (0xfff4d0 + 4 * (i.val + 1))

private def key (i : Fin 43) : Addr := ⟨none, alignToDword (address i)⟩

private def wordExpr (i : Fin 43) : E :=
  match readMem {} (key i) initBlock.res.st.mem with
  | some (e, _) => e
  | none => .c 0#64

private theorem read_cert (i : Fin 43) :
    readMem {} (key i) initBlock.res.st.mem = some (wordExpr i, []) := by
  fin_cases i <;> rfl

private def fill (w : Word) (first : Nat) : Nat → Word
  | 0 => w
  | n + 1 => replaceByte (fill w first n) (first + n) 0#8

private theorem clear_byte (w : Word) (first n j : Nat)
    (hj : first ≤ j) (hlt : j < first + n) (hb : first + n ≤ 8) :
    extractByte (fill w first n) j = 0#8 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fill]
    by_cases h : j = first + n
    · subst j
      exact extractByte_replaceByte_eq _ _ _ (by omega)
    · rw [extractByte_replaceByte_ne _ _ _ _ (by omega) (by omega) (by omega)]
      exact ih (by omega) (by omega)

private theorem full_word (w : Word) : fill w 0 8 = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have h := clear_byte w 0 8 (b / 8) (by omega) (by omega) (by decide)
  have he := congrArg (fun x : BitVec 8 => x.getLsbD (b % 8)) h
  rw [extractByte_getLsbD] at he
  simpa [show b % 8 < 8 by omega, show b / 8 * 8 + b % 8 = b by omega] using he

private theorem high_word (w : Word) : extractWord32 (fill w 4 4) 1 = 0#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have h := clear_byte w 4 4 (4 + b / 8) (by omega) (by omega) (by decide)
  have he := congrArg (fun x : BitVec 8 => x.getLsbD (b % 8)) h
  rw [extractByte_getLsbD] at he
  simp only [show b % 8 < 8 by omega, decide_true, Bool.true_and,
    show (4 + b / 8) * 8 + b % 8 = 32 + b by omega] at he
  simpa [extractWord32, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hb,
    Nat.add_comm] using he

private theorem wordExpr_eval (s : MachineState) (i : Fin 43) :
    (wordExpr i).eval s =
      (if i.val = 0 then fill (s.getMem (alignToDword (address i))) 4 4
       else fill (s.getMem (alignToDword (address i))) 0 8) := by
  fin_cases i <;> rfl

/-- At the beginning of the simplex-rank computation the high 43 limbs are
zero. Limb zero is written by the rank code before the first tail push. -/
theorem high_limbs_zero (s : MachineState) (i : Fin 43) :
    (initBlock.res.toState s).getWord32 (address i) = 0#32 := by
  unfold MachineState.getWord32
  have he := Result.toState_getMem_of_read initBlock.res s (read_cert i) trivial
  rw [show alignToDword (address i) = (key i).eval s by rfl, he, wordExpr_eval]
  by_cases h : i.val = 0
  · have hi : i = ⟨0, by decide⟩ := Fin.ext h
    subst i
    exact high_word _
  · rw [if_neg h, full_word]
    fin_cases i <;> rfl

end ShrincsGolfCandidate.F139_2846.Machine.SignPackRunInitLimbs
