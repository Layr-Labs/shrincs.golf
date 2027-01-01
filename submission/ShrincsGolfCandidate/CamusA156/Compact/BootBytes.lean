-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Write

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace A156.Compact
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Sign

open A156.Clock.Local.Data (word_read getMem_writeBytesAsWords_ne below above length_bytes)

variable {s t : MachineState} {p q n : Nat} {xs : List Nat} {im old : Image}
variable {sk : SecretKey} {msg : ShrincsGolf.Message}

def write (s : MachineState) (p : Nat) (bs : List Byte) :=
  s.writeBytesAsWords (w p) bs

theorem write_fixed (s : MachineState) (p : Word) (bs : List Byte) :
    fixed (s.writeBytesAsWords p bs) = fixed s ∧ (s.writeBytesAsWords p bs).regs = s.regs := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s p with
  | h bs ih =>
    cases bs with
    | nil => rw [MachineState.writeBytesAsWords]; exact ⟨rfl,rfl⟩
    | cons b bs =>
      rw [MachineState.writeBytesAsWords]
      have h : ((b::bs).drop 8).length < (b::bs).length := by simp
      exact ih _ h _ _

theorem write_read (p : Word) (bs : List Byte) (a : Word)
    (h : s.getMem a = t.getMem a) :
    (s.writeBytesAsWords p bs).getMem a = (t.writeBytesAsWords p bs).getMem a := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s t p with
  | h bs ih =>
    cases bs with
    | nil => rw [MachineState.writeBytesAsWords,MachineState.writeBytesAsWords]; exact h
    | cons b bs =>
      rw [MachineState.writeBytesAsWords,MachineState.writeBytesAsWords]
      have l : ((b::bs).drop 8).length < (b::bs).length := by simp
      apply ih _ l
      rw [read_store,read_store,h]

theorem write_window (s : MachineState) (bs : List Byte) (al : p%8=0)
    (lim : p+bs.length ≤ 2^24) :
    Window s (write s p bs) p (p+bs.length) := by
  intro a ha e
  apply getMem_writeBytesAsWords_ne
  intro k hk he
  change w a = w p + w (8*k) at he
  rw [w_add,w_eq ha (by omega)] at he
  omega

theorem get_words (s : MachineState) (e : im.data = Boot.encode xs) (_base : dataBase im = p)
    (lim : p+8*xs.length ≤ 2^24) :
    Words (write s p im.data) p xs := by
  intro k hk
  have len := congrArg List.length e
  rw [Boot.encode_length] at len
  rw [rd,write,←w_add]
  refine (word_read _ _ _ k ?_ ?_).trans ?_
  · rw [w_nat (by omega)];omega
  · omega
  · rw [e,Boot.page_word hk,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,Option.getD_some]

theorem sign_words (sk : SecretKey) (msg : ShrincsGolf.Message)
    (e : im.data = Boot.encode xs) (base : dataBase im = p)
    (lo : 80 ≤ p) (lim : p+8*xs.length ≤ 2^24) :
    Words (first im sk msg) p xs := by
  intro k hk
  rw [Boot.high_mem (by omega) (by omega),Boot.memory,base]
  exact get_words initialMachine e base lim k hk

theorem sign_init (im : Image) (sk : SecretKey) (msg : ShrincsGolf.Message) :
    fixed (first im sk msg) = fixed initialMachine ∧
    ∀ x, x ≠ .x2 → (first im sk msg).regs x = 0 := by
  rw [Boot.load_eq,Boot.loaded,Boot.memory]
  constructor
  · change fixed (((initialMachine.writeBytesAsWords _ _).writeBytesAsWords _ _).writeBytesAsWords _ _) = _
    rw [(write_fixed ..).1,(write_fixed ..).1,(write_fixed ..).1]
  · intro x hx
    simp only [MachineState.setReg,beq_iff_eq,if_neg hx,(write_fixed ..).2]
    rfl

theorem sign_window (old im : Image) (sk : SecretKey) (msg : ShrincsGolf.Message)
    (lo : p ≤ dataBase old) (hi : dataBase old+old.data.length ≤ q)
    (lo' : p ≤ dataBase im) (hi' : dataBase im+im.data.length ≤ q) (fit : q ≤ 2^24) :
    Window (first old sk msg) (first im sk msg) p q := by
  have al (i : Image) : dataBase i%8=0 := by unfold dataBase; omega
  intro a ha e
  rw [Boot.load_eq,Boot.load_eq,Boot.loaded,Boot.loaded,rd,rd,MachineState.getMem_setReg,
    MachineState.getMem_setReg]
  apply write_read
  apply write_read
  exact (write_window initialMachine im.data (al im) (by omega) a ha (by omega)).trans
    (write_window initialMachine old.data (al old) (by omega) a ha (by omega)).symm

theorem sign_zero (im : Image) (sk : SecretKey) (msg : ShrincsGolf.Message)
    (lo : 80 ≤ p) (hi : p+8*n ≤ dataBase im) (fit : dataBase im+im.data.length ≤ 2^24) :
    Words (first im sk msg) p (List.replicate n 0) := by
  rw [Words.repeat]
  intro k hk
  rw [Boot.high_mem (by omega) (by omega),Boot.memory,rd]
  apply above
  · rw [w_nat (by omega),w_nat (by omega)];omega
  · rw [w_nat (by omega)];omega

end A156.Compact
