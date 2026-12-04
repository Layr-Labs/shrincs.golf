import ShrincsGolfCandidate.Wct5.Machine.GroupedWotsSearch
namespace ShrincsGolfCandidate.Wct5.Machine.GroupedWotsSearch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5
open Rv Helpers GroupedVerifyRetry

abbrev rehash (t : MachineState) := wotsHashState (wotsNext t)
abbrev exhausted (t : MachineState) := wotsEndState (wotsGuardState t)

theorem rehash_regs (s : MachineState) : RegsPreserved clobbered s (rehash s) := by
  have a : RegsPreserved clobbered s (wotsGuardState s) :=
    SymState.regsPreserved (st := wotsGuardSym.res.st) rfl _ _
  have b : RegsPreserved clobbered (wotsGuardState s) (wotsNext s) :=
    SymState.regsPreserved (st := wotsIncSym.res.st) rfl _ _
  have c : RegsPreserved clobbered (wotsNext s) (rehash s) :=
    SymState.regsPreserved (st := wotsHashSym.res.st) rfl _ _
  exact (a.trans b (fun _ h => h) (fun _ h => h)).trans c (fun _ h => h) (fun _ h => h)

theorem rehash_mem (s : MachineState) (a : Word) (ha : a ≠ 4096#64) :
    (rehash s).getMem a = s.getMem a := wotsNext_frame s a ha

theorem rehash_zero (s : MachineState) :
    (rehash s).getMem 4096#64 = s.getMem 4096#64 + 16777216#64 := wotsNext_header s

theorem exhausted_input (s : MachineState) : InputFrame s (exhausted s) := fun _ _ => rfl

theorem word_independent (l tree leaf i : Nat) (cur : Node) (j : Nat) (nonzero : j ≠ 0) :
    word l tree leaf i cur j = word l tree leaf (i+1) cur j := by simp [word,nonzero]

theorem buffer_word_address (j : Nat) (hj : j<8) :
    (ADDR_HBUF+BitVec.ofNat 64 (8*j)).toNat = 4096+8*j := by
  change ((4096+(8*j)%18446744073709551616)%18446744073709551616) = 4096+8*j
  rw [Nat.mod_eq_of_lt (by omega : 8*j<18446744073709551616),Nat.mod_eq_of_lt (by omega)]

end ShrincsGolfCandidate.Wct5.Machine.GroupedWotsSearch
