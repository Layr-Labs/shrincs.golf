import ShrincsGolfCandidate.V3.PackBlocks
import ShrincsGolfCandidate.V3.PackSpec
import ShrincsGolfCandidate.V3.VerifyUnpack

/-!
# R2a wire pack: refinement

From the signer state at the pack entry (`0x2600`) the machine halts (`ecall`, `t0 = 1`, `a0 = 0`) with the 366 output
dwords at `0x80` equal to `dword (packNat s₁ 0 packPuts)`: the OR of every put value of `packPuts` shifted to its wire
position, the values evaluated in the state after the copy (`s₁`, whose `0x4000` copy holds the slots).
Both blocks of `PackBlocks` are matched against the model of `PackSpec` by `decide +kernel`.
-/

namespace ShrincsGolfCandidate.V3.SignPack

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon PackBlocks PackSpec UnpackSpec VerifyUnpack

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

def outAddr (q : Nat) : Word := BitVec.ofNat 64 (0x80 + 8 * q)

/-- The machine's term for output dword `q` (initial dwords read as loads; they are zero after `pZero`). -/
def dwordModel (q : Nat) : E := (packPuts.foldl putTerm (fun q => ldT (0x80 + 8 * q))) q

theorem zero_lit : allLit pZero.res.st.mem = true := by decide +kernel
theorem zero_pc : E.beq pZero.res.pc (.c 0x2434) = true := by decide +kernel
theorem zero_x9 : regIs pZero.res .x9 (.c 0x4000) = true := by decide +kernel
theorem zero_copy : ((List.range 367).all fun q =>
    lookupIs pZero.res.st.mem (copyAddr q) (.ld (.c (BitVec.ofNat 64 (0x80 + 8 * q))))) = true := by
  decide +kernel
theorem zero_zero : ((List.range 367).all fun q => lookupIs pZero.res.st.mem (outAddr q) (.c 0)) = true := by
  decide +kernel

theorem runs_lit : allLit pRuns.res.st.mem = true := by decide +kernel
theorem runs_stop : pRuns.res.stop = .ecall := by decide +kernel
theorem runs_pc : E.beq pRuns.res.pc (.c 0x25a0) = true := by decide +kernel
theorem runs_t0 : regIs pRuns.res .x5 (.c 1) = true := by decide +kernel
theorem runs_a0 : regIs pRuns.res .x10 (.c 0) = true := by decide +kernel
theorem runs_wire : ((List.range 366).all fun q => lookupIs pRuns.res.st.mem (outAddr q) (dwordModel q)) = true := by
  decide +kernel

section
variable (s : MachineState)

abbrev ps1 := pZero.res.toState s
abbrev ps2 := pRuns.res.toState (ps1 s)

theorem pack_steps (hpc : s.pc = 0x2408) :
    Steps image s (pZero.res.steps + pRuns.res.steps) (pZero.res.cycles + pRuns.res.cycles) (ps2 s) := by
  have p1 := path_steps (s := s) pZero trivial (init_entry _ hpc)
  have p2 := path_steps (s := ps1 s) pRuns trivial (pin_entry (init_entry _ (pc_c zero_pc _)) (reg_c zero_x9 _))
  exact p1.trans p2

theorem pack_ecall : fetch image (ps2 s) = some (.base .ECALL) := path_ecall pRuns trivial runs_stop

theorem pack_t0 : (ps2 s).getReg .x5 = 1 := reg_c runs_t0 _
theorem pack_a0 : (ps2 s).getReg .x10 = 0 := reg_c runs_a0 _

/-- The output dwords: the OR-pack of every put, values evaluated after the copy. -/
theorem pack_wire (q : Nat) (hq : q < 366) :
    (ps2 s).getMem (outAddr q) = dword (packNat (ps1 s) 0 packPuts) q := by
  have hw := runs_wire
  rw [List.all_eq_true] at hw
  rw [mem_lookupIs runs_lit (hw q (List.mem_range.mpr hq))]
  apply fold_eval
  have hz := zero_zero
  rw [List.all_eq_true] at hz
  show (ps1 s).getMem (BitVec.ofNat 64 (0x80 + 8 * q)) = dword 0 q
  rw [show BitVec.ofNat 64 (0x80 + 8 * q) = outAddr q from rfl,
    mem_lookupIs zero_lit (hz q (List.mem_range.mpr (by omega)))]
  simp only [E.eval, dword, Nat.zero_shiftRight]
  rfl

/-- The copy the puts read: `0x4000 + 8 q` holds the pack-entry dword `0x80 + 8 q`. -/
theorem pack_copy (q : Nat) (hq : q < 367) :
    (ps1 s).getMem (copyAddr q) = s.getMem (BitVec.ofNat 64 (0x80 + 8 * q)) := by
  have hc := zero_copy
  rw [List.all_eq_true] at hc
  rw [mem_lookupIs zero_lit (hc q (List.mem_range.mpr hq))]
  rfl

end

end ShrincsGolfCandidate.V3.SignPack
