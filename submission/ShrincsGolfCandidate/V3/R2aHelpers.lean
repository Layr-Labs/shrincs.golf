import ShrincsGolfCandidate.V3.R2aMaps

/-!
# Frozen-v3 verifier helpers

These are the blocks appended after the last B1 instruction (`0x20a0`). Each
`jal ra, helper` in a patched B1 block returns through `jalr zero, 0(ra)`.
The symbolic runs pin `ra` to `0x3000` and stop there, so the helper is one
block and the caller is proved separately.

| block     | start   | stop    | effect                                      |
| HC_s9     | `0x2030` | `0x3000` | `s9`, `t2` ← chain form of `(s9, remu t2 5)` |
| HC_s3     | `0x2054` | `0x3000` | same, register `s3`                          |
| HC_s8     | `0x2078` | `0x3000` | same, register `s8`                          |
| H_ITEM7   | `0x209c` | `0x190c` | `s3` ← Merkle form of the chain word; `s4 = 3` |
| HM_s3     | `0x20c8` | `0x3000` | `s3` ← Merkle form of `gp+8`, digit `gp+0x10` |
| HM_a5     | `0x20ec` | `0x3000` | same, register `a5`                          |
| HM_s8     | `0x2110` | `0x3000` | same, register `s8`                          |
| H_RAW_BGS | `0x2134` | `0x19b0` | four answer words `gp+0..0x18` → `t0+0..0x18` |
| H_RAW_LAYER | `0x2158` | `0x1e98` | same copy                                    |
| H_DIGEST  | `0x217c` | `0x1b74` | four root words into the hash buffer, two zeros |
| H_CMASK   | `0x21a8` | `0x3000` | mask at `t6+0x170`, or `t6+0x180` when `s4 = 23` |
| H_CLEN    | `0x21c0` | `0x3000` | `a1 = 384`, or `448` when `s4 = 23`          |

`t1` (`x6`) is a temporary in the chain helpers. `t0`/`t1` (`x5`/`x6`) are
temporaries in the Merkle helpers. Callers already treat those as free.
-/

namespace ShrincsGolfCandidate.V3.R2aHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon R2aMaps

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

private abbrev image := Images.verifyImage

/-! ### Chain form: `HC_s9`, `HC_s3`, `HC_s8` -/

shrincs_block hcS9 := pathRun {} image 0x3000 20 0x1d68 (pin SymState.init .x1 0x3000)
shrincs_block hcS3 := pathRun {} image 0x3000 20 0x1d8c (pin SymState.init .x1 0x3000)
shrincs_block hcS8 := pathRun {} image 0x3000 20 0x1db0 (pin SymState.init .x1 0x3000)

theorem hcS9_stop : hcS9.res.stop = .endOfCode := by rfl
theorem hcS9_steps : hcS9.res.steps = 9 := by rfl
theorem hcS9_cycles : hcS9.res.cycles = 12 := by rfl

theorem hcS3_stop : hcS3.res.stop = .endOfCode := by rfl
theorem hcS3_steps : hcS3.res.steps = 9 := by rfl
theorem hcS3_cycles : hcS3.res.cycles = 12 := by rfl

theorem hcS8_stop : hcS8.res.stop = .endOfCode := by rfl
theorem hcS8_steps : hcS8.res.steps = 9 := by rfl
theorem hcS8_cycles : hcS8.res.cycles = 12 := by rfl

theorem hcS9_hi (s : MachineState) :
    (hcS9.res.toState s).getReg .x25 =
      chainHi (s.getReg .x25) (rv64_remu (s.getReg .x7) 5) := by rfl

theorem hcS9_top (s : MachineState) :
    (hcS9.res.toState s).getReg .x7 =
      chainTop (rv64_remu (s.getReg .x7) 5) := by rfl

theorem hcS3_hi (s : MachineState) :
    (hcS3.res.toState s).getReg .x19 =
      chainHi (s.getReg .x19) (rv64_remu (s.getReg .x7) 5) := by rfl

theorem hcS3_top (s : MachineState) :
    (hcS3.res.toState s).getReg .x7 =
      chainTop (rv64_remu (s.getReg .x7) 5) := by rfl

theorem hcS8_hi (s : MachineState) :
    (hcS8.res.toState s).getReg .x24 =
      chainHi (s.getReg .x24) (rv64_remu (s.getReg .x7) 5) := by rfl

theorem hcS8_top (s : MachineState) :
    (hcS8.res.toState s).getReg .x7 =
      chainTop (rv64_remu (s.getReg .x7) 5) := by rfl

theorem hcS9_run (s : MachineState) (hpc : s.pc = 0x1d68) (hra : s.getReg .x1 = 0x3000) :
    Steps image s hcS9.res.steps hcS9.res.cycles (hcS9.res.toState s) :=
  path_steps hcS9 trivial (pin_entry (init_entry s hpc) hra)

theorem hcS3_run (s : MachineState) (hpc : s.pc = 0x1d8c) (hra : s.getReg .x1 = 0x3000) :
    Steps image s hcS3.res.steps hcS3.res.cycles (hcS3.res.toState s) :=
  path_steps hcS3 trivial (pin_entry (init_entry s hpc) hra)

theorem hcS8_run (s : MachineState) (hpc : s.pc = 0x1db0) (hra : s.getReg .x1 = 0x3000) :
    Steps image s hcS8.res.steps hcS8.res.cycles (hcS8.res.toState s) :=
  path_steps hcS8 trivial (pin_entry (init_entry s hpc) hra)

/-! ### Round-zero owner root: chain word back to a Merkle word -/

shrincs_block hItem7 := pathRun {} image 0x1764 20 0x1dd4 SymState.init

theorem hItem7_stop : hItem7.res.stop = .endOfCode := by rfl
theorem hItem7_steps : hItem7.res.steps = 11 := by rfl
theorem hItem7_cycles : hItem7.res.cycles = 11 := by rfl

theorem hItem7_hi (s : MachineState) :
    (hItem7.res.toState s).getReg .x19 =
      chainToMerkleHi (s.getReg .x19) (s.getMem 0x24d0) := by rfl

theorem hItem7_layer (s : MachineState) :
    (hItem7.res.toState s).getReg .x20 = 3 := by rfl

theorem hItem7_run (s : MachineState) (hpc : s.pc = 0x1dd4) :
    Steps image s hItem7.res.steps hItem7.res.cycles (hItem7.res.toState s) :=
  path_steps hItem7 trivial (init_entry s hpc)

/-! ### Merkle form. `gp` is pinned at `0x2200`, so the answer words are `0x2208` and `0x2210`. -/

private def merkleEntry : SymState :=
  pin (pin SymState.init .x1 0x3000) .x3 0x2200

shrincs_block hmS3 := pathRun {} image 0x3000 20 0x1e00 merkleEntry
shrincs_block hmA5 := pathRun {} image 0x3000 20 0x1e24 merkleEntry
shrincs_block hmS8 := pathRun {} image 0x3000 20 0x1e48 merkleEntry

theorem hmS3_stop : hmS3.res.stop = .endOfCode := by rfl
theorem hmS3_steps : hmS3.res.steps = 9 := by rfl
theorem hmS3_cycles : hmS3.res.cycles = 12 := by rfl

theorem hmA5_stop : hmA5.res.stop = .endOfCode := by rfl
theorem hmA5_steps : hmA5.res.steps = 9 := by rfl
theorem hmA5_cycles : hmA5.res.cycles = 12 := by rfl

theorem hmS8_stop : hmS8.res.stop = .endOfCode := by rfl
theorem hmS8_steps : hmS8.res.steps = 9 := by rfl
theorem hmS8_cycles : hmS8.res.cycles = 12 := by rfl

theorem hmS3_hi (s : MachineState) :
    (hmS3.res.toState s).getReg .x19 =
      merkleHi (s.getMem 0x2208) (rv64_remu (s.getMem 0x2210) 5) := by rfl

theorem hmA5_hi (s : MachineState) :
    (hmA5.res.toState s).getReg .x15 =
      merkleHi (s.getMem 0x2208) (rv64_remu (s.getMem 0x2210) 5) := by rfl

theorem hmS8_hi (s : MachineState) :
    (hmS8.res.toState s).getReg .x24 =
      merkleHi (s.getMem 0x2208) (rv64_remu (s.getMem 0x2210) 5) := by rfl

theorem hmS3_run (s : MachineState) (hpc : s.pc = 0x1e00)
    (hra : s.getReg .x1 = 0x3000) (hgp : s.getReg .x3 = 0x2200) :
    Steps image s hmS3.res.steps hmS3.res.cycles (hmS3.res.toState s) :=
  path_steps hmS3 trivial (pin_entry (pin_entry (init_entry s hpc) hra) hgp)

theorem hmA5_run (s : MachineState) (hpc : s.pc = 0x1e24)
    (hra : s.getReg .x1 = 0x3000) (hgp : s.getReg .x3 = 0x2200) :
    Steps image s hmA5.res.steps hmA5.res.cycles (hmA5.res.toState s) :=
  path_steps hmA5 trivial (pin_entry (pin_entry (init_entry s hpc) hra) hgp)

theorem hmS8_run (s : MachineState) (hpc : s.pc = 0x1e48)
    (hra : s.getReg .x1 = 0x3000) (hgp : s.getReg .x3 = 0x2200) :
    Steps image s hmS8.res.steps hmS8.res.cycles (hmS8.res.toState s) :=
  path_steps hmS8 trivial (pin_entry (pin_entry (init_entry s hpc) hra) hgp)

/-! ### Raw 256-bit roots. `gp = 0x2200`, `t0 = 0x2240`. -/

private def rawEntry : SymState :=
  pin (pin SymState.init .x3 0x2200) .x5 0x2240

shrincs_block hRawBgs := pathRun {} image 0x1800 20 0x1e6c rawEntry
shrincs_block hRawLayer := pathRun {} image 0x1c58 20 0x1e90 rawEntry

theorem hRawBgs_stop : hRawBgs.res.stop = .endOfCode := by rfl
theorem hRawBgs_steps : hRawBgs.res.steps = 9 := by rfl
theorem hRawBgs_cycles : hRawBgs.res.cycles = 9 := by rfl

theorem hRawLayer_stop : hRawLayer.res.stop = .endOfCode := by rfl
theorem hRawLayer_steps : hRawLayer.res.steps = 9 := by rfl
theorem hRawLayer_cycles : hRawLayer.res.cycles = 9 := by rfl

theorem hRawBgs_copy (s : MachineState) :
    (hRawBgs.res.toState s).getMem 0x2240 = s.getMem 0x2200 ∧
    (hRawBgs.res.toState s).getMem 0x2248 = s.getMem 0x2208 ∧
    (hRawBgs.res.toState s).getMem 0x2250 = s.getMem 0x2210 ∧
    (hRawBgs.res.toState s).getMem 0x2258 = s.getMem 0x2218 := ⟨rfl, rfl, rfl, rfl⟩

theorem hRawLayer_copy (s : MachineState) :
    (hRawLayer.res.toState s).getMem 0x2240 = s.getMem 0x2200 ∧
    (hRawLayer.res.toState s).getMem 0x2248 = s.getMem 0x2208 ∧
    (hRawLayer.res.toState s).getMem 0x2250 = s.getMem 0x2210 ∧
    (hRawLayer.res.toState s).getMem 0x2258 = s.getMem 0x2218 := ⟨rfl, rfl, rfl, rfl⟩

theorem hRawBgs_run (s : MachineState) (hpc : s.pc = 0x1e6c)
    (hgp : s.getReg .x3 = 0x2200) (ht0 : s.getReg .x5 = 0x2240) :
    Steps image s hRawBgs.res.steps hRawBgs.res.cycles (hRawBgs.res.toState s) :=
  path_steps hRawBgs trivial (pin_entry (pin_entry (init_entry s hpc) hgp) ht0)

theorem hRawLayer_run (s : MachineState) (hpc : s.pc = 0x1e90)
    (hgp : s.getReg .x3 = 0x2200) (ht0 : s.getReg .x5 = 0x2240) :
    Steps image s hRawLayer.res.steps hRawLayer.res.cycles (hRawLayer.res.toState s) :=
  path_steps hRawLayer trivial (pin_entry (pin_entry (init_entry s hpc) hgp) ht0)

/-! ### Digest packet: four raw words at `t6+0x10..0x28`, zeros at `+0x30` and `+0x38`. -/

private def digestEntry : SymState :=
  pin (pin SymState.init .x31 0x2000) .x6 0x2240

shrincs_block hDigest := pathRun {} image 0x1998 20 0x1eb4 digestEntry

theorem hDigest_stop : hDigest.res.stop = .endOfCode := by rfl
theorem hDigest_steps : hDigest.res.steps = 11 := by rfl
theorem hDigest_cycles : hDigest.res.cycles = 11 := by rfl

theorem hDigest_words (s : MachineState) :
    (hDigest.res.toState s).getMem 0x2010 = s.getMem 0x2240 ∧
    (hDigest.res.toState s).getMem 0x2018 = s.getMem 0x2248 ∧
    (hDigest.res.toState s).getMem 0x2020 = s.getMem 0x2250 ∧
    (hDigest.res.toState s).getMem 0x2028 = s.getMem 0x2258 ∧
    (hDigest.res.toState s).getMem 0x2030 = 0 ∧
    (hDigest.res.toState s).getMem 0x2038 = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hDigest_run (s : MachineState) (hpc : s.pc = 0x1eb4)
    (ht6 : s.getReg .x31 = 0x2000) (ht1 : s.getReg .x6 = 0x2240) :
    Steps image s hDigest.res.steps hDigest.res.cycles (hDigest.res.toState s) :=
  path_steps hDigest trivial (pin_entry (pin_entry (init_entry s hpc) ht6) ht1)

/-! ### Compress mask and length. `s4 = 23` is the layer-3 record; every other `s4` stays on 6 blocks. -/

private def cmaskEntry (layer : Word) : SymState :=
  pin (pin (pin SymState.init .x1 0x3000) .x31 0x2000) .x20 layer

private def clenEntry (layer : Word) : SymState :=
  pin (pin SymState.init .x1 0x3000) .x20 layer

shrincs_block cmask20 := pathRun {} image 0x3000 12 0x1ee0 (cmaskEntry 20)
shrincs_block cmask23 := pathRun {} image 0x3000 12 0x1ee0 (cmaskEntry 23)
shrincs_block clen20 := pathRun {} image 0x3000 12 0x1ef8 (clenEntry 20)
shrincs_block clen23 := pathRun {} image 0x3000 12 0x1ef8 (clenEntry 23)

theorem cmask20_stop : cmask20.res.stop = .endOfCode := by rfl
theorem cmask20_steps : cmask20.res.steps = 4 := by rfl
theorem cmask20_cycles : cmask20.res.cycles = 4 := by rfl

theorem cmask23_stop : cmask23.res.stop = .endOfCode := by rfl
theorem cmask23_steps : cmask23.res.steps = 4 := by rfl
theorem cmask23_cycles : cmask23.res.cycles = 4 := by rfl

theorem clen20_stop : clen20.res.stop = .endOfCode := by rfl
theorem clen20_steps : clen20.res.steps = 4 := by rfl
theorem clen20_cycles : clen20.res.cycles = 4 := by rfl

theorem clen23_stop : clen23.res.stop = .endOfCode := by rfl
theorem clen23_steps : clen23.res.steps = 5 := by rfl
theorem clen23_cycles : clen23.res.cycles = 5 := by rfl

theorem cmask20_store (s : MachineState) :
    (cmask20.res.toState s).getMem 0x2170 = s.getReg .x5 ∧
    (cmask20.res.toState s).getMem 0x2180 = s.getMem 0x2180 := ⟨rfl, rfl⟩

theorem cmask23_store (s : MachineState) :
    (cmask23.res.toState s).getMem 0x2180 = s.getReg .x5 ∧
    (cmask23.res.toState s).getMem 0x2170 = s.getMem 0x2170 := ⟨rfl, rfl⟩

theorem clen20_len (s : MachineState) :
    (clen20.res.toState s).getReg .x11 = 384 := by rfl

theorem clen23_len (s : MachineState) :
    (clen23.res.toState s).getReg .x11 = 448 := by rfl

theorem cmask20_run (s : MachineState) (hpc : s.pc = 0x1ee0)
    (hra : s.getReg .x1 = 0x3000) (ht6 : s.getReg .x31 = 0x2000) (hl : s.getReg .x20 = 20) :
    Steps image s cmask20.res.steps cmask20.res.cycles (cmask20.res.toState s) :=
  path_steps cmask20 trivial
    (pin_entry (pin_entry (pin_entry (init_entry s hpc) hra) ht6) hl)

theorem cmask23_run (s : MachineState) (hpc : s.pc = 0x1ee0)
    (hra : s.getReg .x1 = 0x3000) (ht6 : s.getReg .x31 = 0x2000) (hl : s.getReg .x20 = 23) :
    Steps image s cmask23.res.steps cmask23.res.cycles (cmask23.res.toState s) :=
  path_steps cmask23 trivial
    (pin_entry (pin_entry (pin_entry (init_entry s hpc) hra) ht6) hl)

theorem clen20_run (s : MachineState) (hpc : s.pc = 0x1ef8)
    (hra : s.getReg .x1 = 0x3000) (hl : s.getReg .x20 = 20) :
    Steps image s clen20.res.steps clen20.res.cycles (clen20.res.toState s) :=
  path_steps clen20 trivial (pin_entry (pin_entry (init_entry s hpc) hra) hl)

theorem clen23_run (s : MachineState) (hpc : s.pc = 0x1ef8)
    (hra : s.getReg .x1 = 0x3000) (hl : s.getReg .x20 = 23) :
    Steps image s clen23.res.steps clen23.res.cycles (clen23.res.toState s) :=
  path_steps clen23 trivial (pin_entry (pin_entry (init_entry s hpc) hra) hl)

end ShrincsGolfCandidate.V3.R2aHelpers
