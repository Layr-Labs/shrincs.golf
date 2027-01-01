-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Specialize
import ShrincsGolfCandidate.CamusA156.Compact.Cells

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
attribute [local irreducible] verifyImage

namespace A156.Compact
def gap (k : Nat) := Sign.w (Root.cells.getD (k-81) 0)
def expected (k : Nat) : Word :=
  if 81 ≤ k ∧ k < 8192 then gap k
  else bytesToWordLE ((verifyImage.data.drop (8*k)).take 8)
end A156.Compact

namespace Rebuilt.Clock.Local.Layer
open A156.Compact
def StaticData (s : MachineState) : Prop :=
 ∀ k,8*k < 203136 → s.getMem (word (0xfce680+8*k)) = expected k

theorem original {s : MachineState} (hs : StaticData s) (k : Nat) (hk : 8*k < 203136)
    (out : k < 81 ∨ 8192 ≤ k) :
    s.getMem (word (0xfce680+8*k)) = bytesToWordLE ((verifyImage.data.drop (8*k)).take 8) := by
  rw [hs k hk,expected,if_neg (by omega)]

theorem static_frame {s t : MachineState} (keep : StaticData s)
    (outer : Entry.Outside 0xfcd3f0 0xfcd450 s t) : StaticData t := by
  intro k hk
  have h := (A156.Clock.Local.Layer.aligned_data k hk).2
  exact (outer _ (.inr (by omega))).trans (keep k hk)

end Rebuilt.Clock.Local.Layer

namespace Rebuilt.VerifyWalk.Ranks
abbrev Data := Rebuilt.Clock.Local.Layer.StaticData
end Rebuilt.VerifyWalk.Ranks
