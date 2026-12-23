-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortRAdaptive
import ShrincsGolfCandidate.Bgs4.Security.WaveD.WaveDKernel
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic

namespace ShrincsGolfCandidate.Bgs4.Security.WaveD.R2925

open Finset
open ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR (bern)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortRAdaptive
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel

def MR : ℕ := 151 * 2 ^ 121

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

instance : NeZero MR := ⟨by unfold MR; norm_num⟩

end ShrincsGolfCandidate.Bgs4.Security.WaveD.R2925
