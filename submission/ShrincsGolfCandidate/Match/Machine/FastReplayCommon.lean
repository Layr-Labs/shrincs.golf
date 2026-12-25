import ShrincsGolfCandidate.Match.Machine.FastReplay

/-!
Untrusted replay generator output. Each checkpoint equality below is checked by
the Lean kernel against the actual image and organizer symbolic interpreter.
No emulator result alone is used as proof.
-/
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

deriving instance DecidableEq for E, Addr, Oblig, RegFile, SymState

def replaySnapshot (pc : Word) (rf : RegFile)
    (cells : List (Nat × Word)) : FastReplayState :=
  (pc, ⟨rf, cells.map (fun p => (⟨none, BitVec.ofNat 64 (0xffe4f0 + 8 * p.1)⟩, .c p.2)), []⟩)

theorem fastReplayAppend {n m : Nat} {x y z : FastReplayState}
    (h1 : fastReplayN n x = some y) (h2 : fastReplayN m y = some z) :
    fastReplayN (n + m) x = some z := by
  induction n generalizing x with
  | zero =>
    simp only [fastReplayN, Option.some.injEq] at h1
    subst x
    simpa using h2
  | succ n ih =>
    simp only [fastReplayN] at h1
    cases hs : fastReplayStep x with
    | none => simp [hs] at h1
    | some t =>
      simp only [hs] at h1
      rw [Nat.succ_add, fastReplayN, hs]
      exact ih h1

end ShrincsGolfCandidate.S2769.Machine
