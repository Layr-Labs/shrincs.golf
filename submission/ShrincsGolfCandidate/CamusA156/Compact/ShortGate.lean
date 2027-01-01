-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Routes

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156 A156.Digest A156.Sampling A156.KG.Chain A156.VerifyWalk
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal A156.VerifyWalk.Owner A156.VerifyWalk.HTCaller
open A156.KeyExit A156.Trace
attribute [local irreducible] verifyImage A156.Trace.play Frozen.recover Frozen.verifier
namespace A156.Compact.Graph
variable {s t : MachineState} {d : Draw} {i j n c b : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2748} {pair : Pair}
    {p : Position} {l : Layer} {idx val : Nat} {h : Hash}

variable {im : Image}

theorem short (patch : Patch im) (path : Steps verifyImage s n c t) (stop : ¬past t.pc) :
    ¬past s.pc ∧ (gatePC s.pc → c ≤ potential s.pc) ∧ (s.pc ≠ 0x1000 → Steps im s n c t) := by
  induction path with
  | refl => exact ⟨stop,fun _ => Nat.zero_le _,fun _ => .refl _⟩
  | @step s t u op k d hf ho _ ih =>
    obtain ⟨skip,cost,tail⟩ := ih stop
    obtain ⟨away,stay,lim⟩ := ordinary hf ho
    have first := mt stay skip
    refine ⟨first,?_,fun start => .step (patch _ _ start ?_ hf) ho (tail away.1)⟩
    · intro gate
      obtain ⟨g,e⟩ := (lim gate).resolve_left skip
      have := cost g
      omega
    · intro pc
      apply first
      rw [pc]
      decide

theorem passing (patch : Patch im) (path : Steps verifyImage s n c t)
    (pc : s.pc=0x1254) (exit : t.pc=0x1334 ∨ t.pc=0x1070) :
    Steps im s n c t ∧ c ≤ 224 := by
  have no : ¬past t.pc := by rcases exit with e|e <;> rw [e] <;> decide
  obtain ⟨_,cost,step⟩ := short patch path no
  rw [pc] at cost step
  exact ⟨step (by decide),cost (by decide)⟩

theorem stepLead (patch : Patch im) (path : Steps verifyImage s n c t)
    (start : s.pc ≠ 0x1000) (stop : ¬Tail t) : Steps im s n c t := by
  induction path with
  | refl => exact .refl _
  | @step s t u op k d hf ho _ ih =>
    have route := ordinaryRoute patch (fun _ => 0) ‹Steps verifyImage t k d u›
    have later : ¬ Tail t := mt route.closed stop
    exact .step (patch _ _ start (no_cut (ordinary_to hf ho) (.inr later)) hf) ho
      (ih (ordinary hf ho).1.1 stop)

theorem stepFollow (patch : Patch im) (path : Steps verifyImage s n c t)
    (start : Tail s) : Steps im s n c t := by
  induction path with
  | refl => exact .refl _
  | step hf ho _ ih =>
    exact .step (patch _ _ (off start).1 (off start).2 hf) ho (ih (ordinary_to hf ho (.inl start)))

end A156.Compact.Graph
