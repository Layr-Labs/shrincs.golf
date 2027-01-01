-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.ControlMap

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156 A156.Digest A156.Sampling A156.KG.Chain A156.VerifyWalk
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.VerifyWalk.Terminal A156.VerifyWalk.Owner A156.VerifyWalk.HTCaller
open A156.KeyExit A156.Trace
attribute [local irreducible] A156.Trace.play Frozen.recover Frozen.verifier
namespace A156.Compact.Graph
variable {s t : MachineState} {d : Draw} {i j n c b : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2748} {pair : Pair}
    {p : Position} {l : Layer} {idx val : Nat} {h : Hash}

def Patch (im : Image) : Prop :=
  ∀ (s : MachineState) (op : Instruction), s.pc ≠ 0x1000 → s.pc ≠ 0x1778 →
    fetch verifyImage s = some op → fetch im s = some op

def Tail (s : MachineState) : Prop := late s.pc ∨ (s.pc=0x100c ∧ s.getReg .x5=1)

theorem off {s : MachineState} (h : Tail s) : s.pc ≠ 0x1000 ∧ s.pc ≠ 0x1778 := by
  constructor <;> intro e <;> rw [Tail,e] at h <;>
    exact (show ¬ (_ ∨ _ ∧ s.getReg .x5=1) from
      not_or.mpr ⟨by decide,fun k => (by revert k; simp)⟩) h

theorem ordinary_to {op : Instruction} (hf : fetch verifyImage s = some op)
    (ho : ordinaryStep s op = some t) (p : Tail s ∨ s.pc = 0x1778) : Tail t := by
  by_cases e : s.pc=0x1008
  · have f : fetch verifyImage s=some (.base (.ADDI .x5 .x0 1)) := by unfold fetch;rw [e];rfl
    rw [f,Option.some.injEq] at hf
    subst op
    change some ((s.setReg .x5 1).setPC (s.pc+4)) = some t at ho
    rw [e,Option.some.injEq] at ho
    exact ho ▸ Or.inr ⟨rfl,rfl⟩
  rcases p with (a|a)|a
  · exact .inl ((ordinary hf ho).1.2 (.inl a) e)
  · have f : fetch verifyImage s=some (.base .ECALL) := by unfold fetch;rw [a.1];rfl
    rw [f,Option.some.injEq] at hf
    subst op; contradiction
  · exact .inl ((ordinary hf ho).1.2 (.inr a) e)

theorem hash_to (hf : fetch verifyImage s=some (.base .ECALL)) (call : s.getReg .x5=0)
    (z : BitVec 256) (p : Tail s ∨ s.pc = 0x1778) : Tail (writeHash s z) := by
  have step : edge s.pc (s.pc+4) := of_decide_eq_true (checked hf)
  have e : s.pc ≠ 0x1008 := by
    intro ex
    have f : fetch verifyImage s=some (.base (.ADDI .x5 .x0 1)) := by unfold fetch;rw [ex];rfl
    rw [f] at hf;cases hf
  apply Or.inl
  apply step.2 _ e
  rcases p with (a|a)|a
  · exact .inl a
  · rw [call] at a; exact False.elim ((by decide : (0:Word) ≠ 1) a.2)
  · exact .inr a

variable {im : Image} {u : MachineState} {qs qs' : Log} {n' c' b' : Nat}
structure Route (im : Image) (h : Hash) (s t : MachineState) (qs : Log) (n c b : Nat) : Prop where
  away : s.pc ≠ 0x1000 → t.pc ≠ 0x1000
  closed : Tail s → Tail t
  walk : s.pc ≠ 0x1000 → (Tail s ∨ ¬Tail t) → Walk im h s t qs n c b

theorem Route.trans (a : Route im h s t qs n c b) (d : Route im h t u qs' n' c' b') :
    Route im h s u (qs ++ qs') (n+n') (c+c') (b+b') := by
  refine ⟨d.away ∘ a.away,d.closed ∘ a.closed,?_⟩
  intro start ok
  exact (a.walk start (ok.imp_right (mt d.closed))).trans
    (d.walk (a.away start) (ok.imp_left a.closed))

theorem no_cut (closed : Tail s ∨ s.pc = 0x1778 → Tail t)
    (ok : Tail s ∨ ¬Tail t) : s.pc ≠ 0x1778 := by
  rcases ok with a|d
  · exact (off a).2
  · exact fun eq => d (closed (.inr eq))

theorem ordinaryRoute (patch : Patch im) (h : Hash) (r : Steps verifyImage s n c t) :
    Route im h s t [] n c 0 := by
  induction r with
  | refl => exact ⟨id,id,fun _ _ => .ordinary (.refl _)⟩
  | @step s t u op k d hf ho _ ih =>
    have go := ordinary_to hf ho
    have x : Route im h s t [] 1 (instructionCycles op) 0 := by
      refine ⟨fun _ => (ordinary hf ho).1.1,fun a => go (.inl a),?_⟩
      intro start ok
      exact .ordinary (.step (patch _ _ start (no_cut go ok) hf) ho (.refl _))
    rw [Nat.add_comm k 1]
    exact x.trans ih

theorem walkRoute (patch : Patch im) (w : Walk verifyImage h s t qs n c b) :
    Route im h s t qs n c b := by
  induction w with
  | ordinary e => exact ordinaryRoute patch h e
  | @hash s hf call valid q eq =>
    have step : edge s.pc (s.pc+4) := of_decide_eq_true (checked hf)
    have go := hash_to hf call (h q)
    refine ⟨fun _ => step.1,fun a => go (.inl a),?_⟩
    intro start ok
    exact .hash (patch _ _ start (no_cut go ok) hf) call valid eq
  | trans _ _ a d => exact a.trans d

theorem lead (patch : Patch im) (w : Walk verifyImage h s t qs n c b)
    (start : s.pc ≠ 0x1000) (endPC : ¬Tail t) : Walk im h s t qs n c b :=
  (walkRoute patch w).walk start (.inr endPC)
theorem follow (patch : Patch im) (w : Walk verifyImage h s t qs n c b)
    (start : Tail s) : Walk im h s t qs n c b :=
  (walkRoute patch w).walk (off start).1 (.inl start)

end A156.Compact.Graph
