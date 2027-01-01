-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.DecodeCost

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
namespace A156.Compact.Price
variable {s t : MachineState} {d : Draw} {i j n c b : Nat} {x y : Node} {v : Codec.CodecValue}
    {z : BitVec 256} {m : ShrincsGolf.Message} {pk : PublicKey} {sig : Bytes 2748} {pair : Pair}
    {p : Position} {l : Layer} {idx val : Nat} {h : Hash}

open A156.Compact.Graph A156.Yukon A156.Cached OracleComp
variable {im : Image} {r : Reply} {budget extra : Nat}
attribute [local irreducible] Riscv.execute Port.reference

def startAt (im : Image) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2748) : MachineState :=
  initialState (submitted (solo im)) .verify (m,pk,sig)

def raw (im : Image) (h : Hash) (s : MachineState) : Observation :=
  Cached.observe h (Riscv.execute im CYCLE_LIMIT s) [] 0 0

theorem Finishes.run (p : Finishes im h s r budget) (patch : Patch im)
    (cap : budget + 19 ≤ CYCLE_LIMIT) :
    finished (raw im h s)=r ∧ (raw im h s).2.cycles ≤ budget+19 := by
  obtain ⟨u,k,d,f,w,g,pc,sp,ans⟩ := p
  obtain ⟨steps,ec⟩ := leave_steps u pc sp
  have tail := stepFollow patch steps (.inl (by rw [pc]; decide))
  have regs := leave_regs u
  have hf := patch _ _ (by rw [regs.1]; decide) (by rw [regs.1]; decide) ec
  have full := w.trans (.ordinary tail)
  rw [List.append_nil,Nat.add_zero] at full
  have hk := w.time
  have fuel : CYCLE_LIMIT = (CYCLE_LIMIT-(k+19)+1)+(k+18) := by omega
  unfold raw
  rw [fuel,full.run,execute_halt _ hf regs.2.1,regs.2.2.1,observe_exit]
  simp only [finished,List.append_nil,List.reverse_reverse,Nat.zero_add]
  refine ⟨?_,by omega⟩
  refine Prod.ext rfl ?_
  dsimp only
  rw [←ans,VerifyWalk.answer]
  split <;> simp

theorem raw_time (sub : Submission) (p : Program) (x : Input sub.sizes p) (h : Hash) :
    (evalWithAnswerFn h (sub.run p x)).cycles =
    (raw (sub.image p) h (initialState sub p x)).2.cycles := by
  simp only [Submission.run,evalWithAnswerFn_bind,evalWithAnswerFn_pure,raw,
    Cached.observe,Riscv.Execution.charge,Nat.zero_add]

theorem costAt (im : Image) (h : Hash) (m : ShrincsGolf.Message)
    (pk : PublicKey) (sig : Bytes 2748) :
    (evalWithAnswerFn h (machineRun (solo im) (.verify m pk sig))).cycles =
    (raw im h (startAt im m pk sig)).2.cycles := by
  exact raw_time (submitted (solo im)) .verify (m,pk,sig) h

structure Boots (im : Image) (extra : Nat) : Prop where
  linked : Linked im
  ready : ∃ g : Platform, ∀ m pk sig, ∃ n c, c ≤ extra ∧
    Steps im (startAt im m pk sig) n c (resumed (g.base m pk sig))

structure Correct (im : Image) (budget : Nat) : Prop where
  agrees : ∀ m pk sig, Images.Agrees im (.verify m pk sig)
  cycles : ∀ (h : Hash) m pk sig,
    (evalWithAnswerFn h (machineRun (solo im) (.verify m pk sig))).cycles ≤ budget

theorem Boots.correct (boot : Boots im extra) (cap : extra+477657 ≤ CYCLE_LIMIT) :
    Correct im (extra+477657) := by
  obtain ⟨g,p⟩ := boot.ready
  have both (h : Hash) (m : ShrincsGolf.Message) (pk : PublicKey) (sig : Bytes 2748) :
      finished (raw im h (startAt im m pk sig)) = play h (Port.reference (.verify m pk sig)) ∧
      (raw im h (startAt im m pk sig)).2.cycles ≤ extra+477657 := by
    obtain ⟨n,c,e,path⟩ := p m pk sig
    have done := (user_path boot.linked g h m pk sig).steps path
    exact (done.relax (more:=extra+477638) (by omega)).run boot.linked.patch cap
  constructor
  · intro m pk sig h
    exact (VerifyWalk.begin m pk sig im h).trans (both h m pk sig).1
  · intro h m pk sig
    rw [costAt]
    exact (both h m pk sig).2

theorem Correct.compress (ok : Correct im budget) (h : Hash) (m : ShrincsGolf.Message)
    (pk : PublicKey) (sig : Bytes 2748) :
    (evalWithAnswerFn h (machineRun (solo im) (.verify m pk sig))).compressions ≤ 2249 := by
  have e := congrArg Prod.fst (ok.agrees m pk sig h)
  have price := (run_priced (submitted (solo im)) h .verify (m,pk,sig)).1
  exact (price.trans (congrArg Paid.blocks e)).trans_le (Port.verify_ceiling h pk m sig).2
end A156.Compact.Price
