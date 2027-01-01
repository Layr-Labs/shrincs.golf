-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Compact.Bundle

/-! Transport the original signer certificate through the paired executions. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace A156.Shrink
open ShrincsGolf ShrincsGolf.Riscv OracleComp
open A156.Assembly A156.Bounded A156.Sign A156.Early.CoinsLift
open A156.Early.SecurityTransport
attribute [local irreducible] A156.Sign.Close.image Submission.run evalWithAnswerFn
  A156.Frozen.signFull A156.Trace.play A156.Yukon.log

def resultOf (im : Image) (sk : SecretKey) (m : Message) (h : Hash) :=
  evalWithAnswerFn h ((candidate im).run .sign (sk, m))

def traceOf (im : Image) (sk : SecretKey) (m : Message) (h : Hash) :=
  A156.Yukon.log h (machinePrograms (candidate im) .sign (sk, m))

structure Transfer (old new : Image) : Prop where
  time : SignTime new
  blocks : ∀ sk m h, (resultOf new sk m h).compressions = (resultOf old sk m h).compressions
  outputs : ∀ sk m h, (resultOf new sk m h).output = (resultOf old sk m h).output
  trace : ∀ sk m h, traceOf new sk m h = traceOf old sk m h

theorem transfer {old new : Image} (before : Machine old)
    (small : new.byteSize < MAX_PROGRAM_BYTES) (refine : Transfer old new) : Machine new := by
  refine ⟨small, fun sk m h ↦ refine.time sk m h, ?_, ?_, ?_⟩
  · intro h sk m
    exact (refine.blocks sk m h).trans_le (before.blocks h sk m)
  · intro h sk m low
    exact (refine.outputs sk m h).trans (before.outputs h sk m low)
  · intro h sk m low
    have e := before.calls h sk m low
    rw [calls_eq_log_length] at e ⊢
    exact e.trans_eq (congrArg List.length (refine.trace sk m h)).symm

theorem installSmall {im : Image} (small : im.byteSize < MAX_PROGRAM_BYTES)
    (sim : Transfer Close.image im) (spec : Reduced) :
    ShrincsGolf.Certificate (candidate im) 530708 :=
  A156.Bounded.install im (transfer Close.machine small sim) spec

end A156.Shrink

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Passage (library)

theorem meteredCap {im : Image} {l : Code} {s t : MachineState}
    {h : Hash} {c b n : Nat} (code : Located im 0 (program l)) (pc : s.pc = addr 0)
    (run : Runs h l s t 0 0 c b n) :
    (view im h s CYCLE_LIMIT).cycles ≤ allowance + 7 := by
  rw [program, Located.append, Located.append] at code
  obtain ⟨introCode, body, exitCode⟩ := code
  have start := entry introCode pc h
  have fit : 2 + allowance + 5 < CYCLE_LIMIT := by decide
  have x : Leg im h 2 (2+l.length) s t 0 0 c b n := run body
  rcases x allowance (by decide) with ⟨g,w,_,_,ww,z⟩ | ⟨_,u,b',n',_,_,z⟩
  · obtain ⟨t',_,e⟩ := leaving exitCode h t g
    obtain ⟨k,kk,rv⟩ := (start.close (z.close e)) CYCLE_LIMIT (by omega)
    rw [rv]
    dsimp
    omega
  · obtain ⟨k,kk,rv⟩ := (start.close z) CYCLE_LIMIT (by omega)
    rw [rv]
    dsimp
    omega

theorem oldCap (sk : SecretKey) (m : Message) (h : Hash) :
    (Actual Close.image sk m h).cycles ≤ 68652367879 := by
  have a : library.length ≤ 22998 := by rw [Passage.total]; decide
  have b : 4 * (64000 + Close.task.length) + 8 * (2466 + library.length) ≤ 2^20 := by
    rw [Close.task_length, Passage.total]; decide
  obtain ⟨lo,fit,short,n,_⟩ := Boot.sizes a b
  have sim := Boot.implementation (im:=Boot.image Close.task library) rfl lo fit short
    (Close.attempts _) Close.price
  obtain ⟨t,c,r,_,_⟩ := sim.implements sk m h
  have code : Located Close.image 0 (Boot.allCode Close.task) :=
    Emit.faithful (Boot.all_valid Close.task_ok Close.gates) n
  exact meteredCap code (first_pc Close.image sk m) r

end A156.Sign

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
namespace A156.Shrink
open ShrincsGolf ShrincsGolf.Riscv OracleComp A156.Sign A156.Assembly
open A156.Early.CoinsLift A156.Early.SecurityTransport
attribute [local irreducible] Close.image

structure Simulation (im : Image) (delta : Nat) : Prop where
  time : ∀ sk m h, (Actual im sk m h).cycles ≤ (Actual Close.image sk m h).cycles + delta
  exit : ∀ sk m h, (Actual im sk m h).exit = (Actual Close.image sk m h).exit
  mem : ∀ sk m h, (Actual im sk m h).exit = .success →
    (Actual im sk m h).state.mem = (Actual Close.image sk m h).state.mem
  log : ∀ sk m h, traceOf im sk m h = traceOf Close.image sk m h

theorem priced (im : Image) (sk : SecretKey) (m : Message) (h : Hash) :
    (resultOf im sk m h).compressions = Paid.blocks (traceOf im sk m h) := by
  unfold traceOf machinePrograms
  rw [Yukon.log_map]
  exact (Yukon.run_priced (candidate im) h .sign (sk,m)).1

theorem ofSimulation {im : Image} {d : Nat} (sim : Simulation im d)
    (fits : 68652367879 + d < CYCLE_LIMIT) : Transfer Close.image im := by
  refine ⟨?_, ?_, ?_, sim.log⟩
  · intro sk m h
    have cap := (sim.time sk m h).trans (Nat.add_le_add_right (oldCap sk m h) _)
    exact (observed im sk m h).1.trans_lt (cap.trans_lt fits)
  · intro sk m h
    rw [priced, priced, sim.log]
  · intro sk m h
    have x := (observed im sk m h).2.2.1
    have y := (observed Close.image sk m h).2.2.1
    refine x.trans (Eq.trans ?_ y.symm)
    rw [← sim.exit sk m h]
    split
    · next e => exact congrArg some (read_eq (sim.mem sk m h e))
    · rfl

def Bundle.signer (u : Bundle) : Image :=
  ⟨u.newCode.map emit, Close.image.data⟩

theorem oldLocated : Located Close.image 0 (Boot.allCode Close.task) :=
  by
    unfold Close.image Boot.image
    exact Emit.faithful (Boot.all_valid Close.task_ok Close.gates)
      (by rw [Close.program_length]; decide)

theorem sp_eq (im : Image) (sk : SecretKey) (m : Message) (e : BitVec.ofNat 64 (dataBase im) = stack) :
    (first im sk m).setReg .x2 stack = first im sk m := by
  rw [← e]
  unfold first initialState
  dsimp only
  apply overwrite

theorem sameBytes (im : Image) (l : List (BitVec 32)) (sk : SecretKey) (m : Message) :
    first ⟨l,im.data⟩ sk m = first im sk m := by rfl

theorem sameData (u : Bundle) (sk : SecretKey) (m : Message) :
    first u.signer sk m = first Close.image sk m := sameBytes Close.image (u.newCode.map emit) sk m

theorem oldStack (sk : SecretKey) (m : Message) :
    (first Close.image sk m).setReg .x2 stack = first Close.image sk m := by
  have e : BitVec.ofNat 64 (dataBase Close.image) = stack := by
    rw [dataBase, Close.data_length]; decide
  exact sp_eq Close.image sk m e

theorem traceObservation (a : Image) (sk : SecretKey) (m : Message) (h : Hash) :
    traceOf a sk m h = (observe a h (first a sk m) CYCLE_LIMIT).queries := by
  unfold traceOf machinePrograms
  rw [Yukon.log_map]
  unfold Submission.run
  rw [Yukon.log_bind]
  simp only [Yukon.log_pure, List.append_nil]
  rfl

theorem obsTime (a : Image) (sk : SecretKey) (m : Message) (h : Hash) :
    (observe a h (first a sk m) CYCLE_LIMIT).time = (Actual a sk m h).cycles := rfl

theorem alignViews (a b : Image) (sk : SecretKey) (m : Message) (h : Hash) (d : Nat)
    (ha : Agrees d (observe a h (first a sk m) CYCLE_LIMIT)
      (observe b h (first b sk m) CYCLE_LIMIT)) :
    (Actual b sk m h).cycles ≤ (Actual a sk m h).cycles + d ∧
    (Actual b sk m h).exit = (Actual a sk m h).exit ∧
    ((Actual b sk m h).exit = .success →
      (Actual b sk m h).state.mem = (Actual a sk m h).state.mem) ∧
    traceOf b sk m h = traceOf a sk m h := by
  rw [traceObservation, traceObservation]
  exact ⟨ha.cost, ha.status, ha.memory, ha.queries⟩

theorem Bundle.simulation {u : Bundle} {d : Nat} (ok : u.ready d = true)
    (identical : u.oldCode = Boot.allCode Close.task)
    (decode : decodes u.newCode = true) (small : u.newCode.length ≤ 2^18)
    (limit : 68652367879 + d < CYCLE_LIMIT) : Simulation u.signer d := by
  have l : Located Close.image 0 u.oldCode := by rw [identical]; exact oldLocated
  have r : Located u.signer 0 u.newCode := faithful (data:=Close.image.data) decode small
  have run (sk : SecretKey) (m : Message) (h : Hash) :
      Agrees d (observe Close.image h (first Close.image sk m) CYCLE_LIMIT)
        (observe u.signer h (first u.signer sk m) CYCLE_LIMIT) := by
    rw [sameData]
    have cost : (observe Close.image h (first Close.image sk m) CYCLE_LIMIT).time ≤
        68652367879 := (obsTime Close.image sk m h).trans_le (oldCap sk m h)
    have q := Bundle.sound (h:=h) (k:=CYCLE_LIMIT) ok l r (first_pc Close.image sk m) (oldStack sk m)
    exact q CYCLE_LIMIT le_rfl (cost.trans_lt (by decide)) CYCLE_LIMIT
      ((Nat.add_le_add_right cost d).trans_lt limit)
  have alignedRun (sk : SecretKey) (m : Message) (h : Hash) :=
    alignViews Close.image u.signer sk m h d (run sk m h)
  exact ⟨fun sk m h ↦ (alignedRun sk m h).1, fun sk m h ↦ (alignedRun sk m h).2.1,
    fun sk m h ↦ (alignedRun sk m h).2.2.1, fun sk m h ↦ (alignedRun sk m h).2.2.2⟩

end A156.Shrink
