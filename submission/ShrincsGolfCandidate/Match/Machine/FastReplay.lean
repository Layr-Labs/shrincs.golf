import ShrincsGolfCandidate.Match.Machine.FastStart
import ShrincsGolfCandidate.Match.Machine.FastDataBridge

/-!
Independent exact-image boot proof route.  All machine steps are justified by the
organizer's symRunAux_sound theorem.  The replay is symbolic in the arbitrary
input memory, but concrete in the fixed, high-memory packed tables.  A failed
decode, non-concrete branch target, unproved obligation or non-unit instruction
cost stops the replay; none is accepted by assumption.
-/
namespace ShrincsGolfCandidate.S2769.Machine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

abbrev FastReplayState := Word × SymState
private abbrev replayPC (i : Nat) : Word :=
  VF_PC_vf_boot + BitVec.ofNat 64 (4 * i)
private abbrev replayCode (i : Nat) : List (BitVec 32) :=
  (CODE_vf_boot.drop i).take 1
private def replayIndex (pc : Word) : Nat :=
  (pc.toNat - VF_PC_vf_boot.toNat) / 4

def fastReplayStepAt (i : Nat) (pc : Word) (st : SymState) : Option FastReplayState :=
  if i < CODE_vf_boot.length ∧ pc = replayPC i then
    match symRunAux {} (replayCode i) pc 1 st with
    | none => none
    | some r =>
      if r.steps = 1 ∧ r.cycles = 1 ∧ r.st.obl.length = 0 then
        match r.pc with
        | .c q => some (q, r.st)
        | _ => none
      else none
  else none

theorem fastReplayStepAt_sound (s : MachineState) (i : Nat)
    (pc q : Word) (st out : SymState)
    (h : fastReplayStepAt i pc st = some (q, out)) :
    Steps verifyImage (st.toState s pc) 1 1 (out.toState s q) := by
  by_cases hv : i < CODE_vf_boot.length ∧ pc = replayPC i
  · simp only [fastReplayStepAt, if_pos hv] at h
    cases hr : symRunAux {} (replayCode i) pc 1 st with
    | none => simp [hr] at h
    | some r =>
      simp only [hr] at h
      by_cases hg : r.steps = 1 ∧ r.cycles = 1 ∧ r.st.obl.length = 0
      · simp only [if_pos hg] at h
        cases hp : r.pc with
        | c p =>
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hc : CodeAt verifyImage pc (replayCode i) := by
            rw [hv.2]
            exact CodeAt.sub codeAt_VF_vf_boot i 1 (by omega)
          have ho : r.st.obl = [] := by simpa using hg.2.2
          have hsteps := (symRunAux_sound {} verifyImage s
            (replayCode i) pc 1 st r hr hc (fun o hm => by simp [ho] at hm)).1
          have htarget : r.toState s = r.st.toState s p := by
            simp only [Result.toState, hp, E.eval]
          rw [htarget] at hsteps
          exact hsteps.of_eq hg.1 hg.2.1
        | reg _ => simp [hp] at h
        | ld _ => simp [hp] at h
        | un _ _ => simp [hp] at h
        | bin _ _ _ => simp [hp] at h
        | ite _ _ _ _ _ => simp [hp] at h
      · rw [if_neg hg] at h
        cases h
  · simp only [fastReplayStepAt, if_neg hv] at h
    cases h

def fastReplayStep (x : FastReplayState) : Option FastReplayState :=
  fastReplayStepAt (replayIndex x.1) x.1 x.2

def fastReplayN : Nat → FastReplayState → Option FastReplayState
  | 0, x => some x
  | n+1, x =>
    match fastReplayStep x with
    | none => none
    | some y => fastReplayN n y

theorem fastReplayN_sound (s : MachineState) (n : Nat) (x y : FastReplayState)
    (h : fastReplayN n x = some y) :
    Steps verifyImage (x.2.toState s x.1) n n (y.2.toState s y.1) := by
  induction n generalizing x y with
  | zero =>
    simp only [fastReplayN, Option.some.injEq] at h
    subst y
    exact Steps.refl _
  | succ n ih =>
    simp only [fastReplayN] at h
    cases hs : fastReplayStep x with
    | none => simp [hs] at h
    | some z =>
      simp only [hs] at h
      have h1 : Steps verifyImage (x.2.toState s x.1) 1 1
          (z.2.toState s z.1) :=
        fastReplayStepAt_sound s (replayIndex x.1) x.1 z.1 x.2 z.2 (by
          simpa only [fastReplayStep, Prod.mk.eta] using hs)
      exact (h1.trans (ih z y h)).of_eq (by omega) (by omega)

def fastReplayInitValue (i : Nat) : Word :=
  if i < 752 then 0 else bytesToWordLE ((vfRawData.drop (8 * (i - 752))).take 8)

private def replayInitCell (i : Nat) : Addr × E :=
  (⟨none, BitVec.ofNat 64 (0xffe4f0 + 8 * i)⟩, .c (fastReplayInitValue i))

def fastReplayInit : SymState :=
  ⟨(RegFile.init.set .x1 (.c 0x1004#64)).set .x2 (.c 0xfffc70#64),
    (List.range 866).map replayInitCell, []⟩

private theorem replayMemIdentity (s : MachineState) (ws : SymMem)
    (h : ∀ p ∈ ws, p.2.eval s = s.getMem (p.1.eval s)) (a : Word) :
    memEval s ws a = s.getMem a := by
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    rw [memEval_cons]
    split
    · rename_i he
      rw [h p (by simp), ← he]
    · exact ih (fun p hp => h p (by simp [hp]))

theorem fastReplayInit_sound (s : MachineState)
    (hpc : s.pc = VF_PC_vf_boot)
    (h1 : s.getReg .x1 = 0x1004#64)
    (h2 : s.getReg .x2 = 0xfffc70#64)
    (hm : ∀ i < 866, s.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * i)) =
      fastReplayInitValue i) :
    fastReplayInit.toState s VF_PC_vf_boot = s := by
  apply MachineState.ext' <;> try rfl
  · funext r
    cases r <;> first | rfl | exact h1.symm | exact h2.symm
  · funext a
    change memEval s fastReplayInit.mem a = s.getMem a
    apply replayMemIdentity
    intro p hp
    change p ∈ (List.range 866).map replayInitCell at hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    exact (hm i (List.mem_range.mp hi)).symm
  · exact hpc.symm

theorem fastReplayInputData (msg : Message) (pk : PublicKey) (sig : Sig) :
    ∀ i < 866, (initialState vfSub .verify (msg, pk, sig)).getMem
      (BitVec.ofNat 64 (0xffe4f0 + 8 * i)) = fastReplayInitValue i := by
  obtain ⟨_, _, _, _, _, hp, hz⟩ := fast_verify_init msg pk sig
  intro i hi
  unfold fastReplayInitValue
  split
  · rename_i h
    exact hz _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold FAST_DATA_BASE; omega)
  · rename_i h
    have he : 0xffe4f0 + 8 * i = FAST_DATA_BASE + 8 * (i - 752) := by
      unfold FAST_DATA_BASE; omega
    rw [he]
    exact hp (i - 752) (by omega)

shrincs_block replayEntry := symRun {} (CODE_vf_start.take 1) 0x1000#64 10

theorem fastReplayExecution (msg : Message) (pk : PublicKey) (sig : Sig)
    (q : Word) (out : SymState)
    (hr : fastReplayN 14150 (VF_PC_vf_boot, fastReplayInit) = some (q, out)) :
    let s := initialState vfSub .verify (msg, pk, sig)
    let s1 := replayEntry.res.toState s
    Steps verifyImage s 14151 14151 (out.toState s1 q) := by
  dsimp only
  let s := initialState vfSub .verify (msg, pk, sig)
  let s1 := replayEntry.res.toState s
  obtain ⟨hpc, hx2, _, _, _, _, _⟩ := fast_verify_init msg pk sig
  have he : Steps verifyImage s 1 1 s1 :=
    symRun_sound replayEntry (CodeAt.sub codeAt_VF_vf_start 0 1 (by decide)) s hpc trivial
  have hm : ∀ a, s1.getMem a = s.getMem a := fun _ => rfl
  have hi : fastReplayInit.toState s1 VF_PC_vf_boot = s1 :=
    fastReplayInit_sound s1 rfl rfl hx2 (fun i h => (hm _).trans (fastReplayInputData msg pk sig i h))
  have h := fastReplayN_sound s1 14150 (VF_PC_vf_boot, fastReplayInit) (q,out) hr
  change Steps verifyImage (fastReplayInit.toState s1 VF_PC_vf_boot) 14150 14150
    (out.toState s1 q) at h
  rw [hi] at h
  exact he.trans h

theorem fastReplayFrame (s : MachineState) (q : Word) (out : SymState)
    (h : ∀ p ∈ out.mem, 0xffe4f0 ≤ (p.1.eval s).toNat)
    (a : Word) (ha : a.toNat < 0xffe4f0) :
    (out.toState s q).getMem a = s.getMem a := by
  rw [SymState.toState_getMem]
  apply memEval_frame
  intro p hp he
  have hh := h p hp
  rw [← he] at hh
  omega

theorem fastReplayRead (s : MachineState) (q a v : Word) (out : SymState)
    (h : readMem {} ⟨none,a⟩ out.mem = some (.c v, [])) :
    (out.toState s q).getMem a = v := by
  have hh := readMem_sound h s (by simp)
  simpa only [SymState.toState_getMem, Addr.eval, E.eval] using hh

/-- Exact bounded replay computation. A diagnostic evaluation is not a proof;
    the soundness lemmas above require a kernel-established equality. -/
def fastReplayResult : Option FastReplayState :=
  fastReplayN 14150 (VF_PC_vf_boot, fastReplayInit)

#eval match fastReplayResult with
  | none => (false, 0, 0)
  | some (q, out) => (true, q.toNat, out.mem.length)

end ShrincsGolfCandidate.S2769.Machine
