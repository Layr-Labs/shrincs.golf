import ShrincsGolfCandidate.F139_2846.Machine.SignDigestLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterSearch

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
open ShrincsGolfCandidate.F139_2846.Machine.SignDigestRank (RankLimit)
open ShrincsGolfCandidate.F139_2846.Machine.SignDigestGate (PayloadLimit)
open ShrincsGolfCandidate.F139_2846.Machine.SignDigestQuery (Args clobbers)
open ShrincsGolfCandidate.F139_2846.Machine.SignDigestTrial

set_option maxRecDepth 8000

open SignDigestLoop
open private next from ShrincsGolfCandidate.F139_2846.Machine.SignDigestLoop

structure Checked (s t : MachineState) (l : Fin 4) (target i n : Nat) (r : Option (Nat × BitVec 256)) (c : ExecCost) : Prop where
  resultState : match r with
    | none => t.pc = 0x1564#64
    | some (j, a) => i ≤ j ∧ j < i + n ∧ t.pc = 0x1458#64 ∧
        AnswerAt t a ∧ t.getReg .x21 = BitVec.ofNat 64 j ∧ wotsAcceptAns l a target = true
  regs : RegsPreserved loopClobbers s t
  mem : MemEqOutside ranges s t
  cycles : c.cycles ≤ 162 * n
  blocks : c.blocks = (r.map (fun x => x.1 + 1 - i)).getD n
  calls : c.calls = c.blocks

/-- Run digest trials through the first success or the common rejection exit. -/
theorem search (l : Fin 4) (lf limit : Nat) (tree : Word) (child : BitVec 256)
    (rp pp : Word) (target n i : Nat) (s : MachineState)
    (hl : lf < 4096) (hlim : limit ≤ 2 ^ 24) (ht : target < htT l) (htables : TablesOutside rp pp)
    (hcount : i + n = limit) (hpc : s.pc = (if n = 0 then 0x1564#64 else 0x13e0#64))
    (hst : LoopState s l lf i limit tree child rp pp target) :
    SimRun signImage s (SignWotsSearch.search l lf tree child target n i) (30 * n) (Checked s · l target i n · ·) := by
  induction n generalizing s i with
  | zero =>
    refine (SimRun.of_steps_val none (Steps.refl s)).conseq le_rfl ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by decide, rfl, rfl⟩
  | succ n ih =>
    have hround := round s l lf i tree child rp pp target hpc hl (by omega) ht
      hst.args htables hst.rank hst.payload
    let tail := fun a : BitVec 256 =>
      if wotsAcceptAns l a target then pure (some (i, a)) else SignWotsSearch.search l lf tree child target n (i + 1)
    have hrun := hround.bind (ideal₂ := tail) (m₂ := 3 + 30 * n) (by
      intro t a c hc _
      by_cases good : wotsAcceptAns l a target = true
      · rw [show tail a = pure (some (i, a)) by simp [tail, good]]
        refine (SimRun.of_steps_val (some (i, a)) (Steps.refl t)).conseq (by omega)
          (P₂ := fun u r cu => Checked t u l target i (n + 1) r (c.add cu)) ?_
        rintro u r cu ⟨rfl, rfl, rfl⟩ _
        exact ⟨⟨le_rfl, by omega, by simpa only [if_pos good] using hc.pc, hc.answer,
            (hc.regs .x21 (by decide)).trans hst.args.counter, good⟩,
          RegsPreserved.refl _ _, MemEqOutside.refl _ _,
          by simp only [ExecCost.add]; have := hc.cycles; omega,
          by simp [ExecCost.add, hc.blocks], by simp [ExecCost.add, hc.blocks, hc.calls]⟩
      · rw [show tail a = SignWotsSearch.search l lf tree child target n (i + 1) by simp [tail, good]]
        have hreject : t.pc = 0x144c#64 := by simpa only [if_neg good] using hc.pc
        obtain ⟨k, u, hk, htu, huPc, huState, huReg, huMem⟩ :=
          next t l lf i limit tree child rp pp target hreject (by omega) (by omega)
            (hst.of_frame htables hc.regs hc.mem)
        have hzero : (i + 1 = limit) ↔ n = 0 := by omega
        have hTail := ih (i + 1) u (by omega) (by simpa only [hzero] using huPc) huState
        refine (SimRun.steps_then htu hTail).conseq (by omega)
          (P₂ := fun out r cu => Checked t out l target i (n + 1) r (c.add cu)) ?_
        rintro out r cu ⟨c', hout, _, rfl⟩ _
        refine ⟨?_, huReg.trans hout.regs (fun _ x => x) (fun _ x => x),
          fun p hv => (hout.mem p hv).trans (by simp only [MachineState.getMem, huMem]),
          ?_, ?_, ?_⟩
        · cases r with
          | none => exact hout.resultState
          | some val =>
            obtain ⟨j, a⟩ := val
            obtain ⟨hj, hj', hpc, ha, hctr, hvalid⟩ := hout.resultState
            exact ⟨by omega, by omega, hpc, ha, hctr, hvalid⟩
        · simp only [ExecCost.add, Nat.zero_add]; have := hc.cycles; have := hout.cycles; omega
        · simp only [ExecCost.add, Nat.zero_add, hc.blocks, hout.blocks]
          cases r with
          | none => simp [Nat.add_comm]
          | some val =>
            have hj := (show i + 1 ≤ val.1 from (by
              cases val
              exact hout.resultState.1))
            simp only [Option.map_some, Option.getD_some]
            omega
        · simp only [ExecCost.add, Nat.zero_add, hc.blocks, hc.calls, hout.calls])
    refine hrun.conseq (by omega) ?_
    rintro t r c ⟨u, a, c₁, c₂, hc₁, _, hc₂, _, rfl⟩ _
    exact ⟨hc₂.resultState, (hc₁.regs.mono (by intro r h; exact List.mem_cons_of_mem _ h)).trans
      hc₂.regs (fun _ h => h) (fun _ h => h), hc₁.mem.trans hc₂.mem, hc₂.cycles, hc₂.blocks, hc₂.calls⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignHtOuterSearch
