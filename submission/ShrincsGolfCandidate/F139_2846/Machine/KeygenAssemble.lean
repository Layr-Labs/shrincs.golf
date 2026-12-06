import ShrincsGolfCandidate.F139_2846.Machine.KeygenStart
import ShrincsGolfCandidate.F139_2846.Machine.KeygenIdeal
import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenAssemble

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenStart
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

private abbrev treeSteps : Nat := 40000000
private abbrev treeCycles : Nat := 200000000

def RootRun (sk : SecretKey) : Prop :=
  ∀ s : MachineState, s.pc = keygen_pc_xmss_tree →
    s.getReg .x1 = 0x102c#64 → s.getReg .x2 = mainStack → s.getReg .x10 = 8#64 →
    s.getReg .x11 = 1#64 → s.getReg .x12 = 0#64 → s.getMem 0xfffff8#64 = 0x1008#64 →
    s.getMem 0#64 = (skSeedOf sk).1 → s.getMem 8#64 = (skSeedOf sk).2 →
    SimRun keygenImage s (KeygenIdeal.keygen sk) treeSteps (fun t pk c =>
      t.pc = 0x102c#64 ∧ t.getReg .x2 = mainStack ∧ t.getMem 0xfffff8#64 = 0x1008#64 ∧
      (∃ a, AnswerAt t a ∧ pk = packNode16 (loNode a)) ∧
      c.cycles ≤ treeCycles ∧ c.blocks ≤ KEYGEN_COMPS)

/-- Compose the tree call with the contest loader, the public-key store,
    and the HALT wrapper. -/
theorem execute (sk : SecretKey) (hRoot : RootRun sk) :
    ExecSim (fun e pk _ _ =>
      e.exit = .success ∧ readOutput submission.sizes submission.layout .keygen e.state = pk ∧
        e.compressions ≤ KEYGEN_COMPS ∧ e.cycles < CYCLE_LIMIT)
      (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission .keygen sk))
      (KeygenIdeal.keygen sk) := by
  obtain ⟨s, hs, hpc, hra, hsp, hh, hi, hl, hsave, hseed0, hseed1⟩ := start sk
  have hr := SimRun.steps_then hs (hRoot s hpc hra hsp hh hi hl hsave hseed0 hseed1)
  let R : Execution → PublicKey → Nat → Nat → Prop := fun e pk _ _ =>
    e.exit = .success ∧ readOutput submission.sizes submission.layout .keygen e.state = pk ∧
      e.compressions ≤ KEYGEN_COMPS ∧ e.cycles < CYCLE_LIMIT
  have h := hr CYCLE_LIMIT (by decide) pure R (by
    rintro t pk c ⟨c', ⟨htPc, htSp, htSave, ⟨a, ha, rfl⟩, hcy, hbl⟩, _, rfl⟩ hBudget
    obtain ⟨u, hFinish, huPc, huOk, huOut⟩ := finish t a htPc htSp htSave ha.1 ha.2.1
    let tailFuel := CYCLE_LIMIT - (9 + c'.steps) - 11
    have hFuel : CYCLE_LIMIT - ((ExecCost.mk 9 9 0 0).add c').steps = (tailFuel + 2) + 9 := by
      simp only [ExecCost.add, tailFuel, treeSteps, CYCLE_LIMIT] at hBudget ⊢
      omega
    have hHalt := EntryProof.halt .keygen u huPc tailFuel
    change Riscv.execute keygenImage (tailFuel + 2) u =
      pure ⟨if u.getReg .x10 = 0 then .success else .failure, EntryProof.haltBlock.res.toState u, 2, 0⟩ at hHalt
    have huOk' : u.getReg .x10 = (0 : Word) := huOk
    rw [hFuel, hFinish.execute, hHalt, map_pure, if_pos huOk']
    apply ExecSim.pure
    have hRead : readOutput submission.sizes submission.layout .keygen
        (EntryProof.haltBlock.res.toState u) = packNode16 (loNode a) := huOut
    refine ⟨rfl, hRead, ?_, ?_⟩
    · simpa [Execution.charge, ExecCost.add] using hbl
    · simp [Execution.charge, ExecCost.add, CYCLE_LIMIT]
      change c'.cycles ≤ 200000000 at hcy
      omega)
  change ExecSim R (Riscv.execute keygenImage CYCLE_LIMIT _) (KeygenIdeal.keygen sk)
  simpa only [bind_pure] using h

end ShrincsGolfCandidate.F139_2846.Machine.KeygenAssemble
