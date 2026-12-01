import ShrincsGolfCandidate.ShrincsSignSecretHelper

/-! Signing XMSS leaf initialization and its first secret-key hash call. -/
namespace ShrincsGolfCandidate.ShrincsSignLeafEntry
open LegacyGolf LegacyGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignXmssDescent (entry stack)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

shrincs_block firstSetup := pathRun {} ShrincsMachine.signImage 8940 40 8512 (entry 0 0)
-- Each case of `setup` is executed once; `setup` only looks the results up.
shrincs_block setup_run_0 :=
  pathRun {} ShrincsMachine.signImage 8940 40 8512 (entry ⟨0, by decide⟩ 0)
shrincs_block setup_run_1 :=
  pathRun {} ShrincsMachine.signImage 8940 40 8512 (entry ⟨1, by decide⟩ 0)
shrincs_block setup_run_2 :=
  pathRun {} ShrincsMachine.signImage 8940 40 8512 (entry ⟨2, by decide⟩ 0)
shrincs_block setup_run_3 :=
  pathRun {} ShrincsMachine.signImage 8940 40 8512 (entry ⟨3, by decide⟩ 0)
shrincs_block setup_run_4 :=
  pathRun {} ShrincsMachine.signImage 8940 40 8512 (entry ⟨4, by decide⟩ 0)
shrincs_block setup_run_5 :=
  pathRun {} ShrincsMachine.signImage 8940 40 8512 (entry ⟨5, by decide⟩ 0)
shrincs_block setup_run_6 :=
  pathRun {} ShrincsMachine.signImage 8940 40 8512 (entry ⟨6, by decide⟩ 0)
shrincs_block setup_run_7 :=
  pathRun {} ShrincsMachine.signImage 8940 40 8512 (entry ⟨7, by decide⟩ 0)
shrincs_block setup_run_8 :=
  pathRun {} ShrincsMachine.signImage 8940 40 8512 (entry ⟨8, by decide⟩ 0)
shrincs_block setup_run_9 :=
  pathRun {} ShrincsMachine.signImage 8940 40 8512 (entry ⟨9, by decide⟩ 0)

def setup_results : List Result := [
  setup_run_0.res,
  setup_run_1.res,
  setup_run_2.res,
  setup_run_3.res,
  setup_run_4.res,
  setup_run_5.res,
  setup_run_6.res,
  setup_run_7.res,
  setup_run_8.res,
  setup_run_9.res]

def setup (depth : Fin 10) : Result :=
  setup_results.getD (depth.val) firstSetup.res

theorem setup_computed (depth : Fin 10) :
    pathRun {} ShrincsMachine.signImage 8940 40 8512 (entry depth 0) = some (setup depth) := by
  fin_cases depth
  · exact setup_run_0
  · exact setup_run_1
  · exact setup_run_2
  · exact setup_run_3
  · exact setup_run_4
  · exact setup_run_5
  · exact setup_run_6
  · exact setup_run_7
  · exact setup_run_8
  · exact setup_run_9

theorem setup_steps (s : MachineState) (depth : Fin 10) :
    Steps ShrincsMachine.signImage ((entry depth 0).toState s 8512) 20 20 ((setup depth).toState s) := by
  fin_cases depth
  · exact (pathRun_sound {} ShrincsMachine.signImage 8940 s 40 8512 (entry 0 0) (setup 0)
      (setup_computed 0) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 8940 s 40 8512 (entry 1 0) (setup 1)
      (setup_computed 1) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 8940 s 40 8512 (entry 2 0) (setup 2)
      (setup_computed 2) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 8940 s 40 8512 (entry 3 0) (setup 3)
      (setup_computed 3) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 8940 s 40 8512 (entry 4 0) (setup 4)
      (setup_computed 4) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 8940 s 40 8512 (entry 5 0) (setup 5)
      (setup_computed 5) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 8940 s 40 8512 (entry 6 0) (setup 6)
      (setup_computed 6) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 8940 s 40 8512 (entry 7 0) (setup 7)
      (setup_computed 7) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 8940 s 40 8512 (entry 8 0) (setup 8)
      (setup_computed 8) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 8940 s 40 8512 (entry 9 0) (setup 9)
      (setup_computed 9) ((Oblig.all_iff s []).mp True.intro)).1

theorem initialized (s : MachineState) (depth : Fin 10) :
    ((setup depth).toState s).getReg .x18 = s.getReg .x10 ∧
    ((setup depth).toState s).getReg .x9 = s.getReg .x11 ∧
    ((setup depth).toState s).getReg .x8 = s.getReg .x13 ∧
    ((setup depth).toState s).getReg .x19 = 0 ∧
    ((setup depth).toState s).getReg .x20 = 5 ∧
    ((setup depth).toState s).getReg .x21 = 15 ∧
    ((setup depth).toState s).getReg .x22 = BitVec.ofNat 64 (stack depth-688) ∧
    ((setup depth).toState s).getReg .x23 = 35 := by
  fin_cases depth <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

shrincs_block firstCall := pathRun {} ShrincsMachine.signImage 7832 20 8940 (setup 0).st
-- Each case of `callSecret` is executed once; `callSecret` only looks the results up.
shrincs_block callSecret_run_0 :=
  pathRun {} ShrincsMachine.signImage 7832 20 8940 (setup ⟨0, by decide⟩).st
shrincs_block callSecret_run_1 :=
  pathRun {} ShrincsMachine.signImage 7832 20 8940 (setup ⟨1, by decide⟩).st
shrincs_block callSecret_run_2 :=
  pathRun {} ShrincsMachine.signImage 7832 20 8940 (setup ⟨2, by decide⟩).st
shrincs_block callSecret_run_3 :=
  pathRun {} ShrincsMachine.signImage 7832 20 8940 (setup ⟨3, by decide⟩).st
shrincs_block callSecret_run_4 :=
  pathRun {} ShrincsMachine.signImage 7832 20 8940 (setup ⟨4, by decide⟩).st
shrincs_block callSecret_run_5 :=
  pathRun {} ShrincsMachine.signImage 7832 20 8940 (setup ⟨5, by decide⟩).st
shrincs_block callSecret_run_6 :=
  pathRun {} ShrincsMachine.signImage 7832 20 8940 (setup ⟨6, by decide⟩).st
shrincs_block callSecret_run_7 :=
  pathRun {} ShrincsMachine.signImage 7832 20 8940 (setup ⟨7, by decide⟩).st
shrincs_block callSecret_run_8 :=
  pathRun {} ShrincsMachine.signImage 7832 20 8940 (setup ⟨8, by decide⟩).st
shrincs_block callSecret_run_9 :=
  pathRun {} ShrincsMachine.signImage 7832 20 8940 (setup ⟨9, by decide⟩).st

def callSecret_results : List Result := [
  callSecret_run_0.res,
  callSecret_run_1.res,
  callSecret_run_2.res,
  callSecret_run_3.res,
  callSecret_run_4.res,
  callSecret_run_5.res,
  callSecret_run_6.res,
  callSecret_run_7.res,
  callSecret_run_8.res,
  callSecret_run_9.res]

def callSecret (depth : Fin 10) : Result :=
  callSecret_results.getD (depth.val) firstCall.res

theorem call_computed (depth : Fin 10) :
    pathRun {} ShrincsMachine.signImage 7832 20 8940 (setup depth).st = some (callSecret depth) := by
  fin_cases depth
  · exact callSecret_run_0
  · exact callSecret_run_1
  · exact callSecret_run_2
  · exact callSecret_run_3
  · exact callSecret_run_4
  · exact callSecret_run_5
  · exact callSecret_run_6
  · exact callSecret_run_7
  · exact callSecret_run_8
  · exact callSecret_run_9

theorem call_steps (s : MachineState) (depth : Fin 10) :
    Steps ShrincsMachine.signImage ((setup depth).toState s) 12 12 ((callSecret depth).toState s) := by
  fin_cases depth
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 8940 (setup 0).st (callSecret 0)
      (call_computed 0) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 8940 (setup 1).st (callSecret 1)
      (call_computed 1) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 8940 (setup 2).st (callSecret 2)
      (call_computed 2) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 8940 (setup 3).st (callSecret 3)
      (call_computed 3) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 8940 (setup 4).st (callSecret 4)
      (call_computed 4) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 8940 (setup 5).st (callSecret 5)
      (call_computed 5) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 8940 (setup 6).st (callSecret 6)
      (call_computed 6) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 8940 (setup 7).st (callSecret 7)
      (call_computed 7) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 8940 (setup 8).st (callSecret 8)
      (call_computed 8) ((Oblig.all_iff s []).mp True.intro)).1
  · exact (pathRun_sound {} ShrincsMachine.signImage 7832 s 20 8940 (setup 9).st (callSecret 9)
      (call_computed 9) ((Oblig.all_iff s []).mp True.intro)).1

private theorem helper_entry_eq (s : MachineState) (depth : Fin 10) (hp : s.pc = 7832)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (ShrincsSignSecretHelper.stack depth))
    (hr : s.getReg .x1 = 8988)
    (ha : s.getReg .x10 = BitVec.ofNat 64 (ShrincsSignSecretHelper.stack depth))
    (hi : s.getReg .x11 = 128) (hn : s.getReg .x12 = 16) (hd : s.getReg .x13 = 1) :
    (ShrincsSignSecretHelper.entry depth).toState s 7832 = s := by
  apply MachineState.ext' <;> try rfl
  · funext r; cases r <;> first | exact hsp.symm | exact hr.symm | exact ha.symm | exact hi.symm | exact hn.symm | exact hd.symm | rfl
  · exact hp.symm

theorem helper_entry (s : MachineState) (depth : Fin 10) :
    (ShrincsSignSecretHelper.entry depth).toState ((callSecret depth).toState s) 7832 =
      (callSecret depth).toState s := by
  apply helper_entry_eq <;> fin_cases depth <;> rfl

theorem execute_first_secret (s : MachineState) (depth : Fin 10) (fuel : Nat) :
    execute ShrincsMachine.signImage (fuel+823) ((entry depth 0).toState s 8512) = (do
      let answer ← OracleSpec.query (spec := HashSpec)
        (hashInput ((ShrincsSignSecretHelper.frame depth).toState ((callSecret depth).toState s)))
      (fun r : Execution => r.charge 1122 1) <$>
        execute ShrincsMachine.signImage fuel
          (ShrincsSignSecretHelper.returned depth ((callSecret depth).toState s) answer)) := by
  have hp : Steps ShrincsMachine.signImage ((entry depth 0).toState s 8512) 32 32
      ((callSecret depth).toState s) := (setup_steps s depth).trans (call_steps s depth)
  have he := ShrincsSignSecretHelper.execute_helper depth ((callSecret depth).toState s) fuel
  rw [helper_entry] at he
  rw [show fuel+823 = (fuel+791)+32 by omega, hp.execute, he]
  simp only [map_bind, Functor.map_map, charge_charge]

end ShrincsGolfCandidate.ShrincsSignLeafEntry
#print axioms ShrincsGolfCandidate.ShrincsSignLeafEntry.execute_first_secret
