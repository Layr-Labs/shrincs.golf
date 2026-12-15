import ShrincsGolfCandidate.Match.Machine.HybridSafe

/-!
# Stub slot 2801 (`salt_tail[10]`, PC `0x3bc4`) and guest runs through it (unit PACK)

PR 898's `salt_tail[10]` is `or x21,x6,x5`. That `or` has no stream form, so the VM uop at slot 2801 is the one
for `add x21,x6,x5` (`sgStubWord 2801 = 0x00530ab3`), and `ColdPC` excludes the slot.

* `emu_sg_stub_2801`: the VM runs slot 2801 as `x21 := x6 + x5`.
* `PkSteps`: cold guest steps plus that slot, taken only where `x6 &&& x5 = 0`. There `x6 + x5 = x6 ||| x5`, so the VM
  result is the `or` that `signImage` executes.
* `PkSteps.emulate` (`≤ 29` host steps and `≤ 30` host cycles per guest step, as `ColdSteps.emulate`) and
  `HybRun.of_pk_steps` (as `HybRun.of_cold_steps`).
-/

namespace ShrincsGolfCandidate.S2769.Machine.PkStub

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe

private theorem wb_ne (s : MachineState) (v p : Word) {r : Reg} (hr : r ≠ .x10) :
    ((s.setReg .x10 v).setPC p).getReg r = s.getReg r := by
  cases r <;> first | exact absurd rfl hr | rfl

private theorem wb_eq (s : MachineState) (v p : Word) : ((s.setReg .x10 v).setPC p).getReg .x10 = v := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]

/-- The uop at slot 2801: `add`, `rd = x21`, `rs1 = x6`, `rs2 = x5`, no immediate. -/
theorem uop_2801 : sgUopsOpt[2801]? = some (some 0x0000000068702018#64) := by decide +kernel

/-- Stub slot 2801 (`0x3bc4`): the VM computes `x21 := x6 + x5` and goes on at `0x3bc8`. -/
theorem emu_sg_stub_2801 {h g : MachineState} (hm : SgHostMatches h g) (hpc : g.pc = 0x3bc4#64) :
    ∃ h' k c, k ≤ 25 ∧ c ≤ 27 ∧ Steps emuSignImage h k c h' ∧
      SgHostMatches h' ((g.setReg .x21 (g.getReg .x6 + g.getReg .x5)).setPC 0x3bc8#64) := by
  obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
          _, hd_a0, hd_a1, hd_t3, _, _, hd_mem⟩ :=
    sg_step_fetch_disp (Or.inl rfl) (rd := .x21) (rs1 := .x6) (rs2 := .x5) hm
      (by rw [hpc]; decide) (by decide) uop_2801 (by decide) (by decide) (by decide)
  have himm : sgUopUseImm (0x0000000068702018#64) = false := by decide
  rw [himm] at hd_a1
  simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
  have hb : sgUopBase (0x0000000068702018#64) = 24 := by decide
  obtain ⟨hpc_alu, cyc, hcyc, halu⟩ := sg_alu_dispatch_ok 24 (by decide) (by decide) .add rfl
  rw [hb, hpc_alu] at hd_pc
  have sta := sg_step_alu_op halu hd_pc
  rw [hd_a0, hd_a1] at sta
  set ha := (hd.setReg .x10 (BinOp.add.eval (g.getReg .x6) (g.getReg .x5))).setPC SG_PC_VM_WB
  obtain ⟨hf', kw, hkw, stw, hmf, _, _⟩ :=
    sg_step_vm_wb (Or.inl rfl) (h := ha) hm rfl
      ((wb_ne _ _ _ (by decide)).trans hd_s0)
      ((wb_ne _ _ _ (by decide)).trans hd_s1)
      ((wb_ne _ _ _ (by decide)).trans hd_s2)
      ((wb_ne _ _ _ (by decide)).trans hd_s4)
      (wb_eq _ _ _)
      ((wb_ne _ _ _ (by decide)).trans hd_t3) hd_mem
  have e : g.pc + 4#64 = 0x3bc8#64 := by rw [hpc]; decide
  rw [e] at hmf
  exact ⟨hf', kd + 2 + kw, kd + (cyc + 1) + kw, by omega, by omega, (std.trans sta).trans stw, hmf⟩

/-- The guest state after `or x21,x6,x5` at `0x3bc4`. -/
def stubNext (s : MachineState) : MachineState :=
  (s.setReg .x21 (s.getReg .x6 ||| s.getReg .x5)).setPC 0x3bc8#64

theorem stubNext_pc (s : MachineState) : (stubNext s).pc = 0x3bc8#64 := rfl
theorem stubNext_getMem (s : MachineState) (a : Word) : (stubNext s).getMem a = s.getMem a := rfl
theorem stubNext_x21 (s : MachineState) : (stubNext s).getReg .x21 = s.getReg .x6 ||| s.getReg .x5 := by
  unfold stubNext; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
theorem stubNext_getReg {r : Reg} (hr : r ≠ .x21) (s : MachineState) : (stubNext s).getReg r = s.getReg r := by
  cases r <;> first | exact absurd rfl hr | rfl

/-- Cold guest steps and the `or` at stub slot 2801 (only where its operands have disjoint bits). -/
inductive PkSteps : MachineState → Nat → Nat → MachineState → Prop where
  | cold {s t : MachineState} {k c : Nat} (h : ColdSteps s k c t) : PkSteps s k c t
  | stub {s : MachineState} (hpc : s.pc = 0x3bc4#64) (hd : s.getReg .x6 &&& s.getReg .x5 = 0#64) :
      PkSteps s 1 1 (stubNext s)
  | trans {s t u : MachineState} {k₁ c₁ k₂ c₂ : Nat} (h₁ : PkSteps s k₁ c₁ t) (h₂ : PkSteps t k₂ c₂ u) :
      PkSteps s (k₁ + k₂) (c₁ + c₂) u

theorem PkSteps.refl (s : MachineState) : PkSteps s 0 0 s := .cold (PSteps.refl s)

theorem PkSteps.of_eq {s t : MachineState} {k c k' c' : Nat} (h : PkSteps s k c t) (hk : k = k') (hc : c = c') :
    PkSteps s k' c' t := by subst hk hc; exact h

/-- Cold steps after a `PkSteps` run. -/
theorem PkSteps.tc {s t u : MachineState} {k₁ c₁ k₂ c₂ : Nat} (h₁ : PkSteps s k₁ c₁ t) (h₂ : ColdSteps t k₂ c₂ u) :
    PkSteps s (k₁ + k₂) (c₁ + c₂) u := .trans h₁ (.cold h₂)

/-- Cold steps before a `PkSteps` run. -/
theorem PkSteps.ct {s t u : MachineState} {k₁ c₁ k₂ c₂ : Nat} (h₁ : ColdSteps s k₁ c₁ t) (h₂ : PkSteps t k₂ c₂ u) :
    PkSteps s (k₁ + k₂) (c₁ + c₂) u := .trans (.cold h₁) h₂

/-- The VM runs every `PkSteps` sequence of `k` guest instructions in `≤ 29 * k` host steps and `≤ 30 * k` host cycles. -/
theorem PkSteps.emulate {g g' : MachineState} {k cyc : Nat} (hp : PkSteps g k cyc g') :
    ∀ {h : MachineState}, SgHostMatches h g →
      ∃ h' hk hc, hk ≤ 29 * k ∧ hc ≤ 30 * k ∧ Steps emuSignImage h hk hc h' ∧ SgHostMatches h' g' := by
  induction hp with
  | cold hcs => exact fun hm => hcs.emulate hm
  | @stub s hpc hd =>
    intro h hm
    obtain ⟨h', k, c, hk, hc, st, hm'⟩ := emu_sg_stub_2801 hm hpc
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ hd] at hm'
    exact ⟨h', k, c, by omega, by omega, st, hm'⟩
  | trans _ _ ih₁ ih₂ =>
    intro h hm
    obtain ⟨h1, k1, c1, hk1, hc1, st1, hm1⟩ := ih₁ hm
    obtain ⟨h2, k2, c2, hk2, hc2, st2, hm2⟩ := ih₂ hm1
    exact ⟨h2, k1 + k2, c1 + c2, by rw [Nat.mul_add]; omega, by rw [Nat.mul_add]; omega, st1.trans st2, hm2⟩

/-- `HybRun.of_cold_steps` for `PkSteps`. -/
theorem HybRun.of_pk_steps {g g' : MachineState} {k cyc : Nat} (hp : PkSteps g k cyc g') :
    HybRun g (pure ()) (29 * k)
      (fun u _ c => u = g' ∧ c.steps ≤ 29 * k ∧ c.cycles ≤ 30 * k ∧ c.blocks = 0 ∧ c.calls = 0) :=
  fun h hm => by
    obtain ⟨h', hk, hc, hkle, hcle, st, hm'⟩ := hp.emulate hm
    exact (SimRun.of_steps st).conseq hkle fun h'' _ c ⟨h1, h2⟩ _ => by
      subst h1 h2
      exact ⟨g', hm', rfl, hkle, hcle, rfl, rfl⟩

/-- `HybRun.steps_then` for `PkSteps`. -/
theorem HybRun.pk_steps_then {g g' : MachineState} {k cyc m : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}
    (hp : PkSteps g k cyc g') (hr : HybRun g' ideal m P) :
    HybRun g ideal (29 * k + m)
      (fun u a c => ∃ (c0 c' : ExecCost), c0.steps ≤ 29 * k ∧ c0.cycles ≤ 30 * k ∧ c0.blocks = 0 ∧ c0.calls = 0 ∧
        P u a c' ∧ c'.steps ≤ m ∧ c = c0.add c') :=
  fun h hm => by
    obtain ⟨h1, hk, hc, hkle, hcle, st, hm1⟩ := hp.emulate hm
    exact (SimRun.steps_then st (hr h1 hm1)).conseq (by omega) fun h' a c ⟨c', ⟨g'', hm'', hp⟩, hst', hc_eq⟩ _ =>
      ⟨g'', hm'', ⟨hk, hc, 0, 0⟩, c', hkle, hcle, rfl, rfl, hp, hst', hc_eq⟩

/-- At the stub the two operands are `x <<< d` and `y >>> (64 - d)`, which share no bit. -/
theorem shl_and_shr {x y : Word} {d : Nat} (hd : d ≤ 64) : (x <<< d) &&& (y >>> (64 - d)) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero]
  by_cases h : k < d
  · simp [h]
  · rw [BitVec.getLsbD_of_ge y (64 - d + k) (by omega)]; simp

end ShrincsGolfCandidate.S2769.Machine.PkStub
