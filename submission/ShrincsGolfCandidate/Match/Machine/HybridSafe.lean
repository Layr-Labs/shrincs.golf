import ShrincsGolfCandidate.Match.Machine.SgVmBoot

/-!
# Hybrid Bytecode VM Simulation Framework (`HybridSafe.lean`)

Provides:
- `PSteps image P`: `SafeSteps` whose every executed PC satisfies `P`;
- `ColdPC` / `ColdSteps := PSteps signImage ColdPC`: cold guest execution in `signImage`
  that stays outside `[0xfd0000, 0xe10000)` and avoids `sgHotTarget` and the 3 stub slots `{57, 58, 59}`;
- `symRun_psteps_sound`, `symRun_psteps_reloc`, `symRun_cold_sound`, `symRun_cold_reloc`;
- `emu_sg_stub_93`, `emu_sg_stub_94`, `emu_sg_stub_95` for the 3 patched `try_loop` call-stub slots;
- `HybRun`: direct simulation on `emuSignImage` parameterized by guest state `g` via `SgHostMatches`,
  composing cold VM execution (`ColdSteps`, cold `HASH` ECALL) with 1-way native hot calls
  (`emu_sg_nat_enter` + native `SimRun emuSignImage` at `1×` speed + `emu_sg_nat_exit`) and
  halting directly into `ExecSim (Riscv.execute emuSignImage CYCLE_LIMIT (emuSgInit sk msg)) ideal`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.HybridSafe

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm

set_option maxHeartbeats 800000

/-! ### Cold PC predicate for `signImage` -/

/-- Only guest slots in the following intervals can be used by cold execution.
    The proof checks all of these intervals against the decoded stream once.
    PR 898 port (unit D): every guest slot of unit A's image except the try-loop stubs 93..95 (hot 96), the hot
    slots outside cold code (222, 863, 943, 1014, 1094, 1361, 1699, 2711, 2854, 3291) and the `or`->`add` stub 2801;
    `SG_mt_boot` is 4161..4335 (inside 3836..4335). -/
def coldSlot (i : Nat) : Bool :=
  decide (i < 75) || decide (79 ≤ i ∧ i < 93) || decide (131 ≤ i ∧ i < 173) || decide (187 ≤ i ∧ i < 193) ||
  decide (195 ≤ i ∧ i < 202) || decide (956 ≤ i ∧ i < 962) || decide (1115 ≤ i ∧ i < 1283) || decide (1298 ≤ i ∧ i < 1318) ||
  decide (1343 ≤ i ∧ i < 1361) || decide (1444 ≤ i ∧ i < 1546) || decide (1563 ≤ i ∧ i < 1588) || decide (1610 ≤ i ∧ i < 1699) ||
  decide (1964 ≤ i ∧ i < 2247) || decide (2260 ≤ i ∧ i < 2308) || decide (2310 ≤ i ∧ i < 2396) || decide (2399 ≤ i ∧ i < 2415) ||
  decide (2416 ≤ i ∧ i < 2456) || decide (2458 ≤ i ∧ i < 2614) || decide (2615 ≤ i ∧ i < 2711) || decide (2791 ≤ i ∧ i < 2801) ||
  decide (2802 ≤ i ∧ i < 2804) || decide (2899 ≤ i ∧ i < 2950) || decide (3017 ≤ i ∧ i < 3040) || decide (3071 ≤ i ∧ i < 3122) ||
  decide (3401 ≤ i ∧ i < 3408) || decide (3836 ≤ i ∧ i < 4336)

private def slotsOk : Nat → List (Option Word) → Bool
  | _, [] => true
  | i, x :: xs => (!coldSlot i || x.isSome) && slotsOk (i+1) xs

private theorem slotsOk_lookup (xs : List (Option Word)) (i j : Nat) (h : slotsOk i xs = true)
    (hj : j < xs.length) (hc : coldSlot (i+j) = true) : ∃ u, xs[j]? = some (some u) := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons x xs ih =>
    rw [slotsOk, Bool.and_eq_true] at h
    cases j with
    | zero =>
      rw [Nat.add_zero] at hc
      cases x with
      | none => simp [hc] at h
      | some w => exact ⟨w, rfl⟩
    | succ j =>
      exact ih (i+1) j h.2 (by simp at hj; exact hj) (by rwa [show i+1+j = i+j.succ by omega])

set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
private theorem slots_ok : slotsOk 0 sgUopsOpt = true ∧ sgUopsOpt.length = 4336 := by decide +kernel

def coldPCBool (pc : Word) : Bool :=
  let n := pc.toNat
  let idx := (n - 0x1000) / 4
  decide (0x1000 ≤ n) && decide (n % 4 = 0) && decide (idx < 4336) &&
  decide (idx ≠ 93) && decide (idx ≠ 94) && decide (idx ≠ 95) && decide (idx ≠ 2002) && decide (idx ≠ 2801) &&
  (sgHotTarget idx).isNone &&
  coldSlot idx

def ColdPC (pc : Word) : Prop := coldPCBool pc = true

def coldRangeBool (pc : Word) (n : Nat) : Bool :=
  (List.range n).all fun j => coldPCBool (pc + BitVec.ofNat 64 (4 * j))

theorem coldRangeBool_spec {pc : Word} {n : Nat} (h : coldRangeBool pc n = true) :
    ∀ j < n, ColdPC (pc + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  exact List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem ColdPC.unpack {pc : Word} (h : ColdPC pc) :
    0x1000 ≤ pc.toNat ∧ pc.toNat % 4 = 0 ∧ (pc.toNat - 0x1000) / 4 < 4336 ∧
    ((pc.toNat - 0x1000) / 4 ≠ 93 ∧ (pc.toNat - 0x1000) / 4 ≠ 94 ∧
      (pc.toNat - 0x1000) / 4 ≠ 95 ∧ (pc.toNat - 0x1000) / 4 ≠ 2002 ∧ (pc.toNat - 0x1000) / 4 ≠ 2801) ∧
    (∃ u, sgUopsOpt[(pc.toNat - 0x1000) / 4]? = some (some u) ∧
      sgHotTarget ((pc.toNat - 0x1000) / 4) = none) := by
  unfold ColdPC coldPCBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h55⟩, h56⟩, h57⟩, h2002⟩, h2801⟩, hhot⟩, hu⟩ := h
  refine ⟨h1, h2, h3, ⟨h55, h56, h57, h2002, h2801⟩, ?_⟩
  obtain ⟨u, hu'⟩ := slotsOk_lookup sgUopsOpt 0 ((pc.toNat - 0x1000) / 4)
    slots_ok.1 (by rw [slots_ok.2]; exact h3) (by rw [Nat.zero_add]; exact hu)
  exact ⟨u, hu', hhot⟩

abbrev ColdSteps := PSteps signImage ColdPC

theorem symRun_cold_sound {cfg : Config} {code : List (BitVec 32)} {pc : Word} {fuel : Nat} {r : Result}
    (hrun : symRun cfg code pc fuel = some r)
    (hcode : CodeAt signImage pc code)
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligsSafe s)
    (hcs : symRunConstSafe cfg code pc fuel SymState.init = true := by decide)
    (hcold : coldRangeBool pc code.length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound hrun hcode (coldRangeBool_spec hcold) s hpc hobl hcs

theorem symRun_cold_reloc {cfg : Config} {sub : List (BitVec 32)} {pc : Word} {fuel : Nat} {r : Result}
    (hrun : symRun cfg sub 0x1000#64 fuel = some r)
    (hindep : allPcIndep sub = true)
    (hcode : CodeAt signImage pc sub)
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligsSafe s)
    (hcs : symRunConstSafe cfg sub 0x1000#64 fuel SymState.init = true := by decide)
    (hcold : coldRangeBool pc sub.length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.st.toState s (r.pc.eval s + (pc - 0x1000#64))) :=
  symRun_psteps_reloc hrun hindep hcode (coldRangeBool_spec hcold) s hpc hobl hcs

/-- Every `ColdSteps` sequence of `k` guest instructions emulates on `emuSignImage` in `≤ 29 * k` host steps
    and `≤ 30 * k` host cycles. -/
theorem ColdSteps.emulate_at {rb : Word} (hrb : validRegBase rb) {g g' : MachineState} {k cyc : Nat}
    (hcs : ColdSteps g k cyc g') :
    ∀ {h : MachineState}, SgHostMatchesAt rb h g →
      ∃ h' hk hc, hk ≤ 25 * k ∧ hc ≤ 27 * k ∧ Steps emuSignImage h hk hc h' ∧
        SgHostMatchesAt rb h' g' ∧
        (∀ r ∈ cbHostKeep, h'.getReg r = h.getReg r) ∧
        (∀ a : Word, ¬SafeWord a → (∀ r : Reg, a ≠ rb + BitVec.ofNat 64 (8 * sgSlot r)) →
          h'.getMem a = h.getMem a) := by
  induction hcs with
  | refl s =>
    intro h hm
    exact ⟨h, 0, 0, by omega, by omega, Steps.refl h, hm, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | @step s t u i k c hf hs hsafe hp _ ih =>
    intro h hm
    obtain ⟨_, _, _, hnostub, hcold⟩ := hp.unpack
    obtain ⟨h1, k1, c1, hk1, hc1, st1, hm1, hk_r1, hm_m1⟩ :=
      emu_sg_ordinary_step_at hrb hm hf hs hsafe hcold hnostub
    obtain ⟨h2, k2, c2, hk2, hc2, st2, hm2, hk_r2, hm_m2⟩ := ih hm1
    exact ⟨h2, k1 + k2, c1 + c2, by omega, by omega, st1.trans st2, hm2,
      fun r hr => (hk_r2 r hr).trans (hk_r1 r hr),
      fun a hns hnr => (hm_m2 a hns hnr).trans (hm_m1 a hns hnr)⟩

theorem ColdSteps.emulate {g g' : MachineState} {k cyc : Nat}
    (hcs : ColdSteps g k cyc g') :
    ∀ {h : MachineState}, SgHostMatches h g →
      ∃ h' hk hc, hk ≤ 29 * k ∧ hc ≤ 30 * k ∧ Steps emuSignImage h hk hc h' ∧ SgHostMatches h' g' := by
  intro h hm
  obtain ⟨h', hk, hc, h1, h2, st, hm', _, _⟩ := hcs.emulate_at (Or.inl rfl) hm
  exact ⟨h', hk, hc, by omega, by omega, st, hm'⟩

/-! ### Patched 3-instruction `try_loop` call stub (`idx = 55, 56, 57`) -/

/-- Stub slot 55 (`0x10dc`): `jal x1, +12` -> sets `x1 := 0x10e0`, `pc := 0x10e8` (`NAT_try_loop`). -/
theorem emu_sg_stub_93 {h g : MachineState} (hm : SgHostMatches h g) (hpc : g.pc = 0x1174#64) :
    ∃ h' k, k ≤ 27 ∧ Steps emuSignImage h k k h' ∧
      SgHostMatches h' ((g.setReg .x1 0x1178#64).setPC 0x1180#64) := by
  have hu : sgUopsOpt[93]? = some (some 0xffffffa40000f800#64) := by decide
  obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
          _, _, _, hd_t3, hd_t6, _, hd_mem⟩ :=
    sg_step_fetch_disp (Or.inl rfl) (rd := .x1) (rs1 := .x0) (rs2 := .x0) hm
      (by rw [hpc]; decide) (by decide) hu (by decide) (by decide) (by decide)
  have hd_pc' : hd.pc = SG_PV 119 := hd_pc.trans (by decide)
  have st_jal := sgVmBlk b_sg_h_jal (by decide) hd hd_pc' trivial
  set h1 := b_sg_h_jal.res.toState hd
  have h1_s2 : h1.getReg .x18 = 0x1180#64 := by
    change hd.getReg .x20 + hd.getReg .x31 = 0x1180#64
    rw [hd_s4, hd_t6]; decide
  have h1_a0 : h1.getReg .x10 = 0x1178#64 := by
    change hd.getReg .x18 = 0x1178#64; rw [hd_s2, hpc]; decide
  obtain ⟨h', kwb, hkwb, stwb, hm', _, _⟩ :=
    sg_step_vm_wb (Or.inl rfl) (h := h1) hm rfl hd_s0 hd_s1 h1_s2 hd_s4 h1_a0 hd_t3 hd_mem
  exact ⟨h', kd + 2 + kwb, by omega, (std.trans st_jal).trans stwb, hm'⟩

/-- Stub slot 56 (`0x10e0`): `beq x10, x0, +292` -> `0x1204` if `x10 = 0`, else `0x10e4`. -/
theorem emu_sg_stub_94 {h g : MachineState} (hm : SgHostMatches h g) (hpc : g.pc = 0x1178#64) :
    ∃ h' k, k ≤ 24 ∧ Steps emuSignImage h k k h' ∧
      SgHostMatches h' (g.setPC (if g.getReg .x10 = 0#64 then 0x130c#64 else 0x117c#64)) := by
  have hu : sgUopsOpt[94]? = some (some 0x00000190008800b4#64) := by decide
  obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
          _, hd_a0, hd_a1, hd_t3, hd_t6, _, hd_mem⟩ :=
    sg_step_fetch_disp (Or.inl rfl) (rd := .x0) (rs1 := .x10) (rs2 := .x0) hm
      (by rw [hpc]; decide) (by decide) hu (by decide) (by decide) (by decide)
  have hbase : sgUopBase 0x00000190008800b4#64 = 180 := by decide
  have huse : sgUopUseImm 0x00000190008800b4#64 = false := by decide
  rw [huse] at hd_a1; simp only [Bool.false_eq_true, ↓reduceIte] at hd_a1
  obtain ⟨hpc_br, hbrok⟩ := sg_branch_dispatch_ok 180 (by decide) (by decide) .eq (by decide)
  rw [hbase] at hd_pc; rw [hpc_br] at hd_pc
  obtain ⟨nb, hnb, stb⟩ := hbrok hd hd_pc
  rw [hd_a0, hd_a1] at stb
  have hx0 : g.getReg .x0 = 0#64 := rfl
  have hcmp : CmpOp.eval .eq (g.getReg .x10) (g.getReg .x0) = decide (g.getReg .x10 = 0#64) := by
    rw [hx0]; simp [CmpOp.eval]; rfl
  rw [hcmp] at stb
  by_cases hz : g.getReg .x10 = 0#64
  · simp only [hz, decide_true, ↓reduceIte] at stb ⊢
    obtain ⟨h', stt, hm', _, _⟩ := sg_step_vm_br_taken (h := hd.setPC SG_PC_VM_BR_TAKEN) hm rfl
      hd_s0 hd_s1 hd_s2 hd_s4 hd_t3 hd_t6 hd_mem
    have hpc_t : g.pc + (sgUopImm 0x00000190008800b4#64 + 4#64) = 0x130c#64 := by
      rw [hpc]; decide
    rw [hpc_t] at hm'
    exact ⟨h', kd + nb + 2, by omega, (std.trans stb).trans stt, hm'⟩
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at stb ⊢
    have hpc_nt : g.pc + 4#64 = 0x117c#64 := by rw [hpc]; decide
    refine ⟨hd.setPC SG_PC_VM_FETCH, kd + nb, by omega, std.trans stb, ?_⟩
    exact {
      pcH := rfl
      s0H := hd_s0
      s1H := hd_s1
      s2H := by change hd.getReg .x18 = 0x117c#64; rw [hd_s2, hpc_nt]
      s4H := hd_s4
      uopsH := fun i u hi hu' => by simpa [hd_mem] using hm.uopsH i u hi hu'
      regsH := fun r => by simpa [hd_mem] using hm.regsH r
      memH := fun a ha => by simpa [hd_mem] using hm.memH a ha
      cbZeroH := (hd_mem _).trans hm.cbZeroH }

/-- Stub slot 57 (`0x10e4`): `jal x0, +96` -> sets `pc := 0x1144` (attempt body). -/
theorem emu_sg_stub_95 {h g : MachineState} (hm : SgHostMatches h g) (hpc : g.pc = 0x117c#64) :
    ∃ h' k, k ≤ 27 ∧ Steps emuSignImage h k k h' ∧
      SgHostMatches h' (g.setPC 0x120c#64) := by
  have hu : sgUopsOpt[95]? = some (some 0x0000003000000000#64) := by decide
  obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
          _, _, _, hd_t3, hd_t6, _, hd_mem⟩ :=
    sg_step_fetch_disp (Or.inl rfl) (rd := .x0) (rs1 := .x0) (rs2 := .x0) hm
      (by rw [hpc]; decide) (by decide) hu (by decide) (by decide) (by decide)
  have hd_pc' : hd.pc = SG_PV 119 := hd_pc.trans (by decide)
  have st_jal := sgVmBlk b_sg_h_jal (by decide) hd hd_pc' trivial
  set h1 := b_sg_h_jal.res.toState hd
  have h1_s2 : h1.getReg .x18 = 0x120c#64 := by
    change hd.getReg .x20 + hd.getReg .x31 = 0x120c#64
    rw [hd_s4, hd_t6]; decide
  obtain ⟨h', kwb, hkwb, stwb, hm', _, _⟩ :=
    sg_step_vm_wb (Or.inl rfl) (h := h1) hm rfl hd_s0 hd_s1 h1_s2 hd_s4 hd_s2 hd_t3 hd_mem
  have hx0 : g.setReg .x0 (g.pc + 4#64) = g := by cases g; simp [MachineState.setReg]
  rw [hx0] at hm'
  exact ⟨h', kd + 2 + kwb, by omega, (std.trans st_jal).trans stwb, hm'⟩

/-- Stub slot 2002 (`0x2f48`): `jal x1, 0x436c` -> sets `x1 := 0x2f4c`, `pc := 0x436c`. -/
theorem emu_sg_stub_2002 {h g : MachineState} (hm : SgHostMatches h g) (hpc : g.pc = 0x2f48#64) :
    ∃ h' k, k ≤ 27 ∧ Steps emuSignImage h k k h' ∧
      SgHostMatches h' ((g.setReg .x1 0x2f4c#64).setPC 0x436c#64) := by
  have hu : sgUopsOpt[2002]? = some (some 0x000031900000f800#64) := by decide +kernel
  obtain ⟨hd, kd, hkd, std, hd_pc, hd_s0, hd_s1, hd_s2, hd_s4,
          _, _, _, hd_t3, hd_t6, _, hd_mem⟩ :=
    sg_step_fetch_disp (Or.inl rfl) (rd := .x1) (rs1 := .x0) (rs2 := .x0) hm
      (by rw [hpc]; decide) (by decide) hu (by decide) (by decide) (by decide)
  have hd_pc' : hd.pc = SG_PV 119 := hd_pc.trans (by decide)
  have st_jal := sgVmBlk b_sg_h_jal (by decide) hd hd_pc' trivial
  set h1 := b_sg_h_jal.res.toState hd
  have h1_s2 : h1.getReg .x18 = 0x436c#64 := by
    change hd.getReg .x20 + hd.getReg .x31 = 0x436c#64
    rw [hd_s4, hd_t6]; decide
  have h1_a0 : h1.getReg .x10 = 0x2f4c#64 := by
    change hd.getReg .x18 = 0x2f4c#64; rw [hd_s2, hpc]; decide
  obtain ⟨h', kwb, hkwb, stwb, hm', _, _⟩ :=
    sg_step_vm_wb (Or.inl rfl) (h := h1) hm rfl hd_s0 hd_s1 h1_s2 hd_s4 h1_a0 hd_t3 hd_mem
  exact ⟨h', kd + 2 + kwb, by omega, (std.trans st_jal).trans stwb, hm'⟩

/-! ### Direct Hybrid Simulation (`HybRun`) on `emuSignImage` -/

/-- Direct hybrid simulation of `emuSignImage` from any host state `h` matching guest state `g`.
    `M` bounds host steps; `c` in `P g' a c` is the **exact host `ExecCost`** on `emuSignImage`
    (so `c.cycles` is the true host cycle count, `c.blocks` is exact oracle blocks, etc.). -/
def HybRun (g : MachineState) {α : Type} (ideal : OracleComp HashSpec α)
    (M : Nat) (P : MachineState → α → ExecCost → Prop) : Prop :=
  ∀ h, SgHostMatches h g →
    SimRun emuSignImage h ideal M (fun h' a c => ∃ g', SgHostMatches h' g' ∧ P g' a c)

theorem HybRun.conseq {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α}
    {m₁ m₂ : Nat} {P₁ P₂ : MachineState → α → ExecCost → Prop}
    (hr : HybRun g ideal m₁ P₁) (hm : m₁ ≤ m₂)
    (himp : ∀ g' a c, P₁ g' a c → c.steps ≤ m₁ → P₂ g' a c) :
    HybRun g ideal m₂ P₂ := fun h hmatch =>
  (hr h hmatch).conseq hm fun h' a c ⟨g', hm', hp⟩ hst => ⟨g', hm', himp g' a c hp hst⟩

theorem HybRun.ret {g : MachineState} {α : Type} (a : α) :
    HybRun g (pure a) 0 (fun g' x c => g' = g ∧ x = a ∧ c = ⟨0, 0, 0, 0⟩) := fun h hm =>
  (SimRun.of_steps_val a (Steps.refl h)).conseq le_rfl fun _ _ _ ⟨h1, h2, h3⟩ _ =>
    ⟨g, h1 ▸ hm, rfl, h2, h3⟩

theorem HybRun.of_cold_steps_val {g g' : MachineState} {k cyc : Nat} {α : Type}
    (hcs : ColdSteps g k cyc g') (a : α) :
    HybRun g (pure a) (29 * k)
      (fun u x c => u = g' ∧ x = a ∧ c.steps ≤ 29 * k ∧ c.cycles ≤ 30 * k ∧ c.blocks = 0 ∧ c.calls = 0) :=
  fun h hm => by
    obtain ⟨h', hk, hc, hkle, hcle, st, hm'⟩ := hcs.emulate hm
    exact (SimRun.of_steps_val a st).conseq hkle fun h'' x c ⟨h1, h2, h3⟩ _ => by
      subst h1 h2 h3
      exact ⟨g', hm', rfl, rfl, hkle, hcle, rfl, rfl⟩

theorem HybRun.of_cold_steps {g g' : MachineState} {k cyc : Nat}
    (hcs : ColdSteps g k cyc g') :
    HybRun g (pure ()) (29 * k)
      (fun u _ c => u = g' ∧ c.steps ≤ 29 * k ∧ c.cycles ≤ 30 * k ∧ c.blocks = 0 ∧ c.calls = 0) :=
  (HybRun.of_cold_steps_val hcs ()).conseq le_rfl fun _ _ _ ⟨h1, _, h3, h4, h5, h6⟩ _ =>
    ⟨h1, h3, h4, h5, h6⟩

theorem HybRun.steps_then {g g' : MachineState} {k cyc m : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}
    (hcs : ColdSteps g k cyc g') (hr : HybRun g' ideal m P) :
    HybRun g ideal (29 * k + m)
      (fun u a c => ∃ (c0 c' : ExecCost), c0.steps ≤ 29 * k ∧ c0.cycles ≤ 30 * k ∧ c0.blocks = 0 ∧ c0.calls = 0 ∧
        P u a c' ∧ c'.steps ≤ m ∧ c = c0.add c') :=
  fun h hm => by
    obtain ⟨h1, hk, hc, hkle, hcle, st, hm1⟩ := hcs.emulate hm
    exact (SimRun.steps_then st (hr h1 hm1)).conseq (by omega) fun h' a c ⟨c', ⟨g'', hm'', hp⟩, hst', hc_eq⟩ _ =>
      ⟨g'', hm'', ⟨hk, hc, 0, 0⟩, c', hkle, hcle, rfl, rfl, hp, hst', hc_eq⟩

theorem HybRun.then_steps_var {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α}
    {m M : Nat} {P Q : MachineState → α → ExecCost → Prop}
    (hr : HybRun g ideal m P)
    (hs : ∀ g1 a c, P g1 a c → c.steps ≤ m →
      ∃ k cyc g2, k ≤ M ∧ ColdSteps g1 k cyc g2 ∧
        ∀ hk hc, hk ≤ 29 * k → hc ≤ 30 * k → Q g2 a (c.add ⟨hk, hc, 0, 0⟩)) :
    HybRun g ideal (m + 29 * M) Q :=
  fun h hm =>
    (hr h hm).then_steps_var (M := 29 * M) fun h1 a c ⟨g1, hm1, hp⟩ hst => by
      obtain ⟨k, cyc, g2, hkM, hcs, hq⟩ := hs g1 a c hp hst
      obtain ⟨h2, hk, hc, hkle, hcle, st, hm2⟩ := hcs.emulate hm1
      exact ⟨hk, hc, h2, by omega, st, g2, hm2, hq hk hc hkle hcle⟩

theorem HybRun.then_steps {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α}
    {m k cyc : Nat} {P : MachineState → α → ExecCost → Prop} {f : MachineState → MachineState}
    (hr : HybRun g ideal m P)
    (hs : ∀ g1 a c, P g1 a c → c.steps ≤ m → ColdSteps g1 k cyc (f g1)) :
    HybRun g ideal (m + 29 * k)
      (fun u a c => ∃ g1 c' hk hc, P g1 a c' ∧ c'.steps ≤ m ∧ u = f g1 ∧
        hk ≤ 29 * k ∧ hc ≤ 30 * k ∧ c = c'.add ⟨hk, hc, 0, 0⟩) :=
  hr.then_steps_var fun g1 a c hp hst =>
    ⟨k, cyc, f g1, le_rfl, hs g1 a c hp hst, fun hk hc hkle hcle => ⟨g1, c, hk, hc, hp, hst, rfl, hkle, hcle, rfl⟩⟩

theorem HybRun.bind {g : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : HybRun g ideal₁ m₁ P₁)
    (h₂ : ∀ g1 a c₁, P₁ g1 a c₁ → c₁.steps ≤ m₁ → HybRun g1 (ideal₂ a) m₂ (P₂ g1 a c₁)) :
    HybRun g (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ g1 a c₁ c₂, P₁ g1 a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ g1 a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) :=
  fun h hm => by
    refine ((h₁ h hm).bind (P₂ := fun h1 a c₁ h2 b c₂ =>
        ∃ g1, SgHostMatches h1 g1 ∧ P₁ g1 a c₁ ∧
          ∃ g2, SgHostMatches h2 g2 ∧ P₂ g1 a c₁ g2 b c₂)
      fun h1 a c₁ ⟨g1, hm1, hp1⟩ hst1 =>
        (h₂ g1 a c₁ hp1 hst1 h1 hm1).conseq le_rfl fun h2 b c₂ ⟨g2, hm2, hp2⟩ _ =>
          ⟨g1, hm1, hp1, g2, hm2, hp2⟩).conseq le_rfl ?_
    rintro h2 b c ⟨h1, a, c₁, c₂, _, hst1, ⟨g1, _, hp1, g2, hm2, hp2⟩, hst2, hc_eq⟩ _
    exact ⟨g2, hm2, g1, a, c₁, c₂, hp1, hst1, hp2, hst2, hc_eq⟩

theorem HybRun.bind_flat {g : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : HybRun g ideal₁ m₁ P₁)
    (h₂ : ∀ g1 a c₁, P₁ g1 a c₁ → c₁.steps ≤ m₁ → HybRun g1 (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    HybRun g (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl fun _ _ _ ⟨_, _, _, _, _, _, hq, _, hc⟩ _ => hc ▸ hq

theorem HybRun.map {g : MachineState} {α β : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hr : HybRun g ideal m P) (f : α → β) :
    HybRun g (f <$> ideal) m (fun u b c => ∃ a, P u a c ∧ b = f a) :=
  fun h hm => ((hr h hm).map f).conseq le_rfl fun _ _ _ ⟨a, ⟨g', hm', hp⟩, hfa⟩ _ => ⟨g', hm', a, hp, hfa⟩

/-- Cold guest `HASH` ECALL (`SafeHash g` + `ColdPC g.pc`): at most `26` host steps and `25 + 130 * q.blocks` host cycles. -/
theorem HybRun.of_hash {g : MachineState} {q : Query}
    (hf : fetch signImage g = some (.base .ECALL))
    (ht0 : g.getReg .x5 = 0#64)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g)
    (hcold : ColdPC g.pc)
    (hq : hashInput g = q) :
    HybRun g (hQuery q) 26
      (fun u a c => u = writeHash g a ∧ c.steps ≤ 26 ∧
        c.cycles ≤ 25 + ORACLE_QUERY_RISCV_CYCLES * q.blocks ∧ c.blocks = q.blocks ∧ c.calls = 1) :=
  fun h hm => by
    obtain ⟨_, _, _, hnostub, hcold_u⟩ := hcold.unpack
    obtain ⟨he, ke, hke, ste, hfe, hpe, hs0, hs1, hs2, hs4, h5, h10, h11, h12, hmem⟩ :=
      emu_sg_ecall_pre hm hf hcold_u hnostub
    obtain ⟨hv_he, hq_he⟩ := emu_sg_hash_input_eq hm h10 h11 h12 hmem hv hsafe
    have hsim_hash := SimRun.of_hash hfe (h5.trans ht0) hv_he (hq_he.trans hq)
    have h1 := SimRun.steps_then ste hsim_hash
    have h2 := h1.then_steps_var (M := 1) (Q := fun h' a c => ∃ g', SgHostMatches h' g' ∧
        g' = writeHash g a ∧ c.steps ≤ 26 ∧
        c.cycles ≤ 25 + ORACLE_QUERY_RISCV_CYCLES * q.blocks ∧ c.blocks = q.blocks ∧ c.calls = 1)
      fun hw a c ⟨c', ⟨hwr, hc'⟩, _, hc_eq⟩ _ => by
        subst hwr hc'
        obtain ⟨h', stp, hm'⟩ := emu_sg_hash_post a hm hpe hs0 hs1 hs2 hs4 h12 hmem hv hsafe
        exact ⟨1, 1, h', le_rfl, stp, writeHash g a, hm', rfl,
          by simp [hc_eq, ExecCost.add]; omega, by simp [hc_eq, ExecCost.add]; omega,
          by simp [hc_eq, ExecCost.add], by simp [hc_eq, ExecCost.add]⟩
    exact h2.conseq (by omega) fun _ _ _ h' _ => h'

/-- 1-way native hot call for any native `SimRun emuSignImage` (including `NAT_try_loop`, `SG_ms_search`, `run_chain`,
    `run_fold`, `hash_merge_m`, etc.) with explicit post-call guest state `g'` matching `emu_sg_nat_exit`. -/
theorem HybRun.of_nat_sim_raw {g : MachineState} {idx : Nat} {npc : Word}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < 4336)
    (hhot : sgHotTarget idx = some npc)
    (hnpc_al : npc &&& ~~~1#64 = npc)
    (hnat : ∀ h0 h_nat, SgHostMatches h0 g →
      h_nat.pc = npc →
      h_nat.getReg .x1  = SG_PC_NAT_RET →
      h_nat.getReg .x8  = 0xfce000#64 →
      h_nat.getReg .x9  = SG_VM_REGS →
      h_nat.getReg .x18 = g.pc + 4#64 →
      h_nat.getReg .x20 = SG_PC_HANDLERS_BASE →
      (∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r) →
      (∀ a, h_nat.getMem a = h0.getMem a) →
      SimRun emuSignImage h_nat ideal m (fun h_ret a c =>
        ∃ g',
          h_ret.pc = SG_PC_NAT_RET ∧
          h_ret.getReg .x8  = 0xfce000#64 ∧
          h_ret.getReg .x9  = SG_VM_REGS ∧
          h_ret.getReg .x20 = SG_PC_HANDLERS_BASE ∧
          (∀ (i : Nat) (u : Word), i < 4336 → sgUopsOpt[i]? = some (some u) →
            h_ret.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = u) ∧
          (∀ r : Reg, r ∉ natExitClob →
            h_ret.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)) = g'.getReg r) ∧
          (∀ r ∈ natExitClob, h_ret.getReg r = g'.getReg r) ∧
          g'.pc = (g'.getReg .x1) &&& ~~~1#64 ∧
          (∀ a : Word, SafeWord a → h_ret.getMem a = g'.getMem a) ∧
          h_ret.getMem SG_CB_REGS = 0#64 ∧
          (∀ ke, ke ≤ 42 → P g' a ((ExecCost.mk ke ke 0 0).add (c.add ⟨8, 8, 0, 0⟩))))) :
    HybRun g ideal (42 + m + 18) P :=
  fun h0 hm0 => by
    obtain ⟨h_nat, ke, hke, ste, hnpc, hx1, hs0, hs1, hs2, hs4, hregs, hmem⟩ :=
      emu_sg_nat_enter hm0 hpc_idx hidx hhot hnpc_al
    have hrun := hnat h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hmem
    have h1 := SimRun.steps_then ste hrun
    have h2 := h1.then_steps_var (M := 18) (Q := fun h' a c => ∃ g', SgHostMatches h' g' ∧ P g' a c)
      fun h_ret a c ⟨c', ⟨g', hr_pc, hr_s0, hr_s1, hr_s4,
        huops, hkeep, hclob, hgpc', hmsafe, hcb0, hp⟩, _, hc_eq⟩ _ => by
      obtain ⟨h', stx, hm'⟩ := emu_sg_nat_exit hm0 hr_pc hr_s0 hr_s1 hr_s4 huops hkeep hclob hgpc' hmsafe hcb0
      refine ⟨8, 8, h', by decide, stx, g', hm', ?_⟩
      have hassoc : ((ExecCost.mk ke ke 0 0).add c').add ⟨8, 8, 0, 0⟩ =
          (ExecCost.mk ke ke 0 0).add (c'.add ⟨8, 8, 0, 0⟩) := by
        simp [ExecCost.add, Nat.add_assoc]
      rw [hc_eq, hassoc]
      exact hp ke hke
    exact h2.conseq (by omega) fun _ _ _ h' _ => h'

/-- Guest state constructed from `g` after a standard native call (`clob ⊆ natExitClob`,
    preserving non-`natExitClob` guest registers and `[VM_LO, VM_HI)` memory). -/
def natPostGuest (g h_ret : MachineState) : MachineState :=
  { pc := (g.getReg .x1) &&& ~~~1#64
    regs := fun r => if r ∈ natExitClob then h_ret.getReg r else g.getReg r
    mem := fun a => if safeWordBool a then h_ret.getMem a else g.getMem a }

theorem natPostGuest_pc (g h_ret : MachineState) :
    (natPostGuest g h_ret).pc = (g.getReg .x1) &&& ~~~1#64 := rfl

theorem natPostGuest_getReg_clob {g h_ret : MachineState} {r : Reg} (hr : r ∈ natExitClob) :
    (natPostGuest g h_ret).getReg r = h_ret.getReg r := by
  have hne : r ≠ .x0 := by rintro rfl; simp [natExitClob] at hr
  simp [MachineState.getReg, natPostGuest, hr]

theorem natPostGuest_getReg_keep {g h_ret : MachineState} {r : Reg} (hr : r ∉ natExitClob) :
    (natPostGuest g h_ret).getReg r = g.getReg r := by
  by_cases hr0 : r = .x0
  · subst hr0; simp [MachineState.getReg]
  · simp [MachineState.getReg, natPostGuest, hr]

theorem natPostGuest_getMem_safe {g h_ret : MachineState} {a : Word} (ha : SafeWord a) :
    (natPostGuest g h_ret).getMem a = h_ret.getMem a := by
  simp [MachineState.getMem, natPostGuest, safeWordBool_iff.mpr ha]

theorem natPostGuest_getMem_unsafe {g h_ret : MachineState} {a : Word} (ha : ¬SafeWord a) :
    (natPostGuest g h_ret).getMem a = g.getMem a := by
  have hfalse : safeWordBool a = false := by
    cases hb : safeWordBool a
    · rfl
    · exact absurd (safeWordBool_iff.mp hb) ha
  simp [MachineState.getMem, natPostGuest, hfalse]

/-- Standard 1-way native hot call for any routine preserving `x8, x9, x19, x20` and `[VM_LO, VM_HI)` memory
    (covers all 14 non-`try_loop` hot native routines!). -/
theorem HybRun.of_nat_sim {g : MachineState} {idx : Nat} {npc : Word}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < 4336)
    (hhot : sgHotTarget idx = some npc)
    (hnpc_al : npc &&& ~~~1#64 = npc)
    (hnat : ∀ h0 h_nat, SgHostMatches h0 g →
      h_nat.pc = npc →
      h_nat.getReg .x1  = SG_PC_NAT_RET →
      h_nat.getReg .x8  = 0xfce000#64 →
      h_nat.getReg .x9  = SG_VM_REGS →
      h_nat.getReg .x18 = g.pc + 4#64 →
      h_nat.getReg .x20 = SG_PC_HANDLERS_BASE →
      (∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r) →
      (∀ a, h_nat.getMem a = h0.getMem a) →
      SimRun emuSignImage h_nat ideal m (fun h_ret a c =>
        h_ret.pc = SG_PC_NAT_RET ∧
        h_ret.getReg .x8  = 0xfce000#64 ∧
        h_ret.getReg .x9  = SG_VM_REGS ∧
        h_ret.getReg .x20 = SG_PC_HANDLERS_BASE ∧
        (∀ a : Word, ¬SafeWord a → h_ret.getMem a = h_nat.getMem a) ∧
        (∀ ke, ke ≤ 42 → P (natPostGuest g h_ret) a ((ExecCost.mk ke ke 0 0).add (c.add ⟨8, 8, 0, 0⟩))))) :
    HybRun g ideal (42 + m + 18) P :=
  HybRun.of_nat_sim_raw hpc_idx hidx hhot hnpc_al fun h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hmem =>
    (hnat h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hmem).conseq le_rfl
      fun h_ret a c ⟨hr_pc, hr_s0, hr_s1, hr_s4, hvm_mem, hp⟩ _ => by
        refine ⟨natPostGuest g h_ret, hr_pc, hr_s0, hr_s1, hr_s4, ?_, ?_, ?_, ?_, ?_, ?_, hp⟩
        · intro i u hi hu
          have hns : ¬SafeWord (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) := by
            unfold SafeWord VM_LO VM_HI SG_VM_UOPS
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hvm_mem _ hns, hmem]; exact hm0.uopsH i u hi hu
        · intro r hr
          have hns : ¬SafeWord (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)) := by
            have hlt : sgSlot r < 32 := by cases r <;> decide
            unfold SafeWord VM_LO VM_HI SG_VM_REGS
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hvm_mem _ hns, hmem, natPostGuest_getReg_keep hr]; exact hm0.regsH r
        · intro r hr; exact (natPostGuest_getReg_clob hr).symm
        · rw [natPostGuest_pc, natPostGuest_getReg_keep (by decide)]
        · intro a ha; exact (natPostGuest_getMem_safe ha).symm
        · have hns : ¬SafeWord SG_CB_REGS := by unfold SafeWord VM_LO VM_HI SG_CB_REGS; decide
          rw [hvm_mem _ hns, hmem]; exact hm0.cbZeroH

/-- Pure (zero-hash) 1-way native hot call for `Steps emuSignImage`. -/
theorem HybRun.of_nat_steps {g : MachineState} {idx : Nat} {npc : Word} {k cyc : Nat}
    {P : MachineState → ExecCost → Prop}
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < 4336)
    (hhot : sgHotTarget idx = some npc)
    (hnpc_al : npc &&& ~~~1#64 = npc)
    (hnat : ∀ h0 h_nat, SgHostMatches h0 g →
      h_nat.pc = npc →
      h_nat.getReg .x1  = SG_PC_NAT_RET →
      h_nat.getReg .x8  = 0xfce000#64 →
      h_nat.getReg .x9  = SG_VM_REGS →
      h_nat.getReg .x18 = g.pc + 4#64 →
      h_nat.getReg .x20 = SG_PC_HANDLERS_BASE →
      (∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r) →
      (∀ a, h_nat.getMem a = h0.getMem a) →
      ∃ h_ret k' cyc', k' ≤ k ∧ cyc' ≤ cyc ∧ Steps emuSignImage h_nat k' cyc' h_ret ∧
        h_ret.pc = SG_PC_NAT_RET ∧
        h_ret.getReg .x8  = 0xfce000#64 ∧
        h_ret.getReg .x9  = SG_VM_REGS ∧
        h_ret.getReg .x20 = SG_PC_HANDLERS_BASE ∧
        (∀ a : Word, ¬SafeWord a → h_ret.getMem a = h_nat.getMem a) ∧
        (∀ ke, ke ≤ 42 → P (natPostGuest g h_ret) ⟨ke + k' + 8, ke + cyc' + 8, 0, 0⟩)) :
    HybRun g (pure ()) (42 + k + 18) (fun g' _ c => P g' c) :=
  HybRun.of_nat_sim (P := fun g' _ c => P g' c) hpc_idx hidx hhot hnpc_al fun h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hmem => by
    obtain ⟨h_ret, k', cyc', hk', hcyc', st, hr_pc, hr_s0, hr_s1, hr_s4, hvm, hp⟩ :=
      hnat h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hmem
    exact (SimRun.of_steps st).conseq hk' fun h_r _ c ⟨h1, h2⟩ _ => by
      subst h1 h2
      exact ⟨hr_pc, hr_s0, hr_s1, hr_s4, hvm, fun ke hke => by
        simpa [ExecCost.add, Nat.add_assoc] using hp ke hke⟩

/-- `HybRun` wrappers for the 3 stub slots `57, 58, 59`. -/
theorem HybRun.of_stub_93 {g : MachineState} (hpc : g.pc = 0x1174#64) :
    HybRun g (pure ()) 27
      (fun u _ c => u = (g.setReg .x1 0x1178#64).setPC 0x1180#64 ∧
        c.steps ≤ 27 ∧ c.cycles ≤ 27 ∧ c.blocks = 0 ∧ c.calls = 0) :=
  fun h hm => by
    obtain ⟨h', k, hk, st, hm'⟩ := emu_sg_stub_93 hm hpc
    exact (SimRun.of_steps st).conseq hk fun h'' _ c ⟨h1, h2⟩ _ => by
      subst h1 h2; exact ⟨_, hm', rfl, hk, hk, rfl, rfl⟩

theorem HybRun.of_stub_94 {g : MachineState} (hpc : g.pc = 0x1178#64) :
    HybRun g (pure ()) 24
      (fun u _ c => u = g.setPC (if g.getReg .x10 = 0#64 then 0x130c#64 else 0x117c#64) ∧
        c.steps ≤ 24 ∧ c.cycles ≤ 24 ∧ c.blocks = 0 ∧ c.calls = 0) :=
  fun h hm => by
    obtain ⟨h', k, hk, st, hm'⟩ := emu_sg_stub_94 hm hpc
    exact (SimRun.of_steps st).conseq hk fun h'' _ c ⟨h1, h2⟩ _ => by
      subst h1 h2; exact ⟨_, hm', rfl, hk, hk, rfl, rfl⟩

theorem HybRun.of_stub_95 {g : MachineState} (hpc : g.pc = 0x117c#64) :
    HybRun g (pure ()) 27
      (fun u _ c => u = g.setPC 0x120c#64 ∧
        c.steps ≤ 27 ∧ c.cycles ≤ 27 ∧ c.blocks = 0 ∧ c.calls = 0) :=
  fun h hm => by
    obtain ⟨h', k, hk, st, hm'⟩ := emu_sg_stub_95 hm hpc
    exact (SimRun.of_steps st).conseq hk fun h'' _ c ⟨h1, h2⟩ _ => by
      subst h1 h2; exact ⟨_, hm', rfl, hk, hk, rfl, rfl⟩

theorem HybRun.of_stub_2002 {g : MachineState} (hpc : g.pc = 0x2f48#64) :
    HybRun g (pure ()) 27
      (fun u _ c => u = (g.setReg .x1 0x2f4c#64).setPC 0x436c#64 ∧
        c.steps ≤ 27 ∧ c.cycles ≤ 27 ∧ c.blocks = 0 ∧ c.calls = 0) :=
  fun h hm => by
    obtain ⟨h', k, hk, st, hm'⟩ := emu_sg_stub_2002 hm hpc
    exact (SimRun.of_steps st).conseq hk fun h'' _ c ⟨h1, h2⟩ _ => by
      subst h1 h2; exact ⟨_, hm', rfl, hk, hk, rfl, rfl⟩

/-- End-to-end boot + `HybRun` + cold `ECALL` halt -> `ExecSim` on `emuSignImage`! -/
theorem HybRun.halt_from_init {α : Type} {sk : SecretKey} {msg : Message}
    {ideal : OracleComp HashSpec α} {M : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {R : Execution → α → Nat → Nat → Prop}
    (hrun : HybRun (natSgInit sk msg) ideal M P)
    (hfuel : 6_000_000 + M + 25 ≤ CYCLE_LIMIT)
    (hhalt : ∀ g a c, P g a c → c.steps ≤ M →
      fetch signImage g = some (.base .ECALL) ∧
      ColdPC g.pc ∧
      g.getReg .x5 = 1#64 ∧
      ∀ (h_ec : MachineState) (k_boot ke : Nat),
        k_boot ≤ 6_000_000 → ke ≤ 24 →
        (∀ a : Word, SafeWord a → h_ec.getMem a = g.getMem a) →
        h_ec.getReg .x5 = 1#64 →
        h_ec.getReg .x10 = g.getReg .x10 →
        R { exit := if g.getReg .x10 = 0 then .success else .failure
            state := h_ec
            cycles := k_boot + c.cycles + ke + 1
            compressions := c.blocks } a c.blocks c.calls) :
    ExecSim R (Riscv.execute emuSignImage CYCLE_LIMIT (emuSgInit sk msg)) ideal := by
  obtain ⟨h_boot, k_boot, hk_boot, st_boot, hm_boot⟩ := sg_boot_unpack sk msg
  have h1 := SimRun.steps_then st_boot (hrun h_boot hm_boot)
  have h2 := h1.then_steps_var (M := 24) (Q := fun he a c =>
      fetch emuSignImage he = some (.base .ECALL) ∧
      he.getReg .x5 = 1#64 ∧
      R { exit := if he.getReg .x10 = 0 then .success else .failure
          state := he
          cycles := c.cycles + 1
          compressions := c.blocks } a c.blocks c.calls)
    fun h1s a c ⟨c', ⟨g, hm_g, hp⟩, hst', hc_eq⟩ _ => by
      obtain ⟨hf_ec, hcold, hx5, hR⟩ := hhalt g a c' hp hst'
      obtain ⟨_, _, _, hnostub, hcold_u⟩ := hcold.unpack
      obtain ⟨he, ke, hke, ste, hfe, _, _, _, _, _, h5, h10, _, _, hmem⟩ :=
        emu_sg_ecall_pre hm_g hf_ec hcold_u hnostub
      have hsafe_mem : ∀ w : Word, SafeWord w → he.getMem w = g.getMem w := fun w hw =>
        (hmem w).trans (hm_g.memH w hw)
      have hcyc : (c.add ⟨ke, ke, 0, 0⟩).cycles + 1 = k_boot + c'.cycles + ke + 1 := by
        simp only [hc_eq, ExecCost.add]
      have hbl : (c.add ⟨ke, ke, 0, 0⟩).blocks = c'.blocks := by simp [hc_eq, ExecCost.add]
      have hca : (c.add ⟨ke, ke, 0, 0⟩).calls = c'.calls := by simp [hc_eq, ExecCost.add]
      refine ⟨ke, ke, he, hke, ste, hfe, h5.trans hx5, ?_⟩
      rw [h10, hcyc, hbl, hca]
      exact hR he k_boot ke hk_boot hke hsafe_mem (h5.trans hx5) h10
  exact h2.halt (by omega) fun he a c h _ => h

/-! ### 1-Level Native → Cold-VM Callback Trampoline (`vm_cb` / `cb_exit`) -/

/-- Unpacked VM bytecode table present in host memory at `SG_VM_UOPS`. -/
def UopsAt (h : MachineState) : Prop :=
  ∀ (idx : Nat) (u : Word), idx < 4336 → sgUopsOpt[idx]? = some (some u) →
    h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) = u

/-- Initial cold-guest state constructed by `NAT_CODE_vm_cb` from native host state `h` at `entryPc`. -/
def cbGuestInitAt (h : MachineState) (entryPc : Word) : MachineState :=
  { pc := entryPc
    regs := fun r =>
      match r with
      | .x0 => 0#64
      | .x1 | .x2 | .x3 | .x4 | .x19 | .x21 | .x24 | .x25 | .x27 | .x28 | .x29 => h.getReg r
      | _ => h.getMem (SG_CB_REGS + BitVec.ofNat 64 (8 * sgSlot r))
    mem := h.mem }

abbrev cbGuestInit (h : MachineState) : MachineState := cbGuestInitAt h 0x3d4c#64

theorem cbGuestInitAt_pc (h : MachineState) (ep : Word) : (cbGuestInitAt h ep).pc = ep := rfl
theorem cbGuestInitAt_getMem (h : MachineState) (ep a : Word) : (cbGuestInitAt h ep).getMem a = h.getMem a := rfl
theorem cbGuestInitAt_getReg_arg (h : MachineState) (ep : Word) {r : Reg}
    (hr : r ∈ ([.x1, .x2, .x3, .x4, .x19, .x21, .x24, .x25, .x27, .x28, .x29] : List Reg)) :
    (cbGuestInitAt h ep).getReg r = h.getReg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

shrincs_block b_nat_cb_word  := symRun {} (NAT_CODE_vm_cb.take 3) NAT_PC_vm_cb_word 10
shrincs_block b_cb_save := symRun {} ((NAT_CODE_vm_cb.drop 3).take 1) NAT_PC_vm_cb_const 5
shrincs_block b_cb_tail := symRun {} ((NAT_CODE_vm_cb.drop 4).take 1) (NAT_PC_vm_cb_const + 4#64) 5
shrincs_block b_nat_cb_go    := symRun {} ((NAT_CODE_vm_cb.drop 5).take 21) NAT_PC_vm_cb_go 30

shrincs_block b_nat_cb_h69   := symRun {} (NAT_CODE_cb_exit.take 2) NAT_PC_cb_hit_a 10
shrincs_block b_nat_cb_h69_j := symRun {} ((NAT_CODE_cb_exit.drop 2).take 1) (NAT_PC_cb_hit_a + 8#64) 5
shrincs_block b_nat_cb_h82   := symRun {} ((NAT_CODE_cb_exit.drop 3).take 3) NAT_PC_cb_hit_b 10
shrincs_block b_nat_cb_h82_j := symRun {} ((NAT_CODE_cb_exit.drop 6).take 1) (NAT_PC_cb_hit_b + 12#64) 5
shrincs_block b_nat_cb_cret  := symRun {} ((NAT_CODE_cb_exit.drop 7).take 3) NAT_PC_cb_const_ret 10
shrincs_block b_nat_cb_cmn   := symRun {} ((NAT_CODE_cb_exit.drop 10).take 6) NAT_PC_cb_cmn 15

private theorem cb_ent_slice {off len : Nat} (ho : off + len ≤ 26) :
    CodeAt emuSignImage (NAT_PC_vm_cb_word + BitVec.ofNat 64 (4 * off)) ((NAT_CODE_vm_cb.drop off).take len) :=
  CodeAt.sub codeAt_NAT_vm_cb off len (by show off + len ≤ 26; omega)

private theorem cb_ex_slice {off len : Nat} (ho : off + len ≤ 16) :
    CodeAt emuSignImage (NAT_PC_cb_hit_a + BitVec.ofNat 64 (4 * off)) ((NAT_CODE_cb_exit.drop off).take len) :=
  CodeAt.sub codeAt_NAT_cb_exit off len (by show off + len ≤ 16; omega)

/-- Shared callback entry + cold execution up to a cold sentinel PC (`h2`, at `SG_PC_VM_FETCH`). -/
private theorem cb_enter_and_cold {h g1 : MachineState} {ep : Word} {k cyc : Nat}
    (hpre : (h.pc = NAT_PC_vm_cb_word ∧ ep = 0x3d4c#64))
    (huops : UopsAt h)
    (hcb0 : h.getMem SG_CB_REGS = 0#64)
    (hcs : ColdSteps (cbGuestInitAt h ep) k cyc g1) :
    ∃ h2 k2 c2, k2 ≤ 25 * k + 24 ∧ c2 ≤ 27 * k + 24 ∧
      Steps emuSignImage h k2 c2 h2 ∧
      SgHostMatchesAt SG_CB_REGS h2 g1 ∧
      (∀ r ∈ cbHostKeep, h2.getReg r = h.getReg r) ∧
      h2.getMem (SG_CB_REGS + 256#64) = h.getReg .x8 ∧
      h2.getMem (SG_CB_REGS + 272#64) = h.getReg .x18 ∧
      h2.getMem (SG_CB_REGS + 280#64) = h.getReg .x20 ∧
      (∀ a : Word, ¬SafeWord a → (a.toNat < 0xfd9208 ∨ 0xfd9320 ≤ a.toNat) → h2.getMem a = h.getMem a) := by
  -- Step 1: prefix sets `x5 := ep` and lands at `NAT_PC_vm_cb_go`
  have hpref : ∃ h0 k0, k0 ≤ 3 ∧ Steps emuSignImage h k0 k0 h0 ∧
      h0.pc = NAT_PC_vm_cb_go ∧ h0.getReg .x5 = ep ∧
      (∀ r : Reg, r ≠ .x5 → h0.getReg r = h.getReg r) ∧ (∀ a, h0.getMem a = h.getMem a) := by
    rcases hpre with ⟨hpc, rfl⟩
    · have st0 := symRun_sound b_nat_cb_word (cb_ent_slice (off := 0) (len := 3) (by decide)) h hpc trivial
      refine ⟨b_nat_cb_word.res.toState h, 3, le_rfl, st0,
        by simp only [Result.toState_pc, b_nat_cb_word.res, E.eval],
        by simp only [Result.toState_getReg, b_nat_cb_word.res, RegFile.get, E.eval],
        fun r hr => by cases r <;> first | exact absurd rfl hr | rfl, fun _ => rfl⟩
  obtain ⟨h0, k0, hk0, st0, h0_pc, h0_x5, h0_reg, h0_mem⟩ := hpref
  have st_go := symRun_sound b_nat_cb_go (cb_ent_slice (off := 5) (len := 21) (by decide)) h0 h0_pc (by
    simp only [Result.obligs, b_nat_cb_go.res, Oblig.all])
  set h1 := b_nat_cb_go.res.toState h0
  have h1_mem_eq : ∀ a : Word, h1.getMem a =
      if a = 0xfd92d8#64 then h.getReg .x29
      else if a = 0xfd9280#64 then h.getReg .x28
      else if a = 0xfd9250#64 then h.getReg .x27
      else if a = 0xfd9240#64 then h.getReg .x25
      else if a = 0xfd9238#64 then h.getReg .x24
      else if a = 0xfd9220#64 then h.getReg .x21
      else if a = 0xfd9210#64 then h.getReg .x19
      else if a = 0xfd9260#64 then h.getReg .x4
      else if a = 0xfd9258#64 then h.getReg .x3
      else if a = 0xfd92c0#64 then h.getReg .x2
      else if a = 0xfd92f8#64 then h.getReg .x1
      else if a = 0xfd9318#64 then h.getReg .x20
      else if a = 0xfd9310#64 then h.getReg .x18
      else if a = 0xfd9300#64 then h.getReg .x8
      else h.getMem a := fun a => by
    simp only [h1, Result.toState_getMem, b_nat_cb_go.res, memEval, Addr.eval, E.eval, BinOp.eval, RegFile.get,
      h0_mem, h0_reg .x29 (by decide), h0_reg .x28 (by decide), h0_reg .x27 (by decide),
      h0_reg .x25 (by decide), h0_reg .x24 (by decide), h0_reg .x21 (by decide), h0_reg .x19 (by decide),
      h0_reg .x4 (by decide), h0_reg .x3 (by decide), h0_reg .x2 (by decide), h0_reg .x1 (by decide),
      h0_reg .x20 (by decide), h0_reg .x18 (by decide), h0_reg .x8 (by decide)]
  have h1_mem_out : ∀ a : Word, (a.toNat < 0xfd9208 ∨ 0xfd9320 ≤ a.toNat) → h1.getMem a = h.getMem a := by
    intro a hout
    rw [h1_mem_eq]
    have hne : ∀ c : Word, 0xfd9208 ≤ c.toNat → c.toNat < 0xfd9320 → a ≠ c := fun c hlo hhi heq => by
      subst heq; omega
    simp only [
      hne 0xfd92d8#64 (by decide) (by decide), hne 0xfd9280#64 (by decide) (by decide),
      hne 0xfd9250#64 (by decide) (by decide), hne 0xfd9240#64 (by decide) (by decide),
      hne 0xfd9238#64 (by decide) (by decide), hne 0xfd9220#64 (by decide) (by decide),
      hne 0xfd9210#64 (by decide) (by decide), hne 0xfd9260#64 (by decide) (by decide),
      hne 0xfd9258#64 (by decide) (by decide), hne 0xfd92c0#64 (by decide) (by decide),
      hne 0xfd92f8#64 (by decide) (by decide), hne 0xfd9318#64 (by decide) (by decide),
      hne 0xfd9310#64 (by decide) (by decide), hne 0xfd9300#64 (by decide) (by decide),
      ↓reduceIte]
  have h1_keep : ∀ r ∈ cbHostKeep, h1.getReg r = h.getReg r := fun r hr => by
    simp only [cbHostKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (show h1.getReg _ = h0.getReg _ from rfl).trans (h0_reg _ (by decide))
  have hm1 : SgHostMatchesAt SG_CB_REGS h1 (cbGuestInitAt h ep) := {
    pcH := by simp only [h1, Result.toState_pc, b_nat_cb_go.res, E.eval]
    s0H := by simp only [h1, Result.toState_getReg, b_nat_cb_go.res, RegFile.get, E.eval]
    s1H := by simp only [h1, Result.toState_getReg, b_nat_cb_go.res, RegFile.get, E.eval]
    s2H := by simp only [h1, Result.toState_getReg, b_nat_cb_go.res, RegFile.get, E.eval, h0_x5, cbGuestInitAt]
    s4H := by simp only [h1, Result.toState_getReg, b_nat_cb_go.res, RegFile.get, E.eval]
    uopsH := fun idx u hi hu => by
      rw [h1_mem_out _ (Or.inl (by simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
      exact huops idx u hi hu
    regsH := fun r => by
      rw [h1_mem_eq]
      cases r <;> simp only [sgSlot, cbGuestInitAt, MachineState.getReg, SG_CB_REGS,
        show (0xfd9200#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0xfd9200#64 from rfl] <;>
        first | (simp; exact hcb0) | simp
    memH := fun a ha => h1_mem_out a (by unfold SafeWord VM_LO VM_HI at ha; omega)
    cbZeroH := (h1_mem_out SG_CB_REGS (Or.inl (by decide))).trans hcb0 }
  obtain ⟨h2, k2, c2, hk2, hc2, st_cold, hm2, h2_keep, h2_mem⟩ :=
    hcs.emulate_at (Or.inr rfl) hm1
  have hsave_not_reg : ∀ c : Word, 0xfd9300 ≤ c.toNat → c.toNat < 0xfd9320 →
      ∀ r : Reg, c ≠ SG_CB_REGS + BitVec.ofNat 64 (8 * sgSlot r) := by
    intro c hlo hhi r heq
    have hr32 : sgSlot r < 32 := by cases r <;> decide
    have ht := congrArg BitVec.toNat heq
    simp only [SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega
  have hsave_ns : ∀ c : Word, 0xfd9300 ≤ c.toNat → c.toNat < 0xfd9320 → ¬SafeWord c := by
    intro c hlo hhi hs; unfold SafeWord VM_LO VM_HI at hs; omega
  have h2_save8 : h2.getMem (SG_CB_REGS + 256#64) = h.getReg .x8 := by
    rw [h2_mem _ (hsave_ns _ (by decide) (by decide)) (hsave_not_reg _ (by decide) (by decide)),
      show SG_CB_REGS + 256#64 = 0xfd9300#64 from rfl, h1_mem_eq]; rfl
  have h2_save18 : h2.getMem (SG_CB_REGS + 272#64) = h.getReg .x18 := by
    rw [h2_mem _ (hsave_ns _ (by decide) (by decide)) (hsave_not_reg _ (by decide) (by decide)),
      show SG_CB_REGS + 272#64 = 0xfd9310#64 from rfl, h1_mem_eq]; rfl
  have h2_save20 : h2.getMem (SG_CB_REGS + 280#64) = h.getReg .x20 := by
    rw [h2_mem _ (hsave_ns _ (by decide) (by decide)) (hsave_not_reg _ (by decide) (by decide)),
      show SG_CB_REGS + 280#64 = 0xfd9318#64 from rfl, h1_mem_eq]; rfl
  have h2_out : ∀ a : Word, ¬SafeWord a → (a.toNat < 0xfd9208 ∨ 0xfd9320 ≤ a.toNat) →
      h2.getMem a = h.getMem a := by
    intro a hns hout
    by_cases ha0 : a = SG_CB_REGS
    · rw [ha0, hm2.cbZeroH, hcb0]
    · have hnr : ∀ r : Reg, a ≠ SG_CB_REGS + BitVec.ofNat 64 (8 * sgSlot r) := by
        intro r heq
        by_cases hr0 : r = .x0
        · subst hr0; exact ha0 (heq.trans (by decide))
        · have hr : 1 ≤ sgSlot r ∧ sgSlot r < 32 := by cases r <;> first | exact absurd rfl hr0 | decide
          have ht := congrArg BitVec.toNat heq
          simp only [SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega
      exact (h2_mem a hns hnr).trans (h1_mem_out a hout)
  exact ⟨h2, k0 + 21 + k2, k0 + 21 + c2, by omega, by omega,
    Steps.of_eq ((st0.trans st_go).trans st_cold) (by dsimp only [b_nat_cb_go.res]) (by dsimp only [b_nat_cb_go.res]),
    hm2, fun r hr => (h2_keep r hr).trans (h1_keep r hr), h2_save8, h2_save18, h2_save20, h2_out⟩

private theorem cb_cmn_step (s : MachineState) (g1 h : MachineState)
    (hpc : s.pc = NAT_PC_cb_cmn) (hs9 : s.getReg .x9 = SG_CB_REGS)
    (h21 : s.getMem (SG_CB_REGS + 32#64) = g1.getReg .x21)
    (h23 : s.getMem (SG_CB_REGS + 48#64) = g1.getReg .x23)
    (h8 : s.getMem (SG_CB_REGS + 256#64) = h.getReg .x8)
    (h20 : s.getMem (SG_CB_REGS + 280#64) = h.getReg .x20)
    (h9 : s.getMem (SG_CB_REGS + 208#64) = g1.getReg .x9) :
    ∃ t, Steps emuSignImage s 6 6 t ∧
      t.pc = s.getReg .x6 &&& ~~~1#64 ∧
      t.getReg .x8 = h.getReg .x8 ∧ t.getReg .x9 = g1.getReg .x9 ∧
      t.getReg .x20 = h.getReg .x20 ∧ t.getReg .x21 = g1.getReg .x21 ∧ t.getReg .x23 = g1.getReg .x23 ∧
      (∀ r : Reg, r ∉ ([.x8, .x9, .x20, .x21, .x23] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have st := symRun_sound b_nat_cb_cmn (cb_ex_slice (off := 10) (len := 6) (by decide)) s hpc (by
    simp only [Result.obligs, b_nat_cb_cmn.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs9, SG_CB_REGS]; decide)
  refine ⟨b_nat_cb_cmn.res.toState s, st, rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · change s.getMem (s.getReg .x9 + 256#64) = _; rw [hs9, h8]
  · change s.getMem (s.getReg .x9 + 208#64) = _; rw [hs9, h9]
  · change s.getMem (s.getReg .x9 + 280#64) = _; rw [hs9, h20]
  · change s.getMem (s.getReg .x9 + 32#64) = _; rw [hs9, h21]
  · change s.getMem (s.getReg .x9 + 48#64) = _; rw [hs9, h23]
  · intro r hr; cases r <;> first | rfl | (simp at hr)

/-- Leave the word callback at the entry to the constant setup. The guest return
    address becomes x1 so the existing native routine can return to its caller. -/
theorem cb_const_exit_bridge {h g1 : MachineState} {k cyc : Nat}
    (hpc : h.pc = NAT_PC_vm_cb_word)
    (huops : UopsAt h) (hcb0 : h.getMem SG_CB_REGS = 0#64)
    (hcs : ColdSteps (cbGuestInit h) k cyc g1) (hexit : g1.pc = 0x1ebc#64) :
    ∃ h4 k' c', k' ≤ 25 * k + 80 ∧ c' ≤ 27 * k + 80 ∧
      Steps emuSignImage h k' c' h4 ∧
      h4.pc = NAT_PC_u_const ∧ h4.getReg .x1 = g1.getReg .x1 ∧
      (∀ r ∈ ([.x2, .x3, .x4, .x9, .x21, .x23, .x24] : List Reg), h4.getReg r = g1.getReg r) ∧
      (∀ r ∈ ([.x8, .x18, .x19, .x20, .x22, .x25, .x26, .x27] : List Reg), h4.getReg r = h.getReg r) ∧
      (∀ a : Word, SafeWord a → h4.getMem a = g1.getMem a) ∧
      (∀ a : Word, ¬SafeWord a → (a.toNat < 0xfd9208 ∨ 0xfd9320 ≤ a.toNat) → h4.getMem a = h.getMem a) := by
  obtain ⟨h2, k2, c2, hk2, hc2, st2, hm2, h2_keep, h2_s8, h2_s18, h2_s20, h2_out⟩ :=
    cb_enter_and_cold ⟨hpc, rfl⟩ huops hcb0 hcs
  obtain ⟨h3, k3, hk3, st_nat, h3_pc, _, _, h3_s1, _, _, h3_ent, h3_keep, h3_mem⟩ :=
    emu_sg_nat_enter_at (Or.inr rfl) hm2 (idx := 943) (npc := NAT_PC_cb_const_ret)
      (by rw [hexit]; decide) (by decide) (by decide) (by decide)
  have st1 := symRun_sound b_nat_cb_cret (cb_ex_slice (off := 7) (len := 3) (by decide)) h3 h3_pc (by
    simp only [Result.obligs, b_nat_cb_cret.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h3_s1, SG_CB_REGS]; decide)
  have stJ := symRun_sound b_cb_save (cb_ent_slice (off := 3) (len := 1) (by decide)) (b_nat_cb_cret.res.toState h3) rfl trivial
  set ha := b_cb_save.res.toState (b_nat_cb_cret.res.toState h3)
  have ha_x18 : ha.getReg .x18 = h.getReg .x18 := by
    change h3.getMem (h3.getReg .x9 + 272#64) = _; rw [h3_s1, h3_mem, h2_s18]
  have ha_x1 : ha.getReg .x1 = g1.getReg .x1 := by
    change h3.getMem (h3.getReg .x9 + 248#64) = _; rw [h3_s1, h3_mem]; exact hm2.regsH .x1
  have ha_x6 : ha.getReg .x6 = NAT_PC_vm_cb_const + 4#64 := by
    simp only [ha, Result.toState_getReg, b_cb_save.res, RegFile.get, E.eval] <;> decide
  have ha_other : ∀ r : Reg, r ∉ ([.x1, .x6, .x18] : List Reg) → ha.getReg r = h3.getReg r := fun r hr => by
    cases r <;> first | rfl | (simp at hr)
  obtain ⟨hb, st_cmn, hb_pc, hb_8, hb_9, hb_20, hb_21, hb_23, hb_other, hb_mem⟩ :=
    cb_cmn_step ha g1 h rfl h3_s1
      ((h3_mem _).trans (hm2.regsH .x21)) ((h3_mem _).trans (hm2.regsH .x23))
      ((h3_mem _).trans h2_s8) ((h3_mem _).trans h2_s20) ((h3_mem _).trans (hm2.regsH .x9))
  have hb_pc' : hb.pc = NAT_PC_vm_cb_const + 4#64 := hb_pc.trans (by rw [ha_x6]; decide)
  have st3 := symRun_sound b_cb_tail (cb_ent_slice (off := 4) (len := 1) (by decide)) hb hb_pc' trivial
  set h4 := b_cb_tail.res.toState hb
  have h4_reg : ∀ r : Reg, h4.getReg r = hb.getReg r := fun r => by cases r <;> rfl
  refine ⟨h4, k2 + k3 + 3 + 1 + 6 + 1, c2 + k3 + 3 + 1 + 6 + 1, by omega, by omega,
    Steps.of_eq (((((st2.trans st_nat).trans st1).trans stJ).trans st_cmn).trans st3)
      (by dsimp only [b_nat_cb_cret.res, b_cb_save.res, b_cb_tail.res]) (by dsimp only [b_nat_cb_cret.res, b_cb_save.res, b_cb_tail.res]),
    by simp only [h4, Result.toState_pc, b_cb_tail.res, E.eval], by rw [h4_reg, hb_other _ (by decide), ha_x1], ?_, ?_,
    fun a hsf => ((hb_mem a).trans (h3_mem a)).trans (hm2.memH a hsf),
    fun a hns hout => ((hb_mem a).trans (h3_mem a)).trans (h2_out a hns hout)⟩
  · intro r hr
    rw [h4_reg]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hb_other _ (by decide), ha_other _ (by decide)]; exact h3_ent _ (by decide)
    · rw [hb_other _ (by decide), ha_other _ (by decide)]; exact h3_ent _ (by decide)
    · rw [hb_other _ (by decide), ha_other _ (by decide)]; exact h3_ent _ (by decide)
    · exact hb_9
    · exact hb_21
    · exact hb_23
    · rw [hb_other _ (by decide), ha_other _ (by decide)]; exact h3_ent _ (by decide)
  · intro r hr
    rw [h4_reg]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb_8
    · rw [hb_other _ (by decide)]; exact ha_x18
    · rw [hb_other _ (by decide), ha_other _ (by decide), h3_keep _ (by decide)]; exact h2_keep _ (by decide)
    · exact hb_20
    · rw [hb_other _ (by decide), ha_other _ (by decide), h3_keep _ (by decide)]; exact h2_keep _ (by decide)
    · rw [hb_other _ (by decide), ha_other _ (by decide), h3_keep _ (by decide)]; exact h2_keep _ (by decide)
    · rw [hb_other _ (by decide), ha_other _ (by decide), h3_keep _ (by decide)]; exact h2_keep _ (by decide)
    · rw [hb_other _ (by decide), ha_other _ (by decide), h3_keep _ (by decide)]; exact h2_keep _ (by decide)

/-- Callback bridge exiting at `ufP_cold` (`0x3184`) directly to `NAT_PC_u_stop + 24`. -/
theorem cb_ufp_exit_bridge {h g1 : MachineState} {k cyc : Nat}
    (hpc : h.pc = NAT_PC_vm_cb_word)
    (huops : UopsAt h) (hcb0 : h.getMem SG_CB_REGS = 0#64)
    (hcs : ColdSteps (cbGuestInit h) k cyc g1) (hexit : g1.pc = 0x3c98#64) :
    ∃ h3 k' c', k' ≤ 25 * k + 66 ∧ c' ≤ 27 * k + 66 ∧
      Steps emuSignImage h k' c' h3 ∧
      h3.pc = NAT_PC_u_fail ∧
      (∀ r ∈ ([.x2, .x3, .x4] : List Reg), h3.getReg r = g1.getReg r) ∧
      (∀ a : Word, SafeWord a → h3.getMem a = g1.getMem a) ∧
      (∀ a : Word, ¬SafeWord a → (a.toNat < 0xfd9208 ∨ 0xfd9320 ≤ a.toNat) → h3.getMem a = h.getMem a) := by
  obtain ⟨h2, k2, c2, hk2, hc2, st2, hm2, _, _, _, _, h2_out⟩ :=
    cb_enter_and_cold ⟨hpc, rfl⟩ huops hcb0 hcs
  obtain ⟨h3, k3, hk3, st_nat, h3_pc, _, _, _, _, _, h3_ent, _, h3_mem⟩ :=
    emu_sg_nat_enter_at (Or.inr rfl) hm2 (idx := 2854) (npc := NAT_PC_u_fail)
      (by rw [hexit]; decide) (by decide) (by decide) (by decide)
  refine ⟨h3, k2 + k3, c2 + k3, by omega, by omega, st2.trans st_nat, h3_pc, ?_,
    fun a hsf => (h3_mem a).trans (hm2.memH a hsf),
    fun a hns hout => (h3_mem a).trans (h2_out a hns hout)⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> exact h3_ent _ (by decide)

/-- Callback bridge exiting at `u_hit[20]` (`0x3344`, phase 1 → `0x148c#64`) via `cb_hit_69`. -/
theorem cb_hit69_exit_bridge {h g1 : MachineState} {k cyc : Nat}
    (hpc : h.pc = NAT_PC_vm_cb_word)
    (huops : UopsAt h) (hcb0 : h.getMem SG_CB_REGS = 0#64)
    (hcs : ColdSteps (cbGuestInit h) k cyc g1) (hexit : g1.pc = 0x3e08#64) :
    ∃ h4 k' c', k' ≤ 25 * k + 76 ∧ c' ≤ 27 * k + 76 ∧
      Steps emuSignImage h k' c' h4 ∧
      h4.pc = 0x148c#64 ∧
      (∀ r ∈ ([.x2, .x3, .x4, .x9, .x21, .x23, .x24] : List Reg), h4.getReg r = g1.getReg r) ∧
      (∀ r ∈ ([.x8, .x18, .x19, .x20, .x22, .x25, .x26, .x27] : List Reg), h4.getReg r = h.getReg r) ∧
      (∀ a : Word, SafeWord a → h4.getMem a = g1.getMem a) ∧
      (∀ a : Word, ¬SafeWord a → (a.toNat < 0xfd9208 ∨ 0xfd9320 ≤ a.toNat) → h4.getMem a = h.getMem a) := by
  obtain ⟨h2, k2, c2, hk2, hc2, st2, hm2, h2_keep, h2_s8, h2_s18, h2_s20, h2_out⟩ :=
    cb_enter_and_cold ⟨hpc, rfl⟩ huops hcb0 hcs
  obtain ⟨h3, k3, hk3, st_nat, h3_pc, _, _, h3_s1, _, _, h3_ent, h3_keep, h3_mem⟩ :=
    emu_sg_nat_enter_at (Or.inr rfl) hm2 (idx := 2946) (npc := NAT_PC_cb_hit_a)
      (by rw [hexit]; decide) (by decide) (by decide) (by decide)
  have st1 := symRun_sound b_nat_cb_h69 (cb_ex_slice (off := 0) (len := 2) (by decide)) h3 h3_pc (by
    simp only [Result.obligs, b_nat_cb_h69.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h3_s1, SG_CB_REGS]; decide)
  set ha := b_nat_cb_h69.res.toState h3
  have ha_x18 : ha.getReg .x18 = h.getReg .x18 := by
    change h3.getMem (h3.getReg .x9 + 272#64) = _; rw [h3_s1, h3_mem, h2_s18]
  have ha_x6 : ha.getReg .x6 = NAT_PC_cb_hit_a + 8#64 := by
    simp only [ha, Result.toState_getReg, b_nat_cb_h69.res, RegFile.get, E.eval]; decide
  have ha_other : ∀ r : Reg, r ∉ ([.x6, .x18] : List Reg) → ha.getReg r = h3.getReg r := fun r hr => by
    cases r <;> first | rfl | (simp at hr)
  obtain ⟨hb, st_cmn, hb_pc, hb_8, hb_9, hb_20, hb_21, hb_23, hb_other, hb_mem⟩ :=
    cb_cmn_step ha g1 h rfl h3_s1
      ((h3_mem _).trans (hm2.regsH .x21)) ((h3_mem _).trans (hm2.regsH .x23))
      ((h3_mem _).trans h2_s8) ((h3_mem _).trans h2_s20) ((h3_mem _).trans (hm2.regsH .x9))
  have hb_pc' : hb.pc = NAT_PC_cb_hit_a + 8#64 := hb_pc.trans (by rw [ha_x6]; decide)
  have st3 := symRun_sound b_nat_cb_h69_j (cb_ex_slice (off := 2) (len := 1) (by decide)) hb hb_pc' trivial
  set h4 := b_nat_cb_h69_j.res.toState hb
  have h4_reg : ∀ r : Reg, h4.getReg r = hb.getReg r := fun r => by cases r <;> rfl
  refine ⟨h4, k2 + k3 + 2 + 6 + 1, c2 + k3 + 2 + 6 + 1, by omega, by omega,
    Steps.of_eq ((((st2.trans st_nat).trans st1).trans st_cmn).trans st3)
      (by dsimp only [b_nat_cb_h69.res, b_nat_cb_h69_j.res]) (by dsimp only [b_nat_cb_h69.res, b_nat_cb_h69_j.res]),
    by simp only [h4, Result.toState_pc, b_nat_cb_h69_j.res, E.eval], ?_, ?_,
    fun a hsf => ((hb_mem a).trans (h3_mem a)).trans (hm2.memH a hsf),
    fun a hns hout => ((hb_mem a).trans (h3_mem a)).trans (h2_out a hns hout)⟩
  · intro r hr
    rw [h4_reg]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hb_other _ (by decide), ha_other _ (by decide)]; exact h3_ent _ (by decide)
    · rw [hb_other _ (by decide), ha_other _ (by decide)]; exact h3_ent _ (by decide)
    · rw [hb_other _ (by decide), ha_other _ (by decide)]; exact h3_ent _ (by decide)
    · exact hb_9
    · exact hb_21
    · exact hb_23
    · rw [hb_other _ (by decide), ha_other _ (by decide)]; exact h3_ent _ (by decide)
  · intro r hr
    rw [h4_reg]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb_8
    · rw [hb_other _ (by decide)]; exact ha_x18
    · rw [hb_other _ (by decide), ha_other _ (by decide), h3_keep _ (by decide)]; exact h2_keep _ (by decide)
    · exact hb_20
    · rw [hb_other _ (by decide), ha_other _ (by decide), h3_keep _ (by decide)]; exact h2_keep _ (by decide)
    · rw [hb_other _ (by decide), ha_other _ (by decide), h3_keep _ (by decide)]; exact h2_keep _ (by decide)
    · rw [hb_other _ (by decide), ha_other _ (by decide), h3_keep _ (by decide)]; exact h2_keep _ (by decide)
    · rw [hb_other _ (by decide), ha_other _ (by decide), h3_keep _ (by decide)]; exact h2_keep _ (by decide)

/-- Callback bridge exiting at `u_hit[23]` (`0x3350`, phase 2 → `0x14c0#64`) via `cb_hit_82`. -/
theorem cb_hit82_exit_bridge {h g1 : MachineState} {k cyc : Nat}
    (hpc : h.pc = NAT_PC_vm_cb_word)
    (huops : UopsAt h) (hcb0 : h.getMem SG_CB_REGS = 0#64)
    (hcs : ColdSteps (cbGuestInit h) k cyc g1) (hexit : g1.pc = 0x3e14#64) :
    ∃ h4 k' c', k' ≤ 25 * k + 76 ∧ c' ≤ 27 * k + 76 ∧
      Steps emuSignImage h k' c' h4 ∧
      h4.pc = 0x14c0#64 ∧
      (∀ r ∈ ([.x2, .x3, .x4, .x9, .x18, .x21, .x22, .x23, .x24] : List Reg), h4.getReg r = g1.getReg r) ∧
      (∀ r ∈ ([.x8, .x19, .x20, .x25, .x26, .x27] : List Reg), h4.getReg r = h.getReg r) ∧
      (∀ a : Word, SafeWord a → h4.getMem a = g1.getMem a) ∧
      (∀ a : Word, ¬SafeWord a → (a.toNat < 0xfd9208 ∨ 0xfd9320 ≤ a.toNat) → h4.getMem a = h.getMem a) := by
  obtain ⟨h2, k2, c2, hk2, hc2, st2, hm2, h2_keep, h2_s8, _, h2_s20, h2_out⟩ :=
    cb_enter_and_cold ⟨hpc, rfl⟩ huops hcb0 hcs
  obtain ⟨h3, k3, hk3, st_nat, h3_pc, _, _, h3_s1, _, _, h3_ent, h3_keep, h3_mem⟩ :=
    emu_sg_nat_enter_at (Or.inr rfl) hm2 (idx := 2949) (npc := NAT_PC_cb_hit_b)
      (by rw [hexit]; decide) (by decide) (by decide) (by decide)
  have st1 := symRun_sound b_nat_cb_h82 (cb_ex_slice (off := 3) (len := 3) (by decide)) h3 h3_pc (by
    simp only [Result.obligs, b_nat_cb_h82.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h3_s1, SG_CB_REGS]; decide)
  set ha := b_nat_cb_h82.res.toState h3
  have ha_x18 : ha.getReg .x18 = g1.getReg .x18 := by
    change h3.getMem (h3.getReg .x9 + 8#64) = _; rw [h3_s1, h3_mem]; exact hm2.regsH .x18
  have ha_x22 : ha.getReg .x22 = g1.getReg .x22 := by
    change h3.getMem (h3.getReg .x9 + 40#64) = _; rw [h3_s1, h3_mem]; exact hm2.regsH .x22
  have ha_x6 : ha.getReg .x6 = NAT_PC_cb_hit_b + 12#64 := by
    simp only [ha, Result.toState_getReg, b_nat_cb_h82.res, RegFile.get, E.eval]; decide
  have ha_other : ∀ r : Reg, r ∉ ([.x6, .x18, .x22] : List Reg) → ha.getReg r = h3.getReg r := fun r hr => by
    cases r <;> first | rfl | (simp at hr)
  obtain ⟨hb, st_cmn, hb_pc, hb_8, hb_9, hb_20, hb_21, hb_23, hb_other, hb_mem⟩ :=
    cb_cmn_step ha g1 h rfl h3_s1
      ((h3_mem _).trans (hm2.regsH .x21)) ((h3_mem _).trans (hm2.regsH .x23))
      ((h3_mem _).trans h2_s8) ((h3_mem _).trans h2_s20) ((h3_mem _).trans (hm2.regsH .x9))
  have hb_pc' : hb.pc = NAT_PC_cb_hit_b + 12#64 := hb_pc.trans (by rw [ha_x6]; decide)
  have st3 := symRun_sound b_nat_cb_h82_j (cb_ex_slice (off := 6) (len := 1) (by decide)) hb hb_pc' trivial
  set h4 := b_nat_cb_h82_j.res.toState hb
  have h4_reg : ∀ r : Reg, h4.getReg r = hb.getReg r := fun r => by cases r <;> rfl
  refine ⟨h4, k2 + k3 + 3 + 6 + 1, c2 + k3 + 3 + 6 + 1, by omega, by omega,
    Steps.of_eq ((((st2.trans st_nat).trans st1).trans st_cmn).trans st3)
      (by dsimp only [b_nat_cb_h82.res, b_nat_cb_h82_j.res]) (by dsimp only [b_nat_cb_h82.res, b_nat_cb_h82_j.res]),
    by simp only [h4, Result.toState_pc, b_nat_cb_h82_j.res, E.eval], ?_, ?_,
    fun a hsf => ((hb_mem a).trans (h3_mem a)).trans (hm2.memH a hsf),
    fun a hns hout => ((hb_mem a).trans (h3_mem a)).trans (h2_out a hns hout)⟩
  · intro r hr
    rw [h4_reg]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hb_other _ (by decide), ha_other _ (by decide)]; exact h3_ent _ (by decide)
    · rw [hb_other _ (by decide), ha_other _ (by decide)]; exact h3_ent _ (by decide)
    · rw [hb_other _ (by decide), ha_other _ (by decide)]; exact h3_ent _ (by decide)
    · exact hb_9
    · rw [hb_other _ (by decide)]; exact ha_x18
    · exact hb_21
    · rw [hb_other _ (by decide)]; exact ha_x22
    · exact hb_23
    · rw [hb_other _ (by decide), ha_other _ (by decide)]; exact h3_ent _ (by decide)
  · intro r hr
    rw [h4_reg]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb_8
    · rw [hb_other _ (by decide), ha_other _ (by decide), h3_keep _ (by decide)]; exact h2_keep _ (by decide)
    · exact hb_20
    · rw [hb_other _ (by decide), ha_other _ (by decide), h3_keep _ (by decide)]; exact h2_keep _ (by decide)
    · rw [hb_other _ (by decide), ha_other _ (by decide), h3_keep _ (by decide)]; exact h2_keep _ (by decide)
    · rw [hb_other _ (by decide), ha_other _ (by decide), h3_keep _ (by decide)]; exact h2_keep _ (by decide)

end ShrincsGolfCandidate.S2769.Machine.HybridSafe
