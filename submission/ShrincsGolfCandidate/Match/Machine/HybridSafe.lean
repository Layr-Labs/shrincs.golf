-- PiHiker, modified 2026-12-15. Updated three jump witnesses and removed GP and TP from the callback return guarantee.
-- Based on @abhay, Layr-Labs/shrincs.golf PR 925,
-- 649d9f9df4ce746c269b46f653a196a5ae3f8326 (Apache-2.0).
-- Modified 2026-12-15 (third follow-up entry): the owner climb loop left the list of guest slots replaced by native code.
-- Modified 2026-12-15 (second follow-up entry): the seed row loop left the list of guest slots replaced by native code.
-- Modified 2026-12-15 (follow-up entry on PR 940): the unused 32-bit store handler and the dead boot store of the signer interpreter removed;
-- handler indices, native addresses and sizes updated.
import ShrincsGolfCandidate.Match.Machine.SgVmBoot

/-!
# Hybrid Bytecode VM Simulation Framework (`HybridSafe.lean`)

Provides:
- `ColdPC` / `ColdSteps := PSteps sgGuestImage ColdPC`: cold guest execution in `sgGuestImage`
  (`signCode ++ sgBootCode`, slots `0..4340`) that stays outside `[0xfd0000, 0xfe0000)` and avoids
  `sgHotTarget` and the 7 patched stub slots `{0, 93, 94, 95, 218, 219, 3568}`;
- `symRun_cold_sound`, `symRun_cold_guest_sound`, `symRun_cold_reloc`;
- All 7 patched stub lemmas (`emu_sg_stub_0/93/94/95/218/219/3568`);
- `HybRunAt rb` (generalized over `rb ∈ {SG_VM_REGS, SG_CB_REGS}`, with `HybRun := HybRunAt SG_VM_REGS`),
  supporting cold steps, cold `HASH` ECALLs, patched stubs, and 1-way native hot calls (`of_nat_sim`);
- Universal `vm_cb` callback bridges (`cb_ret_bridge`, `cb_exit69/82/102/346_bridge`) lifting
  `HybRunAt SG_CB_REGS` directly into `SimRun emuSignImage`!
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
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Cold PC predicate for `sgGuestImage` (`0..4340`) -/

def sgNotStubBool (idx : Nat) : Bool :=
  decide (idx ≠ 0) && decide (idx ≠ 93) && decide (idx ≠ 94) && decide (idx ≠ 95) &&
  decide (idx ≠ 3568)

theorem sgNotStubBool_iff (idx : Nat) : sgNotStubBool idx = true ↔ sgNotStub idx := by
  unfold sgNotStubBool sgNotStub
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

def coldPCBool (pc : Word) : Bool :=
  let n := pc.toNat
  let idx := (n - 0x1000) / 4
  decide (0x1000 ≤ n) && decide (n % 4 = 0) && decide (idx < 4341) &&
  sgNotStubBool idx &&
  (sgHotTarget idx).isNone &&
  match sgUopsOpt[idx]? with
  | some (some _) => true
  | _ => false

def ColdPC (pc : Word) : Prop := coldPCBool pc = true

/-- Exact 38 excluded `[lo, hi]` slot intervals (union of 5 stubs, 12 hot targets, and `none` slots). -/
private def sgExclIntervals : List (Nat × Nat) := [
  (0, 0), (75, 78), (93, 130), (173, 186), (193, 194), (198, 198), (202, 202),
  (205, 205), (222, 222), (723, 794), (865, 942), (962, 1013), (1068, 1078), (1094, 1114), (1283, 1297),
  (1318, 1342), (1393, 1443), (2184, 2184), (2247, 2259),
  (2308, 2309), (2396, 2398), (2415, 2415), (2418, 2419), (2456, 2457),
  (2614, 2614), (2762, 2788), (2804, 2853), (2862, 2898), (2950, 3016),
  (3040, 3070), (3293, 3295), (3387, 3392), (3410, 3411), (3423, 3427),
  (3439, 3443), (3455, 3459), (3471, 3475), (3567, 3568)
]

private def coldIdxOk (idx : Nat) : Bool :=
  decide (idx < 4341) && sgExclIntervals.all (fun p => decide (idx < p.1 ∨ p.2 < idx))

private def coldIntervalRange (idx0 n : Nat) : Bool :=
  let hi := idx0 + n
  decide (hi ≤ 4341) && sgExclIntervals.all (fun p => decide (hi ≤ p.1 ∨ p.2 < idx0))

private lemma coldIntervalRange_mem {idx0 n j : Nat} (h : coldIntervalRange idx0 n = true) (hj : j < n) :
    coldIdxOk (idx0 + j) = true := by
  unfold coldIntervalRange at h
  unfold coldIdxOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  refine ⟨by omega, fun p hp => ?_⟩
  rcases h.2 p hp with hlt | hgt
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private def checkColdSpan (idx : Nat) : Nat → List (Option (BitVec 64)) → Bool
  | 0, _ => true
  | k + 1, ou :: ous =>
    ((!coldIdxOk idx) || (sgNotStubBool idx && (sgHotTarget idx).isNone && ou.isSome)) &&
    checkColdSpan (idx + 1) k ous
  | _ + 1, [] => false

private lemma checkColdSpan_spec : ∀ k idx ous,
    checkColdSpan idx k ous = true →
    ∀ j < k, coldIdxOk (idx + j) = true →
      (sgNotStubBool (idx + j) = true ∧ (sgHotTarget (idx + j)).isNone = true ∧
        ∃ u, ous[j]? = some (some u))
  | 0, _, _, _, _, hj, _ => by omega
  | k + 1, idx, [], h, _, _, _ => by simp [checkColdSpan] at h
  | k + 1, idx, ou :: ous, h, j, hj, hok => by
    simp only [checkColdSpan, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [Nat.add_zero] at hok ⊢
      have h1 := h.1
      rw [hok] at h1
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
      cases ou with
      | none => simp at h1
      | some u => exact ⟨h1.1.1, h1.1.2, u, rfl⟩
    | succ j' =>
      have ih := checkColdSpan_spec k (idx + 1) ous h.2 j' (by omega)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hok)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private theorem checkCold_0  : checkColdSpan 0    256 (sgUopsOpt.drop 0)    = true := by decide +kernel
private theorem checkCold_1  : checkColdSpan 256  256 (sgUopsOpt.drop 256)  = true := by decide +kernel
private theorem checkCold_2  : checkColdSpan 512  256 (sgUopsOpt.drop 512)  = true := by decide +kernel
private theorem checkCold_3  : checkColdSpan 768  256 (sgUopsOpt.drop 768)  = true := by decide +kernel
private theorem checkCold_4  : checkColdSpan 1024 256 (sgUopsOpt.drop 1024) = true := by decide +kernel
private theorem checkCold_5  : checkColdSpan 1280 256 (sgUopsOpt.drop 1280) = true := by decide +kernel
private theorem checkCold_6  : checkColdSpan 1536 256 (sgUopsOpt.drop 1536) = true := by decide +kernel
private theorem checkCold_7  : checkColdSpan 1792 256 (sgUopsOpt.drop 1792) = true := by decide +kernel
private theorem checkCold_8  : checkColdSpan 2048 256 (sgUopsOpt.drop 2048) = true := by decide +kernel
private theorem checkCold_9  : checkColdSpan 2304 256 (sgUopsOpt.drop 2304) = true := by decide +kernel
private theorem checkCold_10 : checkColdSpan 2560 256 (sgUopsOpt.drop 2560) = true := by decide +kernel
private theorem checkCold_11 : checkColdSpan 2816 256 (sgUopsOpt.drop 2816) = true := by decide +kernel
private theorem checkCold_12 : checkColdSpan 3072 256 (sgUopsOpt.drop 3072) = true := by decide +kernel
private theorem checkCold_13 : checkColdSpan 3328 256 (sgUopsOpt.drop 3328) = true := by decide +kernel
private theorem checkCold_14 : checkColdSpan 3584 256 (sgUopsOpt.drop 3584) = true := by decide +kernel
private theorem checkCold_15 : checkColdSpan 3840 256 (sgUopsOpt.drop 3840) = true := by decide +kernel
private theorem checkCold_16 : checkColdSpan 4096 245 (sgUopsOpt.drop 4096) = true := by decide +kernel

private theorem coldIdxOk_sound {idx : Nat} (h : coldIdxOk idx = true) :
    idx < 4341 ∧ sgNotStubBool idx = true ∧ (sgHotTarget idx).isNone = true ∧
      ∃ u, sgUopsOpt[idx]? = some (some u) := by
  have hlt : idx < 4341 := by
    unfold coldIdxOk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  have runSpan : ∀ lo k, lo ≤ idx → idx < lo + k → checkColdSpan lo k (sgUopsOpt.drop lo) = true →
      sgNotStubBool idx = true ∧ (sgHotTarget idx).isNone = true ∧ ∃ u, sgUopsOpt[idx]? = some (some u) := by
    intro lo k hlo hhi hsp
    have hs := checkColdSpan_spec k lo (sgUopsOpt.drop lo) hsp (idx - lo) (by omega)
      (by rwa [show lo + (idx - lo) = idx by omega])
    rw [show lo + (idx - lo) = idx by omega, List.getElem?_drop, show lo + (idx - lo) = idx by omega] at hs
    exact hs
  refine ⟨hlt, ?_⟩
  by_cases h0 : idx < 256
  · exact runSpan 0 256 (by omega) (by omega) checkCold_0
  by_cases h1 : idx < 512
  · exact runSpan 256 256 (by omega) (by omega) checkCold_1
  by_cases h2 : idx < 768
  · exact runSpan 512 256 (by omega) (by omega) checkCold_2
  by_cases h3 : idx < 1024
  · exact runSpan 768 256 (by omega) (by omega) checkCold_3
  by_cases h4 : idx < 1280
  · exact runSpan 1024 256 (by omega) (by omega) checkCold_4
  by_cases h5 : idx < 1536
  · exact runSpan 1280 256 (by omega) (by omega) checkCold_5
  by_cases h6 : idx < 1792
  · exact runSpan 1536 256 (by omega) (by omega) checkCold_6
  by_cases h7 : idx < 2048
  · exact runSpan 1792 256 (by omega) (by omega) checkCold_7
  by_cases h8 : idx < 2304
  · exact runSpan 2048 256 (by omega) (by omega) checkCold_8
  by_cases h9 : idx < 2560
  · exact runSpan 2304 256 (by omega) (by omega) checkCold_9
  by_cases h10 : idx < 2816
  · exact runSpan 2560 256 (by omega) (by omega) checkCold_10
  by_cases h11 : idx < 3072
  · exact runSpan 2816 256 (by omega) (by omega) checkCold_11
  by_cases h12 : idx < 3328
  · exact runSpan 3072 256 (by omega) (by omega) checkCold_12
  by_cases h13 : idx < 3584
  · exact runSpan 3328 256 (by omega) (by omega) checkCold_13
  by_cases h14 : idx < 3840
  · exact runSpan 3584 256 (by omega) (by omega) checkCold_14
  by_cases h15 : idx < 4096
  · exact runSpan 3840 256 (by omega) (by omega) checkCold_15
  exact runSpan 4096 245 (by omega) (by omega) checkCold_16

def coldRangeFast (pc : Word) (n : Nat) : Bool :=
  let base := pc.toNat
  let idx0 := (base - 0x1000) / 4
  decide (0x1000 ≤ base) && decide (base % 4 = 0) && coldIntervalRange idx0 n

theorem coldRangeFast_spec {pc : Word} {n : Nat} (h : coldRangeFast pc n = true) :
    ∀ j < n, ColdPC (pc + BitVec.ofNat 64 (4 * j)) := by
  intro j hj
  unfold coldRangeFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlo, hmod⟩, hrange⟩ := h
  set idx0 := (pc.toNat - 0x1000) / 4
  have hok := coldIntervalRange_mem hrange hj
  obtain ⟨hlt, hns, hhot, u, hu⟩ := coldIdxOk_sound hok
  have hpc : pc.toNat = 0x1000 + 4 * idx0 := by omega
  have hpcj : (pc + BitVec.ofNat 64 (4 * j)).toNat = 0x1000 + 4 * (idx0 + j) := by
    rw [BitVec.toNat_add, hpc, BitVec.toNat_ofNat]
    have : 4 * j < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
    omega
  have hidx : (0x1000 + 4 * (idx0 + j) - 0x1000) / 4 = idx0 + j := by omega
  unfold ColdPC coldPCBool
  dsimp only
  rw [hpcj, hidx]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨by omega, by omega⟩, hlt⟩, hns⟩, hhot⟩, ?_⟩
  rw [hu]

def coldRangeBool (pc : Word) (n : Nat) : Bool := coldRangeFast pc n

theorem coldRangeBool_spec {pc : Word} {n : Nat} (h : coldRangeBool pc n = true) :
    ∀ j < n, ColdPC (pc + BitVec.ofNat 64 (4 * j)) :=
  coldRangeFast_spec h

theorem ColdPC.unpack {pc : Word} (h : ColdPC pc) :
    0x1000 ≤ pc.toNat ∧ pc.toNat % 4 = 0 ∧ (pc.toNat - 0x1000) / 4 < 4341 ∧
    sgNotStub ((pc.toNat - 0x1000) / 4) ∧
    (∃ u, sgUopsOpt[(pc.toNat - 0x1000) / 4]? = some (some u) ∧
      sgHotTarget ((pc.toNat - 0x1000) / 4) = none) := by
  unfold ColdPC coldPCBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hns⟩, hhot⟩, hu⟩ := h
  refine ⟨h1, h2, h3, (sgNotStubBool_iff _).mp hns, ?_⟩
  cases hget : sgUopsOpt[(pc.toNat - 0x1000) / 4]? with
  | none => simp [hget] at hu
  | some ou =>
    cases ou with
    | none => simp [hget] at hu
    | some u => exact ⟨u, rfl, hhot⟩

abbrev ColdSteps := PSteps sgGuestImage ColdPC

theorem codeAt_sgGuest_of_sign {pc : Word} {code : List (BitVec 32)}
    (h : CodeAt signImage pc code) : CodeAt sgGuestImage pc code := by
  obtain ⟨hlo, hmod, hlen, hpfx⟩ := h
  refine ⟨hlo, hmod, hlen, ?_⟩
  change code <+: (signCode ++ sgBootCode).drop ((pc.toNat - 0x1000) / 4)
  by_cases hk : (pc.toNat - 0x1000) / 4 ≤ signCode.length
  · rw [List.drop_append_of_le_length hk]
    exact hpfx.trans (List.prefix_append _ _)
  · have hnil : signCode.drop ((pc.toNat - 0x1000) / 4) = [] := List.drop_eq_nil_of_le (by omega)
    rw [show signImage.code = signCode from rfl, hnil] at hpfx
    have hce : code = [] := List.prefix_nil.mp hpfx
    rw [hce]; exact List.nil_prefix

theorem ColdSteps.of_sign {g g' : MachineState} {k cyc : Nat}
    (h : PSteps signImage ColdPC g k cyc g') : ColdSteps g k cyc g' := by
  induction h with
  | refl s => exact PSteps.refl s
  | step hf hs hsafe hp _ ih =>
    exact PSteps.step (fetch_sgGuestImage_of_signImage hf) hs hsafe hp ih

theorem symRun_cold_sound {cfg : Config} {code : List (BitVec 32)} {pc : Word} {fuel : Nat} {r : Result}
    (hrun : symRun cfg code pc fuel = some r)
    (hcode : CodeAt signImage pc code)
    (s : MachineState) (hpc : s.pc = pc) (hobl : r.obligsSafe s)
    (hcs : symRunConstSafe cfg code pc fuel SymState.init = true := by decide)
    (hcold : coldRangeBool pc code.length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound hrun (codeAt_sgGuest_of_sign hcode) (coldRangeBool_spec hcold) s hpc hobl hcs

theorem symRun_cold_guest_sound {cfg : Config} {code : List (BitVec 32)} {pc : Word} {fuel : Nat} {r : Result}
    (hrun : symRun cfg code pc fuel = some r)
    (hcode : CodeAt sgGuestImage pc code)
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
  symRun_psteps_reloc hrun hindep (codeAt_sgGuest_of_sign hcode) (coldRangeBool_spec hcold) s hpc hobl hcs

/-- Every `ColdSteps` sequence of `k` guest instructions (`cyc` guest cycles) emulates on `emuSignImage`
    in `≤ 21 * k` host steps and `≤ 20 * k + cyc` host cycles. -/
theorem ColdSteps.emulate_at {rb : Word} (hrb : validRegBase rb) {g g' : MachineState} {k cyc : Nat}
    (hcs : ColdSteps g k cyc g') :
    ∀ {h : MachineState}, SgHostMatchesAt rb h g →
      ∃ h' hk hc, hk ≤ 21 * k ∧ hc ≤ 20 * k + cyc ∧ Steps emuSignImage h hk hc h' ∧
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
      ∃ h' hk hc, hk ≤ 21 * k ∧ hc ≤ 20 * k + cyc ∧ Steps emuSignImage h hk hc h' ∧ SgHostMatches h' g' := by
  intro h hm
  obtain ⟨h', hk, hc, h1, h2, st, hm', _, _⟩ := hcs.emulate_at (Or.inl rfl) hm
  exact ⟨h', hk, hc, by omega, by omega, st, hm'⟩

/-! ### Patched stub steps (all 7 slots via `emu_sg_word_step_at`!) -/

theorem emu_sg_stub_0 {h g : MachineState} (hm : SgHostMatches h g) (hpc : g.pc = 0x1000#64) :
    ∃ h' k c, k ≤ 21 ∧ c ≤ 21 ∧ Steps emuSignImage h k c h' ∧
      SgHostMatches h' (g.setPC 0x5104#64) ∧
      (∀ r ∈ cbHostKeep, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, ¬SafeWord a → (∀ r : Reg, a ≠ SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)) →
        h'.getMem a = h.getMem a) := by
  have hs : ordinaryStep g (.base (.JAL .x0 16644#21)) = some (g.setPC 0x5104#64) := by
    rw [classify_sound (m := .jal .x0 (signExtend21 16644#21)) rfl g]
    simp only [Micro.exec, hpc, MachineState.setReg, Option.some.injEq]
    exact congrArg g.setPC (by decide)
  obtain ⟨h', k, c, hk, hc, st, hm', hkp, hmem⟩ :=
    emu_sg_word_step_at (Or.inl rfl) hm (idx := 0) (by rw [hpc]; decide) (by rw [hpc]; decide) (by decide)
      (by rw [show sgStubWord 0 _ = 0x1040406f#32 from rfl]; rfl) hs
      (by simp [SafeInstr, memAccess]) ⟨0x00008200000000a0#64, by decide, by decide⟩
  exact ⟨h', k, c, hk, by simpa [instructionCycles] using hc, st, hm', hkp, hmem⟩

theorem emu_sg_stub_93 {h g : MachineState} (hm : SgHostMatches h g) (hpc : g.pc = 0x1174#64) :
    ∃ h' k c, k ≤ 21 ∧ c ≤ 21 ∧ Steps emuSignImage h k c h' ∧
      SgHostMatches h' ((g.setReg .x1 0x1178#64).setPC 0x1180#64) ∧
      (∀ r ∈ cbHostKeep, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, ¬SafeWord a → (∀ r : Reg, a ≠ SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)) →
        h'.getMem a = h.getMem a) := by
  have hs : ordinaryStep g (.base (.JAL .x1 12#21)) = some ((g.setReg .x1 0x1178#64).setPC 0x1180#64) := by
    rw [classify_sound (m := .jal .x1 (signExtend21 12#21)) rfl g]
    simp only [Micro.exec, hpc, Option.some.injEq]
    rw [show (0x1174#64 : Word) + 4 = 0x1178#64 from by decide,
        show (0x1174#64 : Word) + signExtend21 12#21 = 0x1180#64 from by decide]
  obtain ⟨h', k, c, hk, hc, st, hm', hkp, hmem⟩ :=
    emu_sg_word_step_at (Or.inl rfl) hm (idx := 93) (by rw [hpc]; decide) (by rw [hpc]; decide) (by decide)
      (by rw [show sgStubWord 93 _ = 0x00c000ef#32 from rfl]; rfl) hs
      (by simp [SafeInstr, memAccess]) ⟨0xffffc30000006801#64, by decide, by decide⟩
  exact ⟨h', k, c, hk, by simpa [instructionCycles] using hc, st, hm', hkp, hmem⟩

theorem emu_sg_stub_94 {h g : MachineState} (hm : SgHostMatches h g) (hpc : g.pc = 0x1178#64) :
    ∃ h' k c, k ≤ 21 ∧ c ≤ 21 ∧ Steps emuSignImage h k c h' ∧
      SgHostMatches h' (g.setPC (if g.getReg .x10 = 0#64 then 0x130c#64 else 0x117c#64)) ∧
      (∀ r ∈ cbHostKeep, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, ¬SafeWord a → (∀ r : Reg, a ≠ SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)) →
        h'.getMem a = h.getMem a) := by
  have hs : ordinaryStep g (.base (.BEQ .x10 .x0 404#13)) =
      some (g.setPC (if g.getReg .x10 = 0#64 then 0x130c#64 else 0x117c#64)) := by
    rw [classify_sound (m := .branch .eq .x10 .x0 (signExtend13 404#13)) rfl g]
    have hx0 : g.getReg .x0 = 0#64 := rfl
    simp only [Micro.exec, CmpOp.eval, hx0, hpc, beq_iff_eq, Option.some.injEq]
    split <;> exact congrArg g.setPC (by decide)
  obtain ⟨h', k, c, hk, hc, st, hm', hkp, hmem⟩ :=
    emu_sg_word_step_at (Or.inl rfl) hm (idx := 94) (by rw [hpc]; decide) (by rw [hpc]; decide) (by decide)
      (by rw [show sgStubWord 94 _ = 0x18050a63#32 from rfl]; rfl) hs
      (by simp [SafeInstr, memAccess]) ⟨0x00000320002000a0#64, by decide, by decide⟩
  exact ⟨h', k, c, hk, by simpa [instructionCycles] using hc, st, hm', hkp, hmem⟩

theorem emu_sg_stub_95 {h g : MachineState} (hm : SgHostMatches h g) (hpc : g.pc = 0x117c#64) :
    ∃ h' k c, k ≤ 21 ∧ c ≤ 21 ∧ Steps emuSignImage h k c h' ∧
      SgHostMatches h' (g.setPC 0x120c#64) ∧
      (∀ r ∈ cbHostKeep, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, ¬SafeWord a → (∀ r : Reg, a ≠ SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)) →
        h'.getMem a = h.getMem a) := by
  have hs : ordinaryStep g (.base (.JAL .x0 144#21)) = some (g.setPC 0x120c#64) := by
    rw [classify_sound (m := .jal .x0 (signExtend21 144#21)) rfl g]
    simp only [Micro.exec, hpc, MachineState.setReg, Option.some.injEq]
    exact congrArg g.setPC (by decide)
  obtain ⟨h', k, c, hk, hc, st, hm', hkp, hmem⟩ :=
    emu_sg_word_step_at (Or.inl rfl) hm (idx := 95) (by rw [hpc]; decide) (by rw [hpc]; decide) (by decide)
      (by rw [show sgStubWord 95 _ = 0x0900006f#32 from rfl]; rfl) hs
      (by simp [SafeInstr, memAccess]) ⟨0x00000118000000a0#64, by decide, by decide⟩
  exact ⟨h', k, c, hk, by simpa [instructionCycles] using hc, st, hm', hkp, hmem⟩

theorem emu_sg_stub_3568_at {rb : Word} {h g : MachineState} (hrb : validRegBase rb)
    (hm : SgHostMatchesAt rb h g) (hpc : g.pc = 0x47c0#64)
    (hv : accessValid (g.getReg .x2 + 120#64) 8 = true) (hsf : SafeWord (g.getReg .x2 + 120#64)) :
    ∃ h' k c, k ≤ 21 ∧ c ≤ 21 ∧ Steps emuSignImage h k c h' ∧
      SgHostMatchesAt rb h' ((g.setMem (g.getReg .x2 + 120#64) (g.getReg .x1)).setPC 0x47c4#64) ∧
      (∀ r ∈ cbHostKeep, h'.getReg r = h.getReg r) ∧
      (∀ a : Word, ¬SafeWord a → (∀ r : Reg, a ≠ rb + BitVec.ofNat 64 (8 * sgSlot r)) →
        h'.getMem a = h.getMem a) := by
  have hs : ordinaryStep g (.base (.SD .x2 .x1 120#12)) =
      some ((g.setMem (g.getReg .x2 + 120#64) (g.getReg .x1)).setPC 0x47c4#64) := by
    rw [classify_sound (m := .store .d .x2 .x1 (signExtend12 120#12)) rfl g]
    simp only [Micro.exec, StoreKind.width, StoreKind.write, show signExtend12 120#12 = 120#64 from rfl, hv, hpc]
    rfl
  obtain ⟨h', k, c, hk, hc, st, hm', hkeep, hmem⟩ :=
    emu_sg_word_step_at hrb hm (idx := 3568) (by rw [hpc]; decide) (by rw [hpc]; decide) (by decide)
      (by rw [show sgStubWord 3568 _ = 0x06113c23#32 from rfl]; rfl) hs
      (by simp only [SafeInstr, memAccess, show signExtend12 120#12 = 120#64 from rfl]; exact hsf)
      ⟨0x0000007868600090#64, by decide +kernel, by decide⟩
  exact ⟨h', k, c, hk, by simpa [instructionCycles] using hc, st, hm', hkeep, hmem⟩

/-! ### Direct Hybrid Simulation (`HybRunAt rb` and `HybRun`) on `emuSignImage` -/

/-- Host-side framing invariant preserved across any `HybRunAt rb` execution. -/
def HybFrame (rb : Word) (h h' : MachineState) : Prop :=
  (∀ r ∈ cbHostKeep, h'.getReg r = h.getReg r) ∧
  (∀ a : Word, ¬SafeWord a → (∀ r : Reg, a ≠ rb + BitVec.ofNat 64 (8 * sgSlot r)) →
    h'.getMem a = h.getMem a)

theorem HybFrame.refl (rb : Word) (h : MachineState) : HybFrame rb h h :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem HybFrame.trans {rb : Word} {h1 h2 h3 : MachineState}
    (h12 : HybFrame rb h1 h2) (h23 : HybFrame rb h2 h3) : HybFrame rb h1 h3 :=
  ⟨fun r hr => (h23.1 r hr).trans (h12.1 r hr),
   fun a hns hnr => (h23.2 a hns hnr).trans (h12.2 a hns hnr)⟩

/-- Direct hybrid simulation of `emuSignImage` from any host state `h` matching guest state `g`
    in register bank `rb ∈ {SG_VM_REGS, SG_CB_REGS}`, preserving `HybFrame rb`. -/
def HybRunAt (rb : Word) (g : MachineState) {α : Type} (ideal : OracleComp HashSpec α)
    (M : Nat) (P : MachineState → α → ExecCost → Prop) : Prop :=
  ∀ h, SgHostMatchesAt rb h g →
    SimRun emuSignImage h ideal M (fun h' a c => ∃ g', SgHostMatchesAt rb h' g' ∧ HybFrame rb h h' ∧ P g' a c)

abbrev HybRun (g : MachineState) {α : Type} (ideal : OracleComp HashSpec α)
    (M : Nat) (P : MachineState → α → ExecCost → Prop) : Prop :=
  HybRunAt SG_VM_REGS g ideal M P

theorem HybRunAt.conseq {rb : Word} {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α}
    {m₁ m₂ : Nat} {P₁ P₂ : MachineState → α → ExecCost → Prop}
    (hr : HybRunAt rb g ideal m₁ P₁) (hm : m₁ ≤ m₂)
    (himp : ∀ g' a c, P₁ g' a c → c.steps ≤ m₁ → P₂ g' a c) :
    HybRunAt rb g ideal m₂ P₂ := fun h hmatch =>
  (hr h hmatch).conseq hm fun _h' a c ⟨g', hm', hf, hp⟩ hst => ⟨g', hm', hf, himp g' a c hp hst⟩

theorem HybRunAt.ret {rb : Word} {g : MachineState} {α : Type} (a : α) :
    HybRunAt rb g (pure a) 0 (fun g' x c => g' = g ∧ x = a ∧ c = ⟨0, 0, 0, 0⟩) := fun h hm =>
  (SimRun.of_steps_val a (Steps.refl h)).conseq le_rfl fun _ _ _ ⟨h1, h2, h3⟩ _ =>
    ⟨g, h1 ▸ hm, h1 ▸ HybFrame.refl rb h, rfl, h2, h3⟩

theorem HybRunAt.of_cold_steps_val {rb : Word} (hrb : validRegBase rb) {g g' : MachineState} {k cyc : Nat} {α : Type}
    (hcs : ColdSteps g k cyc g') (a : α) :
    HybRunAt rb g (pure a) (21 * k)
      (fun u x c => u = g' ∧ x = a ∧ c.steps ≤ 21 * k ∧ c.cycles ≤ 20 * k + cyc ∧ c.blocks = 0 ∧ c.calls = 0) :=
  fun h hm => by
    obtain ⟨h', hk, hc, hkle, hcle, st, hm', hkeep, hmem⟩ := hcs.emulate_at hrb hm
    exact (SimRun.of_steps_val a st).conseq hkle fun h'' x c ⟨h1, h2, h3⟩ _ => by
      subst h1 h2 h3
      exact ⟨g', hm', ⟨hkeep, hmem⟩, rfl, rfl, hkle, hcle, rfl, rfl⟩

theorem HybRunAt.of_cold_steps {rb : Word} (hrb : validRegBase rb) {g g' : MachineState} {k cyc : Nat}
    (hcs : ColdSteps g k cyc g') :
    HybRunAt rb g (pure ()) (21 * k)
      (fun u _ c => u = g' ∧ c.steps ≤ 21 * k ∧ c.cycles ≤ 20 * k + cyc ∧ c.blocks = 0 ∧ c.calls = 0) :=
  (HybRunAt.of_cold_steps_val hrb hcs ()).conseq le_rfl fun _ _ _ ⟨h1, _, h3, h4, h5, h6⟩ _ =>
    ⟨h1, h3, h4, h5, h6⟩

theorem HybRunAt.steps_then {rb : Word} (hrb : validRegBase rb) {g g' : MachineState} {k cyc m : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}
    (hcs : ColdSteps g k cyc g') (hr : HybRunAt rb g' ideal m P) :
    HybRunAt rb g ideal (21 * k + m)
      (fun u a c => ∃ (c0 c' : ExecCost), c0.steps ≤ 21 * k ∧ c0.cycles ≤ 20 * k + cyc ∧ c0.blocks = 0 ∧ c0.calls = 0 ∧
        P u a c' ∧ c'.steps ≤ m ∧ c = c0.add c') :=
  fun h hm => by
    obtain ⟨h1, hk, hc, hkle, hcle, st, hm1, hkeep1, hmem1⟩ := hcs.emulate_at hrb hm
    exact (SimRun.steps_then st (hr h1 hm1)).conseq (by omega) fun h' a c ⟨c', ⟨g'', hm'', hf2, hp⟩, hst', hc_eq⟩ _ =>
      ⟨g'', hm'', HybFrame.trans ⟨hkeep1, hmem1⟩ hf2, ⟨hk, hc, 0, 0⟩, c', hkle, hcle, rfl, rfl, hp, hst', hc_eq⟩

theorem HybRunAt.then_steps_var {rb : Word} (hrb : validRegBase rb) {g : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m M : Nat} {P Q : MachineState → α → ExecCost → Prop}
    (hr : HybRunAt rb g ideal m P)
    (hs : ∀ g1 a c, P g1 a c → c.steps ≤ m →
      ∃ k cyc g2, k ≤ M ∧ ColdSteps g1 k cyc g2 ∧
        ∀ hk hc, hk ≤ 21 * k → hc ≤ 20 * k + cyc → Q g2 a (c.add ⟨hk, hc, 0, 0⟩)) :
    HybRunAt rb g ideal (m + 21 * M) Q :=
  fun h hm =>
    (hr h hm).then_steps_var (M := 21 * M) fun h1 a c ⟨g1, hm1, hf1, hp⟩ hst => by
      obtain ⟨k, cyc, g2, hkM, hcs, hq⟩ := hs g1 a c hp hst
      obtain ⟨h2, hk, hc, hkle, hcle, st, hm2, hkeep2, hmem2⟩ := hcs.emulate_at hrb hm1
      exact ⟨hk, hc, h2, by omega, st, g2, hm2, hf1.trans ⟨hkeep2, hmem2⟩, hq hk hc hkle hcle⟩

theorem HybRunAt.then_steps {rb : Word} (hrb : validRegBase rb) {g : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m k cyc : Nat} {P : MachineState → α → ExecCost → Prop}
    {f : MachineState → MachineState}
    (hr : HybRunAt rb g ideal m P)
    (hs : ∀ g1 a c, P g1 a c → c.steps ≤ m → ColdSteps g1 k cyc (f g1)) :
    HybRunAt rb g ideal (m + 21 * k)
      (fun u a c => ∃ g1 c' hk hc, P g1 a c' ∧ c'.steps ≤ m ∧ u = f g1 ∧
        hk ≤ 21 * k ∧ hc ≤ 20 * k + cyc ∧ c = c'.add ⟨hk, hc, 0, 0⟩) :=
  hr.then_steps_var hrb fun g1 a c hp hst =>
    ⟨k, cyc, f g1, le_rfl, hs g1 a c hp hst, fun hk hc hkle hcle => ⟨g1, c, hk, hc, hp, hst, rfl, hkle, hcle, rfl⟩⟩

theorem HybRunAt.bind {rb : Word} {g : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : HybRunAt rb g ideal₁ m₁ P₁)
    (h₂ : ∀ g1 a c₁, P₁ g1 a c₁ → c₁.steps ≤ m₁ → HybRunAt rb g1 (ideal₂ a) m₂ (P₂ g1 a c₁)) :
    HybRunAt rb g (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ g1 a c₁ c₂, P₁ g1 a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ g1 a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) :=
  fun h hm => by
    refine ((h₁ h hm).bind (P₂ := fun h1 a c₁ h2 b c₂ =>
        ∃ g1, SgHostMatchesAt rb h1 g1 ∧ HybFrame rb h h1 ∧ P₁ g1 a c₁ ∧
          ∃ g2, SgHostMatchesAt rb h2 g2 ∧ HybFrame rb h1 h2 ∧ P₂ g1 a c₁ g2 b c₂)
      fun h1 a c₁ ⟨g1, hm1, hf1, hp1⟩ hst1 =>
        (h₂ g1 a c₁ hp1 hst1 h1 hm1).conseq le_rfl fun h2 b c₂ ⟨g2, hm2, hf2, hp2⟩ _ =>
          ⟨g1, hm1, hf1, hp1, g2, hm2, hf2, hp2⟩).conseq le_rfl ?_
    rintro h2 b c ⟨h1, a, c₁, c₂, _, hst1, ⟨g1, _, hf1, hp1, g2, hm2, hf2, hp2⟩, hst2, hc_eq⟩ _
    exact ⟨g2, hm2, hf1.trans hf2, g1, a, c₁, c₂, hp1, hst1, hp2, hst2, hc_eq⟩

theorem HybRunAt.bind_flat {rb : Word} {g : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : HybRunAt rb g ideal₁ m₁ P₁)
    (h₂ : ∀ g1 a c₁, P₁ g1 a c₁ → c₁.steps ≤ m₁ → HybRunAt rb g1 (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    HybRunAt rb g (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl fun _ _ _ ⟨_, _, _, _, _, _, hq, _, hc⟩ _ => hc ▸ hq

theorem HybRunAt.map {rb : Word} {g : MachineState} {α β : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hr : HybRunAt rb g ideal m P) (f : α → β) :
    HybRunAt rb g (f <$> ideal) m (fun u b c => ∃ a, P u a c ∧ b = f a) :=
  fun h hm => ((hr h hm).map f).conseq le_rfl fun _ _ _ ⟨a, ⟨g', hm', hf, hp⟩, hfa⟩ _ => ⟨g', hm', hf, a, hp, hfa⟩

/-- Cold guest `HASH` ECALL at any `rb ∈ {SG_VM_REGS, SG_CB_REGS}`. -/
theorem HybRunAt.of_hash {rb : Word} (hrb : validRegBase rb) {g : MachineState} {q : Query}
    (hf : fetch signImage g = some (.base .ECALL))
    (ht0 : g.getReg .x5 = 0#64)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g)
    (hcold : ColdPC g.pc)
    (hq : hashInput g = q) :
    HybRunAt rb g (hQuery q) 24
      (fun u a c => u = writeHash g a ∧ c.steps ≤ 24 ∧
        c.cycles ≤ 23 + ORACLE_QUERY_RISCV_CYCLES * q.blocks ∧ c.blocks = q.blocks ∧ c.calls = 1) :=
  fun h hm => by
    obtain ⟨_, _, _, hnostub, hcold_u⟩ := hcold.unpack
    obtain ⟨he, ke, hke, ste, hfe, hpe, hs0, hs1, hs2, hs4, h5, h10, h11, h12, hkeep, hmem⟩ :=
      emu_sg_ecall_pre_at hrb hm (fetch_sgGuestImage_of_signImage hf) hcold_u hnostub
    obtain ⟨hv_he, hq_he⟩ := emu_sg_hash_input_eq_at hm h10 h11 h12 hmem hv hsafe
    have hsim_hash := SimRun.of_hash hfe (h5.trans ht0) hv_he (hq_he.trans hq)
    have h1 := SimRun.steps_then ste hsim_hash
    have h2 := h1.then_steps_var (M := 1) (Q := fun h' a c => ∃ g', SgHostMatchesAt rb h' g' ∧ HybFrame rb h h' ∧
        g' = writeHash g a ∧ c.steps ≤ 24 ∧
        c.cycles ≤ 23 + ORACLE_QUERY_RISCV_CYCLES * q.blocks ∧ c.blocks = q.blocks ∧ c.calls = 1)
      fun hw a c ⟨c', ⟨hwr, hc'⟩, _, hc_eq⟩ _ => by
        subst hwr hc'
        obtain ⟨h', stp, hm', hkp', hns'⟩ :=
          emu_sg_hash_post_at a hrb hm hpe hs0 hs1 hs2 hs4 h12 hkeep hmem hv hsafe
        exact ⟨1, 1, h', le_rfl, stp, writeHash g a, hm', ⟨hkp', fun w hns _ => hns' w hns⟩, rfl,
          by simp [hc_eq, ExecCost.add]; omega, by simp [hc_eq, ExecCost.add]; omega,
          by simp [hc_eq, ExecCost.add], by simp [hc_eq, ExecCost.add]⟩
    exact h2.conseq (by omega) fun _ _ _ h' _ => h'

/-- Convenience `HybRun` aliases matching the `s2756` API (`rb = SG_VM_REGS`). -/
theorem HybRun.conseq {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α}
    {m₁ m₂ : Nat} {P₁ P₂ : MachineState → α → ExecCost → Prop}
    (hr : HybRun g ideal m₁ P₁) (hm : m₁ ≤ m₂)
    (himp : ∀ g' a c, P₁ g' a c → c.steps ≤ m₁ → P₂ g' a c) :
    HybRun g ideal m₂ P₂ := HybRunAt.conseq hr hm himp

theorem HybRun.ret {g : MachineState} {α : Type} (a : α) :
    HybRun g (pure a) 0 (fun g' x c => g' = g ∧ x = a ∧ c = ⟨0, 0, 0, 0⟩) := HybRunAt.ret a

theorem HybRun.of_cold_steps_val {g g' : MachineState} {k cyc : Nat} {α : Type}
    (hcs : ColdSteps g k cyc g') (a : α) :
    HybRun g (pure a) (21 * k)
      (fun u x c => u = g' ∧ x = a ∧ c.steps ≤ 21 * k ∧ c.cycles ≤ 20 * k + cyc ∧ c.blocks = 0 ∧ c.calls = 0) :=
  HybRunAt.of_cold_steps_val (Or.inl rfl) hcs a

theorem HybRun.of_cold_steps {g g' : MachineState} {k cyc : Nat}
    (hcs : ColdSteps g k cyc g') :
    HybRun g (pure ()) (21 * k)
      (fun u _ c => u = g' ∧ c.steps ≤ 21 * k ∧ c.cycles ≤ 20 * k + cyc ∧ c.blocks = 0 ∧ c.calls = 0) :=
  HybRunAt.of_cold_steps (Or.inl rfl) hcs

theorem HybRun.steps_then {g g' : MachineState} {k cyc m : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}
    (hcs : ColdSteps g k cyc g') (hr : HybRun g' ideal m P) :
    HybRun g ideal (21 * k + m)
      (fun u a c => ∃ (c0 c' : ExecCost), c0.steps ≤ 21 * k ∧ c0.cycles ≤ 20 * k + cyc ∧ c0.blocks = 0 ∧ c0.calls = 0 ∧
        P u a c' ∧ c'.steps ≤ m ∧ c = c0.add c') :=
  HybRunAt.steps_then (Or.inl rfl) hcs hr

theorem HybRun.then_steps_var {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α}
    {m M : Nat} {P Q : MachineState → α → ExecCost → Prop}
    (hr : HybRun g ideal m P)
    (hs : ∀ g1 a c, P g1 a c → c.steps ≤ m →
      ∃ k cyc g2, k ≤ M ∧ ColdSteps g1 k cyc g2 ∧
        ∀ hk hc, hk ≤ 21 * k → hc ≤ 20 * k + cyc → Q g2 a (c.add ⟨hk, hc, 0, 0⟩)) :
    HybRun g ideal (m + 21 * M) Q :=
  HybRunAt.then_steps_var (Or.inl rfl) hr hs

theorem HybRun.then_steps {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α}
    {m k cyc : Nat} {P : MachineState → α → ExecCost → Prop} {f : MachineState → MachineState}
    (hr : HybRun g ideal m P)
    (hs : ∀ g1 a c, P g1 a c → c.steps ≤ m → ColdSteps g1 k cyc (f g1)) :
    HybRun g ideal (m + 21 * k)
      (fun u a c => ∃ g1 c' hk hc, P g1 a c' ∧ c'.steps ≤ m ∧ u = f g1 ∧
        hk ≤ 21 * k ∧ hc ≤ 20 * k + cyc ∧ c = c'.add ⟨hk, hc, 0, 0⟩) :=
  HybRunAt.then_steps (Or.inl rfl) hr hs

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
  HybRunAt.bind h₁ h₂

theorem HybRun.bind_flat {g : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : HybRun g ideal₁ m₁ P₁)
    (h₂ : ∀ g1 a c₁, P₁ g1 a c₁ → c₁.steps ≤ m₁ → HybRun g1 (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    HybRun g (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  HybRunAt.bind_flat h₁ h₂

theorem HybRun.map {g : MachineState} {α β : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hr : HybRun g ideal m P) (f : α → β) :
    HybRun g (f <$> ideal) m (fun u b c => ∃ a, P u a c ∧ b = f a) :=
  HybRunAt.map hr f

theorem HybRun.of_hash {g : MachineState} {q : Query}
    (hf : fetch signImage g = some (.base .ECALL))
    (ht0 : g.getReg .x5 = 0#64)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g)
    (hcold : ColdPC g.pc)
    (hq : hashInput g = q) :
    HybRun g (hQuery q) 24
      (fun u a c => u = writeHash g a ∧ c.steps ≤ 24 ∧
        c.cycles ≤ 23 + ORACLE_QUERY_RISCV_CYCLES * q.blocks ∧ c.blocks = q.blocks ∧ c.calls = 1) :=
  HybRunAt.of_hash (Or.inl rfl) hf ht0 hv hsafe hcold hq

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

/-- 1-way native hot call at any register bank `rb ∈ {SG_VM_REGS, SG_CB_REGS}`! -/
theorem HybRunAt.of_nat_sim_raw {rb : Word} (hrb : validRegBase rb) {g : MachineState} {idx : Nat} {npc : Word}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < 4341)
    (hhot : sgHotTarget idx = some npc)
    (hnpc_al : npc &&& ~~~1#64 = npc)
    (hnat : ∀ h0 h_nat, SgHostMatchesAt rb h0 g →
      h_nat.pc = npc →
      h_nat.getReg .x1  = SG_PC_NAT_RET →
      h_nat.getReg .x8  = 0xfce000#64 →
      h_nat.getReg .x9  = rb →
      h_nat.getReg .x18 = 0xfce000#64 + ((g.pc + 4#64) <<< 1) →
      h_nat.getReg .x20 = SG_PC_S4_BASE →
      (∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r) →
      (∀ r ∈ cbHostKeep, h_nat.getReg r = h0.getReg r) →
      (∀ a, h_nat.getMem a = h0.getMem a) →
      SimRun emuSignImage h_nat ideal m (fun h_ret a c =>
        ∃ g',
          h_ret.pc = SG_PC_NAT_RET ∧
          h_ret.getReg .x8  = 0xfce000#64 ∧
          h_ret.getReg .x9  = rb ∧
          h_ret.getReg .x20 = SG_PC_S4_BASE ∧
          (∀ (i : Nat) (u : Word), i < 4341 → sgUopsOpt[i]? = some (some u) →
            h_ret.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = u) ∧
          (∀ r : Reg, r ∉ natExitClob →
            h_ret.getMem (rb + BitVec.ofNat 64 (8 * sgSlot r)) = g'.getReg r) ∧
          (∀ r ∈ natExitClob, h_ret.getReg r = g'.getReg r) ∧
          g'.pc = (g'.getReg .x1) &&& ~~~1#64 ∧
          (∀ a : Word, SafeWord a → h_ret.getMem a = g'.getMem a) ∧
          h_ret.getMem SG_CB_REGS = 0#64 ∧
          HybFrame rb h0 h_ret ∧
          (∀ ke, ke ≤ 31 → P g' a ((ExecCost.mk ke ke 0 0).add (c.add ⟨11, 11, 0, 0⟩))))) :
    HybRunAt rb g ideal (42 + m + 18) P :=
  fun h0 hm0 => by
    obtain ⟨h_nat, ke, hke, ste, hnpc, hx1, hs0, hs1, hs2, hs4, hregs, hkeep, hmem⟩ :=
      emu_sg_nat_enter_at hrb hm0 hpc_idx hidx hhot hnpc_al
    have hrun := hnat h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hkeep hmem
    have h1 := SimRun.steps_then ste hrun
    have h2 := h1.then_steps_var (M := 18)
      (Q := fun h' a c => ∃ g', SgHostMatchesAt rb h' g' ∧ HybFrame rb h0 h' ∧ P g' a c)
      fun h_ret a c ⟨c', ⟨g', hr_pc, hr_s0, hr_s1, hr_s4,
        huops, hkeep_r, hclob, hgpc', hmsafe, hcb0, hfr, hp⟩, _, hc_eq⟩ _ => by
      obtain ⟨h', stx, hm', hkp', hmem'⟩ :=
        emu_sg_nat_exit_at hrb hm0 hr_pc hr_s0 hr_s1 hr_s4 huops hkeep_r hclob hgpc' hmsafe hcb0
      have hfr' : HybFrame rb h0 h' :=
        hfr.trans ⟨hkp', fun w _ hnr => hmem' w (fun r _ => hnr r)⟩
      refine ⟨11, 11, h', by decide, stx, g', hm', hfr', ?_⟩
      have hassoc : ((ExecCost.mk ke ke 0 0).add c').add ⟨11, 11, 0, 0⟩ =
          (ExecCost.mk ke ke 0 0).add (c'.add ⟨11, 11, 0, 0⟩) := by
        simp [ExecCost.add, Nat.add_assoc]
      rw [hc_eq, hassoc]
      exact hp ke hke
    exact h2.conseq (by omega) fun _ _ _ h' _ => h'

/-- Standard 1-way native hot call at any `rb ∈ {SG_VM_REGS, SG_CB_REGS}` preserving `cbHostKeep` and `[VM_LO, VM_HI)` memory. -/
theorem HybRunAt.of_nat_sim {rb : Word} (hrb : validRegBase rb) {g : MachineState} {idx : Nat} {npc : Word}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < 4341)
    (hhot : sgHotTarget idx = some npc)
    (hnpc_al : npc &&& ~~~1#64 = npc)
    (hnat : ∀ h0 h_nat, SgHostMatchesAt rb h0 g →
      h_nat.pc = npc →
      h_nat.getReg .x1  = SG_PC_NAT_RET →
      h_nat.getReg .x8  = 0xfce000#64 →
      h_nat.getReg .x9  = rb →
      h_nat.getReg .x18 = 0xfce000#64 + ((g.pc + 4#64) <<< 1) →
      h_nat.getReg .x20 = SG_PC_S4_BASE →
      (∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r) →
      (∀ r ∈ cbHostKeep, h_nat.getReg r = h0.getReg r) →
      (∀ a, h_nat.getMem a = h0.getMem a) →
      SimRun emuSignImage h_nat ideal m (fun h_ret a c =>
        h_ret.pc = SG_PC_NAT_RET ∧
        h_ret.getReg .x8  = 0xfce000#64 ∧
        h_ret.getReg .x9  = rb ∧
        h_ret.getReg .x20 = SG_PC_S4_BASE ∧
        (∀ r ∈ cbHostKeep, h_ret.getReg r = h_nat.getReg r) ∧
        (∀ a : Word, ¬SafeWord a → h_ret.getMem a = h_nat.getMem a) ∧
        (∀ ke, ke ≤ 31 → P (natPostGuest g h_ret) a ((ExecCost.mk ke ke 0 0).add (c.add ⟨11, 11, 0, 0⟩))))) :
    HybRunAt rb g ideal (42 + m + 18) P :=
  HybRunAt.of_nat_sim_raw hrb hpc_idx hidx hhot hnpc_al fun h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hkeep hmem =>
    (hnat h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hkeep hmem).conseq le_rfl
      fun h_ret a c ⟨hr_pc, hr_s0, hr_s1, hr_s4, hkp_ret, hvm_mem, hp⟩ _ => by
        refine ⟨natPostGuest g h_ret, hr_pc, hr_s0, hr_s1, hr_s4, ?_, ?_, ?_, ?_, ?_, ?_,
          ⟨fun r hr => (hkp_ret r hr).trans (hkeep r hr), fun w hns _ => (hvm_mem w hns).trans (hmem w)⟩, hp⟩
        · intro i u hi hu
          have hns : ¬SafeWord (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) := by
            unfold SafeWord VM_LO VM_HI SG_VM_UOPS
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hvm_mem _ hns, hmem]; exact hm0.uopsH i u hi hu
        · intro r hr
          have hns : ¬SafeWord (rb + BitVec.ofNat 64 (8 * sgSlot r)) := by
            have hlt : sgSlot r < 32 := sgSlot_lt r
            rcases hrb with rfl | rfl <;>
              (simp only [SafeWord, VM_LO, VM_HI, SG_VM_REGS, SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          rw [hvm_mem _ hns, hmem, natPostGuest_getReg_keep hr]; exact hm0.regsH r
        · intro r hr; exact (natPostGuest_getReg_clob hr).symm
        · rw [natPostGuest_pc, natPostGuest_getReg_keep (by decide)]
        · intro a ha; exact (natPostGuest_getMem_safe ha).symm
        · have hns : ¬SafeWord SG_CB_REGS := by unfold SafeWord VM_LO VM_HI SG_CB_REGS; decide
          rw [hvm_mem _ hns, hmem]; exact hm0.cbZeroH

theorem HybRunAt.of_nat_steps {rb : Word} (hrb : validRegBase rb) {g : MachineState} {idx : Nat} {npc : Word}
    {k cyc : Nat} {P : MachineState → ExecCost → Prop}
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < 4341)
    (hhot : sgHotTarget idx = some npc)
    (hnpc_al : npc &&& ~~~1#64 = npc)
    (hnat : ∀ h0 h_nat, SgHostMatchesAt rb h0 g →
      h_nat.pc = npc →
      h_nat.getReg .x1  = SG_PC_NAT_RET →
      h_nat.getReg .x8  = 0xfce000#64 →
      h_nat.getReg .x9  = rb →
      h_nat.getReg .x18 = 0xfce000#64 + ((g.pc + 4#64) <<< 1) →
      h_nat.getReg .x20 = SG_PC_S4_BASE →
      (∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r) →
      (∀ r ∈ cbHostKeep, h_nat.getReg r = h0.getReg r) →
      (∀ a, h_nat.getMem a = h0.getMem a) →
      ∃ h_ret k' cyc', k' ≤ k ∧ cyc' ≤ cyc ∧ Steps emuSignImage h_nat k' cyc' h_ret ∧
        h_ret.pc = SG_PC_NAT_RET ∧
        h_ret.getReg .x8  = 0xfce000#64 ∧
        h_ret.getReg .x9  = rb ∧
        h_ret.getReg .x20 = SG_PC_S4_BASE ∧
        (∀ r ∈ cbHostKeep, h_ret.getReg r = h_nat.getReg r) ∧
        (∀ a : Word, ¬SafeWord a → h_ret.getMem a = h_nat.getMem a) ∧
        (∀ ke, ke ≤ 31 → P (natPostGuest g h_ret) ⟨ke + k' + 11, ke + cyc' + 11, 0, 0⟩)) :
    HybRunAt rb g (pure ()) (42 + k + 18) (fun g' _ c => P g' c) :=
  HybRunAt.of_nat_sim hrb (P := fun g' _ c => P g' c) hpc_idx hidx hhot hnpc_al
    fun h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hkeep hmem => by
      obtain ⟨h_ret, k', cyc', hk', hcyc', st, hr_pc, hr_s0, hr_s1, hr_s4, hkp, hvm, hp⟩ :=
        hnat h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hkeep hmem
      exact (SimRun.of_steps st).conseq hk' fun h_r _ c ⟨h1, h2⟩ _ => by
        subst h1 h2
        exact ⟨hr_pc, hr_s0, hr_s1, hr_s4, hkp, hvm, fun ke hke => by
          simpa [ExecCost.add, Nat.add_assoc] using hp ke hke⟩

/-- `HybRun` wrappers for patched stubs. -/
theorem HybRun.of_stub_0 {g : MachineState} (hpc : g.pc = 0x1000#64) :
    HybRun g (pure ()) 21
      (fun u _ c => u = g.setPC 0x5104#64 ∧
        c.steps ≤ 21 ∧ c.cycles ≤ 21 ∧ c.blocks = 0 ∧ c.calls = 0) :=
  fun h hm => by
    obtain ⟨h1, k1, c1, hk1, hc1, st1, hm1, hkp1, hmem1⟩ := emu_sg_stub_0 hm hpc
    exact (SimRun.of_steps st1).conseq hk1 fun h'' _ c' ⟨h1', h2'⟩ _ => by
      subst h1' h2'; exact ⟨_, hm1, ⟨hkp1, hmem1⟩, rfl, hk1, hc1, rfl, rfl⟩

theorem HybRun.of_stub_93 {g : MachineState} (hpc : g.pc = 0x1174#64) :
    HybRun g (pure ()) 21
      (fun u _ c => u = (g.setReg .x1 0x1178#64).setPC 0x1180#64 ∧
        c.steps ≤ 21 ∧ c.cycles ≤ 21 ∧ c.blocks = 0 ∧ c.calls = 0) :=
  fun h hm => by
    obtain ⟨h1, k1, c1, hk1, hc1, st1, hm1, hkp1, hmem1⟩ := emu_sg_stub_93 hm hpc
    exact (SimRun.of_steps st1).conseq hk1 fun h'' _ c' ⟨h1', h2'⟩ _ => by
      subst h1' h2'; exact ⟨_, hm1, ⟨hkp1, hmem1⟩, rfl, hk1, hc1, rfl, rfl⟩

theorem HybRun.of_stub_94 {g : MachineState} (hpc : g.pc = 0x1178#64) :
    HybRun g (pure ()) 21
      (fun u _ c => u = g.setPC (if g.getReg .x10 = 0#64 then 0x130c#64 else 0x117c#64) ∧
        c.steps ≤ 21 ∧ c.cycles ≤ 21 ∧ c.blocks = 0 ∧ c.calls = 0) :=
  fun h hm => by
    obtain ⟨h1, k1, c1, hk1, hc1, st1, hm1, hkp1, hmem1⟩ := emu_sg_stub_94 hm hpc
    exact (SimRun.of_steps st1).conseq hk1 fun h'' _ c' ⟨h1', h2'⟩ _ => by
      subst h1' h2'; exact ⟨_, hm1, ⟨hkp1, hmem1⟩, rfl, hk1, hc1, rfl, rfl⟩

theorem HybRun.of_stub_95 {g : MachineState} (hpc : g.pc = 0x117c#64) :
    HybRun g (pure ()) 21
      (fun u _ c => u = g.setPC 0x120c#64 ∧
        c.steps ≤ 21 ∧ c.cycles ≤ 21 ∧ c.blocks = 0 ∧ c.calls = 0) :=
  fun h hm => by
    obtain ⟨h1, k1, c1, hk1, hc1, st1, hm1, hkp1, hmem1⟩ := emu_sg_stub_95 hm hpc
    exact (SimRun.of_steps st1).conseq hk1 fun h'' _ c' ⟨h1', h2'⟩ _ => by
      subst h1' h2'; exact ⟨_, hm1, ⟨hkp1, hmem1⟩, rfl, hk1, hc1, rfl, rfl⟩

theorem HybRunAt.of_stub_3568 {rb : Word} (hrb : validRegBase rb) {g : MachineState}
    (hpc : g.pc = 0x47c0#64)
    (hv : accessValid (g.getReg .x2 + 120#64) 8 = true) (hsf : SafeWord (g.getReg .x2 + 120#64)) :
    HybRunAt rb g (pure ()) 21
      (fun u _ c => u = (g.setMem (g.getReg .x2 + 120#64) (g.getReg .x1)).setPC 0x47c4#64 ∧
        c.steps ≤ 21 ∧ c.cycles ≤ 21 ∧ c.blocks = 0 ∧ c.calls = 0) :=
  fun h hm => by
    obtain ⟨h', k, c, hk, hc, st, hm', hkp, hmem⟩ := emu_sg_stub_3568_at hrb hm hpc hv hsf
    exact (SimRun.of_steps st).conseq hk fun h'' _ c' ⟨h1, h2⟩ _ => by
      subst h1 h2; exact ⟨_, hm', ⟨hkp, hmem⟩, rfl, hk, hc, rfl, rfl⟩

/-- End-to-end boot + `HybRun (bootGuestInit sk msg)` + cold `ECALL` halt -> `ExecSim` on `emuSignImage`! -/
theorem HybRun.halt_from_init {α : Type} {sk : SecretKey} {msg : Message}
    {ideal : OracleComp HashSpec α} {M : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {R : Execution → α → Nat → Nat → Prop}
    (hrun : HybRun (bootGuestInit sk msg) ideal M P)
    (hfuel : 6_700_000 + M + 25 ≤ CYCLE_LIMIT)
    (hhalt : ∀ g a c, P g a c → c.steps ≤ M →
      fetch signImage g = some (.base .ECALL) ∧
      ColdPC g.pc ∧
      g.getReg .x5 = 1#64 ∧
      ∀ (h_ec : MachineState) (k_boot ke : Nat),
        k_boot ≤ 6_700_000 → ke ≤ 24 →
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
    fun h1s a c ⟨c', ⟨g, hm_g, _, hp⟩, hst', hc_eq⟩ _ => by
      obtain ⟨hf_ec, hcold, hx5, hR⟩ := hhalt g a c' hp hst'
      obtain ⟨_, _, _, hnostub, hcold_u⟩ := hcold.unpack
      obtain ⟨he, ke, hke, ste, hfe, _, _, _, _, _, h5, h10, _, _, hmem⟩ :=
        emu_sg_ecall_pre hm_g (fetch_sgGuestImage_of_signImage hf_ec) hcold_u hnostub
      have hsafe_mem : ∀ w : Word, SafeWord w → he.getMem w = g.getMem w := fun w hw =>
        (hmem w).trans (hm_g.memH w hw)
      have hcyc : (c.add ⟨ke, ke, 0, 0⟩).cycles + 1 = k_boot + c'.cycles + ke + 1 := by
        simp only [hc_eq, ExecCost.add]
      have hbl : (c.add ⟨ke, ke, 0, 0⟩).blocks = c'.blocks := by simp [hc_eq, ExecCost.add]
      have hca : (c.add ⟨ke, ke, 0, 0⟩).calls = c'.calls := by simp [hc_eq, ExecCost.add]
      refine ⟨ke, ke, he, by omega, ste, hfe, h5.trans hx5, ?_⟩
      rw [h10, hcyc, hbl, hca]
      exact hR he k_boot ke hk_boot (by omega) hsafe_mem (h5.trans hx5) h10
  exact h2.halt (by omega) fun he a c h _ => h

/-! ### Universal `vm_cb` Callback Bridge (`HybRunAt SG_CB_REGS → SimRun emuSignImage`) -/

def UopsAt (h : MachineState) : Prop :=
  ∀ (idx : Nat) (u : Word), idx < 4341 → sgUopsOpt[idx]? = some (some u) →
    h.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * idx)) = u

abbrev CB_RET_SLOT : Word := 0x1328#64

/-- Registers saved by `NAT_CODE_vm_cb_enter` into `SG_CB_REGS` (`0xfd9008`). -/
def cbSaveRegs : List Reg :=
  [.x2, .x8, .x9, .x10, .x11, .x12, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x27, .x28, .x29]

/-- Registers restored by `NAT_CODE_vm_cb_exit` (8w) from `SG_CB_REGS` (including `.x5 = T0` and `.x9 = S1` last;
    `natEntryRegs = [SP, A0..A7, S8]` are already loaded by `NAT_CALL` right before jumping to `vm_cb_exit`). -/
def cbRestoreRegs : List Reg :=
  [.x5, .x8, .x9, .x18, .x20, .x23]

/-- Initial guest state constructed by `NAT_CODE_vm_cb_enter` (at `retPc = CB_RET_SLOT`) or
    `NAT_CODE_vm_cb_enter.drop 2` (at `retPc = h.getReg .x7`, e.g. `SG_CB_EXIT_PC`). -/
def cbGuestInit (h : MachineState) (entryPc retPc : Word) : MachineState :=
  { pc := entryPc
    regs := fun r =>
      match r with
      | .x0 => 0#64
      | .x1 => retPc
      | .x2 | .x8 | .x9 | .x10 | .x11 | .x12 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x27 | .x28 | .x29 =>
        h.getReg r
      | _ => h.getMem (SG_CB_REGS + BitVec.ofNat 64 (8 * sgSlot r))
    mem := h.mem }

abbrev cbGuestInitAt (h : MachineState) (entryPc : Word) : MachineState :=
  cbGuestInit h entryPc CB_RET_SLOT

theorem cbGuestInit_pc (h : MachineState) (ep rp : Word) : (cbGuestInit h ep rp).pc = ep := rfl
theorem cbGuestInit_getMem (h : MachineState) (ep rp a : Word) : (cbGuestInit h ep rp).getMem a = h.getMem a := rfl
theorem cbGuestInit_ra (h : MachineState) (ep rp : Word) : (cbGuestInit h ep rp).getReg .x1 = rp := rfl
theorem cbGuestInit_getReg_saved (h : MachineState) (ep rp : Word) {r : Reg} (hr : r ∈ cbSaveRegs) :
    (cbGuestInit h ep rp).getReg r = h.getReg r := by
  simp only [cbSaveRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

shrincs_block b_nat_cb_enter    := symRun {} NAT_CODE_vm_cb_enter NAT_PC_vm_cb_enter 40
shrincs_block b_nat_cb_enter_t2 := symRun {} (NAT_CODE_vm_cb_enter.drop 2) (NAT_PC_vm_cb_enter + 8#64) 40
shrincs_block b_nat_cb_exit     := symRun {} NAT_CODE_vm_cb_exit NAT_PC_vm_cb_exit 25
shrincs_block b_nat_cb_exit_ms  := symRun {} NAT_CODE_cb_exit_ms NAT_PC_cb_exit_ms 10

private theorem cb_enter_mem_out {h : MachineState} {retPc : Word}
    {m : Word → Word}
    (hm : ∀ a : Word, m a =
      if a = 0xfd9090#64 then h.getReg .x29
      else if a = 0xfd9088#64 then h.getReg .x28
      else if a = 0xfd9038#64 then h.getReg .x12
      else if a = 0xfd9030#64 then h.getReg .x11
      else if a = 0xfd9028#64 then h.getReg .x10
      else if a = 0xfd90f0#64 then h.getReg .x27
      else if a = 0xfd90e0#64 then h.getReg .x25
      else if a = 0xfd90d8#64 then h.getReg .x24
      else if a = 0xfd90d0#64 then h.getReg .x23
      else if a = 0xfd90c8#64 then h.getReg .x22
      else if a = 0xfd90c0#64 then h.getReg .x21
      else if a = 0xfd90b8#64 then h.getReg .x20
      else if a = 0xfd90b0#64 then h.getReg .x19
      else if a = 0xfd90a8#64 then h.getReg .x18
      else if a = 0xfd9080#64 then h.getReg .x9
      else if a = 0xfd9078#64 then h.getReg .x8
      else if a = 0xfd9068#64 then h.getReg .x2
      else if a = 0xfd9070#64 then retPc
      else if a = 0xfd9000#64 then h.getReg .x1
      else h.getMem a) :
    (∀ a : Word, (a.toNat < 0xfd9000 ∨ 0xfd9108 ≤ a.toNat) → m a = h.getMem a) ∧
    m SG_CB_REGS = h.getMem SG_CB_REGS ∧
    m 0xfd9000#64 = h.getReg .x1 := by
  have hne : ∀ (a c : Word), (a.toNat < 0xfd9000 ∨ 0xfd9108 ≤ a.toNat) →
      0xfd9000 ≤ c.toNat → c.toNat < 0xfd9108 → a ≠ c := fun a c ho hlo hhi heq => by
    subst heq; omega
  refine ⟨fun a ho => ?_, ?_, ?_⟩
  · rw [hm]
    simp only [
      hne a 0xfd9090#64 ho (by decide) (by decide), hne a 0xfd9088#64 ho (by decide) (by decide),
      hne a 0xfd9038#64 ho (by decide) (by decide), hne a 0xfd9030#64 ho (by decide) (by decide),
      hne a 0xfd9028#64 ho (by decide) (by decide), hne a 0xfd90f0#64 ho (by decide) (by decide),
      hne a 0xfd90e0#64 ho (by decide) (by decide), hne a 0xfd90d8#64 ho (by decide) (by decide),
      hne a 0xfd90d0#64 ho (by decide) (by decide), hne a 0xfd90c8#64 ho (by decide) (by decide),
      hne a 0xfd90c0#64 ho (by decide) (by decide), hne a 0xfd90b8#64 ho (by decide) (by decide),
      hne a 0xfd90b0#64 ho (by decide) (by decide), hne a 0xfd90a8#64 ho (by decide) (by decide),
      hne a 0xfd9080#64 ho (by decide) (by decide), hne a 0xfd9078#64 ho (by decide) (by decide),
      hne a 0xfd9068#64 ho (by decide) (by decide), hne a 0xfd9070#64 ho (by decide) (by decide),
      hne a 0xfd9000#64 ho (by decide) (by decide), ↓reduceIte]
  · rw [hm]; simp only [SG_CB_REGS]; rfl
  · rw [hm]; simp only []; rfl

/-- Enter `SG_CB_REGS` VM mode from `NAT_PC_vm_cb_enter` (`retPc = CB_RET_SLOT = 0x1328`). Takes 29 cycles. -/
theorem cb_enter_step {h : MachineState} {ep : Word}
    (hpc : h.pc = NAT_PC_vm_cb_enter)
    (ht0 : 0xfd4000#64 + (h.getReg .x5 <<< 3) = 0xfce000#64 + (ep <<< 1))
    (huops : UopsAt h)
    (hcb0 : h.getMem SG_CB_REGS = 0#64)
    (hs4 : h.getMem 0xfd9128#64 = SG_PC_S4_BASE) :
    ∃ h1, Steps emuSignImage h 29 29 h1 ∧
      SgHostMatchesAt SG_CB_REGS h1 (cbGuestInit h ep CB_RET_SLOT) ∧
      (∀ r ∈ cbHostKeep, h1.getReg r = h.getReg r) ∧
      h1.getMem 0xfd9000#64 = h.getReg .x1 ∧
      (∀ a : Word, (a.toNat < 0xfd9000 ∨ 0xfd9108 ≤ a.toNat) → h1.getMem a = h.getMem a) := by
  have st := symRun_sound b_nat_cb_enter codeAt_NAT_vm_cb_enter h hpc (by
    simp only [Result.obligs, b_nat_cb_enter.res, Oblig.all])
  set h1 := b_nat_cb_enter.res.toState h
  have h1_mem : ∀ a : Word, h1.getMem a =
      if a = 0xfd9090#64 then h.getReg .x29
      else if a = 0xfd9088#64 then h.getReg .x28
      else if a = 0xfd9038#64 then h.getReg .x12
      else if a = 0xfd9030#64 then h.getReg .x11
      else if a = 0xfd9028#64 then h.getReg .x10
      else if a = 0xfd90f0#64 then h.getReg .x27
      else if a = 0xfd90e0#64 then h.getReg .x25
      else if a = 0xfd90d8#64 then h.getReg .x24
      else if a = 0xfd90d0#64 then h.getReg .x23
      else if a = 0xfd90c8#64 then h.getReg .x22
      else if a = 0xfd90c0#64 then h.getReg .x21
      else if a = 0xfd90b8#64 then h.getReg .x20
      else if a = 0xfd90b0#64 then h.getReg .x19
      else if a = 0xfd90a8#64 then h.getReg .x18
      else if a = 0xfd9080#64 then h.getReg .x9
      else if a = 0xfd9078#64 then h.getReg .x8
      else if a = 0xfd9068#64 then h.getReg .x2
      else if a = 0xfd9070#64 then CB_RET_SLOT
      else if a = 0xfd9000#64 then h.getReg .x1
      else h.getMem a := fun a => by
    simp only [h1, Result.toState_getMem, b_nat_cb_enter.res, memEval, Addr.eval, E.eval, BinOp.eval, CB_RET_SLOT]; rfl
  obtain ⟨h1_out, h1_cb0, h1_ra⟩ := cb_enter_mem_out h1_mem
  refine ⟨h1, st, ?_, ?_, h1_ra, h1_out⟩
  · exact {
      pcH := by simp only [h1, Result.toState_pc, b_nat_cb_enter.res, E.eval]; decide
      s0H := by simp only [h1, Result.toState_getReg, b_nat_cb_enter.res, RegFile.get, E.eval]
      s1H := by simp only [h1, Result.toState_getReg, b_nat_cb_enter.res, RegFile.get, E.eval]
      s2H := by
        change (h.getReg .x5 <<< ((3#64 : Word).toNat % 64)) + 0xfd4000#64 = 0xfce000#64 + (ep <<< 1)
        rw [BitVec.add_comm]; exact ht0
      s4H := by
        simp only [h1, Result.toState_getReg, b_nat_cb_enter.res, RegFile.get, E.eval, Addr.eval, memEval]
        exact hs4
      uopsH := fun idx u hi hu => by
        rw [h1_out _ (Or.inl (by simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
        exact huops idx u hi hu
      regsH := fun r => by
        rw [h1_mem]
        cases r <;> simp only [sgSlot, cbGuestInit, MachineState.getReg, SG_CB_REGS] <;>
          first | (simp; exact hcb0) | simp
      memH := fun a ha => h1_out a (by unfold SafeWord VM_LO VM_HI at ha; omega)
      cbZeroH := h1_cb0.trans hcb0 }
  · intro r hr
    simp only [cbHostKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Enter `SG_CB_REGS` VM mode from `NAT_PC_vm_cb_enter + 8` with custom `retPc := h.getReg .x7` (used by `cb_tree3`). Takes 27 cycles. -/
theorem cb_enter_t2_step {h : MachineState} {ep : Word}
    (hpc : h.pc = NAT_PC_vm_cb_enter + 8#64)
    (ht0 : 0xfd4000#64 + (h.getReg .x5 <<< 3) = 0xfce000#64 + (ep <<< 1))
    (huops : UopsAt h)
    (hcb0 : h.getMem SG_CB_REGS = 0#64)
    (hs4 : h.getMem 0xfd9128#64 = SG_PC_S4_BASE) :
    ∃ h1, Steps emuSignImage h 27 27 h1 ∧
      SgHostMatchesAt SG_CB_REGS h1 (cbGuestInit h ep (h.getReg .x7)) ∧
      (∀ r ∈ cbHostKeep, h1.getReg r = h.getReg r) ∧
      h1.getMem 0xfd9000#64 = h.getReg .x1 ∧
      (∀ a : Word, (a.toNat < 0xfd9000 ∨ 0xfd9108 ≤ a.toNat) → h1.getMem a = h.getMem a) := by
  have hc : CodeAt emuSignImage (NAT_PC_vm_cb_enter + 8#64) (NAT_CODE_vm_cb_enter.drop 2) := by
    have hsub := CodeAt.sub codeAt_NAT_vm_cb_enter 2 (NAT_CODE_vm_cb_enter.length - 2) (by decide)
    simpa [List.take_of_length_le] using hsub
  have st := symRun_sound b_nat_cb_enter_t2 hc h hpc (by
    simp only [Result.obligs, b_nat_cb_enter_t2.res, Oblig.all])
  set h1 := b_nat_cb_enter_t2.res.toState h
  have h1_mem : ∀ a : Word, h1.getMem a =
      if a = 0xfd9090#64 then h.getReg .x29
      else if a = 0xfd9088#64 then h.getReg .x28
      else if a = 0xfd9038#64 then h.getReg .x12
      else if a = 0xfd9030#64 then h.getReg .x11
      else if a = 0xfd9028#64 then h.getReg .x10
      else if a = 0xfd90f0#64 then h.getReg .x27
      else if a = 0xfd90e0#64 then h.getReg .x25
      else if a = 0xfd90d8#64 then h.getReg .x24
      else if a = 0xfd90d0#64 then h.getReg .x23
      else if a = 0xfd90c8#64 then h.getReg .x22
      else if a = 0xfd90c0#64 then h.getReg .x21
      else if a = 0xfd90b8#64 then h.getReg .x20
      else if a = 0xfd90b0#64 then h.getReg .x19
      else if a = 0xfd90a8#64 then h.getReg .x18
      else if a = 0xfd9080#64 then h.getReg .x9
      else if a = 0xfd9078#64 then h.getReg .x8
      else if a = 0xfd9068#64 then h.getReg .x2
      else if a = 0xfd9070#64 then h.getReg .x7
      else if a = 0xfd9000#64 then h.getReg .x1
      else h.getMem a := fun a => by
    simp only [h1, Result.toState_getMem, b_nat_cb_enter_t2.res, memEval, Addr.eval, E.eval, BinOp.eval]; rfl
  obtain ⟨h1_out, h1_cb0, h1_ra⟩ := cb_enter_mem_out h1_mem
  refine ⟨h1, st, ?_, ?_, h1_ra, h1_out⟩
  · exact {
      pcH := by simp only [h1, Result.toState_pc, b_nat_cb_enter_t2.res, E.eval]; decide
      s0H := by simp only [h1, Result.toState_getReg, b_nat_cb_enter_t2.res, RegFile.get, E.eval]
      s1H := by simp only [h1, Result.toState_getReg, b_nat_cb_enter_t2.res, RegFile.get, E.eval]
      s2H := by
        change (h.getReg .x5 <<< ((3#64 : Word).toNat % 64)) + 0xfd4000#64 = 0xfce000#64 + (ep <<< 1)
        rw [BitVec.add_comm]; exact ht0
      s4H := by
        simp only [h1, Result.toState_getReg, b_nat_cb_enter_t2.res, RegFile.get, E.eval, Addr.eval, memEval]
        exact hs4
      uopsH := fun idx u hi hu => by
        rw [h1_out _ (Or.inl (by simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
        exact huops idx u hi hu
      regsH := fun r => by
        rw [h1_mem]
        cases r <;> simp only [sgSlot, cbGuestInit, MachineState.getReg, SG_CB_REGS] <;>
          first | (simp; exact hcb0) | simp
      memH := fun a ha => h1_out a (by unfold SafeWord VM_LO VM_HI at ha; omega)
      cbZeroH := h1_cb0.trans hcb0 }
  · intro r hr
    simp only [cbHostKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Universal `vm_cb_exit` execution (`8` cycles): restores `cbRestoreRegs` from `SG_CB_REGS` and jumps to `h.getMem 0xfd9000`. -/
theorem cb_exit_step {h : MachineState} {g1 : MachineState}
    (hpc : h.pc = NAT_PC_vm_cb_exit)
    (hs1 : h.getReg .x9 = SG_CB_REGS)
    (hregs : ∀ r ∈ cbRestoreRegs, h.getMem (SG_CB_REGS + BitVec.ofNat 64 (8 * sgSlot r)) = g1.getReg r) :
    ∃ h', Steps emuSignImage h 8 8 h' ∧
      h'.pc = h.getMem 0xfd9000#64 &&& ~~~1#64 ∧
      (∀ r ∈ cbRestoreRegs, h'.getReg r = g1.getReg r) ∧
      (∀ r : Reg, r ≠ .x6 → r ∉ cbRestoreRegs → h'.getReg r = h.getReg r) ∧
      (∀ a, h'.getMem a = h.getMem a) := by
  have st := symRun_sound b_nat_cb_exit codeAt_NAT_vm_cb_exit h hpc (by
    simp only [Result.obligs, b_nat_cb_exit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1, SG_CB_REGS]; decide)
  refine ⟨b_nat_cb_exit.res.toState h, st, ?_, ?_, ?_, fun _ => rfl⟩
  · simp only [Result.toState_pc, b_nat_cb_exit.res, E.eval, Addr.eval, memEval, hs1, SG_CB_REGS]; rfl
  · intro r hr
    have hrg := hregs r hr
    simp only [cbRestoreRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Result.toState_getReg, b_nat_cb_exit.res, RegFile.get, E.eval, Addr.eval, memEval, hs1]; exact hrg)
  · intro r hne hr
    cases r <;> first | exact absurd rfl hne | rfl | (simp [cbRestoreRegs] at hr)

/-- Universal `vm_cb` bridge for `HybRunAt SG_CB_REGS` exiting at a `NAT_CALL` target (`vm_cb_exit` or `cb_exit_ms`)! -/
theorem cb_hyb_bridge_gen {h : MachineState} {ep rp : Word} {α : Type}
    {ideal : OracleComp HashSpec α} {m k_ent : Nat} {exitIdx : Nat} {exitNpc : Word}
    {P : MachineState → α → ExecCost → Prop}
    (hent : ∃ h1, Steps emuSignImage h k_ent k_ent h1 ∧
      SgHostMatchesAt SG_CB_REGS h1 (cbGuestInit h ep rp) ∧
      (∀ r ∈ cbHostKeep, h1.getReg r = h.getReg r) ∧
      h1.getMem 0xfd9000#64 = h.getReg .x1 ∧
      (∀ a : Word, (a.toNat < 0xfd9000 ∨ 0xfd9108 ≤ a.toNat) → h1.getMem a = h.getMem a))
    (hcb0 : h.getMem SG_CB_REGS = 0#64)
    (hidx : exitIdx < 4341)
    (hhot : sgHotTarget exitIdx = some exitNpc)
    (hnpc_al : exitNpc &&& ~~~1#64 = exitNpc)
    (hrun : HybRunAt SG_CB_REGS (cbGuestInit h ep rp) ideal m (fun g1 a c =>
      (0x1000 ≤ g1.pc.toNat ∧ g1.pc.toNat % 4 = 0 ∧ (g1.pc.toNat - 0x1000) / 4 = exitIdx) ∧ P g1 a c)) :
    SimRun emuSignImage h ideal (k_ent + m + 29) (fun h3 a c =>
      ∃ g1 c_in ke, ke ≤ 29 ∧ c = (ExecCost.mk k_ent k_ent 0 0).add (c_in.add ⟨ke, ke, 0, 0⟩) ∧
        P g1 a c_in ∧
        h3.pc = exitNpc ∧
        h3.getReg .x9 = SG_CB_REGS ∧
        (∀ r ∈ natEntryRegs, h3.getReg r = g1.getReg r) ∧
        (∀ r ∈ cbHostKeep, h3.getReg r = h.getReg r) ∧
        (∀ r ∈ cbRestoreRegs, h3.getMem (SG_CB_REGS + BitVec.ofNat 64 (8 * sgSlot r)) = g1.getReg r) ∧
        h3.getMem 0xfd9000#64 = h.getReg .x1 ∧
        (∀ a : Word, SafeWord a → h3.getMem a = g1.getMem a) ∧
        (∀ a : Word, ¬SafeWord a → (a.toNat < 0xfd9000 ∨ 0xfd9108 ≤ a.toNat) → h3.getMem a = h.getMem a) ∧
        h3.getMem SG_CB_REGS = 0#64) := by
  obtain ⟨h1, st1, hm1, h1_keep, h1_ra, h1_out⟩ := hent
  have hs1 := SimRun.steps_then st1 (hrun h1 hm1)
  refine (hs1.then_steps_var (M := 29) fun h2 a c ⟨c_in, ⟨g1, hm2, hf2, hpc1, hp1⟩, _, hc_eq⟩ _ => by
    obtain ⟨h3, ke, hke, st3, h3_pc, _, _, h3_s1, _, _, h3_ent, h3_keep, h3_mem⟩ :=
      emu_sg_nat_enter_fast_at (Or.inr rfl) hm2 hpc1 hidx hhot hnpc_al
    have hsave_ns : ¬SafeWord 0xfd9000#64 := by unfold SafeWord VM_LO VM_HI; decide
    have hsave_nr : ∀ r : Reg, (0xfd9000#64 : Word) ≠ SG_CB_REGS + BitVec.ofNat 64 (8 * sgSlot r) := by
      intro r heq; have hr := sgSlot_lt r; have ht := congrArg BitVec.toNat heq
      simp only [SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega
    have h3_ra : h3.getMem 0xfd9000#64 = h.getReg .x1 := by
      rw [h3_mem, hf2.2 _ hsave_ns hsave_nr, h1_ra]
    have h3_out : ∀ w : Word, ¬SafeWord w → (w.toNat < 0xfd9000 ∨ 0xfd9108 ≤ w.toNat) → h3.getMem w = h.getMem w := by
      intro w hns hout
      rw [h3_mem]
      have hnr : ∀ r : Reg, w ≠ SG_CB_REGS + BitVec.ofNat 64 (8 * sgSlot r) := by
        intro r heq; have hr := sgSlot_lt r; have ht := congrArg BitVec.toNat heq
        simp only [SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega
      exact (hf2.2 w hns hnr).trans (h1_out w hout)
    exact ⟨ke, ke, h3, hke, st3, g1, c_in, ke, hke, by rw [hc_eq]; simp [ExecCost.add, Nat.add_assoc], hp1,
      h3_pc, h3_s1, h3_ent, fun r hr => (h3_keep r hr).trans (hf2.1 r hr |>.trans (h1_keep r hr)),
      fun r _ => (h3_mem _).trans (hm2.regsH r), h3_ra,
      fun w hw => (h3_mem w).trans (hm2.memH w hw), h3_out, (h3_mem _).trans hm2.cbZeroH⟩).conseq (by omega) fun _ _ _ x _ => x

/-- Combined registers restored from guest `g1` on `vm_cb_exit` (16 registers: `natEntryRegs ∪ cbRestoreRegs`, incl. `.x5 = T0`). -/
def cbOutRegs : List Reg :=
  [.x2, .x5, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x20, .x23, .x24]

/-- Host registers untouched by `vm_cb_enter` + VM + `vm_cb_exit` (preserved from `h`). -/
def cbKeepOutRegs : List Reg := [.x19, .x21, .x22, .x25, .x26, .x27]

/-- Universal `cb_ret` bridge: cold routine in `SG_CB_REGS` returns via `jr ra` (`CB_RET_SLOT = 0x1328`)
    directly into `NAT_PC_vm_cb_exit` (8w), returning to native `h.getReg .x1 &&& ~~~1`! Overhead: `≤ 66` cycles (`29 + 29 + 8`). -/
theorem cb_ret_bridge {h : MachineState} {ep : Word} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hpc : h.pc = NAT_PC_vm_cb_enter)
    (ht0 : 0xfd4000#64 + (h.getReg .x5 <<< 3) = 0xfce000#64 + (ep <<< 1))
    (huops : UopsAt h)
    (hcb0 : h.getMem SG_CB_REGS = 0#64)
    (hs4 : h.getMem 0xfd9128#64 = SG_PC_S4_BASE)
    (hrun : HybRunAt SG_CB_REGS (cbGuestInitAt h ep) ideal m (fun g1 a c => g1.pc = CB_RET_SLOT ∧ P g1 a c)) :
    SimRun emuSignImage h ideal (m + 69) (fun h4 a c =>
      ∃ g1 c_in, P g1 a c_in ∧
        c.steps ≤ c_in.steps + 69 ∧ c.cycles ≤ c_in.cycles + 66 ∧
        c.blocks = c_in.blocks ∧ c.calls = c_in.calls ∧
        h4.pc = h.getReg .x1 &&& ~~~1#64 ∧
        (∀ r ∈ cbOutRegs, h4.getReg r = g1.getReg r) ∧
        (∀ r ∈ cbKeepOutRegs, h4.getReg r = h.getReg r) ∧
        (∀ a : Word, SafeWord a → h4.getMem a = g1.getMem a) ∧
        (∀ a : Word, ¬SafeWord a → (a.toNat < 0xfd9000 ∨ 0xfd9108 ≤ a.toNat) → h4.getMem a = h.getMem a) ∧
        h4.getMem SG_CB_REGS = 0#64) := by
  have hraw := cb_hyb_bridge_gen (exitIdx := 202) (exitNpc := NAT_PC_vm_cb_exit)
    (cb_enter_step hpc ht0 huops hcb0 hs4) hcb0 (by decide) (by decide) (by decide)
    (hrun.conseq le_rfl fun g1 a c ⟨hpc1, hp1⟩ _ => ⟨by rw [hpc1]; decide, hp1⟩)
  refine (hraw.then_steps_var (M := 8) fun h3 a c ⟨g1, c_in, ke, hke, hc_eq, hp1, h3_pc, h3_s1, h3_ent, h3_keep, h3_rst, h3_ra, h3_safe, h3_out, h3_cb0⟩ _ => by
    obtain ⟨h4, st_x, h4_pc, h4_rst, h4_oth, h4_mem⟩ := cb_exit_step h3_pc h3_s1 h3_rst
    refine ⟨8, 8, h4, le_rfl, st_x, g1, c_in, hp1,
      by simp [hc_eq, ExecCost.add]; omega, by simp [hc_eq, ExecCost.add]; omega,
      by simp [hc_eq, ExecCost.add], by simp [hc_eq, ExecCost.add],
      h4_pc.trans (by rw [h3_ra]), ?_, ?_,
      fun w hw => (h4_mem w).trans (h3_safe w hw),
      fun w hns hout => (h4_mem w).trans (h3_out w hns hout),
      (h4_mem _).trans h3_cb0⟩
    · intro r hr
      simp only [cbOutRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact h4_rst _ (by decide)
        | (rw [h4_oth _ (by decide) (by decide)]; exact h3_ent _ (by decide))
    · intro r hr
      simp only [cbKeepOutRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [h4_oth _ (by decide) (by decide)]; exact h3_keep _ (by decide))).conseq (by omega) fun _ _ _ x _ => x

/-- Universal `cb_exit_ms` bridge: cold routine in `SG_CB_REGS` (entered via `vm_cb_enter` OR `cb_tree3`/`vm_cb_enter+8`)
    exits at `SG_CB_EXIT_PC = 0x3c7c` (slot 2847 -> `NAT_PC_cb_exit_ms`), restoring host `s0 = 0xfce000`, `s1, s4`
    from `SG_HOST_SAVE + 16, +32` (`0xfd9118, 0xfd9128`) and jumping directly to `SG_PC_NAT_RET` with `a0 = g1.getReg .x10`! -/
theorem cb_exit_ms_bridge {h : MachineState} {ep rp : Word} {α : Type}
    {ideal : OracleComp HashSpec α} {m k_ent : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hent : ∃ h1, Steps emuSignImage h k_ent k_ent h1 ∧
      SgHostMatchesAt SG_CB_REGS h1 (cbGuestInit h ep rp) ∧
      (∀ r ∈ cbHostKeep, h1.getReg r = h.getReg r) ∧
      h1.getMem 0xfd9000#64 = h.getReg .x1 ∧
      (∀ a : Word, (a.toNat < 0xfd9000 ∨ 0xfd9108 ≤ a.toNat) → h1.getMem a = h.getMem a))
    (hcb0 : h.getMem SG_CB_REGS = 0#64)
    (hrun : HybRunAt SG_CB_REGS (cbGuestInit h ep rp) ideal m (fun g1 a c => g1.pc = SG_CB_EXIT_PC ∧ P g1 a c)) :
    SimRun emuSignImage h ideal (k_ent + m + 36) (fun h4 a c =>
      ∃ g1 c_in, P g1 a c_in ∧
        c.steps ≤ c_in.steps + (k_ent + 36) ∧ c.cycles ≤ c_in.cycles + (k_ent + 36) ∧
        c.blocks = c_in.blocks ∧ c.calls = c_in.calls ∧
        h4.pc = SG_PC_NAT_RET ∧
        h4.getReg .x10 = g1.getReg .x10 ∧
        h4.getReg .x8 = 0xfce000#64 ∧
        h4.getReg .x9 = h.getMem 0xfd9118#64 ∧
        h4.getReg .x20 = h.getMem 0xfd9128#64 ∧
        (∀ a : Word, SafeWord a → h4.getMem a = g1.getMem a) ∧
        (∀ a : Word, ¬SafeWord a → (a.toNat < 0xfd9000 ∨ 0xfd9108 ≤ a.toNat) → h4.getMem a = h.getMem a) ∧
        h4.getMem SG_CB_REGS = 0#64) := by
  have hraw := cb_hyb_bridge_gen (exitIdx := 2847) (exitNpc := NAT_PC_cb_exit_ms)
    hent hcb0 (by decide) (by decide) (by decide)
    (hrun.conseq le_rfl fun g1 a c ⟨hpc1, hp1⟩ _ => ⟨by rw [hpc1]; decide, hp1⟩)
  refine (hraw.then_steps_var (M := 5) fun h3 a c ⟨g1, c_in, ke, hke, hc_eq, hp1, h3_pc, _, h3_ent, _, _, _, h3_safe, h3_out, h3_cb0⟩ _ => by
    have st_m := symRun_sound b_nat_cb_exit_ms codeAt_NAT_cb_exit_ms h3 h3_pc (by
      simp only [Result.obligs, b_nat_cb_exit_ms.res, Oblig.all])
    set h4 := b_nat_cb_exit_ms.res.toState h3
    have hns : ∀ a : Word, 0xfd9108 ≤ a.toNat → a.toNat < 0xfd9130 → ¬SafeWord a := fun a hlo hhi => by
      unfold SafeWord VM_LO VM_HI; omega
    refine ⟨5, 5, h4, le_rfl, st_m, g1, c_in, hp1,
      by simp [hc_eq, ExecCost.add]; omega, by simp [hc_eq, ExecCost.add]; omega,
      by simp [hc_eq, ExecCost.add], by simp [hc_eq, ExecCost.add],
      ?_, ?_, ?_, ?_, ?_,
      fun w hw => h3_safe w hw,
      fun w hw hout => h3_out w hw hout,
      h3_cb0⟩
    · simp only [h4, Result.toState_pc, b_nat_cb_exit_ms.res, E.eval]; decide
    · exact h3_ent .x10 (by decide)
    · simp only [h4, Result.toState_getReg, b_nat_cb_exit_ms.res, RegFile.get, E.eval]
    · simp only [h4, Result.toState_getReg, b_nat_cb_exit_ms.res, RegFile.get, E.eval, Addr.eval, memEval]
      exact h3_out 0xfd9118#64 (hns _ (by decide) (by decide)) (Or.inr (by decide))
    · simp only [h4, Result.toState_getReg, b_nat_cb_exit_ms.res, RegFile.get, E.eval, Addr.eval, memEval]
      exact h3_out 0xfd9128#64 (hns _ (by decide) (by decide)) (Or.inr (by decide))).conseq (by omega) fun _ _ _ x _ => x

/-- 2-exit callback bridge for `u_word` inside `NAT_CODE_u1_offers`:
    cold routine in `SG_CB_REGS` (entered at `NAT_PC_vm_cb_enter` with `retPc = CB_RET_SLOT`) EITHER
    - returns via `CB_RET_SLOT` (`0x1328`) → `vm_cb_exit` → resumes native `u1_offers` at `h.getReg .x1 &&& ~~~1`, OR
    - exits via `SG_CB_EXIT_PC` (`0x3c7c`) → `cb_exit_ms` → returns directly to `SG_PC_NAT_RET` (on accept or exhaust)!
    Overhead: `≤ 69` cycles (`29 + 31 + 8`). -/
theorem cb_ret_or_exit_ms_bridge {h : MachineState} {ep : Word} {α : Type}
    {ideal : OracleComp HashSpec α} {m : Nat}
    {P_ret P_exit : MachineState → α → ExecCost → Prop}
    (hpc : h.pc = NAT_PC_vm_cb_enter)
    (ht0 : 0xfd4000#64 + (h.getReg .x5 <<< 3) = 0xfce000#64 + (ep <<< 1))
    (huops : UopsAt h)
    (hcb0 : h.getMem SG_CB_REGS = 0#64)
    (hs4 : h.getMem 0xfd9128#64 = SG_PC_S4_BASE)
    (hrun : HybRunAt SG_CB_REGS (cbGuestInitAt h ep) ideal m (fun g1 a c =>
      (g1.pc = CB_RET_SLOT ∧ P_ret g1 a c) ∨ (g1.pc = SG_CB_EXIT_PC ∧ P_exit g1 a c))) :
    SimRun emuSignImage h ideal (m + 69) (fun h4 a c =>
      (∃ g1 c_in, P_ret g1 a c_in ∧
        c.steps ≤ c_in.steps + 69 ∧ c.cycles ≤ c_in.cycles + 69 ∧
        c.blocks = c_in.blocks ∧ c.calls = c_in.calls ∧
        h4.pc = h.getReg .x1 &&& ~~~1#64 ∧
        (∀ r ∈ cbOutRegs, h4.getReg r = g1.getReg r) ∧
        (∀ r ∈ cbKeepOutRegs, h4.getReg r = h.getReg r) ∧
        (∀ a : Word, SafeWord a → h4.getMem a = g1.getMem a) ∧
        (∀ a : Word, ¬SafeWord a → (a.toNat < 0xfd9000 ∨ 0xfd9108 ≤ a.toNat) → h4.getMem a = h.getMem a) ∧
        h4.getMem SG_CB_REGS = 0#64) ∨
      (∃ g1 c_in, P_exit g1 a c_in ∧
        c.steps ≤ c_in.steps + 66 ∧ c.cycles ≤ c_in.cycles + 66 ∧
        c.blocks = c_in.blocks ∧ c.calls = c_in.calls ∧
        h4.pc = SG_PC_NAT_RET ∧
        h4.getReg .x10 = g1.getReg .x10 ∧
        h4.getReg .x8 = 0xfce000#64 ∧
        h4.getReg .x9 = h.getMem 0xfd9118#64 ∧
        h4.getReg .x20 = h.getMem 0xfd9128#64 ∧
        (∀ a : Word, SafeWord a → h4.getMem a = g1.getMem a) ∧
        (∀ a : Word, ¬SafeWord a → (a.toNat < 0xfd9000 ∨ 0xfd9108 ≤ a.toNat) → h4.getMem a = h.getMem a) ∧
        h4.getMem SG_CB_REGS = 0#64)) := by
  obtain ⟨h1, st1, hm1, h1_keep, h1_ra, h1_out⟩ := cb_enter_step hpc ht0 huops hcb0 hs4
  have hs1 := SimRun.steps_then st1 (hrun h1 hm1)
  refine (hs1.then_steps_var (M := 39) fun h2 a c ⟨c_in, ⟨g1, hm2, hf2, hcase⟩, _, hc_eq⟩ _ => by
    have hsave_ns : ¬SafeWord 0xfd9000#64 := by unfold SafeWord VM_LO VM_HI; decide
    have hsave_nr : ∀ r : Reg, (0xfd9000#64 : Word) ≠ SG_CB_REGS + BitVec.ofNat 64 (8 * sgSlot r) := by
      intro r heq; have hr := sgSlot_lt r; have ht := congrArg BitVec.toNat heq
      simp only [SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega
    have hout_of : ∀ (h3 : MachineState), (∀ w, h3.getMem w = h2.getMem w) →
        ∀ w : Word, ¬SafeWord w → (w.toNat < 0xfd9000 ∨ 0xfd9108 ≤ w.toNat) → h3.getMem w = h.getMem w := by
      intro h3 h3m w hns hout
      rw [h3m]
      have hnr : ∀ r : Reg, w ≠ SG_CB_REGS + BitVec.ofNat 64 (8 * sgSlot r) := by
        intro r heq; have hr := sgSlot_lt r; have ht := congrArg BitVec.toNat heq
        simp only [SG_CB_REGS, BitVec.toNat_add, BitVec.toNat_ofNat] at ht; omega
      exact (hf2.2 w hns hnr).trans (h1_out w hout)
    rcases hcase with ⟨hpc1, hp_ret⟩ | ⟨hpc1, hp_exit⟩
    · obtain ⟨h3, ke, hke, st3, h3_pc, _, _, h3_s1, _, _, h3_ent, h3_keep, h3_mem⟩ :=
        emu_sg_nat_enter_at (Or.inr rfl) (idx := 202) (npc := NAT_PC_vm_cb_exit)
          hm2 (by rw [hpc1]; decide) (by decide) (by decide) (by decide)
      obtain ⟨h4, st_x, h4_pc, h4_rst, h4_oth, h4_mem⟩ :=
        cb_exit_step h3_pc h3_s1 (fun r _ => (h3_mem _).trans (hm2.regsH r))
      have h3_ra : h3.getMem 0xfd9000#64 = h.getReg .x1 := by
        rw [h3_mem, hf2.2 _ hsave_ns hsave_nr, h1_ra]
      refine ⟨ke + 8, ke + 8, h4, by omega, st3.trans st_x, Or.inl ⟨g1, c_in, hp_ret,
        by simp [hc_eq, ExecCost.add]; omega, by simp [hc_eq, ExecCost.add]; omega,
        by simp [hc_eq, ExecCost.add], by simp [hc_eq, ExecCost.add],
        h4_pc.trans (by rw [h3_ra]), ?_, ?_,
        fun w hw => (h4_mem w).trans ((h3_mem w).trans (hm2.memH w hw)),
        fun w hns hout => (h4_mem w).trans (hout_of h3 h3_mem w hns hout),
        (h4_mem _).trans ((h3_mem _).trans hm2.cbZeroH)⟩⟩
      · intro r hr
        simp only [cbOutRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first
          | exact h4_rst _ (by decide)
          | (rw [h4_oth _ (by decide) (by decide)]; exact h3_ent _ (by decide))
      · intro r hr
        simp only [cbKeepOutRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (rw [h4_oth _ (by decide) (by decide)]; exact (h3_keep _ (by decide)).trans ((hf2.1 _ (by decide)).trans (h1_keep _ (by decide))))
    · obtain ⟨h3, ke, hke, st3, h3_pc, _, _, _, _, _, h3_ent, _, h3_mem⟩ :=
        emu_sg_nat_enter_at (Or.inr rfl) (idx := 2847) (npc := NAT_PC_cb_exit_ms)
          hm2 (by rw [hpc1]; decide) (by decide) (by decide) (by decide)
      have st_m := symRun_sound b_nat_cb_exit_ms codeAt_NAT_cb_exit_ms h3 h3_pc (by
        simp only [Result.obligs, b_nat_cb_exit_ms.res, Oblig.all])
      set h4 := b_nat_cb_exit_ms.res.toState h3
      have h3_out := hout_of h3 h3_mem
      have hns : ∀ a : Word, 0xfd9108 ≤ a.toNat → a.toNat < 0xfd9130 → ¬SafeWord a := fun a hlo hhi => by
        unfold SafeWord VM_LO VM_HI; omega
      refine ⟨ke + 5, ke + 5, h4, by omega, st3.trans st_m, Or.inr ⟨g1, c_in, hp_exit,
        by simp [hc_eq, ExecCost.add]; omega, by simp [hc_eq, ExecCost.add]; omega,
        by simp [hc_eq, ExecCost.add], by simp [hc_eq, ExecCost.add],
        ?_, ?_, ?_, ?_, ?_,
        fun w hw => (h3_mem w).trans (hm2.memH w hw),
        h3_out,
        (h3_mem _).trans hm2.cbZeroH⟩⟩
      · simp only [h4, Result.toState_pc, b_nat_cb_exit_ms.res, E.eval]; decide
      · exact h3_ent .x10 (by decide)
      · simp only [h4, Result.toState_getReg, b_nat_cb_exit_ms.res, RegFile.get, E.eval]
      · simp only [h4, Result.toState_getReg, b_nat_cb_exit_ms.res, RegFile.get, E.eval, Addr.eval, memEval]
        exact h3_out 0xfd9118#64 (hns _ (by decide) (by decide)) (Or.inr (by decide))
      · simp only [h4, Result.toState_getReg, b_nat_cb_exit_ms.res, RegFile.get, E.eval, Addr.eval, memEval]
        exact h3_out 0xfd9128#64 (hns _ (by decide) (by decide)) (Or.inr (by decide))).conseq (by omega) fun _ _ _ x _ => x

/-! ### Top-level hybrid simulation `TopRun` (no `cbHostKeep` restriction on `SG_VM_REGS`) -/

/-- Direct top-level hybrid simulation on `emuSignImage` from any host state `h` matching
    guest state `g` at `SG_VM_REGS` (without `HybFrame`'s `cbHostKeep` constraint, which
    only applies to nested `vm_cb` callbacks at `SG_CB_REGS`). -/
def TopRun (g : MachineState) {α : Type} (ideal : OracleComp HashSpec α)
    (M : Nat) (P : MachineState → α → ExecCost → Prop) : Prop :=
  ∀ h, SgHostMatches h g →
    SimRun emuSignImage h ideal M (fun h' a c => ∃ g', SgHostMatches h' g' ∧ P g' a c)

theorem TopRun.of_hybRun {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α}
    {M : Nat} {P : MachineState → α → ExecCost → Prop}
    (hr : HybRun g ideal M P) : TopRun g ideal M P := fun h hm =>
  (hr h hm).conseq le_rfl fun _ _ _ ⟨g', hm', _, hp⟩ _ => ⟨g', hm', hp⟩

theorem TopRun.conseq {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α}
    {m₁ m₂ : Nat} {P₁ P₂ : MachineState → α → ExecCost → Prop}
    (hr : TopRun g ideal m₁ P₁) (hm : m₁ ≤ m₂)
    (himp : ∀ g' a c, P₁ g' a c → c.steps ≤ m₁ → P₂ g' a c) :
    TopRun g ideal m₂ P₂ := fun h hm0 =>
  (hr h hm0).conseq hm fun _ a c ⟨g', hm', hp⟩ hst => ⟨g', hm', himp g' a c hp hst⟩

theorem TopRun.ret {g : MachineState} {α : Type} (a : α) :
    TopRun g (pure a) 0 (fun g' x c => g' = g ∧ x = a ∧ c = ⟨0, 0, 0, 0⟩) :=
  TopRun.of_hybRun (HybRun.ret a)

theorem TopRun.of_cold_steps_val {g g' : MachineState} {k cyc : Nat} {α : Type}
    (hcs : ColdSteps g k cyc g') (a : α) :
    TopRun g (pure a) (21 * k)
      (fun u x c => u = g' ∧ x = a ∧ c.steps ≤ 21 * k ∧ c.cycles ≤ 20 * k + cyc ∧ c.blocks = 0 ∧ c.calls = 0) :=
  TopRun.of_hybRun (HybRun.of_cold_steps_val hcs a)

theorem TopRun.of_cold_steps {g g' : MachineState} {k cyc : Nat}
    (hcs : ColdSteps g k cyc g') :
    TopRun g (pure ()) (21 * k)
      (fun u _ c => u = g' ∧ c.steps ≤ 21 * k ∧ c.cycles ≤ 20 * k + cyc ∧ c.blocks = 0 ∧ c.calls = 0) :=
  TopRun.of_hybRun (HybRun.of_cold_steps hcs)

theorem TopRun.steps_then {g g' : MachineState} {k cyc m : Nat}
    {α : Type} {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}
    (hcs : ColdSteps g k cyc g') (hr : TopRun g' ideal m P) :
    TopRun g ideal (21 * k + m)
      (fun u a c => ∃ (c0 c' : ExecCost), c0.steps ≤ 21 * k ∧ c0.cycles ≤ 20 * k + cyc ∧ c0.blocks = 0 ∧ c0.calls = 0 ∧
        P u a c' ∧ c'.steps ≤ m ∧ c = c0.add c') :=
  fun h hm => by
    obtain ⟨h1, hk, hc, hkle, hcle, st, hm1, _, _⟩ := hcs.emulate_at (Or.inl rfl) hm
    exact (SimRun.steps_then st (hr h1 hm1)).conseq (by omega) fun _ a c ⟨c', ⟨g'', hm'', hp⟩, hst', hc_eq⟩ _ =>
      ⟨g'', hm'', ⟨hk, hc, 0, 0⟩, c', hkle, hcle, rfl, rfl, hp, hst', hc_eq⟩

theorem TopRun.then_steps_var {g : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m M : Nat} {P Q : MachineState → α → ExecCost → Prop}
    (hr : TopRun g ideal m P)
    (hs : ∀ g1 a c, P g1 a c → c.steps ≤ m →
      ∃ k cyc g2, k ≤ M ∧ ColdSteps g1 k cyc g2 ∧
        ∀ hk hc, hk ≤ 21 * k → hc ≤ 20 * k + cyc → Q g2 a (c.add ⟨hk, hc, 0, 0⟩)) :
    TopRun g ideal (m + 21 * M) Q :=
  fun h hm =>
    (hr h hm).then_steps_var (M := 21 * M) fun h1 a c ⟨g1, hm1, hp⟩ hst => by
      obtain ⟨k, cyc, g2, hkM, hcs, hq⟩ := hs g1 a c hp hst
      obtain ⟨h2, hk, hc, hkle, hcle, st, hm2, _, _⟩ := hcs.emulate_at (Or.inl rfl) hm1
      exact ⟨hk, hc, h2, by omega, st, g2, hm2, hq hk hc hkle hcle⟩

theorem TopRun.then_steps {g : MachineState} {α : Type}
    {ideal : OracleComp HashSpec α} {m k cyc : Nat} {P : MachineState → α → ExecCost → Prop}
    {f : MachineState → MachineState}
    (hr : TopRun g ideal m P)
    (hs : ∀ g1 a c, P g1 a c → c.steps ≤ m → ColdSteps g1 k cyc (f g1)) :
    TopRun g ideal (m + 21 * k)
      (fun u a c => ∃ g1 c' hk hc, P g1 a c' ∧ c'.steps ≤ m ∧ u = f g1 ∧
        hk ≤ 21 * k ∧ hc ≤ 20 * k + cyc ∧ c = c'.add ⟨hk, hc, 0, 0⟩) :=
  hr.then_steps_var fun g1 a c hp hst =>
    ⟨k, cyc, f g1, le_rfl, hs g1 a c hp hst, fun hk hc hkle hcle => ⟨g1, c, hk, hc, hp, hst, rfl, hkle, hcle, rfl⟩⟩

theorem TopRun.bind {g : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop}
    {P₂ : MachineState → α → ExecCost → MachineState → β → ExecCost → Prop}
    (h₁ : TopRun g ideal₁ m₁ P₁)
    (h₂ : ∀ g1 a c₁, P₁ g1 a c₁ → c₁.steps ≤ m₁ → TopRun g1 (ideal₂ a) m₂ (P₂ g1 a c₁)) :
    TopRun g (ideal₁ >>= ideal₂) (m₁ + m₂)
      (fun u b c => ∃ g1 a c₁ c₂, P₁ g1 a c₁ ∧ c₁.steps ≤ m₁ ∧
        P₂ g1 a c₁ u b c₂ ∧ c₂.steps ≤ m₂ ∧ c = c₁.add c₂) :=
  fun h hm => by
    refine ((h₁ h hm).bind (P₂ := fun _ a c₁ h2 b c₂ =>
        ∃ g1, P₁ g1 a c₁ ∧ ∃ g2, SgHostMatches h2 g2 ∧ P₂ g1 a c₁ g2 b c₂)
      fun h1 a c₁ ⟨g1, hm1, hp1⟩ hst1 =>
        (h₂ g1 a c₁ hp1 hst1 h1 hm1).conseq le_rfl fun _ b c₂ ⟨g2, hm2, hp2⟩ _ =>
          ⟨g1, hp1, g2, hm2, hp2⟩).conseq le_rfl ?_
    rintro _ b c ⟨_, a, c₁, c₂, _, hst1, ⟨g1, hp1, g2, hm2, hp2⟩, hst2, hc_eq⟩ _
    exact ⟨g2, hm2, g1, a, c₁, c₂, hp1, hst1, hp2, hst2, hc_eq⟩

theorem TopRun.bind_flat {g : MachineState} {α β : Type}
    {ideal₁ : OracleComp HashSpec α} {ideal₂ : α → OracleComp HashSpec β}
    {m₁ m₂ : Nat}
    {P₁ : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h₁ : TopRun g ideal₁ m₁ P₁)
    (h₂ : ∀ g1 a c₁, P₁ g1 a c₁ → c₁.steps ≤ m₁ → TopRun g1 (ideal₂ a) m₂ (fun u b c₂ => Q u b (c₁.add c₂))) :
    TopRun g (ideal₁ >>= ideal₂) (m₁ + m₂) Q :=
  (h₁.bind h₂).conseq le_rfl fun _ _ _ ⟨_, _, _, _, _, _, hq, _, hc⟩ _ => hc ▸ hq

theorem TopRun.map {g : MachineState} {α β : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hr : TopRun g ideal m P) (f : α → β) :
    TopRun g (f <$> ideal) m (fun u b c => ∃ a, P u a c ∧ b = f a) := by
  have h1 := hr.bind (m₂ := 0) (ideal₂ := fun a => pure (f a))
    (P₂ := fun g1 a _ u b c₂ => u = g1 ∧ b = f a ∧ c₂ = ⟨0, 0, 0, 0⟩)
    (fun g1 a _ _ _ => TopRun.ret (f a))
  rw [show ideal >>= (fun a => pure (f a)) = f <$> ideal from by simp [map_eq_bind_pure_comp]] at h1
  exact h1.conseq (by omega) fun u b c ⟨g1, a, c₁, c₂, hp, _, ⟨hu, hb, hc2⟩, _, hc⟩ _ => by
    subst hu hc2; exact ⟨a, by simpa [hc, ExecCost.add] using hp, hb⟩

theorem TopRun.of_hash {g : MachineState} {q : Query}
    (hf : fetch signImage g = some (.base .ECALL))
    (ht0 : g.getReg .x5 = 0#64)
    (hv : hashArgumentsValid g = true)
    (hsafe : SafeHash g)
    (hcold : ColdPC g.pc)
    (hq : hashInput g = q) :
    TopRun g (hQuery q) 24
      (fun u a c => u = writeHash g a ∧ c.steps ≤ 24 ∧
        c.cycles ≤ 23 + ORACLE_QUERY_RISCV_CYCLES * q.blocks ∧ c.blocks = q.blocks ∧ c.calls = 1) :=
  TopRun.of_hybRun (HybRun.of_hash hf ht0 hv hsafe hcold hq)

/-- Direct-to-`VM_FETCH` native hot block (for inline top-level loops like `cf_limbs` and `bgs_climb`
    that update `s2` and jump directly to `SG_PC_VM_FETCH`). -/
theorem TopRun.of_nat_fetch {g : MachineState} {idx : Nat} {npc : Word}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < 4341)
    (hhot : sgHotTarget idx = some npc)
    (hnpc_al : npc &&& ~~~1#64 = npc)
    (hnat : ∀ h0 h_nat, SgHostMatches h0 g →
      h_nat.pc = npc →
      h_nat.getReg .x1  = SG_PC_NAT_RET →
      h_nat.getReg .x8  = 0xfce000#64 →
      h_nat.getReg .x9  = SG_VM_REGS →
      h_nat.getReg .x18 = 0xfce000#64 + ((g.pc + 4#64) <<< 1) →
      h_nat.getReg .x20 = SG_PC_S4_BASE →
      (∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r) →
      (∀ a, h_nat.getMem a = h0.getMem a) →
      SimRun emuSignImage h_nat ideal m (fun h_ret a c =>
        ∃ g', SgHostMatches h_ret g' ∧
          (∀ ke, ke ≤ 31 → P g' a ((ExecCost.mk ke ke 0 0).add c)))) :
    TopRun g ideal (31 + m) P :=
  fun h0 hm0 => by
    obtain ⟨h_nat, ke, hke, ste, hnpc, hx1, hs0, hs1, hs2, hs4, hregs, _, hmem⟩ :=
      emu_sg_nat_enter_at (Or.inl rfl) hm0 hpc_idx hidx hhot hnpc_al
    have hrun := hnat h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hmem
    exact (SimRun.steps_then ste hrun).conseq (by omega) fun _ a c ⟨c', ⟨g', hm', hp⟩, _, hc_eq⟩ _ =>
      ⟨g', hm', hc_eq ▸ hp ke hke⟩

/-- Top-level 1-way native call (returning via `SG_PC_NAT_RET`) without `cbHostKeep` restriction! -/
theorem TopRun.of_nat_sim_raw {g : MachineState} {idx : Nat} {npc : Word}
    {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (hpc_idx : 0x1000 ≤ g.pc.toNat ∧ g.pc.toNat % 4 = 0 ∧ (g.pc.toNat - 0x1000) / 4 = idx)
    (hidx : idx < 4341)
    (hhot : sgHotTarget idx = some npc)
    (hnpc_al : npc &&& ~~~1#64 = npc)
    (hnat : ∀ h0 h_nat, SgHostMatches h0 g →
      h_nat.pc = npc →
      h_nat.getReg .x1  = SG_PC_NAT_RET →
      h_nat.getReg .x8  = 0xfce000#64 →
      h_nat.getReg .x9  = SG_VM_REGS →
      h_nat.getReg .x18 = 0xfce000#64 + ((g.pc + 4#64) <<< 1) →
      h_nat.getReg .x20 = SG_PC_S4_BASE →
      (∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r) →
      (∀ a, h_nat.getMem a = h0.getMem a) →
      SimRun emuSignImage h_nat ideal m (fun h_ret a c =>
        ∃ g',
          h_ret.pc = SG_PC_NAT_RET ∧
          h_ret.getReg .x8  = 0xfce000#64 ∧
          h_ret.getReg .x9  = SG_VM_REGS ∧
          h_ret.getReg .x20 = SG_PC_S4_BASE ∧
          (∀ (i : Nat) (u : Word), i < 4341 → sgUopsOpt[i]? = some (some u) →
            h_ret.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = u) ∧
          (∀ r : Reg, r ∉ natExitClob →
            h_ret.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)) = g'.getReg r) ∧
          (∀ r ∈ natExitClob, h_ret.getReg r = g'.getReg r) ∧
          g'.pc = (g'.getReg .x1) &&& ~~~1#64 ∧
          (∀ a : Word, SafeWord a → h_ret.getMem a = g'.getMem a) ∧
          h_ret.getMem SG_CB_REGS = 0#64 ∧
          (∀ ke, ke ≤ 31 → P g' a ((ExecCost.mk ke ke 0 0).add (c.add ⟨11, 11, 0, 0⟩))))) :
    TopRun g ideal (42 + m + 18) P :=
  fun h0 hm0 => by
    obtain ⟨h_nat, ke, hke, ste, hnpc, hx1, hs0, hs1, hs2, hs4, hregs, _, hmem⟩ :=
      emu_sg_nat_enter_at (Or.inl rfl) hm0 hpc_idx hidx hhot hnpc_al
    have hrun := hnat h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hmem
    have h1 := SimRun.steps_then ste hrun
    have h2 := h1.then_steps_var (M := 18)
      (Q := fun h' a c => ∃ g', SgHostMatches h' g' ∧ P g' a c)
      fun h_ret a c ⟨c', ⟨g', hr_pc, hr_s0, hr_s1, hr_s4,
        huops, hkeep_r, hclob, hgpc', hmsafe, hcb0, hp⟩, _, hc_eq⟩ _ => by
      obtain ⟨h', stx, hm', _, _⟩ :=
        emu_sg_nat_exit_at (Or.inl rfl) hm0 hr_pc hr_s0 hr_s1 hr_s4 huops hkeep_r hclob hgpc' hmsafe hcb0
      refine ⟨11, 11, h', by decide, stx, g', hm', ?_⟩
      have hassoc : ((ExecCost.mk ke ke 0 0).add c').add ⟨11, 11, 0, 0⟩ =
          (ExecCost.mk ke ke 0 0).add (c'.add ⟨11, 11, 0, 0⟩) := by
        simp [ExecCost.add, Nat.add_assoc]
      rw [hc_eq, hassoc]
      exact hp ke hke
    exact h2.conseq (by omega) fun _ _ _ h' _ => h'

theorem TopRun.halt_from_init {α : Type} {sk : SecretKey} {msg : Message}
    {ideal : OracleComp HashSpec α} {M : Nat}
    {P : MachineState → α → ExecCost → Prop}
    {R : Execution → α → Nat → Nat → Prop}
    (hrun : TopRun (bootGuestInit sk msg) ideal M P)
    (hfuel : 6_700_000 + M + 25 ≤ CYCLE_LIMIT)
    (hhalt : ∀ g a c, P g a c → c.steps ≤ M →
      fetch signImage g = some (.base .ECALL) ∧
      ColdPC g.pc ∧
      g.getReg .x5 = 1#64 ∧
      ∀ (h_ec : MachineState) (k_boot ke : Nat),
        k_boot ≤ 6_700_000 → ke ≤ 24 →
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
        emu_sg_ecall_pre hm_g (fetch_sgGuestImage_of_signImage hf_ec) hcold_u hnostub
      have hsafe_mem : ∀ w : Word, SafeWord w → he.getMem w = g.getMem w := fun w hw =>
        (hmem w).trans (hm_g.memH w hw)
      have hcyc : (c.add ⟨ke, ke, 0, 0⟩).cycles + 1 = k_boot + c'.cycles + ke + 1 := by
        simp only [hc_eq, ExecCost.add]
      have hbl : (c.add ⟨ke, ke, 0, 0⟩).blocks = c'.blocks := by simp [hc_eq, ExecCost.add]
      have hca : (c.add ⟨ke, ke, 0, 0⟩).calls = c'.calls := by simp [hc_eq, ExecCost.add]
      refine ⟨ke, ke, he, by omega, ste, hfe, h5.trans hx5, ?_⟩
      rw [h10, hcyc, hbl, hca]
      exact hR he k_boot ke hk_boot (by omega) hsafe_mem (h5.trans hx5) h10
  exact h2.halt (by omega) fun he a c h _ => h

end ShrincsGolfCandidate.S2769.Machine.HybridSafe
