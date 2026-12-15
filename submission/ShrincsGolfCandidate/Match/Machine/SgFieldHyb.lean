-- PiHiker, modified 2026-12-15. Integrate the 47-word multiplier from @yukonautominer PR 965.
-- Source 9104a4ce8f5657418a32eeebb9b418de6f3e3477, Layr-Labs/shrincs.golf (Apache-2.0).
-- PiHiker, modified 2026-12-15. Give the native entry link to poly_at and account for its shorter prologue.
-- Based on @abhay, Layr-Labs/shrincs.golf PR 925,
-- 649d9f9df4ce746c269b46f653a196a5ae3f8326 (Apache-2.0).
import ShrincsGolfCandidate.Match.Machine.SgNatWrap
import ShrincsGolfCandidate.Match.Machine.TreeLeafFieldRun

/-!
# Hybrid VM Specs for Field Routines (`SgFieldHyb.lean`)

In `C6-Gold-v2`:
- `mulmod` (`SG_PC_mulmod = 0x1f10`, slots `964..1013`) is hot native (`NAT_PC_mulmod`);
- `cf_limbs` (`SG_PC_coefs + 4 * 54`, slots `1068..1078`) is hot native (`NAT_PC_cf_limbs`,
  wrapped by `SgNatWrap.top_cf_limbs`);
- `poly_at` (`SG_PC_poly_at = 0x2118`, slot `1094`) is hot native (`NAT_PC_poly_at`, calling `NAT_PC_mulmod`);
- the outer loops of `coefs` (`SG_PC_coefs = 0x1fd8`, slots `1014..1067` and `1079..1093`) are 100% cold.

Exports (in `ShrincsGolfCandidate.S2769.Machine.SgFieldHyb`):
- `hyb_mulmod_clob_at` / `hyb_mulmod_clob`: `HybRunAt` / `HybRun` native `mulmod` preserving `mulmodClob`
  (`≤ 110` host steps, `≤ 116` host cycles)
- `polyAt_hyb_at` / `polyAt_hyb` / `polyAt_top`: native `poly_at` (`≤ 1470` host steps, `≤ 2060` host cycles)
- `coefs_top`: `TopRun` hybrid `coefs` (`≤ 155054` host steps, `Cost c 217444 13`)
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgFieldHyb

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs hiding CoefAt
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap
open ShrincsGolfCandidate.S2769.Machine.FieldRun

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Shared Safe Memory Helpers -/

private theorem safeAv_low {a : Word} (h8 : a.toNat % 8 = 0) (hhi : a.toNat + 8 ≤ VM_LO) :
    safeAccessValid a 8 = true := by
  have hmb : VM_LO ≤ MEMORY_BYTES := by decide
  exact safeAccessValid_of_nat a 8 (by omega) h8 (Or.inl (by omega))

private theorem safeAv_stk {sp : Word} {n k : Nat}
    (hsp : sp.toNat % 8 = 0 ∧ 0x200000 + n ≤ sp.toNat ∧ sp.toNat ≤ MEMORY_BYTES)
    (hsafe : sp.toNat ≤ VM_LO ∨ VM_HI + n ≤ sp.toNat)
    (hk1 : 8 ≤ k) (hk2 : k ≤ n) (hk8 : k % 8 = 0) :
    safeAccessValid (sp + BitVec.ofNat 64 (2 ^ 64 - k)) 8 = true := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  have hto : (sp + BitVec.ofNat 64 (2 ^ 64 - k)).toNat = sp.toNat - k := by
    rw [wadd, wof]; omega
  refine safeAccessValid_of_nat _ 8 (by omega) (by omega) ?_
  rcases hsafe with hlo | hhi
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem safeAv_stk_off {sp : Word} {n : Nat} {d o : Word}
    (hsp : sp.toNat % 8 = 0 ∧ 0x200000 + n ≤ sp.toNat ∧ sp.toNat ≤ MEMORY_BYTES)
    (hsafe : sp.toNat ≤ VM_LO ∨ VM_HI + n ≤ sp.toNat)
    (hn8 : n % 8 = 0) (hd : d.toNat = 2 ^ 64 - n)
    (ho1 : o.toNat + 8 ≤ n) (ho8 : o.toNat % 8 = 0) :
    safeAccessValid (sp + d + o) 8 = true := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  have hto : (sp + d + o).toNat = sp.toNat - n + o.toNat := by
    rw [wadd, wadd, hd]; omega
  refine safeAccessValid_of_nat _ 8 (by omega) (by omega) ?_
  rcases hsafe with hlo | hhi
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-! ### 1. Native `mulmod` preserving `mulmodClob` (`HybRunAt rb`, `≤ 110` steps, `≤ 116` cycles) -/

theorem hyb_mulmod_clob_at {rb : Word} (hrb : validRegBase rb)
    (g : MachineState) (hpc : g.pc = SG_PC_mulmod)
    (acc x c : Nat) (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs g .x10 .x11 .x12 acc) (h13 : g.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs g .x14 .x15 .x16 c) :
    HybRunAt rb g (pure ()) 110 (fun u _ cst =>
      cst.cycles ≤ 116 ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      NatRegs u .x10 .x11 .x12 ((acc * x + c) % P_F) ∧
      u.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) ∧
      Ret g u mulmodClob []) :=
  HybRunAt.of_nat_steps hrb (idx := 964) (npc := NAT_PC_mulmod) (k := 50) (cyc := 74)
    (by rw [hpc]; decide) (by decide) rfl (by decide)
    fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs _ hmem => by
      have ha_n : NatRegs h_nat .x10 .x11 .x12 acc :=
        ⟨(hregs .x10 (by decide)).trans ha.1, (hregs .x11 (by decide)).trans ha.2.1, (hregs .x12 (by decide)).trans ha.2.2⟩
      have hcr_n : NatRegs h_nat .x14 .x15 .x16 c :=
        ⟨(hregs .x14 (by decide)).trans hcr.1, (hregs .x15 (by decide)).trans hcr.2.1, (hregs .x16 (by decide)).trans hcr.2.2⟩
      obtain ⟨h_ret, st, hret, hn_r, hq17⟩ :=
        mulmod_emu h_nat hnpc acc x c hacc hx hcP hcx ha_n ((hregs .x13 (by decide)).trans h13) hcr_n
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      have r8 : h_ret.getReg .x8 = 0xfce000#64 := (hret.2.1 .x8 (by decide)).trans hs0
      have r9 : h_ret.getReg .x9 = rb := (hret.2.1 .x9 (by decide)).trans hs1
      have r20 : h_ret.getReg .x20 = SG_PC_S4_BASE := (hret.2.1 .x20 (by decide)).trans hs4
      have hkp : ∀ r ∈ cbHostKeep, h_ret.getReg r = h_nat.getReg r := fun r hr =>
        hret.2.1 r (by revert hr; cases r <;> decide)
      have hvm := memEqOutside_vm_safe hret.2.2 (by simp)
      refine ⟨h_ret, 47, 71, by decide, by decide, st, hpc_ret, r8, r9, r20, hkp, hvm, fun ke hke =>
        ⟨by simp; omega, rfl, rfl,
          ⟨(natPostGuest_getReg_clob (by decide)).trans hn_r.1,
           (natPostGuest_getReg_clob (by decide)).trans hn_r.2.1,
           (natPostGuest_getReg_clob (by decide)).trans hn_r.2.2⟩,
          (natPostGuest_getReg_clob (by decide)).trans hq17,
          natPostGuest_pc g h_ret,
          fun r hr => by
            by_cases hcl : r ∈ natExitClob
            · rw [natPostGuest_getReg_clob hcl, hret.2.1 r hr, hregs r (natExitClob_sub_entry r hcl)]
            · exact natPostGuest_getReg_keep hcl,
          fun a ha => by
            by_cases hsa : SafeWord a
            · rw [natPostGuest_getMem_safe hsa, hret.2.2 a ha, hmem a, hm0.memH a hsa]
            · exact natPostGuest_getMem_unsafe hsa⟩⟩

theorem hyb_mulmod_clob (g : MachineState) (hpc : g.pc = SG_PC_mulmod)
    (acc x c : Nat) (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs g .x10 .x11 .x12 acc) (h13 : g.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs g .x14 .x15 .x16 c) :
    HybRun g (pure ()) 110 (fun u _ cst =>
      cst.cycles ≤ 116 ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      NatRegs u .x10 .x11 .x12 ((acc * x + c) % P_F) ∧
      u.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) ∧
      Ret g u mulmodClob []) :=
  hyb_mulmod_clob_at (Or.inl rfl) g hpc acc x c hacc hx hcP hcx ha h13 hcr

/-! ### 2. Native `poly_at` (`SG_PC_poly_at = 0x2118`, slot 1094 -> `NAT_PC_poly_at`) -/

def POLY_AT_STEPS_HYB : Nat := 1470
def POLY_AT_CYC_HYB : Nat := 2050

/-- Hybrid `poly_at` at `SG_PC_poly_at` via native `NAT_PC_poly_at` (`≤ 1470` host steps, `≤ 2060` host cycles)
    for any register bank `rb`. -/
theorem polyAt_hyb_at {rb : Word} (hrb : validRegBase rb)
    (s : MachineState) (hpc : s.pc = SG_PC_poly_at)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (hsp : StackOK s 32)
    (hsp_safe : (s.getReg .x2).toNat ≤ VM_LO ∨ VM_HI + 32 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    HybRunAt rb s (pure ()) POLY_AT_STEPS_HYB (fun t _ c =>
      c.cycles ≤ POLY_AT_CYC_HYB ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret s t callerClob [stk s 32]) := by
  have hA : a.toNat % 8 = 0 ∧ 32 ≤ a.toNat ∧ a.toNat + 808 ≤ VM_LO ∧ a.toNat + 808 ≤ MEMORY_BYTES := by
    rcases ha with rfl | rfl | rfl <;> decide
  have hpos := hcs.pos
  have hlen := hcs.len
  have hrun := HybRunAt.of_nat_steps hrb (idx := 1094) (npc := NAT_PC_poly_at) (k := 1408) (cyc := 2008)
    (P := fun t c => c.cycles ≤ POLY_AT_CYC_HYB ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧ Ret s t callerClob [stk s 32])
    (by rw [hpc]; decide) (by decide) rfl (by decide)
    fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs _ hmem => by
      have hVM : VM_LO < 2 ^ 63 := by decide
      have hsafe_mem : ∀ k < 808, h_nat.getMem (a + BitVec.ofNat 64 k) = s.getMem (a + BitVec.ofNat 64 k) := fun k hk => by
        have hsw : SafeWord (a + BitVec.ofNat 64 k) := Or.inl (by rw [add_nat (by omega)]; omega)
        rw [hmem, hm0.memH _ hsw]
      have hN : ∀ j < cs.length, NodeAt h_nat (a + BitVec.ofNat 64 (32 * j)) (BitVec.ofNat 129 (cs.getD j 0)) := fun j hj => by
        obtain ⟨h0m, h1m, h2m⟩ := hcs.mem j hj
        rw [BitVec.add_assoc, bv_ofNat_add] at h1m h2m
        refine ⟨(hsafe_mem _ (by omega)).trans h0m, ?_, ?_⟩
        · rw [BitVec.add_assoc, bv_ofNat_add]; exact (hsafe_mem _ (by omega)).trans h1m
        · rw [BitVec.add_assoc, bv_ofNat_add]; exact (hsafe_mem _ (by omega)).trans h2m
      have hlast : h_nat.getMem (a + 800#64) = a + BitVec.ofNat 64 (32 * (cs.length - 1)) :=
        (hsafe_mem 800 (by omega)).trans hcs.last
      obtain ⟨h_ret, st, hret_pc, hval, hpres, hmem_eq⟩ :=
        polyAt_emu h_nat hnpc hx1 x a cs hx hA.1 hA.2.1 hA.2.2.2 hpos hlen hcs.lt hN hlast
          ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret_pc.trans (by rw [hx1]; decide)
      have r8 : h_ret.getReg .x8 = 0xfce000#64 := (hpres .x8 (by decide)).trans hs0
      have r9 : h_ret.getReg .x9 = rb := (hpres .x9 (by decide)).trans hs1
      have r20 : h_ret.getReg .x20 = SG_PC_S4_BASE := (hpres .x20 (by decide)).trans hs4
      have hkp : ∀ r ∈ cbHostKeep, h_ret.getReg r = h_nat.getReg r := fun r hr =>
        hpres r (by revert hr; cases r <;> decide)
      have hvm : ∀ w : Word, ¬SafeWord w → h_ret.getMem w = h_nat.getMem w := fun w _ => hmem_eq w
      refine ⟨h_ret, 7 + 53 * cs.length, 7 + 77 * cs.length, by omega, by omega, st, hpc_ret, r8, r9, r20, hkp, hvm, fun ke hke =>
        ⟨by simp only [POLY_AT_CYC_HYB]; omega, rfl, rfl,
          nodeRegs_nat (polyAt_lt x cs)
            ⟨(natPostGuest_getReg_clob (by decide)).trans hval.1,
             (natPostGuest_getReg_clob (by decide)).trans hval.2.1,
             (natPostGuest_getReg_clob (by decide)).trans hval.2.2⟩,
          natPostGuest_pc s h_ret,
          fun r hr => by
            have hnc : r ∉ natExitClob := fun h => hr (by revert h; cases r <;> decide)
            exact natPostGuest_getReg_keep hnc,
          fun m _ => by
            by_cases hsa : SafeWord m
            · rw [natPostGuest_getMem_safe hsa, hmem_eq m, hmem m, hm0.memH m hsa]
            · exact natPostGuest_getMem_unsafe hsa⟩⟩
  exact hrun.conseq (by unfold POLY_AT_STEPS_HYB; omega) (fun _ _ _ h _ => h)

/-- `HybRun` hybrid `poly_at` at `SG_PC_poly_at` (`≤ 1470` host steps, `≤ 2060` host cycles). -/
theorem polyAt_hyb (s : MachineState) (hpc : s.pc = SG_PC_poly_at)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (hsp : StackOK s 32)
    (hsp_safe : (s.getReg .x2).toNat ≤ VM_LO ∨ VM_HI + 32 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    HybRun s (pure ()) POLY_AT_STEPS_HYB (fun t _ c =>
      c.cycles ≤ POLY_AT_CYC_HYB ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret s t callerClob [stk s 32]) :=
  polyAt_hyb_at (Or.inl rfl) s hpc x a cs hx ha hcs hsp hsp_safe ha0 ha1

/-- `TopRun` alias of `polyAt_hyb`. -/
theorem polyAt_top (s : MachineState) (hpc : s.pc = SG_PC_poly_at)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt s a cs)
    (hsp : StackOK s 32)
    (hsp_safe : (s.getReg .x2).toNat ≤ VM_LO ∨ VM_HI + 32 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 x) (ha1 : s.getReg .x11 = a) :
    TopRun s (pure ()) POLY_AT_STEPS_HYB (fun t _ c =>
      c.cycles ≤ POLY_AT_CYC_HYB ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      NodeRegs t .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret s t callerClob [stk s 32]) :=
  TopRun.of_hybRun (polyAt_hyb s hpc x a cs hx ha hcs hsp hsp_safe ha0 ha1)

/-! ### 3. Hybrid `coefs_top` (`SG_PC_coefs = 0x1fd8`, cold outer + hot native `top_cf_limbs`) -/

/-! #### 3a. Hybrid digit loop (`cf_dig_top`, `cf_digs_top`) -/

private def cfD1_c : List (BitVec 32) := (CODE_coefs.drop 46).take 8
private def cfD2_c : List (BitVec 32) := (CODE_coefs.drop 65).take 5
shrincs_block cfSymD1_c := symRun {} cfD1_c 0x1000#64 30
shrincs_block cfSymD2_c := symRun {} cfD2_c 0x1000#64 30
private theorem cfIndD1_c : allPcIndep cfD1_c = true := rfl
private theorem cfIndD2_c : allPcIndep cfD2_c = true := rfl

private theorem cf_dig_top (n X A N k : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 52)
    (hA8 : A % 8 = 0) (hA1 : 0x41a0 ≤ A) (hA2 : A + 808 ≤ 0x200000) (hN : N ≤ 25) (hk : k < N)
    (s : MachineState) (hpc : s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 46))
    (h9 : s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1))) (h18 : s.getReg .x18 = 0x4000#64)
    (h19 : s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k)) (h20 : s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N))
    (hX : X < 2 ^ (64 * n)) (hL : Lims s n X) :
    TopRun s (pure ()) (111 * n + 311) (fun t _ cst =>
      cst.cycles ≤ 159 * n + 311 ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * if k + 1 = N then 70 else 46) ∧ RegsPreserved digClob s t ∧
      t.getReg .x19 = BitVec.ofNat 64 (A + 32 * (k + 1)) ∧ Lims t n (X / P_F) ∧
      NodeAt t (BitVec.ofNat 64 (A + 32 * k)) (BitVec.ofNat 129 (X % P_F)) ∧
      MemEqOutside [(0x4000, 0x41a0), (A + 32 * k, A + 32 * (k + 1))] s t) := by
  have hP : 0 < P_F := by norm_num [P_F]
  have s1 := symRun_cold_reloc cfSymD1_c cfIndD1_c (CodeAt.sub codeAt_SG_coefs 46 8 (by decide)) s hpc
    (by simp [Result.obligsSafe, cfSymD1_c.res, Oblig.allSafe])
  generalize hq1 : cfSymD1_c.res.pc.eval s + (SG_PC_coefs + BitVec.ofNat 64 (4 * 46) - 0x1000#64) = q1 at *
  have r1 : RegsPreserved digClob s (cfSymD1_c.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := cfSymD1_c.res.st) rfl s q1
  have v1 : (cfSymD1_c.res.st.toState s q1).getReg .x21 = s.getReg .x9 ∧ (cfSymD1_c.res.st.toState s q1).getReg .x13 = BitVec.ofNat 64 (2 ^ 32) ∧
      (cfSymD1_c.res.st.toState s q1).getReg .x15 = 0#64 ∧ (cfSymD1_c.res.st.toState s q1).getReg .x16 = 0#64 ∧
      NatRegs (cfSymD1_c.res.st.toState s q1) .x10 .x11 .x12 0 := by
    simp only [NatRegs, SymState.toState_getReg, cfSymD1_c.res, RegFile.get, E.eval, BinOp.eval, Nat.zero_div, and_self, true_and]
    try decide
  have p1 : (cfSymD1_c.res.st.toState s q1).pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 54) :=
    hq1.symm.trans (bv_reloc_off SG_PC_coefs _ _ _ (by simp [cfSymD1_c.res, E.eval]))
  have k1 : (cfSymD1_c.res.st.toState s q1).getReg .x19 = s.getReg .x19 := rfl
  generalize cfSymD1_c.res.st.toState s q1 = t1 at *
  have s2 := top_cf_limbs n X (n - 1) hn (by omega) t1 p1 (v1.1.trans h9) v1.2.1 v1.2.2.1 v1.2.2.2.1
    (by rw [Nat.sub_add_cancel hn0, Nat.div_eq_of_lt hX]; exact v1.2.2.2.2)
    (by rw [Nat.sub_add_cancel hn0]; intro j hj; rw [m1]; exact hL j hj)
  have h12 := TopRun.steps_then s1 s2
  refine (h12.then_steps_var (M := 5) ?_).conseq (by simp only [cfSymD1_c.res]; omega) (fun _ _ _ h _ => h)
  rintro t2 _ cst ⟨c0, c1, _, hc0_cy, hc0_b, hc0_ca, ⟨p2, r2, l2, v2, m2, hc1_cy, hc1_b, hc1_ca⟩, _, rfl⟩ -
  rw [Nat.sub_add_cancel hn0] at l2 m2 hc1_cy
  have e19 : t2.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) := by rw [r2 _ (by decide), k1, h19]
  have e20 : t2.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) := by rw [r2 _ (by decide), r1 _ (by decide), h20]
  have hVM : 0x200000 ≤ VM_LO := by decide
  have s3 := symRun_cold_reloc cfSymD2_c cfIndD2_c (CodeAt.sub codeAt_SG_coefs 65 5 (by decide)) t2 p2 (by
    simp only [Result.obligsSafe, cfSymD2_c.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, e19]
    refine ⟨?_, ?_, ?_⟩ <;> apply safeAv_low <;> simp only [wadd, wof] <;> omega)
  have eg : BitVec.ofNat 64 (A + 32 * k) + 32#64 = BitVec.ofNat 64 (A + 32 * (k + 1)) := bv_ofNat_add _ 32
  have hmem : ∀ q3 m, (∀ i < 3, m ≠ BitVec.ofNat 64 (A + 32 * k + 8 * i)) → (cfSymD2_c.res.st.toState t2 q3).getMem m = t2.getMem m := by
    intro q3 m hm
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [cfSymD2_c.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, e19]
    · have := hm 2 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 1 (by omega); rwa [← bv_ofNat_add] at this
    · have := hm 0 (by omega); rwa [← bv_ofNat_add] at this
  refine ⟨_, _, _, by simp [cfSymD2_c.res], s3, fun hk3 hc3 hkle hcle => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ExecCost.add, cfSymD1_c.res, cfSymD2_c.res] at hc0_cy hc1_cy hcle ⊢; omega
  · simp only [ExecCost.add, hc0_b, hc1_b]
  · simp only [ExecCost.add, hc0_ca, hc1_ca]
  · simp only [SymState.toState_pc, cfSymD2_c.res, E.eval, BinOp.eval, CmpOp.eval, e19, e20, eg, bv_ult_eq, decide_eq_true_eq]
    rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h0 : k + 1 = N
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off SG_PC_coefs _ _ _ (by decide)
    · rw [if_neg h0, if_pos (by omega)]
      exact bv_reloc_off SG_PC_coefs _ _ _ (by decide)
  · exact (r1.trans r2 (fun _ h => h) (by decide)).trans (SymState.regsPreserved (clob := [.x19]) rfl t2 _) (fun _ h => h) (by decide)
  · simp only [SymState.toState_getReg, cfSymD2_c.res, RegFile.get, E.eval, BinOp.eval, e19, eg]
  · intro j hj
    rw [hmem _ _ fun i hi => adr_ne (by omega) (by omega) (by omega)]; exact l2 j hj
  · rw [nodeAt_nat (Nat.mod_lt _ hP), ← e19]
    have a0 := read_reg cfSymD2_c.res.st t2 (cfSymD2_c.res.pc.eval t2 + (SG_PC_coefs + BitVec.ofNat 64 (4 * 65) - 0x1000#64)) .x19 0#64 (v := .reg .x10) rfl
    rw [BitVec.add_zero] at a0
    exact ⟨a0.trans v2.1, (read_reg _ t2 _ .x19 _ (v := .reg .x11) rfl).trans v2.2.1, (read_reg _ t2 _ .x19 _ (v := .reg .x12) rfl).trans v2.2.2⟩
  · intro m hm
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [hmem, m2, m1]
    · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega
    · rintro i hi rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at h2; omega

private theorem cf_digs_top (n A N : Nat) (hn0 : 1 ≤ n) (hn : n ≤ 52)
    (hA8 : A % 8 = 0) (hA1 : 0x41a0 ≤ A) (hA2 : A + 808 ≤ 0x200000) (hN : N ≤ 25) :
    ∀ d k X, k + d + 1 = N → ∀ s : MachineState, s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 46) →
      s.getReg .x9 = BitVec.ofNat 64 (0x4000 + 8 * (n - 1)) →
      s.getReg .x18 = 0x4000#64 → s.getReg .x19 = BitVec.ofNat 64 (A + 32 * k) → s.getReg .x20 = BitVec.ofNat 64 (A + 32 * N) →
      X < 2 ^ (64 * n) → Lims s n X →
      TopRun s (pure ()) ((111 * n + 311) * (d + 1)) (fun t _ cst =>
        cst.cycles ≤ (159 * n + 311) * (d + 1) ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
        t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 70) ∧ RegsPreserved digClob s t ∧
        (∀ i < d + 1, NodeAt t (BitVec.ofNat 64 (A + 32 * (k + i))) (BitVec.ofNat 129 (X / P_F ^ i % P_F))) ∧
        MemEqOutside [(0x4000, 0x41a0), (A + 32 * k, A + 32 * N)] s t) := by
  intro d
  induction d with
  | zero =>
    intro k X hk s hpc h9 h18 h19 h20 hX hL
    have h := cf_dig_top n X A N k hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h9 h18 h19 h20 hX hL
    refine h.conseq (by omega) fun t _ cst ⟨hcy, hbl, hca, pt, rt, _, _, nt, mt⟩ _ => ?_
    rw [if_pos (by omega)] at pt
    refine ⟨by omega, hbl, hca, pt, rt, fun i hi => ?_, ?_⟩
    · obtain rfl : i = 0 := by omega
      simpa using nt
    · rw [show N = k + 1 by omega]; exact mt
  | succ d ih =>
    intro k X hk s hpc h9 h18 h19 h20 hX hL
    have h1 := cf_dig_top n X A N k hn0 hn hA8 hA1 hA2 hN (by omega) s hpc h9 h18 h19 h20 hX hL
    rw [show (pure () : OracleComp HashSpec Unit) = pure () >>= fun _ => pure () from (pure_bind () _).symm]
    refine (h1.bind (ideal₂ := fun _ => pure ()) (m₂ := (111 * n + 311) * (d + 1))
      (P₂ := fun _ _ c1 u _ c2 =>
        (c1.add c2).cycles ≤ (159 * n + 311) * (d + 1 + 1) ∧ (c1.add c2).blocks = 0 ∧ (c1.add c2).calls = 0 ∧
        u.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 70) ∧ RegsPreserved digClob s u ∧
        (∀ i < d + 1 + 1, NodeAt u (BitVec.ofNat 64 (A + 32 * (k + i))) (BitVec.ofNat 129 (X / P_F ^ i % P_F))) ∧
        MemEqOutside [(0x4000, 0x41a0), (A + 32 * k, A + 32 * N)] s u)
      fun t _ c1 ⟨hcy1, hbl1, hca1, pt, rt, et, lt, nt, mt⟩ _ => by
        rw [if_neg (by omega)] at pt
        have h2 := ih (k + 1) (X / P_F) (by omega) t pt ((rt _ (by decide)).trans h9) ((rt _ (by decide)).trans h18) et
          ((rt _ (by decide)).trans h20) (lt_of_le_of_lt (Nat.div_le_self _ _) hX) lt
        refine h2.conseq le_rfl fun u _ c2 ⟨hcy2, hbl2, hca2, pu, ru, nu, mu⟩ _ => ?_
        refine ⟨by simp only [ExecCost.add]; rw [Nat.mul_add, Nat.mul_one]; omega,
          by simp [ExecCost.add, hbl1, hbl2], by simp [ExecCost.add, hca1, hca2],
          pu, rt.trans ru (fun _ h => h) (fun _ h => h), fun i hi => ?_, fun m hm => ?_⟩
        · cases i with
          | zero =>
            have hf : ∀ j < 3, u.getMem (BitVec.ofNat 64 (A + 32 * k + 8 * j)) = t.getMem (BitVec.ofNat 64 (A + 32 * k + 8 * j)) :=
              fun j hj => mu _ fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rw [bv_ofNat_toNat_of_lt (by omega)]
                rcases hr with rfl | rfl <;> simp only <;> omega
            obtain ⟨n0, n1, n2⟩ := nt
            rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add] at n1
            rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add] at n2
            rw [pow_zero, Nat.div_one]
            refine ⟨(hf 0 (by omega)).trans n0, ?_, ?_⟩
            · rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact (hf 1 (by omega)).trans n1
            · rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact (hf 2 (by omega)).trans n2
          | succ i =>
            have h := nu i (by omega)
            rw [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + i = k + (i + 1) by omega] at h
            exact h
        · have h1 := hm _ (List.mem_cons_self ..)
          have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          simp only at h1 h2
          rw [mu, mt] <;> · intro r hr
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                            rcases hr with rfl | rfl <;> simp only <;> omega).conseq
      (le_of_eq (by ring)) fun _ _ _ ⟨_, _, _, _, _, _, hq, _, hc⟩ _ => hc ▸ hq

/-! #### 3b. Cold PRF loop (`cf_turn_hyb_at`, `cf_prf_hyb_at`) -/

private def cfP1_c : List (BitVec 32) := (CODE_coefs.drop 39).take 1
private def cfP2_c : List (BitVec 32) := (CODE_coefs.drop 41).take 5
shrincs_block cfSymP1_c := symRun {} cfP1_c 0x1000#64 30
shrincs_block cfSymP2_c := symRun {} cfP2_c 0x1000#64 30
private theorem cfIndP1_c : allPcIndep cfP1_c = true := rfl
private theorem cfIndP2_c : allPcIndep cfP2_c = true := rfl

private theorem cf_turn_hyb_at {rb : Word} (hrb : validRegBase rb)
    (seed : BitVec 128) (l tree g c r : Nat) (hcr : c + r < 13)
    (s : MachineState) (hpc : s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 39))
    (h6 : s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0) (hR : PrfRegs s)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c)) (h13 : s.getReg .x13 = BitVec.ofNat 64 r)
    (hB : PrfBuf s seed tree) :
    HybRunAt rb s (hQuery (wirePrfHt l tree g c seed)) 150 (fun t a k =>
      t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * if r = 0 then 46 else 39) ∧ RegsPreserved prfClob s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g (c + 1) 0 0 ∧
      t.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1)) ∧ t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * c + 24) ∧
      (∀ r', r = r' + 1 → t.getReg .x13 = BitVec.ofNat 64 r') ∧
      (∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * c + 8 * i)) = a.extractLsb' (64 * i) 64) ∧
      MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + 1))] s t ∧
      k.cycles ≤ 149 + ORACLE_QUERY_RISCV_CYCLES ∧ k.blocks = 1 ∧ k.calls = 1) := by
  obtain ⟨h5, h7, h10, h11, h16⟩ := hR
  have s1 := symRun_cold_reloc cfSymP1_c cfIndP1_c (CodeAt.sub codeAt_SG_coefs 39 1 (by decide)) s hpc (by
    simp only [Result.obligsSafe, cfSymP1_c.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h16]; decide)
  generalize hq1 : cfSymP1_c.res.pc.eval s + (SG_PC_coefs + BitVec.ofNat 64 (4 * 39) - 0x1000#64) = q1 at *
  have r1 : ∀ r, (cfSymP1_c.res.st.toState s q1).getReg r = s.getReg r := fun r => SymState.regsPreserved (clob := []) rfl s _ r (by simp)
  have a1 : (cfSymP1_c.res.st.toState s q1).getMem 0x1000#64 = packHdr0 TAG_PRF 0 l g c 0 0 := by
    have := read_reg cfSymP1_c.res.st s q1 .x16 0#64 (v := .reg .x6) rfl
    rw [h16] at this; exact this.trans h6
  have m1 : ∀ m, m ≠ 0x1000#64 → (cfSymP1_c.res.st.toState s q1).getMem m = s.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [cfSymP1_c.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simpa only [Addr.eval, E.eval, h16, BitVec.add_zero] using hm
  have p1 : (cfSymP1_c.res.st.toState s q1).pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 40) :=
    hq1.symm.trans (bv_reloc_off SG_PC_coefs _ _ _ (by simp [cfSymP1_c.res, E.eval]))
  generalize cfSymP1_c.res.st.toState s q1 = t1 at *
  have hf : fetch signImage t1 = some (.base .ECALL) := (CodeAt.fetch_at codeAt_SG_coefs 40 0x00000073#32 rfl t1 p1).trans decode_ecall
  have hc40 : ColdPC t1.pc := by
    rw [p1]; exact coldRangeBool_spec (pc := SG_PC_coefs) (n := 54) (by decide) 40 (by decide)
  have hMB : 0x200000 ≤ MEMORY_BYTES := by decide
  have hva : hashArgumentsValid t1 = true := hashArgumentsValid_of t1 0x1000#64 (BitVec.ofNat 64 (0x4000 + 32 * c)) 1
    ((r1 _).trans h10) ((r1 _).trans h11) ((r1 _).trans h12)
    le_rfl (by decide) (by decide) (by rw [wof]; omega) (by rw [wof]; omega)
  have hsafe : SafeHash t1 := by
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · rw [r1 .x10, r1 .x11, h10, h11]; decide
    · rw [r1 .x12, h12, wof]; unfold VM_LO; omega
  have hq : hashInput t1 = wirePrfHt l tree g c seed := by
    unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery t1 0x1000#64 1 le_rfl _ ((r1 _).trans h10) ((r1 _).trans h11) (by decide) (by decide)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact a1
    · exact (m1 _ (by decide)).trans b1
    · exact (m1 _ (by decide)).trans b2
    · exact (m1 _ (by decide)).trans b3
    · exact (m1 _ (by decide)).trans b4
    · exact (m1 _ (by decide)).trans b5
    · exact (m1 _ (by decide)).trans b6
    · exact (m1 _ (by decide)).trans b7
  have hblk : (wirePrfHt l tree g c seed).blocks = 1 := rfl
  have hstep1 := HybRunAt.steps_then hrb s1 (HybRunAt.of_hash hrb hf (by rw [r1, h5]) hva hsafe hc40 hq)
  refine (hstep1.then_steps_var hrb (M := 5) ?_).conseq (by simp [cfSymP1_c.res]) (fun _ _ _ h _ => h)
  rintro t a k ⟨c0, c1, _, hc0_cy, hc0_b, hc0_ca, ⟨rfl, _, hc1_cy, hc1_b, hc1_ca⟩, _, rfl⟩ -
  have hwo := writeHash_getMem_words t1 a
  have hwn := writeHash_getMem_ne t1 a
  have e12 := (r1 .x12).trans h12
  rw [e12] at hwo hwn
  have rz : ∀ r, (writeHash t1 a).getReg r = s.getReg r := fun r => (writeHash_getReg t1 a r).trans (r1 r)
  have pz : (writeHash t1 a).pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 41) := by rw [writeHash_pc, p1, BitVec.add_assoc]; rfl
  generalize writeHash t1 a = z at *
  have s3 := symRun_cold_reloc cfSymP2_c cfIndP2_c (CodeAt.sub codeAt_SG_coefs 41 5 (by decide)) z pz
    (by simp [Result.obligsSafe, cfSymP2_c.res, Oblig.allSafe])
  obtain ⟨g1, g2⟩ := ge_dec r (by omega)
  have m3 := SymState.memEq_of_nil (st := cfSymP2_c.res.st) rfl z (cfSymP2_c.res.pc.eval z + (SG_PC_coefs + BitVec.ofNat 64 (4 * 41) - 0x1000#64))
  refine ⟨_, _, _, by simp [cfSymP2_c.res], s3, fun hk3 hc3 hkle hcle => ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, cfSymP2_c.res, E.eval, BinOp.eval, rz, h13, g1, decide_eq_true_eq]
    by_cases h0 : r = 0
    · rw [if_pos h0, if_neg (by omega)]
      exact bv_reloc_off SG_PC_coefs _ _ _ (by decide)
    · rw [if_neg h0, if_pos h0]
      exact bv_reloc_off SG_PC_coefs _ _ _ (by decide)
  · intro r hr
    rw [SymState.regsPreserved (clob := prfClob) rfl z _ r hr, rz]
  · simp only [SymState.toState_getReg, cfSymP2_c.res, RegFile.get, E.eval, BinOp.eval, rz, h6, h7]
    exact hdr_succ l g c (by omega)
  · simp only [SymState.toState_getReg, cfSymP2_c.res, RegFile.get, E.eval, BinOp.eval, rz, h12]
    exact bv_ofNat_add _ 32
  · simp only [SymState.toState_getReg, cfSymP2_c.res, RegFile.get, E.eval, BinOp.eval, rz, h12]
    exact bv_ofNat_add _ 24
  · intro r' hr'
    simp only [SymState.toState_getReg, cfSymP2_c.res, RegFile.get, E.eval, BinOp.eval, rz, h13]
    exact g2 r' hr'
  · intro i hi
    rw [m3, ← bv_ofNat_add]
    interval_cases i
    · exact (congrArg z.getMem (BitVec.add_zero _)).trans hwo.1
    · exact hwo.2.1
    · exact hwo.2.2.1
    · exact hwo.2.2.2
  · intro m hm
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    have hk : ∀ k < 32, m ≠ BitVec.ofNat 64 (0x4000 + 32 * c) + BitVec.ofNat 64 k := by
      rintro k hk rfl
      rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)] at h2; omega
    rw [m3, hwn m (fun h => hk 0 (by omega) (h.trans (BitVec.add_zero _).symm)) (hk 8 (by omega)) (hk 16 (by omega)) (hk 24 (by omega)), m1]
    rintro rfl
    exact absurd h1 (by decide)
  · simp only [ExecCost.add, cfSymP1_c.res, cfSymP2_c.res, hblk, Nat.mul_one] at hc0_cy hc1_cy hcle ⊢; omega
  · simp only [ExecCost.add, hc0_b, hc1_b, hblk]
  · simp only [ExecCost.add, hc0_ca, hc1_ca]

private theorem cf_prf_hyb_at {rb : Word} (hrb : validRegBase rb)
    (seed : BitVec 128) (l tree g : Nat) :
    ∀ r c, c + r < 13 → ∀ s : MachineState, s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 39) →
      s.getReg .x6 = packHdr0 TAG_PRF 0 l g c 0 0 → PrfRegs s →
      s.getReg .x12 = BitVec.ofNat 64 (0x4000 + 32 * c) → s.getReg .x13 = BitVec.ofNat 64 r → PrfBuf s seed tree →
      HybRunAt rb s (seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) c) (150 * (r + 1)) (fun t as k =>
        t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 46) ∧ RegsPreserved prfClob s t ∧
        t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * (c + r) + 24) ∧ as.length = r + 1 ∧
        (∀ j < r + 1, ∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * c, 0x4000 + 32 * (c + r + 1))] s t ∧
        k.cycles ≤ (149 + ORACLE_QUERY_RISCV_CYCLES) * (r + 1) ∧ k.blocks = r + 1 ∧ k.calls = r + 1) := by
  intro r
  induction r with
  | zero =>
    intro c hcr s hpc h6 hR h12 h13 hB
    have h := (cf_turn_hyb_at hrb seed l tree g c 0 hcr s hpc h6 hR h12 h13 hB).map (fun a => [a])
    have e : seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (0 + 1) c = (fun a => [a]) <$> hQuery (wirePrfHt l tree g c seed) := by
      simp [seqM]
    rw [e]
    refine h.conseq (by omega) ?_
    rintro t as k ⟨a, ⟨pt, rt, -, -, e9, -, wt, mt, hcy, hbl, hca⟩, rfl⟩ -
    refine ⟨pt, rt, e9, rfl, fun j hj i hi => ?_, mt, by omega, hbl, hca⟩
    obtain rfl : j = 0 := by omega
    exact wt i hi
  | succ r ih =>
    intro c hcr s hpc h6 hR h12 h13 hB
    have h := (cf_turn_hyb_at hrb seed l tree g c (r + 1) hcr s hpc h6 hR h12 h13 hB).bind
      (ideal₂ := fun a => (fun as => a :: as) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) (c + 1))
      (m₂ := 150 * (r + 1))
      (P₂ := fun t a k1 u bs k => ∃ as, (u.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 46) ∧ RegsPreserved prfClob t u ∧
        u.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * (c + 1 + r) + 24) ∧
        as.length = r + 1 ∧ (∀ j < r + 1, ∀ i < 4, u.getMem (BitVec.ofNat 64 (0x4000 + 32 * (c + 1 + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
        MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * (c + 1), 0x4000 + 32 * (c + 1 + r + 1))] t u ∧
        k.cycles ≤ (149 + ORACLE_QUERY_RISCV_CYCLES) * (r + 1) ∧ k.blocks = r + 1 ∧ k.calls = r + 1) ∧ bs = a :: as)
      (by
        rintro t a k ⟨pt, rt, e6, e12, -, e13, wt, mt, -, -, -⟩ -
        have hM : ∀ m : Word, (m.toNat < 0x1000 ∨ 0x1008 ≤ m.toNat) → m.toNat < 0x4000 → t.getMem m = s.getMem m := fun m h1 h2 => mt m fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact h1
          · left; simp only; omega
        obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hB
        obtain ⟨h5, h7, h10, h11, h16⟩ := hR
        exact (ih (c + 1) (by omega) t pt e6 ⟨(rt _ (by decide)).trans h5, (rt _ (by decide)).trans h7, (rt _ (by decide)).trans h10, (rt _ (by decide)).trans h11,
          (rt _ (by decide)).trans h16⟩ e12 (e13 r rfl) ⟨(hM _ (by decide) (by decide)).trans b1, (hM _ (by decide) (by decide)).trans b2,
          (hM _ (by decide) (by decide)).trans b3, (hM _ (by decide) (by decide)).trans b4, (hM _ (by decide) (by decide)).trans b5,
          (hM _ (by decide) (by decide)).trans b6, (hM _ (by decide) (by decide)).trans b7⟩).map _)
    have e : seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1 + 1) c = (hQuery (wirePrfHt l tree g c seed) >>= fun a =>
        (fun as => a :: as) <$> seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (r + 1) (c + 1)) := by
      rw [seqM]; simp only [map_eq_bind_pure_comp]; rfl
    rw [e]
    refine h.conseq (by omega) ?_
    rintro u bs k ⟨t, a, k1, k2, ⟨pt, rt, -, -, -, -, wt, mt, hcy1, hbl1, hca1⟩, -, ⟨as, ⟨pu, ru, e9, hl, wu, mu, hcy2, hbl2, hca2⟩, rfl⟩, -, rfl⟩ -
    refine ⟨pu, rt.trans ru (fun _ h => h) (fun _ h => h), by rw [e9]; congr 1; omega, by simp [hl], fun j hj i hi => ?_, fun m hm => ?_, ?_, ?_, ?_⟩
    · cases j with
      | zero =>
        rw [mu, Nat.add_zero, wt i hi]; · rfl
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rw [bv_ofNat_toNat_of_lt (by omega)]
        rcases hr with rfl | rfl <;> simp only <;> omega
      | succ j =>
        have := wu j (by omega) i hi
        rw [show c + 1 + j = c + (j + 1) by omega] at this
        exact this
    · have h1 := hm _ (List.mem_cons_self ..)
      have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only at h1 h2
      rw [mu, mt] <;> · intro r hr
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl <;> simp only <;> omega
    · simp only [ExecCost.add]; rw [Nat.mul_add, Nat.mul_one]; omega
    · simp only [ExecCost.add, hbl1, hbl2]; omega
    · simp only [ExecCost.add, hca1, hca2]; omega

/-! #### 3c. Cold prologue, epilogue, and whole `coefs_top` -/

private def cfA1_c : List (BitVec 32) := CODE_coefs.take 13
private def cfA2_c : List (BitVec 32) := (CODE_coefs.drop 13).take 1
private def cfA3_c : List (BitVec 32) := (CODE_coefs.drop 14).take 25
private def cfE_c  : List (BitVec 32) := (CODE_coefs.drop 70).take 9
shrincs_block cfSymA1_c := symRun {} cfA1_c 0x1000#64 30
shrincs_block cfSymA2_c := symRun {} cfA2_c 0x1000#64 30
shrincs_block cfSymA3_c := symRun { noAlias := true } cfA3_c 0x1000#64 30
shrincs_block cfSymE_c  := symRun {} cfE_c  0x1000#64 30
private theorem cfIndA1_c : allPcIndep cfA1_c = true := rfl
private theorem cfIndA2_c : allPcIndep cfA2_c = true := rfl
private theorem cfIndA3_c : allPcIndep cfA3_c = true := rfl
private theorem cfIndE_c  : allPcIndep cfE_c  = true := rfl

private theorem cf_save_cold (s : MachineState) (hpc : s.pc = SG_PC_coefs) (g H : Nat) (hg : 12 * g < H) (hH : H ≤ 1024)
    (hsp : StackOK s 80)
    (hsp_safe : (s.getReg .x2).toNat ≤ VM_LO ∨ VM_HI + 80 ≤ (s.getReg .x2).toNat)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 g) (h13 : s.getReg .x13 = BitVec.ofNat 64 H) :
    ∃ t k, k ≤ 14 ∧ ColdSteps s k (k + 3) t ∧ t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 14) ∧
      RegsPreserved [.x2, .x5, .x6, .x13] s t ∧
      t.getReg .x2 = s.getReg .x2 + 18446744073709551536#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (min 12 (H - 12 * g)) ∧ Saved s t ∧ MemEqOutside [stk s 80] s t := by
  have hMB : MEMORY_BYTES < 2 ^ 63 := by decide
  have hsp' := hsp
  obtain ⟨hs1, hs2, hs3⟩ := hsp
  have s1 := symRun_cold_reloc cfSymA1_c cfIndA1_c
    (by have h := CodeAt.sub codeAt_SG_coefs 0 13 (by decide)
        rwa [show SG_PC_coefs + BitVec.ofNat 64 (4 * 0) = SG_PC_coefs from BitVec.add_zero SG_PC_coefs] at h)
    s hpc (by
      simp only [Result.obligsSafe, cfSymA1_c.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact safeAv_stk hsp' hsp_safe (k := 16) (by decide) (by decide) (by decide)
      · exact safeAv_stk hsp' hsp_safe (k := 24) (by decide) (by decide) (by decide)
      · exact safeAv_stk hsp' hsp_safe (k := 32) (by decide) (by decide) (by decide)
      · exact safeAv_stk hsp' hsp_safe (k := 40) (by decide) (by decide) (by decide)
      · exact safeAv_stk hsp' hsp_safe (k := 48) (by decide) (by decide) (by decide)
      · exact safeAv_stk hsp' hsp_safe (k := 56) (by decide) (by decide) (by decide)
      · exact safeAv_stk hsp' hsp_safe (k := 64) (by decide) (by decide) (by decide)
      · exact safeAv_stk hsp' hsp_safe (k := 80) (by decide) (by decide) (by decide))
  have hd : BitVec.ofNat 64 H - BitVec.ofNat 64 g * 12#64 = BitVec.ofNat 64 (H - 12 * g) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have r1 : RegsPreserved [.x2, .x5, .x6, .x13] s (cfSymA1_c.res.st.toState s (cfSymA1_c.res.pc.eval s + (SG_PC_coefs - 0x1000#64))) :=
    SymState.regsPreserved rfl s _
  have v1 : (cfSymA1_c.res.st.toState s (cfSymA1_c.res.pc.eval s + (SG_PC_coefs - 0x1000#64))).getReg .x2 = s.getReg .x2 + 18446744073709551536#64 ∧
      (cfSymA1_c.res.st.toState s (cfSymA1_c.res.pc.eval s + (SG_PC_coefs - 0x1000#64))).getReg .x13 = BitVec.ofNat 64 (H - 12 * g) ∧
      (cfSymA1_c.res.st.toState s (cfSymA1_c.res.pc.eval s + (SG_PC_coefs - 0x1000#64))).getReg .x5 = 12#64 := by
    rw [← hd, ← h12, ← h13]; exact ⟨rfl, rfl, rfl⟩
  have w1 : Saved s (cfSymA1_c.res.st.toState s (cfSymA1_c.res.pc.eval s + (SG_PC_coefs - 0x1000#64))) :=
    ⟨read_reg _ s _ .x2 _ (v := .reg .x1) rfl, read_reg _ s _ .x2 _ (v := .reg .x9) rfl, read_reg _ s _ .x2 _ (v := .reg .x18) rfl,
      read_reg _ s _ .x2 _ (v := .reg .x19) rfl, read_reg _ s _ .x2 _ (v := .reg .x20) rfl, read_reg _ s _ .x2 _ (v := .reg .x21) rfl,
      read_reg _ s _ .x2 _ (v := .reg .x22) rfl, read_reg _ s _ .x2 _ (v := .reg .x23) rfl⟩
  have m1 : MemEqOutside [stk s 80] s (cfSymA1_c.res.st.toState s (cfSymA1_c.res.pc.eval s + (SG_PC_coefs - 0x1000#64))) := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h0 := hm _ (List.mem_singleton_self _)
    simp only [stk] at h0
    simp only [cfSymA1_c.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval] <;> lane_ne
  have p1 : (cfSymA1_c.res.st.toState s (cfSymA1_c.res.pc.eval s + (SG_PC_coefs - 0x1000#64))).pc =
      SG_PC_coefs + BitVec.ofNat 64 (4 * if H - 12 * g < 12 then 14 else 13) := by
    have e : (BitVec.ofNat 64 (H - 12 * g)).ult 12#64 = decide (H - 12 * g < 12) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega)]; rfl
    simp only [SymState.toState_pc, cfSymA1_c.res, E.eval, BinOp.eval, CmpOp.eval, h12, h13]
    rw [hd, e]
    simp only [decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_eq SG_PC_coefs _ _ rfl
  generalize cfSymA1_c.res.st.toState s (cfSymA1_c.res.pc.eval s + (SG_PC_coefs - 0x1000#64)) = t1 at *
  by_cases h4 : H - 12 * g < 12
  · rw [if_pos h4] at p1
    exact ⟨t1, 13, by omega, s1, p1, r1, v1.1, by rw [min_eq_right (by omega)]; exact v1.2.1, w1, m1⟩
  · rw [if_neg h4] at p1
    have s2 := symRun_cold_reloc cfSymA2_c cfIndA2_c (CodeAt.sub codeAt_SG_coefs 13 1 (by decide)) t1 p1
      (by simp [Result.obligsSafe, cfSymA2_c.res, Oblig.allSafe])
    generalize hq2 : cfSymA2_c.res.pc.eval t1 + (SG_PC_coefs + BitVec.ofNat 64 (4 * 13) - 0x1000#64) = q2 at *
    have r2 : RegsPreserved [.x13] t1 (cfSymA2_c.res.st.toState t1 q2) := SymState.regsPreserved rfl t1 _
    have m2 := SymState.memEq_of_nil (st := cfSymA2_c.res.st) rfl t1 q2
    have e2 : (cfSymA2_c.res.st.toState t1 q2).getReg .x13 = t1.getReg .x5 := rfl
    have p2 : (cfSymA2_c.res.st.toState t1 q2).pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 14) :=
      hq2.symm.trans (bv_reloc_off SG_PC_coefs _ _ _ (by simp [cfSymA2_c.res, E.eval]))
    generalize cfSymA2_c.res.st.toState t1 q2 = t2 at *
    refine ⟨t2, 14, le_rfl, s1.trans s2, p2, r1.trans r2 (fun _ h => h) (by decide), (r2 _ (by decide)).trans v1.1, ?_, ?_, fun m hm => (m2 m).trans (m1 m hm)⟩
    · rw [min_eq_left (by omega), e2, v1.2.2]
    · simpa only [Saved, m2] using w1

private theorem cf_init_cold (s : MachineState) (hpc : s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 14))
    (seed : BitVec 128) (l tree g m : Nat) (dst : Word) (hl : l < 4) (hg : g < 4096) (hm : m ≤ 12)
    (hd8 : dst.toNat % 8 = 0) (hd1 : 0x41a0 ≤ dst.toNat) (hd2 : dst.toNat + 808 ≤ 0x200000)
    (hseed : SkSeedInMem s seed) (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (h11 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 g) (h13 : s.getReg .x13 = BitVec.ofNat 64 m) (h14 : s.getReg .x14 = dst) :
    ∃ t, ColdSteps s 25 25 t ∧ t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 39) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x16, .x18, .x19, .x20] s t ∧
      t.getReg .x6 = packHdr0 TAG_PRF 0 l g 0 0 0 ∧ PrfRegs t ∧ t.getReg .x12 = 0x4000#64 ∧ t.getReg .x18 = 0x4000#64 ∧
      t.getReg .x19 = dst ∧ t.getReg .x20 = BitVec.ofNat 64 (dst.toNat + 32 * (2 * m + 1)) ∧ PrfBuf t seed tree ∧
      t.getMem (dst + 800#64) = dst + BitVec.ofNat 64 (32 * (2 * m)) ∧
      MemEqOutside [(0x1000, 0x1040), (dst.toNat + 800, dst.toNat + 808)] s t := by
  have hVM : 0x200000 ≤ VM_LO := by decide
  have hA : ∀ k : Nat, k < 0x41a0 → BitVec.ofNat 64 k ≠ dst + 800#64 := fun k hk h => by
    replace h := congrArg BitVec.toNat h; simp only [wadd, wof] at h; omega
  have s1 := symRun_cold_reloc cfSymA3_c cfIndA3_c (CodeAt.sub codeAt_SG_coefs 14 25 (by decide)) s hpc (by
    simp only [Result.obligsSafe, cfSymA3_c.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h14]
    exact ⟨hA 24 (by decide), hA 16 (by decide), safeAv_low (by rw [wadd, wof]; omega) (by rw [wadd, wof]; omega)⟩)
  have e6 : BitVec.ofNat 64 m <<< 6 = BitVec.ofNat 64 (32 * (2 * m)) := by
    rw [bv_shl_ofNat_eq m 6 (by decide) (by omega)]; congr 1; omega
  generalize hq1 : cfSymA3_c.res.pc.eval s + (SG_PC_coefs + BitVec.ofNat 64 (4 * 14) - 0x1000#64) = q1 at *
  refine ⟨_, s1, hq1.symm.trans (bv_reloc_off SG_PC_coefs _ _ _ (by simp [cfSymA3_c.res, E.eval])),
    SymState.regsPreserved rfl s _, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, h14, ?_, ?_, ?_, ?_⟩
  · rw [← packHdr0_prfHt l g 0 (by omega) hg (by decide), ← h10, ← h12]
    simp only [SymState.toState_getReg, cfSymA3_c.res, RegFile.get, E.eval, BinOp.eval]
    rw [show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
      show (BitVec.ofNat 64 0 : Word) <<< 28 = 0#64 from rfl, BitVec.or_zero, BitVec.or_comm, BitVec.or_assoc]
  · simp only [SymState.toState_getReg, cfSymA3_c.res, RegFile.get, E.eval, BinOp.eval, h13, h14]
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, e6]
    apply BitVec.eq_of_toNat_eq; simp only [wadd, wof]; omega
  · refine ⟨(read_abs _ s _ _ (v := .reg .x11) rfl).trans h11, (read_abs _ s _ _ (v := .ld (.c 16#64)) rfl).trans hseed.1,
      (read_abs _ s _ _ (v := .ld (.c 24#64)) rfl).trans hseed.2, read_abs _ s _ _ (v := .c 0#64) rfl, read_abs _ s _ _ (v := .c 0#64) rfl,
      read_abs _ s _ _ (v := .c 0#64) rfl, read_abs _ s _ _ (v := .c 0#64) rfl⟩
  · have h := readMem_sound (cfg := { noAlias := true }) (k := ⟨some (.reg .x14), 800#64⟩) (ws := cfSymA3_c.res.st.mem) rfl s (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro o (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp only [Oblig.holds, Addr.eval, E.eval, h14] <;> exact (hA _ (by decide)).symm)
    simp only [Addr.eval, E.eval, BinOp.eval, h13, h14] at h
    rw [show (6#64 : Word).toNat % 64 = 6 from rfl, e6] at h
    rw [SymState.toState_getMem]; exact h
  · refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [cfSymA3_c.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h14] <;> lane_ne

private theorem cf_exit_cold (s0 s : MachineState) (hpc : s.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 70))
    (hsp : StackOK s0 80)
    (hsp_safe : (s0.getReg .x2).toNat ≤ VM_LO ∨ VM_HI + 80 ≤ (s0.getReg .x2).toNat)
    (h2 : s.getReg .x2 = s0.getReg .x2 + 18446744073709551536#64) (hS : Saved s0 s) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = s0.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s t ∧
      (∀ r ∈ [Reg.x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s0.getReg r) ∧
      ∀ m, t.getMem m = s.getMem m := by
  have hsp' := hsp
  obtain ⟨w1, w9, w18, w19, w20, w21, w22, w23⟩ := hS
  have s1 := symRun_cold_reloc cfSymE_c cfIndE_c (CodeAt.sub codeAt_SG_coefs 70 9 (by decide)) s hpc (by
    simp only [Result.obligsSafe, cfSymE_c.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h2, BitVec.add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact safeAv_stk_off hsp' hsp_safe (by decide) (by decide) (by decide) (by decide)
    · exact safeAv_stk_off hsp' hsp_safe (by decide) (by decide) (by decide) (by decide)
    · exact safeAv_stk_off hsp' hsp_safe (by decide) (by decide) (by decide) (by decide)
    · exact safeAv_stk_off hsp' hsp_safe (by decide) (by decide) (by decide) (by decide)
    · exact safeAv_stk_off hsp' hsp_safe (by decide) (by decide) (by decide) (by decide)
    · exact safeAv_stk_off hsp' hsp_safe (by decide) (by decide) (by decide) (by decide)
    · exact safeAv_stk_off hsp' hsp_safe (by decide) (by decide) (by decide) (by decide)
    · exact safeAv_stk hsp' hsp_safe (k := 80) (by decide) (by decide) (by decide))
  generalize hq1 : cfSymE_c.res.pc.eval s + (SG_PC_coefs + BitVec.ofNat 64 (4 * 70) - 0x1000#64) = q1 at *
  have v1 : ∀ r ∈ [Reg.x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23], (cfSymE_c.res.st.toState s q1).getReg r = s0.getReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [SymState.toState_getReg, cfSymE_c.res, RegFile.get, E.eval, BinOp.eval, h2, BitVec.add_assoc, BitVec.reduceAdd,
        BitVec.add_zero, w1, w9, w18, w19, w20, w21, w22, w23]
  have r1 : RegsPreserved [.x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23] s (cfSymE_c.res.st.toState s q1) :=
    SymState.regsPreserved rfl s _
  have m1 := SymState.memEq_of_nil (st := cfSymE_c.res.st) rfl s q1
  have p1 : (cfSymE_c.res.st.toState s q1).pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 79) :=
    hq1.symm.trans (bv_reloc_off SG_PC_coefs _ _ _ (by simp [cfSymE_c.res, E.eval]))
  generalize cfSymE_c.res.st.toState s q1 = t1 at *
  have s2 : ColdSteps t1 1 1 (t1.setPC (t1.getReg .x1 &&& ~~~1#64)) :=
    PSteps.of_ret (codeAt_sgGuest_of_sign codeAt_SG_coefs) 79 rfl t1 p1
      (by rw [p1]; unfold ColdPC; decide)
  refine ⟨_, (s1.trans s2).of_eq rfl rfl, ?_, fun r hr => MachineState.getReg_setPC.trans (r1 r hr),
    fun r hr => MachineState.getReg_setPC.trans (v1 r hr), m1⟩
  change t1.getReg .x1 &&& ~~~1#64 = _
  rw [v1 _ (by simp)]

def COEFS_STEPS_TOP : Nat := 155054
def COEFS_CYC_TOP : Nat := 217444

/-- Hybrid `TopRun` spec of `coefs` at `SG_PC_coefs` using hot native `top_cf_limbs`
    (`≤ 155054` host steps, `Cost c 217444 13`). -/
theorem coefs_top (s : MachineState) (hpc : s.pc = SG_PC_coefs) (seed : BitVec 128) (l tree g : Nat) (dst : Word)
    (hl : l < 4) (hg : g < nGrps l) (hdst : CBuf dst)
    (hsp : StackOK s 80)
    (hsp_safe : (s.getReg .x2).toNat ≤ VM_LO ∨ VM_HI + 80 ≤ (s.getReg .x2).toNat)
    (hseed : SkSeedInMem s seed)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 g) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htN l))
    (ha4 : s.getReg .x14 = dst) :
    TopRun s (coefsM seed l tree g) COEFS_STEPS_TOP (fun t cs c =>
      Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk s 80] ∧
      CoefAt t dst cs ∧ cs.length = grpCoefs l g ∧ Cost c COEFS_CYC_TOP 13) := by
  have hH : htN l ≤ 1024 := by
    have : ∀ l < 4, htN l ≤ 1024 := by decide
    exact this l hl
  have hA : dst.toNat % 8 = 0 ∧ 0x41a0 ≤ dst.toNat ∧ dst.toNat + 808 ≤ 0x200000 := by
    rcases hdst with rfl | rfl | rfl <;> decide
  have hA' : BitVec.ofNat 64 dst.toNat = dst := by simp
  have hg4 : 12 * g < htN l := by unfold nGrps at hg; omega
  have hm1 : 1 ≤ grpLeaves l g := by unfold grpLeaves; omega
  have hm4 : grpLeaves l g ≤ 12 := by unfold grpLeaves; omega
  obtain ⟨t1, k1, hk1, s1, p1, r1, e2, e13, w1, m1⟩ := cf_save_cold s hpc g (htN l) hg4 hH hsp hsp_safe ha2 ha3
  rw [show min 12 (htN l - 12 * g) = grpLeaves l g from rfl] at e13
  unfold coefsM grpCalls grpCoefs
  generalize grpLeaves l g = m at *
  have hseed1 : SkSeedInMem t1 seed := hseed.of_memEqOutside m1
    (fun r hr => by rw [List.mem_singleton.1 hr]; left; have := hsp.2.1; simp only [stk]; omega)
    (fun r hr => by rw [List.mem_singleton.1 hr]; left; have := hsp.2.1; simp only [stk]; omega)
  obtain ⟨t2, s2, p2, r2, f6, fR, f12, f18, f19, f20, fB, fL, m2⟩ := cf_init_cold t1 p1 seed l tree g m dst hl (by omega) hm4 hA.1 hA.2.1 hA.2.2 hseed1
    ((r1 _ (by decide)).trans ha0) ((r1 _ (by decide)).trans ha1) ((r1 _ (by decide)).trans ha2) e13 ((r1 _ (by decide)).trans ha4)
  have w2 : Saved s t2 := w1.frame hsp m2 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
  have hprf : TopRun t2 (seqM (fun c => hQuery (wirePrfHt l tree g c seed)) (m + 1) 0) (150 * (m + 1)) (fun t as k =>
      t.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 46) ∧ RegsPreserved prfClob t2 t ∧
      t.getReg .x9 = BitVec.ofNat 64 (0x4000 + 32 * (0 + m) + 24) ∧ as.length = m + 1 ∧
      (∀ j < m + 1, ∀ i < 4, t.getMem (BitVec.ofNat 64 (0x4000 + 32 * (0 + j) + 8 * i)) = (as.getD j 0).extractLsb' (64 * i) 64) ∧
      MemEqOutside [(0x1000, 0x1008), (0x4000 + 32 * 0, 0x4000 + 32 * (0 + m + 1))] t2 t ∧
      k.cycles ≤ (149 + ORACLE_QUERY_RISCV_CYCLES) * (m + 1) ∧ k.blocks = m + 1 ∧ k.calls = m + 1) :=
    TopRun.of_hybRun (cf_prf_hyb_at (Or.inl rfl) seed l tree g m 0 (by omega) t2 p2 f6 fR f12 ((r2 _ (by decide)).trans e13) fB)
  have hbind := hprf.bind
    (ideal₂ := fun as => pure (coefsOf (2 * m + 1) (joinAns as)))
    (m₂ := (111 * (4 * (m + 1)) + 311) * (2 * m + 1) + 21 * 10)
    (P₂ := fun _ as c1 t cs c2 =>
      Ret s t callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk s 80] ∧
      CoefAt t dst cs ∧ cs.length = 2 * m + 1 ∧
      (c1.add c2).cycles ≤ ORACLE_QUERY_RISCV_CYCLES * (c1.add c2).blocks + 216622 ∧ (c1.add c2).blocks ≤ 13) (by
    rintro t3 as c1 ⟨p3, r3, g9, hlen, hw, m3, hcy3, hbl3, hca3⟩ -
    have hL : Lims t3 (4 * (m + 1)) (joinAns as) := fun j hj => by
      have h := joinAns_limb as (j / 4) (j % 4) (by omega) (Nat.mod_lt _ (by decide))
      have h' := hw (j / 4) (by omega) (j % 4) (Nat.mod_lt _ (by decide))
      rw [Nat.div_add_mod] at h
      rw [h, ← h']; congr 2; omega
    have hX : joinAns as < 2 ^ (64 * (4 * (m + 1))) := by rw [← hlen]; exact joinAns_lt as
    have m3' : MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0)] t2 t3 := m3.mono fun a ha r hr => by
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp only at h1 h2 ⊢ <;> omega
    have hdigs := (cf_digs_top (4 * (m + 1)) dst.toNat (2 * m + 1) (by omega) (by omega) hA.1 hA.2.1 hA.2.2 (by omega)
      (2 * m) 0 (joinAns as) (by omega) t3 p3 (by rw [g9]; congr 1; omega)
      ((r3 _ (by decide)).trans f18) (by rw [r3 _ (by decide), f19]; exact hA'.symm) ((r3 _ (by decide)).trans f20) hX hL).map
      (fun _ => coefsOf (2 * m + 1) (joinAns as))
    rw [show (fun _ => coefsOf (2 * m + 1) (joinAns as)) <$> (pure () : OracleComp HashSpec Unit) =
        pure (coefsOf (2 * m + 1) (joinAns as)) from by simp] at hdigs
    refine (hdigs.then_steps_var (M := 10) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t4 cs c4 ⟨_, ⟨hcy4, hbl4, hca4, p4, r4, n4, m4⟩, rfl⟩ -
    have w4 : Saved s t4 := (w2.frame hsp m3' (by simp)).frame hsp m4 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro r (rfl | rfl) <;> simp only <;> omega)
    obtain ⟨t5, s5, p5, r5, v5, m5⟩ := cf_exit_cold s t4 p4 hsp hsp_safe (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), e2]) w4
    refine ⟨10, 10, t5, le_rfl, s5, fun hk5 hc5 hkle hcle => ?_⟩
    refine ⟨⟨p5, ?_, ?_⟩, ?_, coefsOf_length _ _, ?_, ?_⟩
    · intro r hr
      by_cases h : r ∈ [Reg.x1, .x2, .x9, .x18, .x19, .x20, .x21, .x22, .x23]
      · exact v5 r h
      · rw [r5 r h, r4 r, r3 r, r2 r, r1 r] <;> (revert hr h; cases r <;> decide)
    · intro a ha
      have h1 := ha _ (List.mem_cons_self ..)
      have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have h3 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have h4 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
      simp only at h1 h2 h3
      rw [m5, m4 a, m3' a, m2 a, m1 a] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      · rw [hr]; exact h4
      all_goals rcases hr with rfl | rfl <;> simp only <;> omega
    · refine ⟨by rw [coefsOf_length]; omega, by rw [coefsOf_length]; omega, coefsOf_lt _ _, fun i hi => ?_, ?_⟩
      · rw [coefsOf_length] at hi
        have h := n4 i (by omega)
        rw [← coefsOf_getD (2 * m + 1) _ i hi, Nat.zero_add, ← bv_ofNat_add, hA'] at h
        simpa only [NodeAt, m5] using h
      · rw [coefsOf_length, m5, m4, m3', fL]
        · rfl
        all_goals
          intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rw [show (800#64 : Word) = BitVec.ofNat 64 800 from rfl, add_nat (by omega)]
          rcases hr with rfl | rfl <;> simp only <;> omega
    · simp only [ExecCost.add, hbl3, hbl4, Nat.add_zero] at hcy3 hcy4 hcle ⊢
      interval_cases m <;> simp only [ORACLE_QUERY_RISCV_CYCLES] at hcy3 hcy4 ⊢ <;> omega
    · simp only [ExecCost.add, hbl3, hbl4]; omega)
  have hR2 := TopRun.steps_then (s1.trans s2) hbind
  have hbound : 21 * (k1 + 25) + (150 * (m + 1) + ((111 * (4 * (m + 1)) + 311) * (2 * m + 1) + 21 * 10)) ≤ COEFS_STEPS_TOP := by
    unfold COEFS_STEPS_TOP; interval_cases m <;> omega
  refine hR2.conseq hbound ?_
  rintro t cs c ⟨c0, c', _, hc0_cy, hc0_b, _, ⟨_, _, c1, c2, _, _, ⟨h1, h2, h3, h4, h5⟩, _, rfl⟩, _, rfl⟩ -
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · simp only [ExecCost.add, hc0_b, Nat.zero_add] at h4 ⊢
    unfold COEFS_CYC_TOP; omega
  · simp only [ExecCost.add, hc0_b, Nat.zero_add]; exact h5

end ShrincsGolfCandidate.S2769.Machine.SgFieldHyb
