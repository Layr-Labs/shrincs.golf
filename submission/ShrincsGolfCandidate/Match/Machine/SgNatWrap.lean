-- PiHiker, modified 2026-12-15. Account for two fewer instructions when reducing a node.
-- Based on @abhay, Layr-Labs/shrincs.golf PR 925,
-- 649d9f9df4ce746c269b46f653a196a5ae3f8326 (Apache-2.0).
import ShrincsGolfCandidate.Match.Machine.SgNat
import ShrincsGolfCandidate.Match.Machine.SgColdLib
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

/-!
# Hybrid VM Wrappers for Native & Cold Routines (`SgNatWrap.lean`)

Provides clean `HybRun` and `TopRun` wrappers for all non-`ms_search` hot native
and cold routines in `emuSignImage`:
- Universal `natPostGuest` frame & memory helpers;
- Cold helpers: `hyb_leaf_pos`, `hyb_fold_buf`, `hyb_divmod_128_64`, `hyb_hout_node_c1`,
  `hyb_hout_node_chain`;
- Pure native hot wrappers: `hyb_mulmod`, `hyb_hout_nodem`, `hyb_seed_d_loop`;
- Oracle native hot wrappers: `hyb_hash_merge_m_buf`, `hyb_hash_merge_m`, `hyb_run_chain`,
  `hyb_run_fold_low`, `hyb_run_fold_high`;
- Direct-to-`VM_FETCH` `TopRun` wrappers: `top_cf_limbs`, `top_bgs_climb`;
- Combinators: `hsrun`, `hsdone`, `hsbind`, `tsrun`, `tsdone`, `tsbind`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgNatWrap

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM foldIx pairOf)
open ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.SgColdLib

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Universal `natPostGuest` frame & memory helpers -/

private local instance decidableSafeWord (a : Word) : Decidable (SafeWord a) := by
  unfold SafeWord; infer_instance

theorem natExitClob_sub_entry : ∀ r ∈ natExitClob, r ∈ natEntryRegs := by decide

theorem natPostGuest_ret {rb : Word} {h0 h_nat h_ret g : MachineState} {clob : List Reg} {rs : List (Nat × Nat)}
    (hm0 : SgHostMatchesAt rb h0 g)
    (hregs : ∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r)
    (hmem : ∀ a, h_nat.getMem a = h0.getMem a)
    (hret_regs : RegsPreserved clob h_nat h_ret)
    (hret_mem : MemEqOutside rs h_nat h_ret) :
    Ret g (natPostGuest g h_ret) clob rs := by
  refine ⟨natPostGuest_pc g h_ret, fun r hr => ?_, fun a ha => ?_⟩
  · by_cases hcl : r ∈ natExitClob
    · rw [natPostGuest_getReg_clob hcl, hret_regs r hr, hregs r (natExitClob_sub_entry r hcl)]
    · exact natPostGuest_getReg_keep hcl
  · by_cases hsa : SafeWord a
    · rw [natPostGuest_getMem_safe hsa, hret_mem a ha, hmem a, hm0.memH a hsa]
    · exact natPostGuest_getMem_unsafe hsa

theorem natPostGuest_ret_any {rb : Word} {h0 h_nat h_ret g : MachineState} {rs : List (Nat × Nat)}
    (hm0 : SgHostMatchesAt rb h0 g) (hmem : ∀ a, h_nat.getMem a = h0.getMem a)
    (hret_mem : MemEqOutside rs h_nat h_ret) :
    Ret g (natPostGuest g h_ret) callerClob rs :=
  ⟨natPostGuest_pc g h_ret,
   fun r hr => natPostGuest_getReg_keep (fun h => hr (by revert h; cases r <;> decide)),
   fun a ha => by
     by_cases hsa : SafeWord a
     · rw [natPostGuest_getMem_safe hsa, hret_mem a ha, hmem a, hm0.memH a hsa]
     · exact natPostGuest_getMem_unsafe hsa⟩

theorem memEqOutside_vm_safe {h_nat h_ret : MachineState} {rs : List (Nat × Nat)}
    (hmem : MemEqOutside rs h_nat h_ret)
    (hdisj : ∀ r ∈ rs, r.2 ≤ VM_LO ∨ VM_HI ≤ r.1) :
    ∀ a : Word, ¬SafeWord a → h_ret.getMem a = h_nat.getMem a := fun a hns => by
  unfold SafeWord at hns
  apply hmem a
  intro r hr
  rcases hdisj r hr with h1 | h2
  · right; omega
  · left; omega

theorem vm_regs_of_ret {rb : Word} {h_nat h_ret : MachineState} {clob : List Reg}
    (hret_regs : RegsPreserved clob h_nat h_ret)
    (hcl : ∀ r ∈ clob, r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x20)
    (hs0 : h_nat.getReg .x8 = 0xfce000#64) (hs1 : h_nat.getReg .x9 = rb)
    (hs4 : h_nat.getReg .x20 = SG_PC_S4_BASE) :
    h_ret.getReg .x8 = 0xfce000#64 ∧ h_ret.getReg .x9 = rb ∧
    h_ret.getReg .x20 = SG_PC_S4_BASE :=
  ⟨(hret_regs .x8 fun h => (hcl .x8 h).1 rfl).trans hs0,
   (hret_regs .x9 fun h => (hcl .x9 h).2.1 rfl).trans hs1,
   (hret_regs .x20 fun h => (hcl .x20 h).2.2 rfl).trans hs4⟩

theorem cbHostKeep_of_ret {h_nat h_ret : MachineState} {clob : List Reg}
    (hret_regs : RegsPreserved clob h_nat h_ret)
    (hcl : ∀ r ∈ cbHostKeep, r ∉ clob) :
    ∀ r ∈ cbHostKeep, h_ret.getReg r = h_nat.getReg r :=
  fun r hr => hret_regs r (hcl r hr)

theorem h_nat_mem_safe {rb : Word} {h0 h_nat g : MachineState} (hm0 : SgHostMatchesAt rb h0 g)
    (hmem : ∀ a, h_nat.getMem a = h0.getMem a) {a : Word} (ha : SafeWord a) :
    h_nat.getMem a = g.getMem a := (hmem a).trans (hm0.memH a ha)

theorem nodeAt_safe_lift {s t : MachineState} {a : Word} {nd : Node}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : a.toNat + 24 ≤ VM_LO) (hnd : NodeAt s a nd) : NodeAt t a nd := by
  have hsf : ∀ o ≤ 16, SafeWord (a + BitVec.ofNat 64 o) := fun o ho => Or.inl (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_LO at hlo ⊢; simp only [Nat.reducePow]; omega)
  exact ⟨(hmem a (Or.inl (by unfold VM_LO at hlo ⊢; omega))).trans hnd.1,
         (hmem _ (hsf 8 (by decide))).trans hnd.2.1,
         (hmem _ (hsf 16 (by decide))).trans hnd.2.2⟩

/-! ### Cold small helpers (`leaf_pos`, `fold_buf`, `divmod_128_64`, `hout_node_c1`) -/

theorem hyb_leaf_pos (g : MachineState) (hpc : g.pc = SG_PC_leaf_pos) (l lf : Nat)
    (hl : l < 4) (hlf : lf < htN l) (ha0 : g.getReg .x10 = BitVec.ofNat 64 lf)
    (ha1 : g.getReg .x11 = BitVec.ofNat 64 (htDeep l)) :
    HybRun g (pure ()) 147 (fun u _ c =>
      c.cycles ≤ 147 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = BitVec.ofNat 64 (leafIdx l lf) ∧
      u.getReg .x11 = BitVec.ofNat 64 (shallow l lf) ∧
      Ret g u [.x5, .x10, .x11] []) := by
  obtain ⟨t, hst, r10, r11, hret⟩ := leafPos_cold g hpc l lf hl hlf ha0 ha1
  exact (HybRun.of_cold_steps hst).conseq (by decide) fun u _ c ⟨hu, _, _, hb, hc⟩ _ => by
    subst hu; exact ⟨by omega, hb, hc, r10, r11, hret⟩

theorem hyb_fold_buf (g : MachineState) (L : Nat) (hpc : g.pc = SG_PC_fold_buf)
    (h3 : 3 ≤ L) (h22 : L ≤ 22) (h10 : g.getReg .x10 = BitVec.ofNat 64 L) :
    HybRun g (pure ()) 147 (fun u _ c =>
      c.cycles ≤ 147 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * L) ∧
      u.getReg .x24 = g.getReg .x24 >>> (L - 3) ∧
      Ret g u [.x5, .x6, .x10, .x24] []) := by
  obtain ⟨t, hst, r10, r24, hpc', hreg, hmem⟩ := foldBuf_cold g L hpc h3 h22 h10
  exact (HybRun.of_cold_steps hst).conseq (by decide) fun u _ c ⟨hu, _, _, hb, hc⟩ _ => by
    subst hu; exact ⟨by omega, hb, hc, r10, r24, hpc', hreg, fun a _ => hmem a⟩

theorem hyb_divmod_128_64 (g : MachineState) (hpc : g.pc = SG_PC_divmod_128_64)
    (lo hi : Word) (d : Nat) (hd0 : 0 < d) (hd : d < 2 ^ 63)
    (ha0 : g.getReg .x10 = lo) (ha1 : g.getReg .x11 = hi) (ha2 : g.getReg .x12 = BitVec.ofNat 64 d) :
    HybRun g (pure ()) 13614 (fun u _ c =>
      let V := lo.toNat + hi.toNat * 2 ^ 64
      c.cycles ≤ 13614 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = BitVec.ofNat 64 (V / d % 2 ^ 64) ∧
      u.getReg .x11 = BitVec.ofNat 64 (V / d / 2 ^ 64) ∧
      u.getReg .x12 = BitVec.ofNat 64 (V % d) ∧
      Ret g u divmod128Clob []) := by
  obtain ⟨u, k, cyc, hk, hcy, hcs, hpc_r, r10, r11, r12, hreg_p, hmem_p⟩ :=
    divmod128_64_cold g hpc lo hi d hd0 hd ha0 ha1 ha2
  exact (HybRun.of_cold_steps hcs).conseq (by omega) fun u' _ c ⟨hu, _, hc_c, hbl, hca⟩ _ => by
    subst hu
    exact ⟨by omega, hbl, hca, r10, r11, r12, hpc_r, hreg_p, fun a _ => hmem_p a⟩

private def hnc1C : List (BitVec 32) := CODE_hout_node_c1.take 11
shrincs_block hnc1CS := symRun {} hnc1C 0x1000#64 20
private theorem hnc1CIndep : allPcIndep hnc1C = true := rfl
private theorem hnc1CPres : regFilePreserved houtNodeC1Clob hnc1CS.res.st.regs = true := rfl
private theorem hnc1CMemNil : hnc1CS.res.st.mem = [] := rfl

theorem houtNodeC1_cold (s : MachineState) (hpc : s.pc = SG_PC_hout_node_c1)
    (ans : BitVec 256) (H : Nat) (hH0 : 0 < H) (hH256 : H < 256)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 H)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    let nd : Node := BitVec.ofNat 129
      ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % H) * 2 ^ 121)
    ∃ t : MachineState,
      ColdSteps s 12 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 nd ∧
      t.getReg .x11 = nodeLo1 nd ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved houtNodeC1Clob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro nd
  have hsub : CodeAt signImage SG_PC_hout_node_c1 hnc1C := by
    simpa [hnc1C] using CodeAt.sub codeAt_SG_hout_node_c1 0 11 (by decide)
  have hst := symRun_cold_reloc hnc1CS hnc1CIndep hsub s hpc
    (by simp [Result.obligsSafe, hnc1CS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  set u := hnc1CS.res.st.toState s (hnc1CS.res.pc.eval s + (SG_PC_hout_node_c1 - 0x1000#64)) with hu
  have hupc : u.pc = SG_PC_hout_node_c1 + BitVec.ofNat 64 (4 * 11) := by
    simp only [hu, SymState.toState_pc, hnc1CS.res, E.eval]; exact bv_reloc_eq SG_PC_hout_node_c1 _ _ rfl
  have hret := PSteps.of_ret (P := ColdPC) (codeAt_sgGuest_of_sign codeAt_SG_hout_node_c1) 11 rfl u hupc
    (by rw [hupc]; exact coldRangeBool_spec (pc := SG_PC_hout_node_c1) (n := 12) (by decide) 11 (by decide))
  have hregs : RegsPreserved houtNodeC1Clob s u := SymState.regsPreserved hnc1CPres s _
  obtain ⟨hp0, hp1, hp2⟩ := node_c1_parts ans H hH0 hH256
  refine ⟨_, PSteps.of_eq (hst.trans hret) rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hregs .x1 (by decide)]
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, hnc1CS.res, RegFile.get, E.eval, Addr.eval]
    exact (show s.getMem 4160#64 = ans.extractLsb' 0 64 from hm0).trans hp0.symm
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnc1CS.res, RegFile.get, E.eval, BinOp.eval]
    change (((s.getMem (ADDR_HOUT + 8#64) <<< 7) >>> 7) |||
      ((rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (s.getReg .x13)) <<< 57)) = _
    rw [hm8, hm16, ha3, hp1]
  · simp only [MachineState.getReg_setPC, hu, SymState.toState_getReg, hnc1CS.res, RegFile.get, E.eval, BinOp.eval]
    change (rv64_remu (s.getMem (ADDR_HOUT + 16#64)) (s.getReg .x13)) >>> 7 = _
    rw [hm16, ha3, hp2]
  · intro r hr; rw [MachineState.getReg_setPC]; exact hregs r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hnc1CMemNil s _ a

theorem hyb_hout_node_c1 (g : MachineState) (hpc : g.pc = SG_PC_hout_node_c1)
    (ans : BitVec 256) (H : Nat) (hH0 : 0 < H) (hH256 : H < 256)
    (ha3 : g.getReg .x13 = BitVec.ofNat 64 H)
    (hm0 : g.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : g.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : g.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    let nd : Node := BitVec.ofNat 129
      ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % H) * 2 ^ 121)
    HybRun g (pure ()) 252 (fun u _ c =>
      c.cycles ≤ 255 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = nodeLo0 nd ∧
      u.getReg .x11 = nodeLo1 nd ∧
      u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      Ret g u houtNodeC1Clob []) := by
  intro nd
  obtain ⟨t, hst, hpc', r10, r11, r12, hreg, hmem⟩ := houtNodeC1_cold g hpc ans H hH0 hH256 ha3 hm0 hm8 hm16
  exact (HybRun.of_cold_steps hst).conseq (by decide) fun u _ c ⟨hu, _, _, hb, hc⟩ _ => by
    subst hu; exact ⟨by omega, hb, hc, r10, r11, r12, hpc', hreg, fun a _ => hmem a⟩

theorem hyb_hout_node_chain (g : MachineState) (hpc : g.pc = SG_PC_hout_node_c1)
    (ans : BitVec 256) (ha3 : g.getReg .x13 = 135#64)
    (hm0 : g.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : g.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : g.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    HybRun g (pure ()) 252 (fun u _ c =>
      c.cycles ≤ 255 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = nodeLo0 (chainNodeOf ans) ∧
      u.getReg .x11 = nodeLo1 (chainNodeOf ans) ∧
      u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
      Ret g u houtNodeC1Clob []) :=
  hyb_hout_node_c1 g hpc ans HI_A (by decide) (by decide) ha3 hm0 hm8 hm16

/-! ### Pure native hot call wrappers (`mulmod`, `hout_nodem`, `seed_d_loop`) -/

theorem hyb_mulmod (g : MachineState) (hpc : g.pc = SG_PC_mulmod)
    (acc x c : Nat) (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs g .x10 .x11 .x12 acc) (h13 : g.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs g .x14 .x15 .x16 c) :
    HybRun g (pure ()) 110 (fun u _ cst =>
      cst.cycles ≤ 116 ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      NatRegs u .x10 .x11 .x12 ((acc * x + c) % P_F) ∧
      u.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) ∧
      Ret g u callerClob []) :=
  HybRunAt.of_nat_steps (Or.inl rfl) (idx := 964) (npc := NAT_PC_mulmod) (k := 50) (cyc := 74)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs _ hmem => by
      have ha_n : NatRegs h_nat .x10 .x11 .x12 acc :=
        ⟨(hregs .x10 (by decide)).trans ha.1, (hregs .x11 (by decide)).trans ha.2.1, (hregs .x12 (by decide)).trans ha.2.2⟩
      have hcr_n : NatRegs h_nat .x14 .x15 .x16 c :=
        ⟨(hregs .x14 (by decide)).trans hcr.1, (hregs .x15 (by decide)).trans hcr.2.1, (hregs .x16 (by decide)).trans hcr.2.2⟩
      obtain ⟨h_ret, st, hret, hn_r, hq17⟩ :=
        mulmod_emu h_nat hnpc acc x c hacc hx hcP hcx ha_n ((hregs .x13 (by decide)).trans h13) hcr_n
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hkp := cbHostKeep_of_ret hret.2.1 (by decide)
      have hvm := memEqOutside_vm_safe hret.2.2 (by simp)
      refine ⟨h_ret, 48, 72, by decide, by decide, st, hpc_ret, r8, r9, r20, hkp, hvm, fun ke hke =>
        ⟨by simp; omega, rfl, rfl,
          ⟨(natPostGuest_getReg_clob (by decide)).trans hn_r.1,
           (natPostGuest_getReg_clob (by decide)).trans hn_r.2.1,
           (natPostGuest_getReg_clob (by decide)).trans hn_r.2.2⟩,
          (natPostGuest_getReg_clob (by decide)).trans hq17,
          natPostGuest_ret hm0 hregs hmem (hret.2.1.mono (by decide)) hret.2.2⟩⟩

theorem hyb_hout_nodem_at {rb : Word} (hrb : validRegBase rb) (g : MachineState) (hpc : g.pc = SG_PC_hout_nodem)
    (ans : BitVec 256) (h12 : g.getReg .x12 = ADDR_HOUT)
    (hm0 : g.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : g.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : g.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    HybRunAt rb g (pure ()) 73 (fun u _ c =>
      c.cycles ≤ 58 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = nodeLo0 (S2769.merkleNodeOf ans) ∧
      u.getReg .x11 = nodeLo1 (S2769.merkleNodeOf ans) ∧
      u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (S2769.merkleNodeOf ans)) ∧
      Ret g u houtNodeC1Clob []) :=
  HybRunAt.of_nat_steps hrb (idx := 865) (npc := NAT_PC_hout_nodem) (k := 13) (cyc := 16)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0' hnpc hx1 hs0 hs1 _ hs4 hregs _ hmem => by
      obtain ⟨h_ret, st, hpc_r, r10, r11, r12, hreg_p, hmem_p⟩ :=
        houtNodem_emu h_nat hnpc ans ((hregs .x12 (by decide)).trans h12)
          ((h_nat_mem_safe hm0' hmem (Or.inl (by decide))).trans hm0)
          ((h_nat_mem_safe hm0' hmem (Or.inl (by decide))).trans hm8)
          ((h_nat_mem_safe hm0' hmem (Or.inl (by decide))).trans hm16)
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
      have hkp := cbHostKeep_of_ret hreg_p (by decide)
      refine ⟨h_ret, 11, 14, by decide, by decide, st.toSteps, hpc_ret, r8, r9, r20, hkp, fun a _ => hmem_p a, fun ke hke =>
        ⟨by simp; omega, rfl, rfl,
          (natPostGuest_getReg_clob (by decide)).trans r10,
          (natPostGuest_getReg_clob (by decide)).trans r11,
          (natPostGuest_getReg_clob (by decide)).trans r12,
          natPostGuest_ret hm0' hregs hmem hreg_p (fun a _ => hmem_p a)⟩⟩

theorem hyb_hout_nodem (g : MachineState) (hpc : g.pc = SG_PC_hout_nodem)
    (ans : BitVec 256) (h12 : g.getReg .x12 = ADDR_HOUT)
    (hm0 : g.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : g.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : g.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    HybRun g (pure ()) 73 (fun u _ c =>
      c.cycles ≤ 58 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = nodeLo0 (S2769.merkleNodeOf ans) ∧
      u.getReg .x11 = nodeLo1 (S2769.merkleNodeOf ans) ∧
      u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (S2769.merkleNodeOf ans)) ∧
      Ret g u houtNodeC1Clob []) :=
  hyb_hout_nodem_at (Or.inl rfl) g hpc ans h12 hm0 hm8 hm16

private theorem seedRow_len : ∀ n ds, (seedRow n ds).length = n
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, ds => by simp only [seedRow, List.length_cons, seedRow_len (n + 1)]

private theorem nodes_safe_lift {s t : MachineState} (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w) :
    ∀ {ps : List Node} {a : Nat}, a + 16 * ps.length ≤ VM_LO → SeedD.Nodes s a ps → SeedD.Nodes t a ps
  | [], _, _, _ => trivial
  | _ :: ps, a, hhi, ⟨h1, h2⟩ => by
    simp only [List.length_cons] at hhi
    have h0 : (SeedD.ptr a).toNat < VM_LO := by
      rw [SeedD.ptr, bv_ofNat_toNat_of_lt (by unfold VM_LO at hhi; omega)]; omega
    have h8 : (SeedD.ptr a + 8#64).toNat < VM_LO := by
      rw [SeedD.ptr, bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold VM_LO at hhi; omega)]; omega
    refine ⟨?_, nodes_safe_lift hmem (by omega) h2⟩
    unfold SeedD.readPair at h1 ⊢
    rw [hmem _ (Or.inl h0), hmem _ (Or.inl h8)]; exact h1

theorem hyb_seed_d_loop (g : MachineState) (xs : List (BitVec 256))
    (hpc : g.pc = SG_PC_seed_d + BitVec.ofNat 64 (4 * 41))
    (hx : xs.length = D_CALLS)
    (hc : SeedD.Cells g 0x610000 (SeedD.compact xs)) :
    HybRun g (pure ()) 6415369 (fun u _ c =>
      c.cycles ≤ 6415351 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      SeedD.Nodes u 0x611000 (seedRow 2048 (seedDiffs xs)) ∧
      Ret g u callerClob [(0x610000, 0x6107e0), (0x611000, 0x619000)]) :=
  HybRunAt.of_nat_steps (Or.inl rfl) (idx := 3745) (npc := NAT_PC_seed_d_loop) (k := 6415309) (cyc := 6415309)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs _ hmem => by
      have hc_n : SeedD.Cells h_nat 0x610000 (SeedD.compact xs) := by
        have hlen := SeedD.compact_len xs hx
        refine hc.frame (by unfold D_CALLS MEMORY_BYTES at *; omega) fun x hlo hhi => ?_
        exact h_nat_mem_safe hm0 hmem (Or.inl (by unfold VM_LO; omega))
      obtain ⟨h_ret, st, hpc_r, hreg_p, hnds, hrf⟩ := seedDLoop_emu hnpc hx hc_n
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
      have hkp := cbHostKeep_of_ret hreg_p (by decide)
      have hmo : MemEqOutside [(0x610000, 0x6107e0), (0x611000, 0x619000)] h_nat h_ret := fun a ha =>
        hrf a (ha (0x610000, 0x6107e0) (by simp)) (ha (0x611000, 0x619000) (by simp))
      have hvm := memEqOutside_vm_safe hmo (by
        intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (left; decide))
      have hnds_g : SeedD.Nodes (natPostGuest g h_ret) 0x611000 (seedRow 2048 (seedDiffs xs)) :=
        nodes_safe_lift (fun w hw => natPostGuest_getMem_safe hw)
          (by rw [seedRow_len]; decide) hnds
      refine ⟨h_ret, 5903559, 5903559, by decide, by decide, st.toSteps, hpc_ret, r8, r9, r20, hkp, hvm, fun ke hke =>
        ⟨by simp; omega, rfl, rfl, hnds_g,
          natPostGuest_ret hm0 hregs hmem (hreg_p.mono (by decide)) hmo⟩⟩

/-! ### Native oracle call wrappers (`hash_merge_m`, `run_chain`, `run_fold`) -/

theorem hyb_hash_merge_m_buf_at {rb : Word} (hrb : validRegBase rb) (g : MachineState) (hpc : g.pc = SG_PC_hash_merge_m)
    (kind layer word1 idx1 idx2 : Nat) (l r : Node)
    (ha0 : g.getReg .x10 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha1 : g.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : g.getReg .x12 = nodeLo0 l) (ha3 : g.getReg .x13 = nodeLo1 l) (ha4 : g.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : g.getReg .x15 = nodeLo0 r) (ha6 : g.getReg .x16 = nodeLo1 r) (ha7 : g.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 0 [l, r]
    HybRunAt rb g (hQuery q) 80 (fun u ans c =>
      Ret g u hashMergeMClob hashBufRange ∧
      u.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
      u.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      u.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
      u.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
      u.getReg .x10 = ADDR_HBUF ∧ u.getReg .x12 = ADDR_HOUT ∧
      u.getMem ADDR_HBUF = packHdr0 0 kind layer idx1 idx2 0 (hiMaskOf [l, r]) ∧
      u.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 ∧
      c.cycles ≤ 62 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
  HybRunAt.of_nat_sim hrb (idx := 878) (npc := NAT_PC_hash_merge_m) (m := 20)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs _ hmem => by
      have hrun := (hashMergePacket_emu h_nat hnpc kind layer word1 idx1 idx2 0 l r
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
        ((hregs .x12 (by decide)).trans ha2) ((hregs .x13 (by decide)).trans ha3) ((hregs .x14 (by decide)).trans ha4)
        ((hregs .x15 (by decide)).trans ha5) ((hregs .x16 (by decide)).trans ha6) ((hregs .x17 (by decide)).trans ha7)).toSimRun
      refine hrun.conseq (by decide) fun h_ret ans c ⟨hpc_r, h0', h8', h16', h24', hreg_p, hmem_p, _, r10, _, r12, hbuf, hc_eq⟩ _ => by
        have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
        obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
        have hkp := cbHostKeep_of_ret hreg_p (by decide)
        have hvm := memEqOutside_vm_safe hmem_p (by intro rng hr; simp [hashBufRange] at hr; rcases hr with rfl; left; decide)
        have hb0 : h_ret.getMem ADDR_HBUF = packHdr0 0 kind layer idx1 idx2 0 (hiMaskOf [l, r]) := by
          have := hbuf 0 (by decide); simpa [S2769.Machine.packet] using this
        have hb8 : h_ret.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 := by
          have := hbuf 1 (by decide); simpa [S2769.Machine.packet] using this
        refine ⟨hpc_ret, r8, r9, r20, hkp, hvm, fun ke hke =>
          ⟨natPostGuest_ret hm0 hregs hmem hreg_p hmem_p,
           (natPostGuest_getMem_safe (Or.inl (by decide))).trans h0',
           (natPostGuest_getMem_safe (Or.inl (by decide))).trans h8',
           (natPostGuest_getMem_safe (Or.inl (by decide))).trans h16',
           (natPostGuest_getMem_safe (Or.inl (by decide))).trans h24',
           (natPostGuest_getReg_clob (by decide)).trans r10,
           (natPostGuest_getReg_clob (by decide)).trans r12,
           (natPostGuest_getMem_safe (Or.inl (by decide))).trans hb0,
           (natPostGuest_getMem_safe (Or.inl (by decide))).trans hb8,
           by subst hc_eq; simp [ExecCost.add]; omega,
           by subst hc_eq; rfl, by subst hc_eq; rfl⟩⟩

theorem hyb_hash_merge_m_buf (g : MachineState) (hpc : g.pc = SG_PC_hash_merge_m)
    (kind layer word1 idx1 idx2 : Nat) (l r : Node)
    (ha0 : g.getReg .x10 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha1 : g.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : g.getReg .x12 = nodeLo0 l) (ha3 : g.getReg .x13 = nodeLo1 l) (ha4 : g.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : g.getReg .x15 = nodeLo0 r) (ha6 : g.getReg .x16 = nodeLo1 r) (ha7 : g.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 0 [l, r]
    HybRun g (hQuery q) 80 (fun u ans c =>
      Ret g u hashMergeMClob hashBufRange ∧
      u.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
      u.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      u.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
      u.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
      u.getReg .x10 = ADDR_HBUF ∧ u.getReg .x12 = ADDR_HOUT ∧
      u.getMem ADDR_HBUF = packHdr0 0 kind layer idx1 idx2 0 (hiMaskOf [l, r]) ∧
      u.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 ∧
      c.cycles ≤ 62 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
  hyb_hash_merge_m_buf_at (Or.inl rfl) g hpc kind layer word1 idx1 idx2 l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7

theorem hyb_hash_merge_m_at {rb : Word} (hrb : validRegBase rb) (g : MachineState) (hpc : g.pc = SG_PC_hash_merge_m)
    (kind layer word1 idx1 idx2 : Nat) (l r : Node)
    (ha0 : g.getReg .x10 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha1 : g.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : g.getReg .x12 = nodeLo0 l) (ha3 : g.getReg .x13 = nodeLo1 l) (ha4 : g.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : g.getReg .x15 = nodeLo0 r) (ha6 : g.getReg .x16 = nodeLo1 r) (ha7 : g.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 0 [l, r]
    HybRunAt rb g (hQuery q) 80 (fun u ans c =>
      Ret g u hashMergeMClob hashBufRange ∧
      u.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
      u.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      u.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
      u.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
      u.getReg .x12 = ADDR_HOUT ∧
      c.cycles ≤ 62 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
  (hyb_hash_merge_m_buf_at hrb g hpc kind layer word1 idx1 idx2 l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).conseq le_rfl
    fun _ _ _ ⟨h1, h2, h3, h4, h5, _, h12, _, _, h6, h7, h8⟩ _ => ⟨h1, h2, h3, h4, h5, h12, h6, h7, h8⟩

theorem hyb_hash_merge_m (g : MachineState) (hpc : g.pc = SG_PC_hash_merge_m)
    (kind layer word1 idx1 idx2 : Nat) (l r : Node)
    (ha0 : g.getReg .x10 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha1 : g.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : g.getReg .x12 = nodeLo0 l) (ha3 : g.getReg .x13 = nodeLo1 l) (ha4 : g.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : g.getReg .x15 = nodeLo0 r) (ha6 : g.getReg .x16 = nodeLo1 r) (ha7 : g.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 0 [l, r]
    HybRun g (hQuery q) 80 (fun u ans c =>
      Ret g u hashMergeMClob hashBufRange ∧
      u.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
      u.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      u.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
      u.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
      u.getReg .x12 = ADDR_HOUT ∧
      c.cycles ≤ 62 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
  hyb_hash_merge_m_at (Or.inl rfl) g hpc kind layer word1 idx1 idx2 l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7

theorem hyb_run_chain_at {rb : Word} (hrb : validRegBase rb) (g : MachineState) (hpc : g.pc = SG_PC_run_chain)
    (kind layer idx1 idx2 word1 start steps : Nat) (useStep1 : Bool) (nd : Node)
    (hbound : start + steps < 128)
    (ha0 : g.getReg .x10 = nodeLo0 nd) (ha1 : g.getReg .x11 = nodeLo1 nd) (ha2 : g.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3 : g.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0) (ha4 : g.getReg .x14 = BitVec.ofNat 64 word1)
    (ha5 : g.getReg .x15 = BitVec.ofNat 64 start) (ha6 : g.getReg .x16 = BitVec.ofNat 64 steps)
    (ha7 : g.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    HybRunAt rb g (S2769.Machine.chainIdeal kind layer idx1 idx2 word1 useStep1 start steps nd) (86 + 20 * steps) (fun u res c =>
      Ret g u runChainClob hashBufRange ∧
      u.getReg .x10 = nodeLo0 res ∧ u.getReg .x11 = nodeLo1 res ∧ u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
      c.cycles ≤ 67 + (22 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧ c.blocks = steps ∧ c.calls = steps) :=
  (HybRunAt.of_nat_sim hrb (idx := 898) (npc := NAT_PC_run_chain) (m := 25 + 20 * steps)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs _ hmem => by
      have hrun := (runChain_emu h_nat hnpc kind layer idx1 idx2 word1 start steps useStep1 nd hbound
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
        ((hregs .x13 (by decide)).trans ha3) ((hregs .x14 (by decide)).trans ha4) ((hregs .x15 (by decide)).trans ha5)
        ((hregs .x16 (by decide)).trans ha6) ((hregs .x17 (by decide)).trans ha7)).toSimRun
      refine hrun.conseq le_rfl fun h_ret res c ⟨hpc_r, r10, r11, r12, hreg_p, hmem_p, _, hc_cy, hc_bl, hc_ca⟩ _ => by
        have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
        obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
        have hkp := cbHostKeep_of_ret hreg_p (by decide)
        have hvm := memEqOutside_vm_safe hmem_p (by intro rng hr; simp [hashBufRange] at hr; rcases hr with rfl; left; decide)
        refine ⟨hpc_ret, r8, r9, r20, hkp, hvm, fun ke hke =>
          ⟨natPostGuest_ret hm0 hregs hmem (hreg_p.mono (by decide)) hmem_p,
           (natPostGuest_getReg_clob (by decide)).trans r10,
           (natPostGuest_getReg_clob (by decide)).trans r11,
           (natPostGuest_getReg_clob (by decide)).trans r12,
           by simp [ExecCost.add]; omega, by simp [ExecCost.add, hc_bl], by simp [ExecCost.add, hc_ca]⟩⟩).conseq
    (by omega) fun _ _ _ h _ => h

theorem hyb_run_chain (g : MachineState) (hpc : g.pc = SG_PC_run_chain)
    (kind layer idx1 idx2 word1 start steps : Nat) (useStep1 : Bool) (nd : Node)
    (hbound : start + steps < 128)
    (ha0 : g.getReg .x10 = nodeLo0 nd) (ha1 : g.getReg .x11 = nodeLo1 nd) (ha2 : g.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3 : g.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0) (ha4 : g.getReg .x14 = BitVec.ofNat 64 word1)
    (ha5 : g.getReg .x15 = BitVec.ofNat 64 start) (ha6 : g.getReg .x16 = BitVec.ofNat 64 steps)
    (ha7 : g.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    HybRun g (S2769.Machine.chainIdeal kind layer idx1 idx2 word1 useStep1 start steps nd) (86 + 20 * steps) (fun u res c =>
      Ret g u runChainClob hashBufRange ∧
      u.getReg .x10 = nodeLo0 res ∧ u.getReg .x11 = nodeLo1 res ∧ u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
      c.cycles ≤ 67 + (22 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧ c.blocks = steps ∧ c.calls = steps) :=
  hyb_run_chain_at (Or.inl rfl) g hpc kind layer idx1 idx2 word1 start steps useStep1 nd hbound ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7

section ColdRunFoldPrefix

private def rfHeadC : List (BitVec 32) := CODE_run_fold.take 5
private def rfSelC  : List (BitVec 32) := (CODE_run_fold.drop 5).take 1
private def rfIniC  : List (BitVec 32) := (CODE_run_fold.drop 6).take 5
private def rfPairC : List (BitVec 32) := (CODE_run_fold.drop 11).take 17
private def rfBeqC  : List (BitVec 32) := (CODE_run_fold.drop 28).take 1
private def rfSetC  : List (BitVec 32) := (CODE_run_fold.drop 29).take 22

shrincs_block rfHeadCS := symRun {} rfHeadC 0x1000#64 8
shrincs_block rfSelCS  := symRun {} rfSelC 0x1000#64 4
shrincs_block rfIniCS  := symRun {} rfIniC 0x1000#64 8
shrincs_block rfPairCS := symRun { noAlias := true } rfPairC 0x1000#64 20
shrincs_block rfBeqCS  := symRun {} rfBeqC 0x1000#64 4
shrincs_block rfSetCS  := symRun {} rfSetC 0x1000#64 30

private abbrev foldRngC : List (Nat × Nat) := [(0x1000, 0x1060), (0x3600, 0x38d0)]

private theorem codeAt_rf_sg : CodeAt signImage SG_PC_run_fold CODE_run_fold := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2711).take 79 = CODE_run_fold := by decide +kernel
  exact h ▸ List.take_prefix 79 (signImage.code.drop 2711)

private theorem codeAt_fgo_sg : CodeAt signImage SG_PC_fold_go CODE_SG_fold_go := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (signImage.code.drop 2790).take 1 = CODE_SG_fold_go := by decide +kernel
  exact h ▸ List.take_prefix 1 (signImage.code.drop 2790)

private theorem hdr_toNat_c (K l lf c : Nat) : (packHdr0 0 K l lf c 0 0).toNat = (K % 16) * 2 ^ 8 + (l % 16) * 2 ^ 12 + (lf % 4096) * 2 ^ 16 + (c % 32) * 2 ^ 28 := by
  unfold packHdr0; rw [bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hdr_chain_c (K l lf c : Nat) (hc : c < 32) : (packHdr0 0 K l lf c 0 0 >>> 28 : Word) = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, hdr_toNat_c, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hdr_layer_c (K l lf c : Nat) : ((packHdr0 0 K l lf c 0 0 >>> 12) &&& 1#64 : Word) = BitVec.ofNat 64 (l % 2) := by
  apply BitVec.eq_of_toNat_eq
  have e : (1#64 : Word).toNat = 2 ^ 1 - 1 := rfl
  rw [BitVec.toNat_and, e, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ushiftRight, hdr_toNat_c, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem hiMask_bit_c (es : List Node) (i : Nat) : hiMaskOf es / 2 ^ i % 2 = nodeHiBit (es.getD i 0) := by
  by_cases h : i < es.length
  · rw [hiMaskOf_bit es h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by omega), Nat.div_eq_of_lt (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))]
    decide

private theorem hiMask_pair_c (es : List Node) (p : Nat) : hiMaskOf es / 4 ^ p % 4 = nodeHiBit (pairOf es p).1 + 2 * nodeHiBit (pairOf es p).2 := by
  have h0 := hiMask_bit_c es (2 * p)
  have h1 := hiMask_bit_c es (2 * p + 1)
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
  rw [show (4 : Nat) ^ p = 2 ^ (2 * p) by rw [pow_mul]; norm_num]
  simp only [pairOf]; omega

private theorem pair_bits_c {m : Nat} (hm : m < 2 ^ 64) : ((BitVec.ofNat 64 m &&& 3#64) <<< 41 : Word) = BitVec.ofNat 64 (m % 4 * 2 ^ 41) := by
  apply BitVec.eq_of_toNat_eq
  have e : (BitVec.ofNat 64 m &&& 3#64).toNat = m % 4 := by
    rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hm]; exact Nat.and_two_pow_sub_one_eq_mod m 2
  rw [BitVec.toNat_shiftLeft, e, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

private theorem rf_head_cold (s : MachineState) (l lf c : Nat) (hl : l < 4) (hcL : c < 32) (hpc : s.pc = SG_PC_run_fold)
    (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) :
    ∃ u, ColdSteps s 5 5 u ∧ u.pc = SG_PC_run_fold + BitVec.ofNat 64 (4 * if c < foldA l then 79 else 5) ∧ RegsPreserved [.x5, .x6, .x7] s u ∧ (∀ a, u.getMem a = s.getMem a) ∧
      u.getReg .x5 = BitVec.ofNat 64 c ∧ u.getReg .x6 = BitVec.ofNat 64 (l % 2) ∧ u.getReg .x7 = BitVec.ofNat 64 (foldA l) := by
  have hN := foNat_sg l hl
  have hst := symRun_cold_reloc rfHeadCS (by rfl) (show CodeAt signImage SG_PC_run_fold rfHeadC by simpa [rfHeadC] using CodeAt.sub codeAt_rf_sg 0 5 (by decide)) s hpc
    (by simp [Result.obligsSafe, rfHeadCS.res, Oblig.allSafe]) (by decide) (by decide)
  have e5 := hdr_chain_c KIND_F_HT l lf c hcL
  have e6 := hdr_layer_c KIND_F_HT l lf c
  have e7 : (BitVec.ofNat 64 (l % 2) + 18#64 : Word) = BitVec.ofNat 64 (foldA l) := by
    clear * - hl; interval_cases l <;> decide
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩
  · simp only [SymState.toState_pc, rfHeadCS.res, E.eval, BinOp.eval, h13]
    change (if CmpOp.ltu.eval (packHdr0 0 KIND_F_HT l lf c 0 0 >>> 28) (((packHdr0 0 KIND_F_HT l lf c 0 0 >>> 12) &&& 1#64) + 18#64) then _ else _) + _ = _
    rw [e5, e6, e7]
    simp only [CmpOp.eval, BitVec.ult, bv_ofNat_toNat_of_lt (show c < 2 ^ 64 by omega), bv_ofNat_toNat_of_lt (show foldA l < 2 ^ 64 by omega), decide_eq_true_eq]
    by_cases h : c < foldA l
    · simp only [if_pos h]; exact bv_reloc_eq SG_PC_run_fold _ _ rfl
    · simp only [if_neg h]; exact bv_reloc_eq SG_PC_run_fold _ _ rfl
  · simp only [SymState.toState_getReg, rfHeadCS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e5
  · simp only [SymState.toState_getReg, rfHeadCS.res, RegFile.get, E.eval, BinOp.eval, h13]; exact e6
  · simp only [SymState.toState_getReg, rfHeadCS.res, RegFile.get, E.eval, BinOp.eval, h13]
    exact (congrArg (· + 18#64) e6).trans e7

private theorem pair_step_cold (tree : Nat) (es : List Node) (hes : es.length < 64) (p k : Nat) (hp : p < 10) (hk : k < 10) (s : MachineState)
    (hpc : s.pc = SG_PC_run_fold + BitVec.ofNat 64 (4 * 11)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (pairA p)) (h28 : s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p))
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (k + 1)) (h30 : s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p)) (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (hm : ∀ i, i = 2 * p ∨ i = 2 * p + 1 → s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) :
    ∃ t, ColdSteps s 17 17 t ∧ PB_sg t tree es p ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, pairA p + 72)] s t ∧
      t.getReg .x7 = BitVec.ofNat 64 (pairA (p + 1)) ∧ t.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * (p + 1)) ∧ t.getReg .x29 = BitVec.ofNat 64 k ∧
      t.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ (p + 1)) ∧ t.pc = SG_PC_run_fold + BitVec.ofNat 64 (4 * if k = 0 then 28 else 11) := by
  have hH : hiMaskOf es / 4 ^ p < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le (hiMaskOf_lt_pow es) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hst := symRun_cold_reloc rfPairCS (by rfl) (show CodeAt signImage _ rfPairC by simpa [rfPairC] using CodeAt.sub codeAt_rf_sg 11 17 (by decide)) s hpc
    (by simp only [Result.obligsSafe, rfPairCS.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h7, h28, pairA]; interval_cases p <;> decide)
    (by decide) (by decide)
  have hdec : BitVec.ofNat 64 (k + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 k := bv_add_neg_one (by omega)
  have m0 := hm (2 * p) (by omega)
  have m1 := hm (2 * p + 1) (by omega)
  refine ⟨_, hst, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := hiMask_pair_c es p
    have e0 := pair_bits_c hH
    rw [hb] at e0
    simp only [PB_sg, pairOf] at e0 ⊢
    generalize es.getD (2 * p) 0 = A at *
    generalize es.getD (2 * p + 1) 0 = B at *
    generalize hiMaskOf es / 4 ^ p = H at *
    simp only [SymState.toState_getMem, rfPairCS.res, memEval, Addr.eval, E.eval, BinOp.eval, h7, h28, h30, h14]
    interval_cases p <;> simp [pairA] at m0 m1 e0 ⊢ <;> simp_all
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [rfPairCS.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    simp only [pairA] at h0 h7
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rintro rfl; simp only [Addr.eval, E.eval, h7, BitVec.toNat_add, BitVec.toNat_ofNat] at h0; omega)
  · simp only [SymState.toState_getReg, rfPairCS.res, RegFile.get, E.eval, BinOp.eval, h7, pairA]; interval_cases p <;> rfl
  · simp only [SymState.toState_getReg, rfPairCS.res, RegFile.get, E.eval, BinOp.eval, h28]; interval_cases p <;> rfl
  · simp only [SymState.toState_getReg, rfPairCS.res, RegFile.get, E.eval, BinOp.eval, h29]; exact hdec
  · simp only [SymState.toState_getReg, rfPairCS.res, RegFile.get, E.eval, BinOp.eval, h30]
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 64 _) >>> 2).toNat = _
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hH, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ,
      bv_ofNat_toNat_of_lt (lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (Nat.le_succ p)) (by positivity)) hH)]
  · simp only [SymState.toState_pc, rfPairCS.res, E.eval, BinOp.eval, h29, hdec, CmpOp.eval]
    interval_cases k <;> exact bv_reloc_off SG_PC_run_fold _ _ _ rfl

private theorem pair_loop_cold (tree M : Nat) (es : List Node) (hes : es.length < 64) (hM : M ≤ 10) :
    ∀ (k p : Nat) (s : MachineState), p + (k + 1) = M → s.pc = SG_PC_run_fold + BitVec.ofNat 64 (4 * 11) → s.getReg .x7 = BitVec.ofNat 64 (pairA p) → s.getReg .x28 = BitVec.ofNat 64 (0x1000 + 32 * p) →
      s.getReg .x29 = BitVec.ofNat 64 (k + 1) → s.getReg .x30 = BitVec.ofNat 64 (hiMaskOf es / 4 ^ p) → s.getReg .x14 = BitVec.ofNat 64 tree →
      (∀ i < 2 * M, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)) →
      ∃ t, ColdSteps s (17 * (k + 1)) (17 * (k + 1)) t ∧ (∀ q, p ≤ q → q < M → PB_sg t tree es q) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(pairA p, 0x38d0)] s t ∧
        t.pc = SG_PC_run_fold + BitVec.ofNat 64 (4 * 28) := by
  intro k
  induction k with
  | zero =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨t, hst, hpb, hr, hme, -, -, -, -, hpt⟩ := pair_step_cold tree es hes p 0 (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    refine ⟨t, hst, fun q h1 h2 => (show q = p by omega) ▸ hpb, hr, hme.mono ?_, hpt⟩
    intro a ha rng hrng
    have h0 := ha _ (List.mem_singleton.2 rfl)
    rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega
  | succ k ih =>
    intro p s hp hpc h7 h28 h29 h30 h14 hm
    obtain ⟨u, hst1, hpb1, hr1, hme1, u7, u28, u29, u30, hpu⟩ := pair_step_cold tree es hes p (k + 1) (by omega) (by omega) s hpc h7 h28 h29 h30 h14 (fun i hi => hm i (by omega))
    have hmo : ∀ i < 2 * M, u.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ u.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0) := fun i hi => by
      have ha : ∀ o : Nat, o ≤ 8 → u.getMem (BitVec.ofNat 64 (0x1610 + 16 * i + o)) = s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i + o)) := fun o ho =>
        hme1 _ fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [pairA]; omega
      exact ⟨(ha 0 (by omega)).trans (hm i hi).1, (show u.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) by rw [show 0x1618 + 16 * i = 0x1610 + 16 * i + 8 by omega]; exact ha 8 (by omega)).trans (hm i hi).2⟩
    obtain ⟨t, hst2, hpb2, hr2, hme2, hpt⟩ := ih (p + 1) u (by omega) (by simpa using hpu) u7 u28 u29 u30 (by rw [hr1 .x14 (by decide), h14]) hmo
    refine ⟨t, PSteps.of_eq (hst1.trans hst2) (show 17 + 17 * (k + 1) = 17 * (k + 1 + 1) by ring) (show 17 + 17 * (k + 1) = 17 * (k + 1 + 1) by ring), fun q h1 h2 => ?_, hr1.trans hr2 (fun _ h => h) (fun _ h => h), ?_, hpt⟩
    · by_cases hqp : q = p
      · subst hqp
        exact hpb1.frame fun d hd => hme2 _ fun rng hrng => by
          rw [List.mem_singleton] at hrng; subst hrng; rw [bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)]; simp only [pairA]; omega
      · exact hpb2 q (by omega) h2
    · exact (hme1.mono fun a ha rng hrng => by
          have h0 := ha _ (List.mem_singleton.2 rfl); rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega).trans
        (hme2.mono fun a ha rng hrng => by
          have h0 := ha _ (List.mem_singleton.2 rfl); rw [List.mem_singleton] at hrng; subst hrng; simp only [pairA] at h0 ⊢; omega)

private theorem rf_pairs_cold (s : MachineState) (l tree c : Nat) (es : List Node) (hl : l < 4) (hcL : c < 32) (hes : es.length = foldA l)
    (hpc : s.pc = SG_PC_run_fold + BitVec.ofNat 64 (4 * 5)) (h5 : s.getReg .x5 = BitVec.ofNat 64 c) (h6 : s.getReg .x6 = BitVec.ofNat 64 (l % 2)) (h7 : s.getReg .x7 = BitVec.ofNat 64 (foldA l))
    (h14 : s.getReg .x14 = BitVec.ofNat 64 tree) (hE : if c = foldA l then EndsIn s l es else PairBlk s l tree es) :
    ∃ u k, k ≤ (if c = foldA l then (if l % 2 = 0 then 159 else 176) else 1) ∧ ColdSteps s k k u ∧ u.pc = SG_PC_run_fold + BitVec.ofNat 64 (4 * 28) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s u ∧ MemEqOutside foldRngC s u ∧ ∀ p < foldM l, PB_sg u tree es p := by
  have hN := foNat_sg l hl
  have hst := symRun_cold_reloc rfSelCS (by rfl) (show CodeAt signImage _ rfSelC by simpa [rfSelC] using CodeAt.sub codeAt_rf_sg 5 1 (by decide)) s hpc
    (by simp [Result.obligsSafe, rfSelCS.res, Oblig.allSafe]) (by decide) (by decide)
  set u := rfSelCS.res.st.toState s (rfSelCS.res.pc.eval s + ((SG_PC_run_fold + BitVec.ofNat 64 (4 * 5)) - 0x1000#64)) with hu
  have hur : RegsPreserved [] s u := SymState.regsPreserved rfl s _
  have hum : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h : c = foldA l
  · rw [if_pos h] at hE
    have hupc : u.pc = SG_PC_run_fold + BitVec.ofNat 64 (4 * 6) := by
      simp only [hu, SymState.toState_pc, rfSelCS.res, E.eval, h5, h7, h, CmpOp.eval, bne_self_eq_false, Bool.false_eq_true, if_false]; exact bv_reloc_off SG_PC_run_fold _ _ _ rfl
    have hst2 := symRun_cold_reloc rfIniCS (by rfl) (show CodeAt signImage _ rfIniC by simpa [rfIniC] using CodeAt.sub codeAt_rf_sg 6 5 (by decide)) u hupc
      (by simp [Result.obligsSafe, rfIniCS.res, Oblig.allSafe]) (by decide) (by decide)
    set v := rfIniCS.res.st.toState u (rfIniCS.res.pc.eval u + ((SG_PC_run_fold + BitVec.ofNat 64 (4 * 6)) - 0x1000#64)) with hv
    have hvr : RegsPreserved [.x7, .x28, .x29, .x30] u v := SymState.regsPreserved rfl u _
    have hvm : ∀ a, v.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
    obtain ⟨t, hst3, hpb, hr, hme, hpt⟩ := pair_loop_cold tree (foldM l) es (by omega) (by omega) (foldM l - 1) 0 v (by omega)
      (by simp only [hv, SymState.toState_pc, rfIniCS.res, E.eval]; exact bv_reloc_off SG_PC_run_fold _ _ _ rfl)
      (by simp only [hv, SymState.toState_getReg, rfIniCS.res, RegFile.get, E.eval]; rfl)
      (by simp only [hv, SymState.toState_getReg, rfIniCS.res, RegFile.get, E.eval])
      (by simp only [hv, SymState.toState_getReg, rfIniCS.res, RegFile.get, E.eval, BinOp.eval, hur .x6 (by decide), h6]
          clear * - hl; interval_cases l <;> decide)
      (by simp only [hv, SymState.toState_getReg, rfIniCS.res, RegFile.get, E.eval, BinOp.eval, hur .x24 (by decide), hE.hi, pow_zero, Nat.div_one])
      (by rw [hvr .x14 (by decide), hur .x14 (by decide), h14])
      (fun i hi => by rw [hvm, hum, hvm, hum]; exact hE.mem i hi)
    refine ⟨t, 1 + 5 + 17 * (foldM l - 1 + 1), by rw [if_pos h]; clear * - hl; interval_cases l <;> decide, (hst.trans hst2).trans hst3, hpt, ?_, fun a ha => ?_, fun p hp => hpb p (by omega) hp⟩
    · exact (hur.trans hvr (c := [.x7, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans hr (by decide) (by decide)
    · have h1 := ha (0x3600, 0x38d0) (by simp)
      rw [hme a (fun rng hrng => by rw [List.mem_singleton] at hrng; subst hrng; exact h1), hvm, hum]
  · rw [if_neg h] at hE
    have hne : BitVec.ofNat 64 c ≠ BitVec.ofNat 64 (foldA l) := by
      intro e; have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; exact h this
    refine ⟨u, 1, by rw [if_neg h], hst, ?_, hur.mono (by decide), fun a _ => hum a, fun p hp => PB_sg.frame (hE p hp) fun d _ => hum _⟩
    simp only [hu, SymState.toState_pc, rfSelCS.res, E.eval, h5, h7, CmpOp.eval, bne_iff_ne, if_pos hne]; exact bv_reloc_off SG_PC_run_fold _ _ _ rfl

private theorem rfSet_ptr_c (l c st : Nat) (hl : l < 4) (hcA : foldA l ≤ c) (hcL : c < htL l) (hst : st ≤ htW l - 2) :
    (rv64_remu ((BitVec.ofNat 64 c <<< 1) + BitVec.ofNat 64 c + 34#64 - BitVec.ofNat 64 st) (BitVec.ofNat 64 (l % 2) + 9#64) * 72#64 + 13832#64 : Word) =
      BitVec.ofNat 64 (pairA (foldIx l c st) + 8) := by
  have hN := foNat_sg l hl
  have hc22 : c < 22 := by omega
  have e1 : ((BitVec.ofNat 64 c <<< 1) + BitVec.ofNat 64 c + 34#64 : Word) = BitVec.ofNat 64 (3 * c + 34) := by
    clear * - hc22; interval_cases c <;> decide
  have e2 : (BitVec.ofNat 64 (l % 2) + 9#64 : Word) = BitVec.ofNat 64 (foldM l) := by
    clear * - hl; interval_cases l <;> decide
  have e3 : rv64_remu (BitVec.ofNat 64 (3 * c + 34 - st)) (BitVec.ofNat 64 (foldM l)) = BitVec.ofNat 64 (foldIx l c st) := by
    have hne : BitVec.ofNat 64 (foldM l) ≠ 0#64 := by
      clear * - hl; interval_cases l <;> decide
    have hp8 : foldIx l c st < foldM l := Nat.mod_lt _ (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [rv64_remu_toNat _ _ hne, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    unfold foldIx
    rcases hN with ⟨hL, hA, hM, hW, _⟩ | ⟨hL, hA, hM, hW, _⟩ <;> (rw [hL] at hcL; rw [hA] at hcA ⊢; rw [hW] at hst ⊢; rw [hM]; interval_cases c <;> omega)
  rw [e1, e2, bv_ofNat_sub (by omega) (by omega), e3, show (72#64 : Word) = BitVec.ofNat 64 72 from rfl, show (13832#64 : Word) = BitVec.ofNat 64 13832 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1; unfold pairA; ring

/-- Hybrid cycle/step budget for cold outer `run_fold_high`. -/
def foldCHyb (l c : Nat) : Nat := if c = foldA l then (if l % 2 = 0 then 4050 else 4400) else 712

theorem hyb_run_fold_low (g : MachineState) (hpc : g.pc = SG_PC_run_fold)
    (l tree lf c st n : Nat) (x : Node) (hl : l < 4) (hc : c < foldA l) (hn : st + n < 128)
    (ha : ChainArgs g l tree lf c st n x) :
    HybRun g (htChainM l tree lf c st n x) (212 + 20 * n) (fun u y k =>
      NodeRegs u .x10 .x11 .x12 y ∧ Ret g u leafClob [(0x1000, 0x1060)] ∧ Cost k (193 + 22 * n) n) := by
  have hN := foNat_sg l hl
  obtain ⟨u, hst1, hupc, hur, hum, -, -, -⟩ := rf_head_cold g l lf c hl (by omega) hpc ha.hdr
  rw [if_pos hc] at hupc
  have hfgo : fetch sgGuestImage u = some (.base (.JAL .x0 (BitVec.ofInt 21 (-7568)))) := by
    have hpc' : u.pc = SG_PC_fold_go + BitVec.ofNat 64 (4 * 0) := hupc.trans (by decide)
    rw [CodeAt.fetch_at (codeAt_sgGuest_of_sign codeAt_fgo_sg) 0 0xa70fe06f#32 rfl u hpc']; rfl
  have hst2 : ColdSteps u 1 1 ((u.setReg .x0 (u.pc + 4#64)).setPC (u.pc + signExtend21 (BitVec.ofInt 21 (-7568)))) :=
    PSteps.of_jal (P := ColdPC) hfgo (by rw [hupc]; unfold ColdPC; decide)
  set v := (u.setReg .x0 (u.pc + 4#64)).setPC (u.pc + signExtend21 (BitVec.ofInt 21 (-7568))) with hv
  have hvpc : v.pc = SG_PC_run_chain := by
    show u.pc + signExtend21 (BitVec.ofInt 21 (-7568)) = SG_PC_run_chain; rw [hupc]; decide
  have hvr : ∀ r, v.getReg r = u.getReg r := fun r => by rw [hv, MachineState.getReg_setPC]; simp [MachineState.setReg]
  have hvm : ∀ a, v.getMem a = u.getMem a := fun a => by rw [hv, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hsv : RegsPreserved [.x5, .x6, .x7] g v := fun r hr => by rw [hvr, hur r hr]
  have hrun := hyb_run_chain v hvpc KIND_F_HT l lf c tree st n false x hn
    ((hsv .x10 (by decide)).trans ha.node.1) ((hsv .x11 (by decide)).trans ha.node.2.1) ((hsv .x12 (by decide)).trans ha.node.2.2)
    ((hsv .x13 (by decide)).trans ha.hdr) ((hsv .x14 (by decide)).trans ha.tree) ((hsv .x15 (by decide)).trans ha.st)
    ((hsv .x16 (by decide)).trans ha.n) (((hsv .x17 (by decide)).trans ha.z).trans rfl)
  rw [S2769.Machine.chainIdeal_eq_htChainM] at hrun
  refine (HybRun.steps_then (hst1.trans hst2) hrun).conseq (by omega) ?_
  rintro t y k ⟨c0, c1, _, hc0c, hc0b, _, ⟨hret, r10, r11, r12, hc1c, hc1b, _⟩, _, rfl⟩ _
  refine ⟨⟨r10, r11, r12⟩, ⟨hret.1.trans (congrArg (· &&& ~~~1#64) (hsv .x1 (by decide))), hsv.trans hret.2.1 (by decide) (by decide),
    fun a ha => by rw [hret.2.2 a ha, hvm, hum]⟩, ?_⟩
  simp only [Cost, ExecCost.add, hc0b, hc1b, Nat.zero_add]
  have e : (22 + ORACLE_QUERY_RISCV_CYCLES) * n = 22 * n + ORACLE_QUERY_RISCV_CYCLES * n := by ring
  rw [e] at hc1c
  generalize ORACLE_QUERY_RISCV_CYCLES * n = q at *
  omega

theorem hyb_run_fold_high (g : MachineState) (hpc : g.pc = SG_PC_run_fold)
    (l tree lf c st n : Nat) (x : Node) (es : List Node)
    (hl : l < 4) (hc1 : foldA l ≤ c) (hc2 : c < htL l) (hn : st + n ≤ htW l - 1) (hes : es.length = foldA l)
    (ha : ChainArgs g l tree lf c st n x)
    (hpre : if c = foldA l then EndsIn g l es else PairBlk g l tree es) :
    HybRun g (foldChainM l tree lf c es st n x) (foldCHyb l c + 26 * n) (fun u y k =>
      NodeRegs u .x10 .x11 .x12 y ∧ PairBlk u l tree es ∧
      Ret g u leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (foldCHyb l c + 28 * n) n) := by
  have hN := foNat_sg l hl
  obtain ⟨u, hst1, hupc, hur, hum, u5, u6, u7⟩ := rf_head_cold g l lf c hl (by omega) hpc ha.hdr
  rw [if_neg (by omega)] at hupc
  obtain ⟨v, kP, hkP, hst2, hvpc, hvr, hvm, hvb⟩ := rf_pairs_cold u l tree c es hl (by omega) hes hupc u5 u6 u7 (by rw [hur .x14 (by decide), ha.tree]) (by
    split_ifs at hpre ⊢
    · exact ⟨fun i hi => by rw [hum, hum]; exact hpre.mem i hi, by rw [hur .x24 (by decide)]; exact hpre.hi⟩
    · exact fun p hp => PB_sg.frame (hpre p hp) fun d _ => hum _)
  have hsv : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] g v := hur.trans hvr (by decide) (by decide)
  have hmv : MemEqOutside foldRngC g v := fun a ha => by rw [hvm a ha, hum]
  have v5 : v.getReg .x5 = BitVec.ofNat 64 c := by rw [hvr .x5 (by decide), u5]
  have v6 : v.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hvr .x6 (by decide), u6]
  have hst3 := symRun_cold_reloc rfBeqCS (by rfl) (show CodeAt signImage _ rfBeqC by simpa [rfBeqC] using CodeAt.sub codeAt_rf_sg 28 1 (by decide)) v hvpc
    (by simp [Result.obligsSafe, rfBeqCS.res, Oblig.allSafe]) (by decide) (by decide)
  set w := rfBeqCS.res.st.toState v (rfBeqCS.res.pc.eval v + ((SG_PC_run_fold + BitVec.ofNat 64 (4 * 28)) - 0x1000#64)) with hw
  have hwr : RegsPreserved [] v w := SymState.regsPreserved rfl v _
  have hwm : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have hsw : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30, .x31] g w := hsv.trans hwr (fun _ h => h) (by decide)
  have hmw : MemEqOutside foldRngC g w := fun a ha => by rw [hwm, hmv a ha]
  by_cases h0 : n = 0
  · subst h0
    have hwpc : w.pc = SG_PC_run_fold + BitVec.ofNat 64 (4 * 78) := by
      simp only [hw, SymState.toState_pc, rfBeqCS.res, E.eval, hsv .x16 (by decide), ha.n, CmpOp.eval]; exact bv_reloc_off SG_PC_run_fold _ _ _ rfl
    have hretC := PSteps.of_ret (P := ColdPC) (codeAt_sgGuest_of_sign codeAt_rf_sg) 78 rfl w hwpc (by rw [hwpc]; unfold ColdPC; decide)
    refine (HybRun.of_cold_steps_val (((hst1.trans hst2).trans hst3).trans hretC) x).conseq (by simp only [rfBeqCS.res]; unfold foldCHyb; split_ifs at hkP ⊢ <;> omega) ?_
    rintro t y k' ⟨rfl, rfl, hcS, hcC, hcB, _⟩ _
    refine ⟨⟨?_, ?_, ?_⟩, fun p hp => (hvb p hp).frame fun d _ => by rw [MachineState.getMem_setPC, hwm], ⟨?_, fun r hr => ?_, fun a ha => ?_⟩, ?_⟩
    · rw [MachineState.getReg_setPC, hsw .x10 (by decide)]; exact ha.node.1
    · rw [MachineState.getReg_setPC, hsw .x11 (by decide)]; exact ha.node.2.1
    · rw [MachineState.getReg_setPC, hsw .x12 (by decide)]; exact ha.node.2.2
    · change w.getReg .x1 &&& ~~~1#64 = _; rw [hsw .x1 (by decide)]
    · rw [MachineState.getReg_setPC]; exact (hsw.mono (by decide)) r hr
    · rw [MachineState.getMem_setPC]; exact hmw a ha
    · refine ⟨?_, by omega⟩; simp only [rfBeqCS.res] at hcC ⊢; unfold foldCHyb; split_ifs at hkP ⊢ <;> omega
  · have hne : BitVec.ofNat 64 n ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
    have hwpc : w.pc = SG_PC_run_fold + BitVec.ofNat 64 (4 * 29) := by
      simp only [hw, SymState.toState_pc, rfBeqCS.res, E.eval, hsv .x16 (by decide), ha.n, CmpOp.eval, beq_iff_eq, if_neg hne]; exact bv_reloc_off SG_PC_run_fold _ _ _ rfl
    have hst4 := symRun_cold_reloc rfSetCS (by rfl) (show CodeAt signImage _ rfSetC by simpa [rfSetC] using CodeAt.sub codeAt_rf_sg 29 22 (by decide)) w hwpc
      (by simp [Result.obligsSafe, rfSetCS.res, Oblig.allSafe]) (by decide) (by decide)
    set z := rfSetCS.res.st.toState w (rfSetCS.res.pc.eval w + ((SG_PC_run_fold + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with hz
    have hzr : RegsPreserved leafClob w z := SymState.regsPreserved rfl w _
    have hzm : ∀ a, z.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have w5 : w.getReg .x5 = BitVec.ofNat 64 c := by rw [hwr .x5 (by decide), v5]
    have w6 : w.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hwr .x6 (by decide), v6]
    have w15 : w.getReg .x15 = BitVec.ofNat 64 st := by rw [hsw .x15 (by decide), ha.st]
    have hzpc : z.pc = SG_PC_run_fold + BitVec.ofNat 64 (4 * 51) := by
      simp only [hz, SymState.toState_pc, rfSetCS.res, E.eval]; exact bv_reloc_off SG_PC_run_fold _ _ _ rfl
    have hz10 : z.getReg .x10 = BitVec.ofNat 64 (pairA (foldIx l c st) + 8) := by
      simp only [hz, SymState.toState_getReg, rfSetCS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
      exact rfSet_ptr_c l c st hl hc1 hc2 (by omega)
    have hz11 : z.getReg .x11 = 64#64 := by simp [hz, rfSetCS.res, RegFile.get, E.eval]
    have hz12 : z.getReg .x12 = ADDR_HOUT := by simp [hz, rfSetCS.res, RegFile.get, E.eval]
    have hz13 : z.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0 := by
      simp only [hz, SymState.toState_getReg, rfSetCS.res, RegFile.get, E.eval, BinOp.eval, w15, hsw .x13 (by decide), ha.hdr]
      exact packHdr0_or_step KIND_F_HT l lf c st (by omega)
    have hz14 : z.getReg .x14 = BitVec.ofNat 64 HI_A := by simp [hz, rfSetCS.res, RegFile.get, E.eval]
    have hz15 : z.getReg .x15 = BitVec.ofNat 64 (72 * foldM l) := by
      simp only [hz, SymState.toState_getReg, rfSetCS.res, RegFile.get, E.eval, BinOp.eval, w6]
      clear * - hl; interval_cases l <;> decide
    have hz16 : z.getReg .x16 = BitVec.ofNat 64 n := by
      simp only [hz, SymState.toState_getReg, rfSetCS.res, RegFile.get, E.eval, hsw .x16 (by decide), ha.n]
    have hz17 : z.getReg .x17 = BitVec.ofNat 64 (pairA 0 + 8) := by simp [hz, rfSetCS.res, RegFile.get, E.eval]; decide
    have hz_nd : NodeRegs z .x28 .x29 .x30 x :=
      ⟨by simp only [hz, SymState.toState_getReg, rfSetCS.res, RegFile.get, E.eval, BinOp.eval, hsw .x10 (by decide), BitVec.add_zero]; exact ha.node.1,
       by simp only [hz, SymState.toState_getReg, rfSetCS.res, RegFile.get, E.eval, BinOp.eval, hsw .x11 (by decide), BitVec.add_zero]; exact ha.node.2.1,
       by simp only [hz, SymState.toState_getReg, rfSetCS.res, RegFile.get, E.eval, BinOp.eval, hsw .x12 (by decide), BitVec.add_zero]; exact ha.node.2.2⟩
    have hnat : HybRun z (foldChainM l tree lf c es st n x) (26 * n + 71) (fun u y k =>
        NodeRegs u .x10 .x11 .x12 y ∧ PairBlk u l tree es ∧
        Ret z u leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (28 * n + 63) n) :=
      (HybRunAt.of_nat_sim (Or.inl rfl) (idx := 2762) (npc := NAT_PC_run_fold_ent) (m := 26 * n + 11)
        (by rw [hzpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs _ hmem => by
          have hfm : foldM l ≤ 10 := by interval_cases l <;> decide
          have hrun := runFoldLoopEnt_emu h_nat hnpc hs1 l tree lf c st n x es hl hc1 hc2 hn (by omega)
            ((hregs .x10 (by decide)).trans hz10)
            ((hregs .x11 (by decide)).trans hz11)
            ((hregs .x12 (by decide)).trans hz12)
            ((hregs .x13 (by decide)).trans hz13)
            ((hregs .x14 (by decide)).trans hz14)
            ((hregs .x15 (by decide)).trans hz15)
            ((hregs .x16 (by decide)).trans hz16)
            ((hregs .x17 (by decide)).trans hz17)
            ((hmem _).trans ((hm0.regsH .x28).trans hz_nd.1))
            ((hmem _).trans ((hm0.regsH .x29).trans hz_nd.2.1))
            ((hmem _).trans ((hm0.regsH .x30).trans hz_nd.2.2))
            (fun p hp => ((hvb p hp).frame fun d _ => by rw [hzm, hwm]).frame fun d hd => by
              have hp' : pairA p + d < VM_LO := by unfold pairA VM_LO; omega
              exact h_nat_mem_safe hm0 hmem (Or.inl (by rw [BitVec.toNat_ofNat]; unfold VM_LO at hp' ⊢; omega)))
          refine hrun.conseq (by omega) fun h_ret y cst ⟨hnd, hpb, hret, hcost⟩ _ => by
            have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
            obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
            have hkp := cbHostKeep_of_ret hret.2.1 (by decide)
            have hvm := memEqOutside_vm_safe hret.2.2 (by
              intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl <;> (left; decide))
            refine ⟨hpc_ret, r8, r9, r20, hkp, hvm, fun ke hke =>
              ⟨⟨(natPostGuest_getReg_clob (by decide)).trans hnd.1,
                (natPostGuest_getReg_clob (by decide)).trans hnd.2.1,
                (natPostGuest_getReg_clob (by decide)).trans hnd.2.2⟩,
               fun p hp => by
                 have hp' : pairA p + 72 < VM_LO := by unfold pairA VM_LO; omega
                 have hmS : ∀ o < 72, (natPostGuest z h_ret).getMem (BitVec.ofNat 64 (pairA p + o)) = h_ret.getMem (BitVec.ofNat 64 (pairA p + o)) := fun o ho =>
                   natPostGuest_getMem_safe (Or.inl (by rw [BitVec.toNat_ofNat]; unfold VM_LO at hp' ⊢; omega))
                 have hpp := hpb p hp
                 exact ⟨(hmS 0 (by decide)).trans hpp.1, (hmS 16 (by decide)).trans hpp.2.1,
                   (hmS 40 (by decide)).trans hpp.2.2.1, (hmS 48 (by decide)).trans hpp.2.2.2.1,
                   (hmS 56 (by decide)).trans hpp.2.2.2.2.1, (hmS 64 (by decide)).trans hpp.2.2.2.2.2⟩,
               natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2,
               ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩⟩⟩).conseq
        (by omega) fun _ _ _ h _ => h
    have hpreC := ((hst1.trans hst2).trans hst3).trans hst4
    refine (HybRun.steps_then hpreC hnat).conseq (by simp only [rfBeqCS.res, rfSetCS.res]; unfold foldCHyb; split_ifs at hkP ⊢ <;> omega) ?_
    rintro t y k ⟨c0, c1, _, hc0c, hc0b, _, ⟨hnd, hpb, hret, hcost⟩, _, rfl⟩ _
    have hgz : RegsPreserved leafClob g z := hsw.trans hzr (by decide) (fun _ h => h)
    refine ⟨hnd, hpb, ⟨hret.1.trans (congrArg (· &&& ~~~1#64) (hgz .x1 (by decide))), hgz.trans hret.2.1 (fun _ h => h) (fun _ h => h),
      fun a ha => by rw [hret.2.2 a ha, hzm, hmw a ha]⟩, ?_⟩
    simp only [Cost, ExecCost.add, hc0b, Nat.zero_add] at hcost ⊢
    refine ⟨?_, hcost.2⟩
    simp only [rfBeqCS.res, rfSetCS.res] at hc0c ⊢; unfold foldCHyb; split_ifs at hkP ⊢ <;> omega

end ColdRunFoldPrefix

/-! ### Direct-to-`VM_FETCH` `TopRun` wrappers (`cf_limbs`, `bgs_climb`) -/

/-- Native `cf_limbs` (`SG_PC_coefs + 4 * 54` → `SG_PC_coefs + 4 * 65`), updating `[0x4000, 0x4000 + 8*(j+1))`
    and guest registers `x10, x11, x12` (preserving every other guest register!). -/
theorem top_cf_limbs (n X j : Nat) (hn : n ≤ 52) (hj : j < n) (g : MachineState)
    (hpc : g.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 54))
    (h21 : g.getReg .x21 = BitVec.ofNat 64 (0x4000 + 8 * j))
    (h13 : g.getReg .x13 = BitVec.ofNat 64 (2 ^ 32)) (h15 : g.getReg .x15 = 0#64) (h16 : g.getReg .x16 = 0#64)
    (hA : NatRegs g .x10 .x11 .x12 (X / 2 ^ (64 * (j + 1)) % P_F))
    (hL : FieldRun.Lims g (j + 1) X) :
    TopRun g (pure ()) (31 + (111 * (j + 1) + 7)) (fun u _ c =>
      u.pc = SG_PC_coefs + BitVec.ofNat 64 (4 * 65) ∧
      RegsPreserved [.x10, .x11, .x12] g u ∧
      FieldRun.Lims u (j + 1) (X / P_F) ∧
      NatRegs u .x10 .x11 .x12 (X % P_F) ∧
      MemEqOutside [(0x4000, 0x4000 + 8 * (j + 1))] g u ∧
      c.cycles ≤ 38 + 159 * (j + 1) ∧ c.blocks = 0 ∧ c.calls = 0) :=
  TopRun.of_nat_fetch (idx := 1068) (npc := NAT_PC_cf_limbs)
    (by rw [hpc]; decide) (by decide) rfl (by decide)
    fun h0 h_nat hm0 hnpc _ hs0 hs1 hs2 hs4 hregs hmem => by
      have hL_n : FieldRun.Lims h_nat (j + 1) X := fun i hi =>
        (h_nat_mem_safe hm0 hmem (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hL i hi)
      obtain ⟨h_ret, st, hrpc, hr8, hr9, hr18, hr20, hrL, hm32, hm40, hm48, hmo⟩ :=
        cfLimbs_emu n X j hn hj h_nat hnpc hs0 hs1 hs4
          ((hmem _).trans ((hm0.regsH .x21).trans h21))
          ((hregs .x13 (by decide)).trans h13) ((hregs .x15 (by decide)).trans h15) ((hregs .x16 (by decide)).trans h16)
          ⟨(hregs .x10 (by decide)).trans hA.1, (hregs .x11 (by decide)).trans hA.2.1, (hregs .x12 (by decide)).trans hA.2.2⟩
          hL_n
      let g' : MachineState :=
        { pc := SG_PC_coefs + BitVec.ofNat 64 (4 * 65)
          regs := fun r =>
            if r = .x10 then h_ret.getMem (SG_VM_REGS + 32#64)
            else if r = .x11 then h_ret.getMem (SG_VM_REGS + 40#64)
            else if r = .x12 then h_ret.getMem (SG_VM_REGS + 48#64)
            else g.getReg r
          mem := fun a => if SafeWord a then h_ret.getMem a else g.getMem a }
      have hm_eq : ∀ a : Word,
          (a.toNat < 0x4000 ∨ 0x4000 + 8 * (j + 1) ≤ a.toNat) →
          (a.toNat < SG_VM_REGS.toNat + 32 ∨ SG_VM_REGS.toNat + 56 ≤ a.toNat) →
          h_ret.getMem a = h0.getMem a := fun a ha1 ha2 =>
        (hmo a (by intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                   rcases hrng with rfl | rfl; exact ha1; exact ha2)).trans (hmem a)
      have hm' : SgHostMatches h_ret g' := {
        pcH := hrpc
        s0H := hr8
        s1H := hr9
        s2H := hr18.trans (by rw [hs2, hpc]; dsimp only [g']; decide)
        s4H := hr20
        uopsH := fun i u hi hu =>
          (hm_eq _ (Or.inr (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega))
                   (Or.inl (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp only [SG_VM_REGS, BitVec.toNat_ofNat]; omega))).trans
            (hm0.uopsH i u hi hu)
        regsH := fun r => by
          by_cases h10 : r = .x10
          · subst h10; rfl
          · by_cases h11 : r = .x11
            · subst h11; rfl
            · by_cases h12 : r = .x12
              · subst h12; rfl
              · have hr_out : (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)).toNat < SG_VM_REGS.toNat + 32 ∨
                    SG_VM_REGS.toNat + 56 ≤ (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)).toNat := by
                  cases r <;> first | exact absurd rfl h10 | exact absurd rfl h11 | exact absurd rfl h12 | decide
                have hr_lo : 0x4000 + 8 * (j + 1) ≤ (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)).toNat := by
                  have hge : 0xfd87a8 ≤ (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)).toNat := by cases r <;> decide
                  omega
                have hgt : g'.getReg r = g.getReg r := by
                  cases r <;> first | exact absurd rfl h10 | exact absurd rfl h11 | exact absurd rfl h12 | rfl
                rw [hm_eq _ (Or.inr hr_lo) hr_out, hm0.regsH r, hgt]
        memH := fun a ha => by
          show h_ret.getMem a = if SafeWord a then h_ret.getMem a else g.getMem a
          rw [if_pos ha]
        cbZeroH := (hm_eq SG_CB_REGS (Or.inr (by simp only [SG_CB_REGS, BitVec.toNat_ofNat]; omega)) (Or.inr (by decide))).trans hm0.cbZeroH }
      refine (SimRun.of_steps st).conseq (by omega) ?_
      rintro t _ c ⟨rfl, rfl, rfl⟩ _
      refine ⟨g', hm', fun ke hke => ⟨rfl, ?_, ?_, ⟨hm32, hm40, hm48⟩, ?_, by simp [ExecCost.add]; omega, rfl, rfl⟩⟩
      · intro r hr
        have n10 : r ≠ .x10 := fun h => hr (by simp [h])
        have n11 : r ≠ .x11 := fun h => hr (by simp [h])
        have n12 : r ≠ .x12 := fun h => hr (by simp [h])
        cases r <;> first | exact absurd rfl n10 | exact absurd rfl n11 | exact absurd rfl n12 | rfl
      · intro i hi
        have hsf : SafeWord (BitVec.ofNat 64 (0x4000 + 8 * i)) := Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)
        show (if SafeWord _ then _ else _) = _; rw [if_pos hsf]; exact hrL i hi
      · intro a ha
        show (if SafeWord a then _ else _) = _
        split_ifs with hsf
        · have ha1 : a.toNat < 0x4000 ∨ 0x4000 + 8 * (j + 1) ≤ a.toNat := ha _ (List.mem_singleton_self _)
          have ha2 : a.toNat < SG_VM_REGS.toNat + 32 ∨ SG_VM_REGS.toNat + 56 ≤ a.toNat := by
            rcases hsf with hlt | hge
            · left; simp only [VM_LO, SG_VM_REGS, BitVec.toNat_ofNat] at *; omega
            · right; simp only [VM_HI, SG_VM_REGS, BitVec.toNat_ofNat] at *; omega
          exact (hm_eq a ha1 ha2).trans (hm0.memH a hsf)
        · rfl

/-- Native `bgs_climb` (`SG_PC_bgs_build_owner + 4 * 153` → `SG_PC_bgs_build_owner + 4 * 212`),
    preserving EVERY guest register and updating only `hashBufRange`, `[0x5c400, 0x5c600)`,
    and (if `act`) `[slot, slot + 24)`. -/
theorem top_bgs_climb
    (pos r ow d e_d edgeOff n_chains : Nat) (act : Bool) (sib : Nat) (rowP : Word) (cur : List Node)
    (hr : r < 15) (hd : d < 4) (hcap : cap r d ≤ 14) (he : e_d ≤ cap r d) (hnot14 : ¬ (r = 14 ∧ d = 2))
    (hedge : edgeOff + d ≤ 47) (hn : 1 ≤ n_chains) (hn16 : n_chains ≤ 16) (hsib : sib < n_chains)
    (hrow8 : rowP.toNat % 8 = 0) (hrowSafe : SafeWord rowP) (hrowOut : 0x5c600 ≤ rowP.toNat) (hrowHi : rowP.toNat + 8 ≤ MEMORY_BYTES)
    (g : MachineState) (hpc : g.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 153))
    (hsp_ok : (g.getReg .x2).toNat % 8 = 0 ∧ 0x200000 ≤ (g.getReg .x2).toNat ∧ (g.getReg .x2).toNat + 144 ≤ MEMORY_BYTES)
    (hsp_safe : SafeWord (g.getReg .x2 + 112#64))
    (hr_s0  : g.getReg .x8  = BitVec.ofNat 64 r)
    (hr_s4  : g.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (hr_s6  : g.getReg .x22 = BitVec.ofNat 64 n_chains)
    (hr_s8  : g.getReg .x24 = BitVec.ofNat 64 d)
    (hr_s9  : g.getReg .x25 = BitVec.ofNat 64 (cap r d))
    (hr_s10 : g.getReg .x26 = if act then BitVec.ofNat 64 sib else -1#64)
    (hcur   : ∀ j < n_chains, NodeAt g (BitVec.ofNat 64 (0x5c200 + 32 * j)) (cur.getD j 0))
    (hdig   : g.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 e_d)
    (hrowP  : g.getMem (g.getReg .x2 + 112#64) = rowP)
    (hrowB  : (extractByte (g.getMem rowP) 7).zeroExtend 64 = BitVec.ofNat 64 edgeOff) :
    let slot := 0x2000 + 32 * (edgeOff + d)
    let wrRng : List (Nat × Nat) :=
      [(0x1000, 0x1060), (0x5c400, 0x5c600), if act then (slot, slot + 24) else (0x1000, 0x1060)]
    TopRun g (seqM (fun j => ftsChainSaveM pos r ow d j e_d (cur.getD j 0)) n_chains 0)
      (31 + (17 + n_chains * (86 + 20 * cap r d))) (fun u as c =>
        u.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 212) ∧
        (∀ r' : Reg, u.getReg r' = g.getReg r') ∧
        as.length = n_chains ∧
        (∀ j < n_chains, NodeAt u (BitVec.ofNat 64 (0x5c400 + 32 * j)) (as.getD j 0).1) ∧
        (act → NodeAt u (BitVec.ofNat 64 slot) (as.getD sib 0).2) ∧
        MemEqOutside wrRng g u ∧
        c.cycles ≤ 48 + (if act then 43 else 0) + n_chains * (43 + (22 + ORACLE_QUERY_RISCV_CYCLES) * cap r d) ∧
        c.blocks = n_chains * cap r d ∧ c.calls = n_chains * cap r d) :=
  TopRun.of_nat_fetch (idx := 1852) (npc := NAT_PC_bgs_climb)
    (by rw [hpc]; decide) (by decide) rfl (by decide)
    fun h0 h_nat hm0 hnpc _ hs0 hs1 hs2 hs4 hregs hmem => by
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hcur_n : ∀ j < n_chains, NodeAt h_nat (BitVec.ofNat 64 (0x5c200 + 32 * j)) (cur.getD j 0) := fun j hj =>
        nodeAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega) (hcur j hj)
      have hdig_n : h_nat.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 e_d :=
        (h_nat_mem_safe hm0 hmem (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans hdig
      have hrowP_n : h_nat.getMem (h_nat.getReg .x2 + 112#64) = rowP := by
        rw [hsp_eq]; exact (h_nat_mem_safe hm0 hmem hsp_safe).trans hrowP
      have hrowB_n : (extractByte (h_nat.getMem rowP) 7).zeroExtend 64 = BitVec.ofNat 64 edgeOff := by
        rw [h_nat_mem_safe hm0 hmem hrowSafe]; exact hrowB
      have hrun := bgsClimb_emu pos r ow d e_d edgeOff n_chains act sib rowP cur
        hr hd hcap he hnot14 hedge hn hn16 hsib hrow8 hrowOut hrowHi h_nat hnpc hs1 hs4
        (by rw [hsp_eq]; exact hsp_ok)
        ((hmem _).trans ((hm0.regsH .x8).trans hr_s0))
        ((hmem _).trans ((hm0.regsH .x20).trans hr_s4))
        ((hmem _).trans ((hm0.regsH .x22).trans hr_s6))
        ((hmem _).trans ((hm0.regsH .x24).trans hr_s8))
        ((hmem _).trans ((hm0.regsH .x25).trans hr_s9))
        ((hmem _).trans ((hm0.regsH .x26).trans hr_s10))
        hcur_n hdig_n hrowP_n hrowB_n
      refine hrun.conseq le_rfl fun h_ret as c ⟨hrpc, hr8, hr9, hr18, hr20, hlen, harr, hsl, hmo, _, hcc, hcb, hca⟩ _ => ?_
      let g' : MachineState :=
        { pc := SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 212)
          regs := g.regs
          mem := fun a => if SafeWord a then h_ret.getMem a else g.getMem a }
      have hvm : ∀ a : Word, ¬SafeWord a → h_ret.getMem a = h0.getMem a := fun a hns =>
        (memEqOutside_vm_safe hmo (by
          intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl
          · left; unfold VM_LO; decide
          · left; unfold VM_LO; decide
          · split_ifs <;> (left; unfold VM_LO; omega)) a hns).trans (hmem a)
      have hm' : SgHostMatches h_ret g' := {
        pcH := hrpc
        s0H := hr8.trans hs0
        s1H := hr9
        s2H := hr18.trans (by rw [hs2, hpc]; dsimp only [g']; decide)
        s4H := hr20.trans hs4
        uopsH := fun i u hi hu =>
          (hvm _ (by unfold SafeWord VM_LO VM_HI; rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)).trans
            (hm0.uopsH i u hi hu)
        regsH := fun r' =>
          (hvm _ (by unfold SafeWord VM_LO VM_HI; have : 0xfd87a8 ≤ (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r')).toNat ∧
                       (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r')).toNat < 0xfd8900 := by cases r' <;> decide
                     omega)).trans (hm0.regsH r')
        memH := fun a ha => by show h_ret.getMem a = if SafeWord a then h_ret.getMem a else g.getMem a; rw [if_pos ha]
        cbZeroH := (hvm SG_CB_REGS (by decide)).trans hm0.cbZeroH }
      refine ⟨g', hm', fun ke hke => ⟨rfl, fun _ => rfl, hlen, ?_, ?_, ?_, by simp [ExecCost.add]; omega, by simp [ExecCost.add, hcb], by simp [ExecCost.add, hca]⟩⟩
      · intro j hj
        exact nodeAt_safe_lift (fun w hw => by show (if SafeWord w then h_ret.getMem w else g.getMem w) = h_ret.getMem w; rw [if_pos hw])
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega) (harr j hj)
      · intro hact
        exact nodeAt_safe_lift (fun w hw => by show (if SafeWord w then h_ret.getMem w else g.getMem w) = h_ret.getMem w; rw [if_pos hw])
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega) (hsl hact)
      · intro a ha
        show (if SafeWord a then h_ret.getMem a else g.getMem a) = g.getMem a
        split_ifs with hsf
        · exact (hmo a ha).trans ((hmem a).trans (hm0.memH a hsf))
        · rfl

/-! ### Concise combinators for hybrid cold + hot proofs -/

theorem hsrun {s u : MachineState} {α : Type} {I : OracleComp HashSpec α} {k cyc M : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (h1 : ColdSteps s k cyc u) (h2 : HybRun u I M (fun t a c => P t a (ExecCost.add ⟨21 * k, 20 * k + cyc, 0, 0⟩ c)))
    (hmono : ∀ t a c1 c2, c1.steps ≤ c2.steps → c1.cycles ≤ c2.cycles → c1.blocks = c2.blocks → c1.calls = c2.calls →
      P t a c2 → P t a c1) :
    HybRun s I (21 * k + M) P :=
  (HybRun.steps_then h1 h2).conseq le_rfl fun t a _ ⟨c0, c1, hs0, hc0, hb0, hca0, hp, _, hc_eq⟩ _ => by
    rw [hc_eq]
    exact hmono t a (c0.add c1) ((ExecCost.mk (21 * k) (20 * k + cyc) 0 0).add c1)
      (by simp [ExecCost.add]; omega) (by simp [ExecCost.add]; omega)
      (by simp [ExecCost.add, hb0]) (by simp [ExecCost.add, hca0]) hp

theorem hsdone {s u : MachineState} {α : Type} {k cyc : Nat} (a : α)
    (h1 : ColdSteps s k cyc u)
    {P : MachineState → α → ExecCost → Prop}
    (hp : ∀ c : ExecCost, c.steps ≤ 21 * k → c.cycles ≤ 20 * k + cyc → c.blocks = 0 → c.calls = 0 → P u a c) :
    HybRun s (pure a) (21 * k) P :=
  (HybRun.of_cold_steps_val h1 a).conseq le_rfl fun _ _ c ⟨hu, ha, hs, hc, hb, hca⟩ _ => by
    subst hu ha; exact hp c hs hc hb hca

theorem hsbind {s : MachineState} {α β : Type} {I : OracleComp HashSpec α} {J : α → OracleComp HashSpec β}
    {m1 m2 : Nat} {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h1 : HybRun s I m1 P)
    (h2 : ∀ u a c1, P u a c1 → c1.steps ≤ m1 → HybRun u (J a) m2 (fun t b c2 => Q t b (c1.add c2))) :
    HybRun s (I >>= J) (m1 + m2) Q :=
  h1.bind_flat h2

theorem tsrun {s u : MachineState} {α : Type} {I : OracleComp HashSpec α} {k cyc M : Nat}
    {P : MachineState → α → ExecCost → Prop}
    (h1 : ColdSteps s k cyc u) (h2 : TopRun u I M (fun t a c => P t a (ExecCost.add ⟨21 * k, 20 * k + cyc, 0, 0⟩ c)))
    (hmono : ∀ t a c1 c2, c1.steps ≤ c2.steps → c1.cycles ≤ c2.cycles → c1.blocks = c2.blocks → c1.calls = c2.calls →
      P t a c2 → P t a c1) :
    TopRun s I (21 * k + M) P :=
  (TopRun.steps_then h1 h2).conseq le_rfl fun t a _ ⟨c0, c1, hs0, hc0, hb0, hca0, hp, _, hc_eq⟩ _ => by
    rw [hc_eq]
    exact hmono t a (c0.add c1) ((ExecCost.mk (21 * k) (20 * k + cyc) 0 0).add c1)
      (by simp [ExecCost.add]; omega) (by simp [ExecCost.add]; omega)
      (by simp [ExecCost.add, hb0]) (by simp [ExecCost.add, hca0]) hp

theorem tsdone {s u : MachineState} {α : Type} {k cyc : Nat} (a : α)
    (h1 : ColdSteps s k cyc u)
    {P : MachineState → α → ExecCost → Prop}
    (hp : ∀ c : ExecCost, c.steps ≤ 21 * k → c.cycles ≤ 20 * k + cyc → c.blocks = 0 → c.calls = 0 → P u a c) :
    TopRun s (pure a) (21 * k) P :=
  (TopRun.of_cold_steps_val h1 a).conseq le_rfl fun _ _ c ⟨hu, ha, hs, hc, hb, hca⟩ _ => by
    subst hu ha; exact hp c hs hc hb hca

theorem tsbind {s : MachineState} {α β : Type} {I : OracleComp HashSpec α} {J : α → OracleComp HashSpec β}
    {m1 m2 : Nat} {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h1 : TopRun s I m1 P)
    (h2 : ∀ u a c1, P u a c1 → c1.steps ≤ m1 → TopRun u (J a) m2 (fun t b c2 => Q t b (c1.add c2))) :
    TopRun s (I >>= J) (m1 + m2) Q :=
  h1.bind_flat h2

end ShrincsGolfCandidate.S2769.Machine.SgNatWrap
