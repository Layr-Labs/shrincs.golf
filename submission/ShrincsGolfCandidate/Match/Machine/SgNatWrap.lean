import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

/-!
# Hybrid VM Wrappers for All Native Hot Routines (`SgNatWrap.lean`)

Provides zero-callback `HybRun` call wrappers for all hot native routines in `emuSignImage`:
- Cold helpers: `hyb_leaf_pos`, `hyb_fold_buf`;
- Native pure routines: `hyb_mulmod`, `hyb_poly_at`, `hyb_divmod_128_64`,
  `hyb_hout_node_c1`, `hyb_hout_nodem`;
- Native oracle routines: `hyb_hash_merge_m_buf`, `hyb_hash_merge_m`, `hyb_run_chain`,
  `hyb_run_fold_low`, `hyb_run_fold_high`, `hyb_ms_search_3`, `hyb_ms_search_u`, `hyb_ms_search_uf`;
- Combinators: `hsrun`, `hsdone`, `hsbind`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgNatWrap

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM foldIx pairOf)
open ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.Sr.UO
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

set_option maxRecDepth 8000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

/-! ### Universal `natPostGuest` frame & memory helpers -/

theorem natExitClob_sub_entry : ∀ r ∈ natExitClob, r ∈ natEntryRegs := by decide

theorem natPostGuest_ret {h0 h_nat h_ret g : MachineState} {clob : List Reg} {rs : List (Nat × Nat)}
    (hm0 : SgHostMatches h0 g)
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

theorem natPostGuest_ret_any {h0 h_nat h_ret g : MachineState} {rs : List (Nat × Nat)}
    (hm0 : SgHostMatches h0 g) (hmem : ∀ a, h_nat.getMem a = h0.getMem a)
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

theorem vm_regs_of_ret {h_nat h_ret : MachineState} {clob : List Reg}
    (hret_regs : RegsPreserved clob h_nat h_ret)
    (hcl : ∀ r ∈ clob, r ≠ .x8 ∧ r ≠ .x9 ∧ r ≠ .x20)
    (hs0 : h_nat.getReg .x8 = 0xfce000#64) (hs1 : h_nat.getReg .x9 = SG_VM_REGS)
    (hs4 : h_nat.getReg .x20 = SG_PC_S4_BASE) :
    h_ret.getReg .x8 = 0xfce000#64 ∧ h_ret.getReg .x9 = SG_VM_REGS ∧
    h_ret.getReg .x20 = SG_PC_S4_BASE :=
  ⟨(hret_regs .x8 fun h => (hcl .x8 h).1 rfl).trans hs0,
   (hret_regs .x9 fun h => (hcl .x9 h).2.1 rfl).trans hs1,
   (hret_regs .x20 fun h => (hcl .x20 h).2.2 rfl).trans hs4⟩

theorem h_nat_mem_safe {h0 h_nat g : MachineState} (hm0 : SgHostMatches h0 g)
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

def maxH : Tr → Nat → Nat
  | .tip _, i => i
  | .join _ _ l r, i => max (maxH l (2 * i)) (maxH r (2 * i + 1))

theorem maxH_ge : ∀ (t : Tr) (i : Nat), i ≤ maxH t i
  | .tip _, _ => le_rfl
  | .join _ _ l _, i => le_trans (by omega) (le_trans (maxH_ge l (2 * i)) (Nat.le_max_left _ _))

theorem maxH_ht : ∀ l < 4, maxH (htShape l) 1 < 4 * tip0 l := by decide +kernel
theorem maxH_fts : ∀ u, 4 ≤ u → u ≤ 6 → maxH (ftsShape u) 1 < 4 * tip0 u := by
  intro u h4 h6; interval_cases u <;> decide +kernel

theorem vtAt_safe_lift {s t : MachineState} {heap : Word} {lim : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hhi : heap.toNat + 32 * lim ≤ VM_LO) :
    ∀ {tr : Tr} {v : VT} {i : Nat}, Fit tr v → maxH tr i < lim → VTAt s heap v i → VTAt t heap v i
  | .tip _, .low _ _, i, _, hmax, ⟨hnd, hn⟩ => by
    have hlt : i < lim := Nat.lt_of_le_of_lt (maxH_ge _ i) hmax
    have h1 : (heap + BitVec.ofNat 64 (32 * i)).toNat + 24 ≤ VM_LO := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega
    have h2 : SafeWord (heap + BitVec.ofNat 64 (32 * i + 24)) := Or.inl (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega)
    exact ⟨nodeAt_safe_lift hmem h1 hnd, (hmem _ h2).trans hn⟩
  | .join _ _ l r, .up _ x y, i, ⟨_, hfl, hfr⟩, hmax, ⟨hnd, hvx, hvy⟩ => by
    have hlt : i < lim := Nat.lt_of_le_of_lt (maxH_ge (.join _ _ l r) i) hmax
    have h1 : (heap + BitVec.ofNat 64 (32 * i)).toNat + 24 ≤ VM_LO := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega
    exact ⟨nodeAt_safe_lift hmem h1 hnd,
      vtAt_safe_lift hmem hhi hfl (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax) hvx,
      vtAt_safe_lift hmem hhi hfr (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax) hvy⟩
  | .tip _, .up .., _, hfit, _, _ => False.elim hfit
  | .join .., .low .., _, hfit, _, _ => False.elim hfit

theorem pairAt_safe_lift {s t : MachineState} {heap : Word} {tr : Tr} {p : VT × VT} {lim : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hhi : heap.toNat + 32 * lim ≤ VM_LO)
    (hmax : maxH tr 1 < lim) (hp : PairAt s heap tr p) : PairAt t heap tr p := by
  cases tr with
  | tip _ => exact False.elim hp.fit
  | join _ _ l r =>
    exact ⟨hp.fit,
      vtAt_safe_lift hmem hhi hp.fit.1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax) hp.left,
      vtAt_safe_lift hmem hhi hp.fit.2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax) hp.right⟩

/-! ### Cold small helpers (`leaf_pos`, `fold_buf`) -/

theorem leafPos_spec_cold (s : MachineState) (hpc : s.pc = SG_PC_leaf_pos) (l lf : Nat)
    (hl : l < 4) (hlf : lf < htN l) (ha0 : s.getReg .x10 = BitVec.ofNat 64 lf)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (htDeep l)) :
    ∃ t, ColdSteps s 7 7 t ∧ t.getReg .x10 = BitVec.ofNat 64 (leafIdx l lf) ∧
      t.getReg .x11 = BitVec.ofNat 64 (shallow l lf) ∧ Ret s t [.x5, .x10, .x11] [] := by
  have hN : htN l ≤ 992 := by interval_cases l <;> decide
  have hD : htDeep l ≤ 960 ∧ htDeep l % 2 = 0 := by interval_cases l <;> decide
  have hcode6 : CodeAt signImage SG_PC_leaf_pos lpA := by
    have h := CodeAt.sub codeAt_SG_leaf_pos 0 6 (by decide)
    rwa [show SG_PC_leaf_pos + BitVec.ofNat 64 (4 * 0) = SG_PC_leaf_pos from BitVec.add_zero _] at h
  have st1 := symRun_cold_reloc lpASym rfl hcode6 s hpc
    (by simp [Result.obligsSafe, lpASym.res, Oblig.allSafe])
  have pc1 : lpASym.res.pc.eval s + (SG_PC_leaf_pos - 0x1000#64) = SG_PC_leaf_pos + BitVec.ofNat 64 (4 * 6) :=
    bv_reloc_eq SG_PC_leaf_pos _ _ (by simp [lpASym.res, E.eval])
  have st2 := PSteps.of_ret (P := ColdPC) codeAt_SG_leaf_pos 6 rfl
    (lpASym.res.st.toState s (lpASym.res.pc.eval s + (SG_PC_leaf_pos - 0x1000#64))) pc1
    (by rw [pc1]; exact coldRangeBool_spec (pc := SG_PC_leaf_pos) (n := 7) (by decide) 6 (by decide))
  have hult : (BitVec.ofNat 64 lf).ult (BitVec.ofNat 64 (htDeep l)) = decide (lf < htDeep l) := by
    rw [S2795.Machine.VfCommonHelpers.bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨_, st1.trans st2, ?_, ?_, rfl, fun r hr => ?_, fun a _ => ?_⟩
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, lpASym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, hult]
    by_cases h : lf < htDeep l
    · rw [show leafIdx l lf = lf from if_neg (by omega)]; simp [h]
    · rw [show leafIdx l lf = htDeep l / 2 + (lf - htDeep l) from if_pos (by omega)]
      have e : (BitVec.ofNat 64 (htDeep l) >>> ((1#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (htDeep l / 2) := by
        apply BitVec.eq_of_toNat_eq
        rw [show (1#64 : Word).toNat % 64 = 1 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      simp only [h, decide_false, Bool.false_eq_true, if_false]
      rw [e, show ((0 : Word) + 18446744073709551615#64) = BitVec.allOnes 64 from by decide,
          BitVec.and_allOnes, bv_ofNat_sub (by omega) (by omega)]
      congr 1; omega
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, lpASym.res, RegFile.get, E.eval, BinOp.eval, ha0, ha1, hult]
    by_cases h : lf < htDeep l
    · rw [show shallow l lf = 0 from if_neg (by omega)]; simp only [h, decide_true, if_true]; decide
    · rw [show shallow l lf = 1 from if_pos (by omega)]; simp only [h, decide_false, Bool.false_eq_true, if_false]; decide
  · rw [MachineState.getReg_setPC]; exact SymState.regsPreserved (clob := [.x5, .x10, .x11]) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

theorem hyb_leaf_pos (g : MachineState) (hpc : g.pc = SG_PC_leaf_pos) (l lf : Nat)
    (hl : l < 4) (hlf : lf < htN l) (ha0 : g.getReg .x10 = BitVec.ofNat 64 lf)
    (ha1 : g.getReg .x11 = BitVec.ofNat 64 (htDeep l)) :
    HybRun g (pure ()) 210 (fun u _ c =>
      c.cycles ≤ 210 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = BitVec.ofNat 64 (leafIdx l lf) ∧
      u.getReg .x11 = BitVec.ofNat 64 (shallow l lf) ∧
      Ret g u [.x5, .x10, .x11] []) := by
  obtain ⟨t, hst, r10, r11, hret⟩ := leafPos_spec_cold g hpc l lf hl hlf ha0 ha1
  exact (HybRun.of_cold_steps hst).conseq (by decide) fun u _ c ⟨hu, _, _, hb, hc⟩ _ => by
    subst hu; exact ⟨by omega, hb, hc, r10, r11, hret⟩

private def fbBodyC : List (BitVec 32) := CODE_fold_buf.take 6
shrincs_block fbBodyCSym := symRun {} fbBodyC 0x1000#64 30

theorem foldBuf_spec_cold (s : MachineState) (L : Nat) (hpc : s.pc = SG_PC_fold_buf)
    (h3 : 3 ≤ L) (h22 : L ≤ 22) (h10 : s.getReg .x10 = BitVec.ofNat 64 L) :
    ∃ t, ColdSteps s 7 7 t ∧
      t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * L) ∧
      t.getReg .x24 = s.getReg .x24 >>> (L - 3) ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved [.x5, .x6, .x10, .x24] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hcode6 : CodeAt signImage SG_PC_fold_buf fbBodyC := by
    have h := CodeAt.sub codeAt_SG_fold_buf 0 6 (by decide)
    rwa [show SG_PC_fold_buf + BitVec.ofNat 64 (4 * 0) = SG_PC_fold_buf from BitVec.add_zero _] at h
  have st1 := symRun_cold_reloc fbBodyCSym rfl hcode6 s hpc
    (by simp [Result.obligsSafe, fbBodyCSym.res, Oblig.allSafe])
  set u := fbBodyCSym.res.st.toState s (fbBodyCSym.res.pc.eval s + (SG_PC_fold_buf - 0x1000#64)) with hu
  have hupc : u.pc = SG_PC_fold_buf + BitVec.ofNat 64 (4 * 6) := by
    simp only [hu, SymState.toState_pc, fbBodyCSym.res, E.eval]; exact bv_reloc_eq SG_PC_fold_buf _ _ rfl
  have hreg : RegsPreserved [.x5, .x6, .x10, .x24] s u := SymState.regsPreserved rfl s _
  have st2 := PSteps.of_ret (P := ColdPC) codeAt_SG_fold_buf 6 rfl u hupc
    (by rw [hupc]; exact coldRangeBool_spec (pc := SG_PC_fold_buf) (n := 7) (by decide) 6 (by decide))
  refine ⟨_, st1.trans st2, ?_, ?_, ?_, fun r hr => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbBodyCSym.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> decide
  · rw [MachineState.getReg_setPC]
    simp only [hu, SymState.toState_getReg, fbBodyCSym.res, RegFile.get, E.eval, BinOp.eval, h10]
    interval_cases L <;> rfl
  · change u.getReg .x1 &&& ~~~1#64 = _; rw [hreg .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hreg r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a

theorem hyb_fold_buf (g : MachineState) (L : Nat) (hpc : g.pc = SG_PC_fold_buf)
    (h3 : 3 ≤ L) (h22 : L ≤ 22) (h10 : g.getReg .x10 = BitVec.ofNat 64 L) :
    HybRun g (pure ()) 210 (fun u _ c =>
      c.cycles ≤ 210 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * L) ∧
      u.getReg .x24 = g.getReg .x24 >>> (L - 3) ∧
      Ret g u [.x5, .x6, .x10, .x24] []) := by
  obtain ⟨t, hst, r10, r24, hpc', hreg, hmem⟩ := foldBuf_spec_cold g L hpc h3 h22 h10
  exact (HybRun.of_cold_steps hst).conseq (by decide) fun u _ c ⟨hu, _, _, hb, hc⟩ _ => by
    subst hu; exact ⟨by omega, hb, hc, r10, r24, hpc', hreg, fun a _ => hmem a⟩

/-! ### Pure native hot call wrappers (`mulmod`, `poly_at`, `divmod_128_64`, `hout_node_c1`, `hout_nodem`) -/

theorem hyb_mulmod (g : MachineState) (hpc : g.pc = SG_PC_mulmod)
    (acc x c : Nat) (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs g .x10 .x11 .x12 acc) (h13 : g.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs g .x14 .x15 .x16 c) :
    HybRun g (pure ()) 110 (fun u _ cst =>
      cst.cycles ≤ 134 ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      NatRegs u .x10 .x11 .x12 ((acc * x + c) % P_F) ∧
      u.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) ∧
      Ret g u callerClob []) :=
  HybRun.of_nat_steps (idx := 964) (npc := NAT_PC_mulmod) (k := 50) (cyc := 74)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have ha_n : NatRegs h_nat .x10 .x11 .x12 acc :=
        ⟨(hregs .x10 (by decide)).trans ha.1, (hregs .x11 (by decide)).trans ha.2.1, (hregs .x12 (by decide)).trans ha.2.2⟩
      have hcr_n : NatRegs h_nat .x14 .x15 .x16 c :=
        ⟨(hregs .x14 (by decide)).trans hcr.1, (hregs .x15 (by decide)).trans hcr.2.1, (hregs .x16 (by decide)).trans hcr.2.2⟩
      obtain ⟨h_ret, st, hret, hn_r, hq17⟩ :=
        mulmod_spec codeAt_NAT_mulmod h_nat hnpc acc x c hacc hx hcP hcx ha_n ((hregs .x13 (by decide)).trans h13) hcr_n
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe hret.2.2 (by simp)
      refine ⟨h_ret, 50, 74, le_rfl, le_rfl, st, hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨by simp; omega, rfl, rfl,
          ⟨(natPostGuest_getReg_clob (by decide)).trans hn_r.1,
           (natPostGuest_getReg_clob (by decide)).trans hn_r.2.1,
           (natPostGuest_getReg_clob (by decide)).trans hn_r.2.2⟩,
          (natPostGuest_getReg_clob (by decide)).trans hq17,
          natPostGuest_ret hm0 hregs hmem (hret.2.1.mono (by decide)) hret.2.2⟩⟩

theorem hyb_divmod_128_64 (g : MachineState) (hpc : g.pc = SG_PC_divmod_128_64)
    (lo hi : Word) (d : Nat) (hd0 : 0 < d) (hd : d < 2 ^ 63)
    (ha0 : g.getReg .x10 = lo) (ha1 : g.getReg .x11 = hi) (ha2 : g.getReg .x12 = BitVec.ofNat 64 d) :
    HybRun g (pure ()) 17500 (fun u _ c =>
      let V := lo.toNat + hi.toNat * 2 ^ 64
      c.cycles ≤ 17500 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = BitVec.ofNat 64 (V / d % 2 ^ 64) ∧
      u.getReg .x11 = BitVec.ofNat 64 (V / d / 2 ^ 64) ∧
      u.getReg .x12 = BitVec.ofNat 64 (V % d) ∧
      Ret g u divmod128Clob []) := by
  obtain ⟨u, k, cyc, hk, _, hcs, hpc_r, r10, r11, r12, hreg_p, hmem_p⟩ :=
    divmod128_64_cold g hpc lo hi d hd0 hd ha0 ha1 ha2
  exact (HybRun.of_cold_steps hcs).conseq (by omega) fun u' _ c ⟨hu, _, hcy, hbl, hca⟩ _ => by
    subst hu
    exact ⟨by omega, hbl, hca, r10, r11, r12, hpc_r, hreg_p, fun a _ => hmem_p a⟩

theorem hyb_poly_at (g : MachineState) (hpc : g.pc = SG_PC_poly_at)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt g a cs)
    (_hsp : StackOK g 32) (_hsafe : (g.getReg .x2).toNat ≤ VM_LO ∨ VM_HI ≤ (g.getReg .x2).toNat - 32)
    (ha0 : g.getReg .x10 = BitVec.ofNat 64 x) (ha1 : g.getReg .x11 = a) :
    HybRun g (pure ()) 1480 (fun u _ c =>
      c.cycles ≤ 2080 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      NodeRegs u .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret g u callerClob [stk g 32]) :=
  HybRun.of_nat_steps (idx := 1094) (npc := NAT_PC_poly_at) (k := 1420) (cyc := 2020)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have ha_lo : a.toNat + 808 ≤ VM_LO := by
        rcases ha with rfl | rfl | rfl <;> decide
      have hcs_n : CoefAt h_nat a cs := ⟨hcs.pos, hcs.len, hcs.lt, fun j hj => by
        have hlen := hcs.len
        have h1 : (a + BitVec.ofNat 64 (32 * j)).toNat + 24 ≤ VM_LO := by
          rw [FieldRun.add_nat (by unfold VM_LO at ha_lo; omega)]; unfold VM_LO at ha_lo ⊢; omega
        exact nodeAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) h1 (hcs.mem j hj),
        by rw [show (800#64 : Word) = BitVec.ofNat 64 800 from rfl]
           exact (h_nat_mem_safe hm0 hmem (Or.inl (by rw [FieldRun.add_nat (by unfold VM_LO at ha_lo; omega)]; omega))).trans hcs.last⟩
      obtain ⟨h_ret, k, cyc, hk, hcyc, st, hpc_ret, r8, r9, r20, hn, hm_all⟩ :=
        polyAt_emu h_nat hnpc hs0 hs1 hs4 x a cs hx ha hcs_n
          ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
      have hvm : ∀ w, ¬SafeWord w → h_ret.getMem w = h_nat.getMem w := fun w _ => hm_all w
      refine ⟨h_ret, k, cyc, hk, hcyc, st, hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add], by simp [ExecCost.add],
         ⟨(natPostGuest_getReg_clob (by decide)).trans hn.1,
          (natPostGuest_getReg_clob (by decide)).trans hn.2.1,
          (natPostGuest_getReg_clob (by decide)).trans hn.2.2⟩,
         natPostGuest_ret_any hm0 hmem (fun w _ => hm_all w)⟩⟩

theorem hyb_hout_node_c1 (g : MachineState) (hpc : g.pc = SG_PC_hout_node_c1)
    (ans : BitVec 256) (H : Nat) (hH0 : 0 < H) (hH256 : H < 256)
    (ha3 : g.getReg .x13 = BitVec.ofNat 64 H)
    (hm0 : g.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : g.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : g.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    let nd : Node := BitVec.ofNat 129
      ((ans.extractLsb' 0 121).toNat + ((ans.extractLsb' 128 64).toNat % H) * 2 ^ 121)
    HybRun g (pure ()) 72 (fun u _ c =>
      c.cycles ≤ 75 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = nodeLo0 nd ∧ u.getReg .x11 = nodeLo1 nd ∧ u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd) ∧
      Ret g u houtNodeC1Clob []) := by
  intro nd
  exact HybRun.of_nat_steps (idx := 853) (npc := NAT_PC_hout_node_c1) (k := 12) (cyc := 15)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0' hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      obtain ⟨h_ret, st, hpc_r, r10, r11, r12, hreg_p, hmem_p⟩ :=
        houtNodeC1_spec codeAt_NAT_hout_node_c1 h_nat hnpc ans H hH0 hH256
          ((hregs .x13 (by decide)).trans ha3)
          ((h_nat_mem_safe hm0' hmem (Or.inl (by decide))).trans hm0)
          ((h_nat_mem_safe hm0' hmem (Or.inl (by decide))).trans hm8)
          ((h_nat_mem_safe hm0' hmem (Or.inl (by decide))).trans hm16)
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
      refine ⟨h_ret, 12, 15, le_rfl, le_rfl, st, hpc_ret, r8, r9, r20, fun a _ => hmem_p a, fun ke hke =>
        ⟨by simp; omega, rfl, rfl,
          (natPostGuest_getReg_clob (by decide)).trans r10,
          (natPostGuest_getReg_clob (by decide)).trans r11,
          (natPostGuest_getReg_clob (by decide)).trans r12,
          natPostGuest_ret hm0' hregs hmem hreg_p (fun a _ => hmem_p a)⟩⟩

theorem hyb_hout_node_chain (g : MachineState) (hpc : g.pc = SG_PC_hout_node_c1)
    (ans : BitVec 256) (ha3 : g.getReg .x13 = 135#64)
    (hm0 : g.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : g.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : g.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    HybRun g (pure ()) 72 (fun u _ c =>
      c.cycles ≤ 75 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = nodeLo0 (S2769.chainNodeOf ans) ∧
      u.getReg .x11 = nodeLo1 (S2769.chainNodeOf ans) ∧
      u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (S2769.chainNodeOf ans)) ∧
      Ret g u houtNodeC1Clob []) :=
  HybRun.of_nat_steps (idx := 853) (npc := NAT_PC_hout_node_c1) (k := 12) (cyc := 15)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0' hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      obtain ⟨h_ret, st, hpc_r, r10, r11, r12, hreg_p, hmem_p⟩ :=
        S2769.Machine.houtNodeChain_spec codeAt_NAT_hout_node_c1 h_nat hnpc ans
          ((hregs .x13 (by decide)).trans ha3)
          ((h_nat_mem_safe hm0' hmem (Or.inl (by decide))).trans hm0)
          ((h_nat_mem_safe hm0' hmem (Or.inl (by decide))).trans hm8)
          ((h_nat_mem_safe hm0' hmem (Or.inl (by decide))).trans hm16)
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
      refine ⟨h_ret, 12, 15, le_rfl, le_rfl, st, hpc_ret, r8, r9, r20, fun a _ => hmem_p a, fun ke hke =>
        ⟨by simp; omega, rfl, rfl,
          (natPostGuest_getReg_clob (by decide)).trans r10,
          (natPostGuest_getReg_clob (by decide)).trans r11,
          (natPostGuest_getReg_clob (by decide)).trans r12,
          natPostGuest_ret hm0' hregs hmem hreg_p (fun a _ => hmem_p a)⟩⟩

theorem hyb_hout_nodem (g : MachineState) (hpc : g.pc = SG_PC_hout_nodem)
    (ans : BitVec 256)
    (hm0 : g.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : g.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : g.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    HybRun g (pure ()) 73 (fun u _ c =>
      c.cycles ≤ 76 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = nodeLo0 (S2769.merkleNodeOf ans) ∧
      u.getReg .x11 = nodeLo1 (S2769.merkleNodeOf ans) ∧
      u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (S2769.merkleNodeOf ans)) ∧
      Ret g u houtNodeC1Clob []) :=
  HybRun.of_nat_steps (idx := 865) (npc := NAT_PC_hout_nodem) (k := 13) (cyc := 16)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0' hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      obtain ⟨h_ret, st, hpc_r, r10, r11, r12, hreg_p, hmem_p⟩ :=
        S2769.Machine.houtNodeM_spec codeAt_NAT_hout_nodem h_nat hnpc ans
          ((h_nat_mem_safe hm0' hmem (Or.inl (by decide))).trans hm0)
          ((h_nat_mem_safe hm0' hmem (Or.inl (by decide))).trans hm8)
          ((h_nat_mem_safe hm0' hmem (Or.inl (by decide))).trans hm16)
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
      refine ⟨h_ret, 13, 16, le_rfl, le_rfl, st, hpc_ret, r8, r9, r20, fun a _ => hmem_p a, fun ke hke =>
        ⟨by simp; omega, rfl, rfl,
          (natPostGuest_getReg_clob (by decide)).trans r10,
          (natPostGuest_getReg_clob (by decide)).trans r11,
          (natPostGuest_getReg_clob (by decide)).trans r12,
          natPostGuest_ret hm0' hregs hmem hreg_p (fun a _ => hmem_p a)⟩⟩

/-! ### Native oracle call wrappers (`hash_merge_m`, `run_chain`, `run_fold`, `ms_search`) -/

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
      c.cycles ≤ 70 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
  HybRun.of_nat_sim (idx := 878) (npc := NAT_PC_hash_merge_m) (m := 20)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hrun := hashMergeM_spec_buf codeAt_NAT_hash_merge_m h_nat hnpc kind layer word1 idx1 idx2 l r
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
        ((hregs .x12 (by decide)).trans ha2) ((hregs .x13 (by decide)).trans ha3) ((hregs .x14 (by decide)).trans ha4)
        ((hregs .x15 (by decide)).trans ha5) ((hregs .x16 (by decide)).trans ha6) ((hregs .x17 (by decide)).trans ha7)
      refine hrun.conseq le_rfl fun h_ret ans c ⟨hpc_r, h0', h8', h16', h24', hreg_p, hmem_p, r10, r12, hb0, hb8, hc_eq⟩ _ => by
        have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
        obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
        have hvm := memEqOutside_vm_safe hmem_p (by intro rng hr; simp [hashBufRange] at hr; rcases hr with rfl; left; decide)
        refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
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
      c.cycles ≤ 70 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
  (hyb_hash_merge_m_buf g hpc kind layer word1 idx1 idx2 l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7).conseq le_rfl
    fun _ _ _ ⟨h1, h2, h3, h4, h5, _, _, _, _, h6, h7, h8⟩ _ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem hyb_run_chain (g : MachineState) (hpc : g.pc = SG_PC_run_chain)
    (kind layer idx1 idx2 word1 start steps : Nat) (useStep1 : Bool) (nd : Node)
    (hbound : start + steps < 128)
    (ha0 : g.getReg .x10 = nodeLo0 nd) (ha1 : g.getReg .x11 = nodeLo1 nd) (ha2 : g.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3 : g.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0) (ha4 : g.getReg .x14 = BitVec.ofNat 64 word1)
    (ha5 : g.getReg .x15 = BitVec.ofNat 64 start) (ha6 : g.getReg .x16 = BitVec.ofNat 64 steps)
    (ha7 : g.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    HybRun g (S2769.Machine.chainIdeal kind layer idx1 idx2 word1 useStep1 start steps nd) (86 + 19 * steps) (fun u res c =>
      Ret g u runChainClob hashBufRange ∧
      u.getReg .x10 = nodeLo0 res ∧ u.getReg .x11 = nodeLo1 res ∧ u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
      c.cycles ≤ 76 + (21 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧ c.blocks = steps ∧ c.calls = steps) :=
  (HybRun.of_nat_sim (idx := 898) (npc := NAT_PC_run_chain) (m := 26 + 19 * steps)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hrun := S2769.Machine.runChain_spec codeAt_NAT_run_chain h_nat hnpc kind layer idx1 idx2 word1 start steps useStep1 nd hbound
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
        ((hregs .x13 (by decide)).trans ha3) ((hregs .x14 (by decide)).trans ha4) ((hregs .x15 (by decide)).trans ha5)
        ((hregs .x16 (by decide)).trans ha6) ((hregs .x17 (by decide)).trans ha7)
      refine hrun.conseq le_rfl fun h_ret res c ⟨hpc_r, r10, r11, r12, hreg_p, hmem_p, _, hc_cy, hc_bl, hc_ca⟩ _ => by
        have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
        obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
        have hvm := memEqOutside_vm_safe hmem_p (by intro rng hr; simp [hashBufRange] at hr; rcases hr with rfl; left; decide)
        refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
          ⟨natPostGuest_ret hm0 hregs hmem hreg_p hmem_p,
           (natPostGuest_getReg_clob (by decide)).trans r10,
           (natPostGuest_getReg_clob (by decide)).trans r11,
           (natPostGuest_getReg_clob (by decide)).trans r12,
           by simp [ExecCost.add]; omega, by simp [ExecCost.add, hc_bl], by simp [ExecCost.add, hc_ca]⟩⟩).conseq
    (by omega) fun _ _ _ h _ => h

section ColdRunFoldPrefix

private def rfHeadC : List (BitVec 32) := CODE_run_fold.take 5
private def rfSelC : List (BitVec 32) := (CODE_run_fold.drop 5).take 1
private def rfIniC : List (BitVec 32) := (CODE_run_fold.drop 6).take 5
private def rfPairC : List (BitVec 32) := (CODE_run_fold.drop 11).take 17
private def rfBeqC : List (BitVec 32) := (CODE_run_fold.drop 28).take 1
private def rfSetC : List (BitVec 32) := (CODE_run_fold.drop 29).take 23

shrincs_block rfHeadCS := symRun {} rfHeadC 0x1000#64 8
shrincs_block rfSelCS := symRun {} rfSelC 0x1000#64 4
shrincs_block rfIniCS := symRun {} rfIniC 0x1000#64 8
shrincs_block rfPairCS := symRun { noAlias := true } rfPairC 0x1000#64 20
shrincs_block rfBeqCS := symRun {} rfBeqC 0x1000#64 4
shrincs_block rfSetCS := symRun {} rfSetC 0x1000#64 30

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
    ∃ u k, k ≤ (if c = foldA l then 176 else 1) ∧ ColdSteps s k k u ∧ u.pc = SG_PC_run_fold + BitVec.ofNat 64 (4 * 28) ∧ RegsPreserved [.x7, .x28, .x29, .x30, .x31] s u ∧ MemEqOutside foldRngC s u ∧ ∀ p < foldM l, PB_sg u tree es p := by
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
    refine ⟨t, 1 + 5 + 17 * (foldM l - 1 + 1), by rw [if_pos h]; omega, (hst.trans hst2).trans hst3, hpt, ?_, fun a ha => ?_, fun p hp => hpb p (by omega) hp⟩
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
def foldCHyb (l c : Nat) : Nat := if c = foldA l then 5000 else 792

theorem hyb_run_fold_low (g : MachineState) (hpc : g.pc = SG_PC_run_fold)
    (l tree lf c st n : Nat) (x : Node) (hl : l < 4) (hc : c < foldA l) (hn : st + n < 128)
    (ha : ChainArgs g l tree lf c st n x) :
    HybRun g (htChainM l tree lf c st n x) (230 + 19 * n) (fun u y k =>
      NodeRegs u .x10 .x11 .x12 y ∧ Ret g u leafClob [(0x1000, 0x1060)] ∧ Cost k (230 + 21 * n) n) := by
  have hN := foNat_sg l hl
  obtain ⟨u, hst1, hupc, hur, hum, -, -, -⟩ := rf_head_cold g l lf c hl (by omega) hpc ha.hdr
  rw [if_pos hc] at hupc
  have hfgo : fetch signImage u = some (.base (.JAL .x0 (BitVec.ofInt 21 (-7568)))) := by
    have hpc' : u.pc = SG_PC_fold_go + BitVec.ofNat 64 (4 * 0) := hupc.trans (by decide)
    rw [CodeAt.fetch_at codeAt_fgo_sg 0 0xa70fe06f#32 rfl u hpc']; rfl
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
  have e : (21 + ORACLE_QUERY_RISCV_CYCLES) * n = 21 * n + ORACLE_QUERY_RISCV_CYCLES * n := by ring
  rw [e] at hc1c
  generalize ORACLE_QUERY_RISCV_CYCLES * n = q at *
  omega

theorem hyb_run_fold_high (g : MachineState) (hpc : g.pc = SG_PC_run_fold)
    (l tree lf c st n : Nat) (x : Node) (es : List Node)
    (hl : l < 4) (hc1 : foldA l ≤ c) (hc2 : c < htL l) (hn : st + n ≤ htW l - 1) (hes : es.length = foldA l)
    (ha : ChainArgs g l tree lf c st n x)
    (hpre : if c = foldA l then EndsIn g l es else PairBlk g l tree es) :
    HybRun g (foldChainM l tree lf c es st n x) (foldCHyb l c + 23 * n) (fun u y k =>
      NodeRegs u .x10 .x11 .x12 y ∧ PairBlk u l tree es ∧
      Ret g u leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (foldCHyb l c + 25 * n) n) := by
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
    have hretC := PSteps.of_ret (P := ColdPC) codeAt_rf_sg 78 rfl w hwpc (by rw [hwpc]; unfold ColdPC; decide)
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
    have hst4 := symRun_cold_reloc rfSetCS (by rfl) (show CodeAt signImage _ rfSetC by simpa [rfSetC] using CodeAt.sub codeAt_rf_sg 29 23 (by decide)) w hwpc
      (by simp [Result.obligsSafe, rfSetCS.res, Oblig.allSafe]) (by decide) (by decide)
    set z := rfSetCS.res.st.toState w (rfSetCS.res.pc.eval w + ((SG_PC_run_fold + BitVec.ofNat 64 (4 * 29)) - 0x1000#64)) with hz
    have hzr : RegsPreserved leafClob w z := SymState.regsPreserved rfl w _
    have hzm : ∀ a, z.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
    have w5 : w.getReg .x5 = BitVec.ofNat 64 c := by rw [hwr .x5 (by decide), v5]
    have w6 : w.getReg .x6 = BitVec.ofNat 64 (l % 2) := by rw [hwr .x6 (by decide), v6]
    have w15 : w.getReg .x15 = BitVec.ofNat 64 st := by rw [hsw .x15 (by decide), ha.st]
    have hzpc : z.pc = SG_PC_run_fold + BitVec.ofNat 64 (4 * 52) := by
      simp only [hz, SymState.toState_pc, rfSetCS.res, E.eval]; exact bv_reloc_off SG_PC_run_fold _ _ _ rfl
    have hLz : LoopStNat z l tree lf c st n x es := by
      refine ⟨?_, ?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, fun p hp => (hvb p hp).frame fun d _ => by rw [hzm, hwm]⟩ <;>
        simp only [hz, SymState.toState_getReg, rfSetCS.res, RegFile.get, E.eval, BinOp.eval, w5, w6, w15]
      · rfl
      · exact rfSet_ptr_c l c st hl hc1 hc2 (by omega)
      · rw [hsw .x13 (by decide), ha.hdr]; exact packHdr0_or_step KIND_F_HT l lf c st (by omega)
      · clear * - hl; interval_cases l <;> decide
      · rw [hsw .x16 (by decide), ha.n]
      · rw [hsw .x10 (by decide)]; exact ha.node.1
      · rw [hsw .x11 (by decide)]; exact ha.node.2.1
      · rw [hsw .x12 (by decide)]; exact ha.node.2.2
    have hnat : HybRun z (foldChainM l tree lf c es st n x) (23 * n + 70) (fun u y k =>
        NodeRegs u .x10 .x11 .x12 y ∧ PairBlk u l tree es ∧
        Ret z u leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (25 * n + 63) n) :=
      (HybRun.of_nat_sim (idx := 2763) (npc := NAT_PC_run_fold_loop_ent) (m := 23 * n + 10)
        (by rw [hzpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
          have hfm : foldM l ≤ 10 := by interval_cases l <;> decide
          have hrun := runFoldLoopEnt_emu h_nat hnpc hs1 l tree lf c st n x es hl hc1 hc2 hn (by omega)
            ((hregs .x10 (by decide)).trans (hLz.h10 (by omega)))
            ((hregs .x11 (by decide)).trans hLz.h11)
            ((hregs .x12 (by decide)).trans hLz.h12)
            ((hregs .x13 (by decide)).trans hLz.h13)
            ((hregs .x14 (by decide)).trans hLz.h14)
            ((hregs .x15 (by decide)).trans hLz.h15)
            ((hregs .x16 (by decide)).trans hLz.h16)
            ((hregs .x17 (by decide)).trans hLz.h17)
            ((hmem _).trans ((hm0.regsH .x28).trans hLz.node.1))
            ((hmem _).trans ((hm0.regsH .x29).trans hLz.node.2.1))
            ((hmem _).trans ((hm0.regsH .x30).trans hLz.node.2.2))
            (fun p hp => (hLz.blk p hp).frame fun d hd => by
              have hp' : pairA p + d < VM_LO := by unfold pairA VM_LO; omega
              exact h_nat_mem_safe hm0 hmem (Or.inl (by rw [BitVec.toNat_ofNat]; unfold VM_LO at hp' ⊢; omega)))
          refine hrun.conseq le_rfl fun h_ret y cst ⟨hnd, hpb, hret, hcost⟩ _ => by
            have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
            obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
            have hvm := memEqOutside_vm_safe hret.2.2 (by
              intro rng hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl <;> (left; decide))
            refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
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

theorem hyb_ms_search_3 (g : MachineState) (c : Ctx) (t : Tr) (H k w : Nat) (tab heap : Word)
    (hpc : g.pc = SG_PC_ms_search) (hcase : MsCase c t H k w) (hk : k = 3)
    (htab : MsTabAt g tab k) (ht8 : tab.toNat % 8 = 0) (htlo : (g.getReg .x2).toNat ≤ tab.toNat) (hthi : tab.toNat + 640 ≤ MEMORY_BYTES)
    (hh32 : heap.toNat % 32 = 0) (hhlo : 0x5000 ≤ heap.toNat) (hhhi : heap.toNat + 128 * tip0 k ≤ MS_STATE)
    (hin : ∀ i, tip0 k ≤ i → i < 2 * tip0 k →
      NodeAt g (heap + BitVec.ofNat 64 (64 * i)) (msLv c H i).1 ∧
      NodeAt g (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv c H i).2)
    (hst : StackMS g 144) (ha0 : g.getReg .x10 = tab) (ha1 : g.getReg .x11 = heap) (ha2 : g.getReg .x12 = BitVec.ofNat 64 w) :
    HybRun g (searchP c t H) (42 + (msCyc k + t.hard) + 18) (fun u r cst =>
      Ret g u callerClob [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 k), (MS_STATE, MS_TAB_END), stk g 144] ∧
      Cost cst (msCyc k + 60) t.hard ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u heap t p) :=
  HybRun.of_nat_sim (idx := 222) (npc := NAT_PC_ms_search) (m := msCyc k + t.hard)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hst_n : StackMS h_nat 144 := by rwa [StackMS, hsp_eq]
      have hst_hi : VM_HI ≤ (g.getReg .x2).toNat - 144 := by have := hst.2.1; unfold VM_HI; omega
      have hms : MS_STATE = 0x110000 := rfl
      have htab_n : MsTabAt h_nat tab k := fun i hi =>
        (h_nat_mem_safe hm0 hmem (Or.inr (by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_HI at hst_hi ⊢; simp only [Nat.reducePow]
          have : MEMORY_BYTES = 2 ^ 24 := rfl; omega))).trans (htab i hi)
      have hin_n : ∀ i, tip0 k ≤ i → i < 2 * tip0 k →
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i)) (msLv c H i).1 ∧
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv c H i).2 := by
        intro i hi1 hi2
        obtain ⟨n1, n2⟩ := hin i hi1 hi2
        exact ⟨nodeAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega) n1,
               nodeAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega) n2⟩
      have hrun := ms_spec_emu h_nat c t H k w tab heap hnpc hcase hk htab_n ht8
        (by rwa [hsp_eq]) hthi hh32 hhlo hhhi hin_n hst_n
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
      refine hrun.conseq le_rfl fun h_ret r cst ⟨hret, hcost, hres⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe hret.2.2 (fun rng hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        have hte : MS_TAB_END = 0xdd3000 := rfl
        rcases hr with rfl | rfl | rfl | rfl
        · left; unfold VM_LO; decide
        · left; unfold VM_LO; omega
        · left; unfold VM_LO; omega
        · right; simp only [stk, hsp_eq]; exact hst_hi)
      have hret_g : Ret g (natPostGuest g h_ret) callerClob [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 k), (MS_STATE, MS_TAB_END), stk g 144] := by
        simpa only [stk, hsp_eq] using natPostGuest_ret_any hm0 hmem hret.2.2
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke => ⟨hret_g, ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩, ?_⟩⟩
      cases r with
      | none => exact (natPostGuest_getReg_clob (by decide)).trans hres
      | some p =>
        have hmax : maxH t 1 < 4 * tip0 k := by
          cases hcase with
          | ht l _ _ _ _ => subst hk; exact maxH_ht 3 (by decide)
          | fts _ _ u h4 _ _ => omega
        exact ⟨(natPostGuest_getReg_clob (by decide)).trans hres.1,
          pairAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw) (by unfold VM_LO; omega) hmax hres.2⟩

theorem hyb_ms_search_u (g : MachineState) (l tree tr lf cr : Nat) (nds : List Node) (m tab heap : Word)
    (hpc : g.pc = SG_PC_ms_search) (hl : l < 3) (htr : tree < 2 ^ 64)
    (htr2 : tr < 2 ^ 64) (hlf : lf < htN (l + 1)) (hcr : cr < htCarryT (l + 1))
    (hub : UBAt g l tr lf cr m) (hup : UpAt g l m)
    (htab : MsTabAt g tab l) (ht8 : tab.toNat % 8 = 0) (htlo : (g.getReg .x2).toNat ≤ tab.toNat) (hthi : tab.toNat + 640 ≤ MEMORY_BYTES)
    (hh32 : heap.toNat % 32 = 0) (hhlo : 0x5000 ≤ heap.toNat) (hhhi : heap.toNat + 128 * tip0 l ≤ MS_STATE)
    (hin : ∀ i, tip0 l ≤ i → i < 2 * tip0 l →
      NodeAt g (heap + BitVec.ofNat 64 (64 * i)) (msLv (htCtx l tree nds) (htHeight l) i).1 ∧
      NodeAt g (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx l tree nds) (htHeight l) i).2)
    (hst : StackMS g 192) (ha0 : g.getReg .x10 = tab) (ha1 : g.getReg .x11 = heap) (ha2 : g.getReg .x12 = BitVec.ofNat 64 tree) :
    HybRun g (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
      (42 + (msCyc l + PC_NAT * mTop l + (mTop l + (htShape l).hard)) + 18) (fun u r cst =>
      Ret g u callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk g 192]) ∧
      Cost cst (msCyc l + PC_NAT * mTop l + 60) (mTop l + (htShape l).hard) ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape l) p ∧ WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) :=
  HybRun.of_nat_sim_raw (idx := 222) (npc := NAT_PC_ms_search) (m := msCyc l + PC_NAT * mTop l + (mTop l + (htShape l).hard))
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hst_n : StackMS h_nat 192 := by rwa [StackMS, hsp_eq]
      have hst_hi : VM_HI ≤ (g.getReg .x2).toNat - 192 := by have := hst.2.1; unfold VM_HI; omega
      have hms : MS_STATE = 0x110000 := rfl
      have hm_lo : (g.getReg .x2).toNat ≤ m.toNat := hup.lo
      have hm_hi : m.toNat + 128 ≤ MEMORY_BYTES := hup.hi
      have hub_n : UBAt h_nat l tr lf cr m := by
        have hs : ∀ o ≤ 184, SafeWord (ubA o) := fun o ho => Or.inl (by
          unfold ubA ADDR_UB VM_LO; rw [BitVec.toNat_ofNat]; omega)
        exact ⟨(h_nat_mem_safe hm0 hmem (hs 0 (by decide))).trans hub.hdr,
          (h_nat_mem_safe hm0 hmem (hs 8 (by decide))).trans hub.tree,
          (h_nat_mem_safe hm0 hmem (hs 48 (by decide))).trans hub.z0,
          (h_nat_mem_safe hm0 hmem (hs 56 (by decide))).trans hub.z1,
          (h_nat_mem_safe hm0 hmem (hs 96 (by decide))).trans hub.carry,
          (h_nat_mem_safe hm0 hmem (hs 104 (by decide))).trans hub.row,
          (h_nat_mem_safe hm0 hmem (hs 112 (by decide))).trans hub.offers,
          (h_nat_mem_safe hm0 hmem (hs 120 (by decide))).trans hub.refused,
          (h_nat_mem_safe hm0 hmem (hs 144 (by decide))).trans hub.state⟩
      have hup_n : UpAt h_nat l m := by
        have hdp_hi : dpA (l + 1) + 8192 * 12 + 512 + 8 * htV (l + 1) < VM_LO := by
          interval_cases l <;> decide
        refine ⟨fun i hi => (h_nat_mem_safe hm0 hmem (Or.inr (by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_HI at hst_hi ⊢; simp only [Nat.reducePow]
            have : MEMORY_BYTES = 2 ^ 24 := rfl; omega))).trans (hup.row i hi),
          hup.al, by rwa [hsp_eq], hup.hi,
          fun k hk x hx => (h_nat_mem_safe hm0 hmem (Or.inl (by
            rw [BitVec.toNat_ofNat]; unfold VM_LO at hdp_hi ⊢; omega))).trans (hup.dp k hk x hx)⟩
      have htab_n : MsTabAt h_nat tab l := fun i hi =>
        (h_nat_mem_safe hm0 hmem (Or.inr (by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_HI at hst_hi ⊢; simp only [Nat.reducePow]
          have : MEMORY_BYTES = 2 ^ 24 := rfl; omega))).trans (htab i hi)
      have hin_n : ∀ i, tip0 l ≤ i → i < 2 * tip0 l →
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i)) (msLv (htCtx l tree nds) (htHeight l) i).1 ∧
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx l tree nds) (htHeight l) i).2 := by
        intro i hi1 hi2
        obtain ⟨n1, n2⟩ := hin i hi1 hi2
        exact ⟨nodeAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega) n1,
               nodeAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega) n2⟩
      have huops_n : UopsAt h_nat := fun i u hi hu => (hmem _).trans (hm0.uopsH i u hi hu)
      have hcb0_n : h_nat.getMem SG_CB_REGS = 0#64 := (hmem _).trans hm0.cbZeroH
      have hrun := msU h_nat l tree tr lf cr nds m tab heap
        hnpc hl htr htr2 hlf hcr hub_n hup_n htab_n ht8 (by rwa [hsp_eq]) hthi hh32 hhlo hhhi hin_n hst_n huops_n hcb0_n
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
      refine hrun.conseq le_rfl fun h_ret r cst ⟨hret, hcost, hres⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hte : MS_TAB_END = 0xdd3000 := rfl; have hub_a : ADDR_UB = 0x4900 := rfl
      have hvm_lt : ∀ a : Word, 0xfd0000 ≤ a.toNat → a.toNat < 0xfd8208 → h_ret.getMem a = h_nat.getMem a := fun a h1 h2 =>
        hret.2.2 a (fun rng hr => by
          simp only [uMem, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · simp only [stk, hsp_eq]; unfold VM_HI at hst_hi; omega)
      have hret_mem_safe : MemEqOutside (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk g 192]) g (natPostGuest g h_ret) := fun a ha => by
        by_cases hsf : SafeWord a
        · rw [natPostGuest_getMem_safe hsf, hret.2.2 a (fun rng hr => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · simp only [Prod.fst, Prod.snd]; cases hsf with | inl h1 => unfold VM_LO at h1; omega | inr h2 => unfold VM_HI at h2; omega
            · exact ha rng (by simpa [stk, hsp_eq] using hr')), hmem, hm0.memH a hsf]
        · exact natPostGuest_getMem_unsafe hsf
      have hret_g : Ret g (natPostGuest g h_ret) callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk g 192]) :=
        ⟨(natPostGuest_ret_any hm0 hmem hret.2.2).1,
         (natPostGuest_ret_any hm0 hmem hret.2.2).2.1, hret_mem_safe⟩
      refine ⟨natPostGuest g h_ret, hpc_ret, r8, r9, r20,
        fun i u hi hu => (hvm_lt _ (by simp [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by simp [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans (huops_n i u hi hu),
        fun reg hreg => by
          have hlt32 : reg.toNat < 32 := by cases reg <;> decide
          rw [hvm_lt _ (by simp [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by simp [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega), hmem, hm0.regsH reg, natPostGuest_getReg_keep hreg],
        fun reg hreg => (natPostGuest_getReg_clob hreg).symm,
        by rw [natPostGuest_getReg_keep (by decide)]; rfl,
        fun a ha => (natPostGuest_getMem_safe ha).symm,
        (hvm_lt SG_CB_REGS (by decide) (by decide)).trans hcb0_n,
        fun ke hke => ⟨hret_g, ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩, ?_⟩⟩
      cases r with
      | none => exact (natPostGuest_getReg_clob (by decide)).trans hres
      | some pa =>
        obtain ⟨p, a⟩ := pa
        refine ⟨(natPostGuest_getReg_clob (by decide)).trans hres.1,
          pairAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw) (by unfold VM_LO; omega) (maxH_ht l (by omega)) hres.2.1,
          fun c hc => (natPostGuest_getMem_safe (Or.inl (by
            have : htL (l + 1) ≤ 22 := by interval_cases l <;> decide
            simp only [show ADDR_WOTS_DIGS = 0x1260#64 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega))).trans (hres.2.2 c hc)⟩

theorem hyb_ms_search_uf (g : MachineState) (pos tr lf cr u : Nat) (tops : List (Node × Node)) (m tab heap : Word)
    (hpc : g.pc = SG_PC_ms_search) (hu4 : 4 ≤ u) (hu6 : u ≤ 6) (hpos : pos < 2 ^ 40) (htr : tr < 2 ^ 64)
    (hlf : lf < htN 0) (hcr : cr < htCarryT 0)
    (hub : UBFAt g tr lf cr m) (hup : Up0At g m)
    (htab : MsTabAt g tab u) (ht8 : tab.toNat % 8 = 0) (htlo : (g.getReg .x2).toNat ≤ tab.toNat) (hthi : tab.toNat + 640 ≤ MEMORY_BYTES)
    (hh32 : heap.toNat % 32 = 0) (hhlo : 0x5000 ≤ heap.toNat) (hhhi : heap.toNat + 128 * tip0 u ≤ MS_STATE)
    (hin : ∀ i, tip0 u ≤ i → i < 2 * tip0 u →
      NodeAt g (heap + BitVec.ofNat 64 (64 * i)) (msLv (ftsCtx pos tops) u i).1 ∧
      NodeAt g (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (ftsCtx pos tops) u i).2)
    (hst : StackMS g 192) (ha0 : g.getReg .x10 = tab) (ha1 : g.getReg .x11 = heap) (ha2 : g.getReg .x12 = BitVec.ofNat 64 pos) :
    HybRun g (fullUP (upCtx (ftsCtx pos tops) u 0 tr lf) (accU (skipOK 0) 0 cr) (ftsShape u) u)
      (42 + (msCyc 4 + PC_NAT * mTop 4 + (mTop 4 + (ftsShape u).hard)) + 18) (fun t r cst =>
      Ret g t callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, MS_TAB_END), stk g 192]) ∧
      Cost cst (msCyc 4 + PC_NAT * mTop 4 + 60) (mTop 4 + (ftsShape u).hard) ∧
      match r with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t heap (ftsShape u) p ∧ WDigs t ((decodeHWotsTarget 0 cr a).getD []) (htL 0)) :=
  HybRun.of_nat_sim_raw (idx := 222) (npc := NAT_PC_ms_search) (m := msCyc 4 + PC_NAT * mTop 4 + (mTop 4 + (ftsShape u).hard))
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hst_n : StackMS h_nat 192 := by rwa [StackMS, hsp_eq]
      have hst_hi : VM_HI ≤ (g.getReg .x2).toNat - 192 := by have := hst.2.1; unfold VM_HI; omega
      have hms : MS_STATE = 0x110000 := rfl
      have hm_lo : (g.getReg .x2).toNat ≤ m.toNat := hup.lo
      have hm_hi : m.toNat + 128 ≤ MEMORY_BYTES := hup.hi
      have hub_n : UBFAt h_nat tr lf cr m := by
        have hs : ∀ o ≤ 184, SafeWord (ubA o) := fun o ho => Or.inl (by
          unfold ubA ADDR_UB VM_LO; rw [BitVec.toNat_ofNat]; omega)
        exact ⟨(h_nat_mem_safe hm0 hmem (hs 0 (by decide))).trans hub.hdr,
          (h_nat_mem_safe hm0 hmem (hs 8 (by decide))).trans hub.tree,
          (h_nat_mem_safe hm0 hmem (hs 48 (by decide))).trans hub.z0,
          (h_nat_mem_safe hm0 hmem (hs 56 (by decide))).trans hub.z1,
          (h_nat_mem_safe hm0 hmem (hs 96 (by decide))).trans hub.carry,
          (h_nat_mem_safe hm0 hmem (hs 104 (by decide))).trans hub.row,
          (h_nat_mem_safe hm0 hmem (hs 112 (by decide))).trans hub.offers,
          (h_nat_mem_safe hm0 hmem (hs 120 (by decide))).trans hub.refused,
          (h_nat_mem_safe hm0 hmem (hs 144 (by decide))).trans hub.state⟩
      have hup_n : Up0At h_nat m := by
        have hdp_hi : dpA 0 + 8192 * 12 + 512 + 8 * htV 0 < VM_LO := by decide
        refine ⟨fun i hi => (h_nat_mem_safe hm0 hmem (Or.inr (by
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_HI at hst_hi ⊢; simp only [Nat.reducePow]
            have : MEMORY_BYTES = 2 ^ 24 := rfl; omega))).trans (hup.row i hi),
          hup.al, by rwa [hsp_eq], hup.hi,
          fun k hk x hx => (h_nat_mem_safe hm0 hmem (Or.inl (by
            rw [BitVec.toNat_ofNat]; unfold VM_LO at hdp_hi ⊢; omega))).trans (hup.dp k hk x hx)⟩
      have htab_n : MsTabAt h_nat tab u := fun i hi =>
        (h_nat_mem_safe hm0 hmem (Or.inr (by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_HI at hst_hi ⊢; simp only [Nat.reducePow]
          have : MEMORY_BYTES = 2 ^ 24 := rfl; omega))).trans (htab i hi)
      have hin_n : ∀ i, tip0 u ≤ i → i < 2 * tip0 u →
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i)) (msLv (ftsCtx pos tops) u i).1 ∧
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (ftsCtx pos tops) u i).2 := by
        intro i hi1 hi2
        obtain ⟨n1, n2⟩ := hin i hi1 hi2
        exact ⟨nodeAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega) n1,
               nodeAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega) n2⟩
      have huops_n : UopsAt h_nat := fun i u hi hu => (hmem _).trans (hm0.uopsH i u hi hu)
      have hcb0_n : h_nat.getMem SG_CB_REGS = 0#64 := (hmem _).trans hm0.cbZeroH
      have hrun := msUF h_nat pos tr lf cr u tops m tab heap
        hnpc hu4 hu6 hpos htr hlf hcr hub_n hup_n htab_n ht8 (by rwa [hsp_eq]) hthi hh32 hhlo hhhi hin_n hst_n huops_n hcb0_n
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
      refine hrun.conseq le_rfl fun h_ret r cst ⟨hret, hcost, hres⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hte : MS_TAB_END = 0xdd3000 := rfl; have hub_a : ADDR_UB = 0x4900 := rfl
      have hvm_lt : ∀ a : Word, 0xfd0000 ≤ a.toNat → a.toNat < 0xfd8208 → h_ret.getMem a = h_nat.getMem a := fun a h1 h2 =>
        hret.2.2 a (fun rng hr => by
          simp only [uMem, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · omega
          · omega
          · omega
          · omega
          · omega
          · omega
          · simp only [stk, hsp_eq]; unfold VM_HI at hst_hi; omega)
      have hret_mem_safe : MemEqOutside (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, MS_TAB_END), stk g 192]) g (natPostGuest g h_ret) := fun a ha => by
        by_cases hsf : SafeWord a
        · rw [natPostGuest_getMem_safe hsf, hret.2.2 a (fun rng hr => by
            rcases List.mem_cons.mp hr with rfl | hr'
            · simp only [Prod.fst, Prod.snd]; cases hsf with | inl h1 => unfold VM_LO at h1; omega | inr h2 => unfold VM_HI at h2; omega
            · exact ha rng (by simpa [stk, hsp_eq] using hr')), hmem, hm0.memH a hsf]
        · exact natPostGuest_getMem_unsafe hsf
      have hret_g : Ret g (natPostGuest g h_ret) callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, MS_TAB_END), stk g 192]) :=
        ⟨(natPostGuest_ret_any hm0 hmem hret.2.2).1,
         (natPostGuest_ret_any hm0 hmem hret.2.2).2.1, hret_mem_safe⟩
      refine ⟨natPostGuest g h_ret, hpc_ret, r8, r9, r20,
        fun i u hi hu => (hvm_lt _ (by simp [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by simp [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans (huops_n i u hi hu),
        fun reg hreg => by
          have hlt32 : reg.toNat < 32 := by cases reg <;> decide
          rw [hvm_lt _ (by simp [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) (by simp [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega), hmem, hm0.regsH reg, natPostGuest_getReg_keep hreg],
        fun reg hreg => (natPostGuest_getReg_clob hreg).symm,
        by rw [natPostGuest_getReg_keep (by decide)]; rfl,
        fun a ha => (natPostGuest_getMem_safe ha).symm,
        (hvm_lt SG_CB_REGS (by decide) (by decide)).trans hcb0_n,
        fun ke hke => ⟨hret_g, ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩, ?_⟩⟩
      cases r with
      | none => exact (natPostGuest_getReg_clob (by decide)).trans hres
      | some pa =>
        obtain ⟨p, a⟩ := pa
        refine ⟨(natPostGuest_getReg_clob (by decide)).trans hres.1,
          pairAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw) (by unfold VM_LO; omega) (maxH_fts u hu4 hu6) hres.2.1,
          fun c hc => (natPostGuest_getMem_safe (Or.inl (by
            have : htL 0 ≤ 22 := by decide
            simp only [show ADDR_WOTS_DIGS = 0x1260#64 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega))).trans (hres.2.2 c hc)⟩

/-! ### `HybRun` combinators -/

theorem hsrun {g g1 : MachineState} {k cyc m m' : Nat} {α : Type} {ideal : OracleComp HashSpec α}
    {P : MachineState → α → ExecCost → Prop}
    (hs : ColdSteps g k cyc g1) (hr : HybRun g1 ideal m P) (hle : 21 * k + m ≤ m') :
    HybRun g ideal m' (fun u a c => ∃ c', P u a c' ∧ c.steps ≤ 21 * k + c'.steps ∧
      c.cycles ≤ 20 * k + cyc + c'.cycles ∧ c.blocks = c'.blocks ∧ c.calls = c'.calls) :=
  (HybRun.steps_then hs hr).conseq hle fun _ _ _ ⟨c0, c', hs0, hc0, hb0, hca0, hp, _, heq⟩ _ =>
    ⟨c', hp, by subst heq; simp [ExecCost.add]; omega, by subst heq; simp [ExecCost.add]; omega,
      by subst heq; simp [ExecCost.add, hb0], by subst heq; simp [ExecCost.add, hca0]⟩

theorem hsdone {g g' : MachineState} {k cyc m : Nat} {α : Type} {v : α}
    {P : MachineState → α → ExecCost → Prop}
    (hs : ColdSteps g k cyc g') (hle : 21 * k ≤ m)
    (hp : ∀ c : ExecCost, c.steps ≤ 21 * k → c.cycles ≤ 20 * k + cyc → c.blocks = 0 → c.calls = 0 → P g' v c) :
    HybRun g (pure v) m P :=
  (HybRun.of_cold_steps_val hs v).conseq hle fun _ _ c ⟨hu, hv, hs', hc', hbl, hca⟩ _ => by
    subst hu hv; exact hp c hs' hc' hbl hca

theorem hsbind {g : MachineState} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {m₁ m₂ m : Nat} {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h1 : HybRun g p m₁ P) (h2 : ∀ u a c₁, P u a c₁ → c₁.steps ≤ m₁ → HybRun u (f a) m₂ (fun v b c₂ => Q v b (c₁.add c₂)))
    (hle : m₁ + m₂ ≤ m) : HybRun g (p >>= f) m Q :=
  (h1.bind_flat h2).conseq hle fun _ _ _ h _ => h

end ShrincsGolfCandidate.S2769.Machine.SgNatWrap
