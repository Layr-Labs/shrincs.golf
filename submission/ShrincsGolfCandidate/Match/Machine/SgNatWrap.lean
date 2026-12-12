import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

/-!
# Hybrid VM Wrappers for All Native Hot Routines (`SgNatWrap.lean`)

Provides `HybRun` call wrappers for all standard hot native routines in `emuSignImage`:
- `hyb_leaf_pos`, `hyb_mulmod`, `hyb_poly_at`, `hyb_divmod_128_64`, `hyb_hout_nodem`, `hyb_hout_node_c1`;
- `hyb_hash_merge_m_buf`, `hyb_hash64_go`, `hyb_run_fold_low`, `hyb_run_fold_high`, `hyb_run_chain`;
- `hyb_ms_search_3`, `hyb_ms_search_u`, `hyb_ms_search_uf` (with `PC_NAT = 70`!).
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgNatWrap

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM)
open ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.Sr.UO
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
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
    (hs0 : h_nat.getReg .x8 = 0xdfe000#64) (hs1 : h_nat.getReg .x9 = SG_VM_REGS)
    (hs4 : h_nat.getReg .x20 = SG_PC_HANDLERS_BASE) :
    h_ret.getReg .x8 = 0xdfe000#64 ∧ h_ret.getReg .x9 = SG_VM_REGS ∧
    h_ret.getReg .x20 = SG_PC_HANDLERS_BASE :=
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
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO at hlo ⊢; omega)
  exact ⟨(hmem a (Or.inl (by unfold VM_LO at hlo ⊢; omega))).trans hnd.1,
         (hmem (a + 8#64) (hsf 8 (by omega))).trans hnd.2.1,
         (hmem (a + 16#64) (hsf 16 (by omega))).trans hnd.2.2⟩

def maxH : Tr → Nat → Nat
  | .tip _, i => i
  | .join _ _ l r, i => max (maxH l (2 * i)) (maxH r (2 * i + 1))

theorem maxH_ge : ∀ (t : Tr) (i : Nat), i ≤ maxH t i
  | .tip _, _ => le_rfl
  | .join _ _ l _, i => Nat.le_trans (by omega) (Nat.le_trans (maxH_ge l (2 * i)) (Nat.le_max_left _ _))

theorem maxH_ht : ∀ l < 4, maxH (htShape l) 1 < 4 * tip0 l := by decide +kernel
theorem maxH_fts : ∀ u, 4 ≤ u → u ≤ 6 → maxH (ftsShape u) 1 < 4 * tip0 u := by
  intro u h1 h2; interval_cases u <;> decide +kernel

theorem vtAt_safe_lift {s t : MachineState} {heap : Word} {lim : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hhi : heap.toNat + 32 * lim ≤ VM_LO) :
    ∀ {tr : Tr} {x : VT} {i : Nat}, Fit tr x → maxH tr i < lim → VTAt s heap x i → VTAt t heap x i
  | .tip _, .low v n, i, _, hmax, ⟨hnd, hword⟩ => by
    simp only [maxH] at hmax
    have h1 : (heap + BitVec.ofNat 64 (32 * i)).toNat + 24 ≤ VM_LO := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega
    have h2 : SafeWord (heap + BitVec.ofNat 64 (32 * i + 24)) := Or.inl (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega)
    exact ⟨nodeAt_safe_lift hmem h1 hnd, (hmem _ h2).trans hword⟩
  | .join b n l r, .up v x y, i, ⟨_, hfl, hfr⟩, hmax, ⟨hnd, hvx, hvy⟩ => by
    have hi : i ≤ maxH (.join b n l r) i := maxH_ge (.join b n l r) i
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

/-! ### Pure hot native call wrappers (`leaf_pos`, `mulmod`, `poly_at`, `divmod_128_64`, `hout_nodem`) -/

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
  exact (HybRun.of_cold_steps hst).conseq (by decide) fun u _ c ⟨hu, hst', hcy', hb, hc⟩ _ => by
    subst hu; exact ⟨by omega, hb, hc, r10, r11, hret⟩

theorem hyb_mulmod (g : MachineState) (hpc : g.pc = SG_PC_mulmod)
    (acc x c : Nat) (hacc : acc < P_F) (hx : x ≤ 2 ^ 32) (hcP : c < P_F) (hcx : x = 2 ^ 32 → c < 2 ^ 32)
    (ha : NatRegs g .x10 .x11 .x12 acc) (h13 : g.getReg .x13 = BitVec.ofNat 64 x) (hcr : NatRegs g .x14 .x15 .x16 c) :
    HybRun g (pure ()) 110 (fun u _ cst =>
      cst.cycles ≤ 134 ∧ cst.blocks = 0 ∧ cst.calls = 0 ∧
      NatRegs u .x10 .x11 .x12 ((acc * x + c) % P_F) ∧
      u.getReg .x17 = BitVec.ofNat 64 ((acc * x + c) / P_F) ∧
      Ret g u callerClob []) :=
  HybRun.of_nat_steps (idx := 789) (npc := NAT_PC_mulmod) (k := 50) (cyc := 74)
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
        ⟨by simp [ExecCost.add]; omega, rfl, rfl,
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
      Ret g u S2769.Machine.divmod128Clob []) := by
  obtain ⟨u, k, cyc, hk, _, hcs, hpc_r, r10, r11, r12, hreg_p, hmem_p⟩ :=
    divmod128_64_cold g hpc lo hi d hd0 hd ha0 ha1 ha2
  exact (HybRun.of_cold_steps hcs).conseq (by omega) fun u' _ c ⟨hu, _, hcy, hbl, hca⟩ _ => by
    subst hu
    exact ⟨by omega, hbl, hca, r10, r11, r12, hpc_r, hreg_p, fun a _ => hmem_p a⟩

theorem hyb_poly_at (g : MachineState) (hpc : g.pc = SG_PC_poly_at)
    (x : Nat) (a : Word) (cs : List Nat) (hx : x < 2 ^ 32) (ha : CBuf a) (hcs : CoefAt g a cs)
    (hsp : StackOK g 32) (hsafe : (g.getReg .x2).toNat ≤ VM_LO ∨ VM_HI ≤ (g.getReg .x2).toNat - 32)
    (ha0 : g.getReg .x10 = BitVec.ofNat 64 x) (ha1 : g.getReg .x11 = a) :
    HybRun g (pure ()) 600 (fun u _ c =>
      c.cycles ≤ 820 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      NodeRegs u .x10 .x11 .x12 (BitVec.ofNat 129 (polyAt x cs)) ∧
      Ret g u callerClob [stk g 32]) :=
  HybRun.of_nat_steps (idx := 897) (npc := NAT_PC_poly_at) (k := 540) (cyc := 760)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have ha_lo : a.toNat + 300 < VM_LO := by
        have : a.toNat ≤ 0x4700 := by rcases ha with rfl | rfl | rfl <;> decide
        unfold VM_LO; omega
      have hcs_n : CoefAt h_nat a cs := ⟨hcs.pos, hcs.len, hcs.lt, fun j hj => by
        have hlen := hcs.len
        have h1 : (a + BitVec.ofNat 64 (32 * j)).toNat + 24 ≤ VM_LO := by
          rw [FieldRun.add_nat (by unfold VM_LO at ha_lo; omega)]; unfold VM_LO at ha_lo ⊢; omega
        exact nodeAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) h1 (hcs.mem j hj),
        by rw [show (288#64 : Word) = BitVec.ofNat 64 288 from rfl]
           exact (h_nat_mem_safe hm0 hmem (Or.inl (by rw [FieldRun.add_nat (by unfold VM_LO at ha_lo; omega)]; omega))).trans hcs.last⟩
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      obtain ⟨h_ret, k, cyc, hk, hcyc, st, hn, hret⟩ :=
        polyAt_nat h_nat hnpc x a cs hx ha hcs_n (by rwa [StackOK, hsp_eq]) (by rwa [hsp_eq])
          ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe hret.2.2 (fun r hr => by rw [List.mem_singleton.1 hr]; simp only [stk, hsp_eq]; exact hsafe)
      have hret_g : Ret g (natPostGuest g h_ret) callerClob [stk g 32] := by
        simpa only [stk, hsp_eq] using natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2
      refine ⟨h_ret, k, cyc, hk, hcyc, st, hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨by simp [ExecCost.add]; omega, rfl, rfl,
          ⟨(natPostGuest_getReg_clob (by decide)).trans hn.1,
           (natPostGuest_getReg_clob (by decide)).trans hn.2.1,
           (natPostGuest_getReg_clob (by decide)).trans hn.2.2⟩, hret_g⟩⟩

theorem hyb_hout_nodem (g : MachineState) (hpc : g.pc = SG_PC_hout_nodem)
    (hgp : g.getReg .x3 = 0x1000#64) (ans : BitVec 256)
    (hm0a : g.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8a : g.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16a : g.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    HybRun g (pure ()) 73 (fun u _ c =>
      c.cycles ≤ 76 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = nodeLo0 (S2769.merkleNodeOf ans) ∧
      u.getReg .x11 = nodeLo1 (S2769.merkleNodeOf ans) ∧
      u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (S2769.merkleNodeOf ans)) ∧
      Ret g u houtNodeC1Clob []) :=
  HybRun.of_nat_steps (idx := 774) (npc := NAT_PC_hout_nodem) (k := 13) (cyc := 16)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      obtain ⟨h_ret, st, hpc_r, r10, r11, r12, hreg_p, hmem_p⟩ :=
        S2769.Machine.houtNodeM_spec codeAt_NAT_hout_nodem h_nat hnpc ((hregs .x3 (by decide)).trans hgp) ans
          ((h_nat_mem_safe hm0 hmem (Or.inl (by decide))).trans hm0a)
          ((h_nat_mem_safe hm0 hmem (Or.inl (by decide))).trans hm8a)
          ((h_nat_mem_safe hm0 hmem (Or.inl (by decide))).trans hm16a)
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
      refine ⟨h_ret, 13, 16, le_rfl, le_rfl, st, hpc_ret, r8, r9, r20, fun a _ => hmem_p a, fun ke hke =>
        ⟨by simp [ExecCost.add]; omega, rfl, rfl, (natPostGuest_getReg_clob (by decide)).trans r10,
          (natPostGuest_getReg_clob (by decide)).trans r11,
          (natPostGuest_getReg_clob (by decide)).trans r12,
          natPostGuest_ret hm0 hregs hmem hreg_p (fun a _ => hmem_p a)⟩⟩

/-! ### Hash-bearing hot native call wrappers (`hash_merge_m`, `hash64_go`, `run_chain`, `run_fold`, `ms_search`) -/

theorem hyb_hash_merge_m_buf (g : MachineState) (hpc : g.pc = SG_PC_hash_merge_m)
    (hgp : g.getReg .x3 = 0x1000#64)
    (kind layer word1 idx1 idx2 : Nat) (l r : Node)
    (ha0 : g.getReg .x10 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha1 : g.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : g.getReg .x12 = nodeLo0 l) (ha3 : g.getReg .x13 = nodeLo1 l) (ha4 : g.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : g.getReg .x15 = nodeLo0 r) (ha6 : g.getReg .x16 = nodeLo1 r) (ha7 : g.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 0 [l, r]
    HybRun g (hQuery q) 78 (fun u ans c =>
      Ret g u hashMergeMClob hashBufRange ∧
      u.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
      u.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      u.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
      u.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
      c.cycles ≤ 77 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
  HybRun.of_nat_sim (idx := 756) (npc := NAT_PC_hash_merge_m) (m := 18)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hrun := S2769.Machine.hashMergeM_spec_buf codeAt_NAT_hash_merge_m h_nat hnpc ((hregs .x3 (by decide)).trans hgp)
        kind layer word1 idx1 idx2 l r
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
        ((hregs .x12 (by decide)).trans ha2) ((hregs .x13 (by decide)).trans ha3) ((hregs .x14 (by decide)).trans ha4)
        ((hregs .x15 (by decide)).trans ha5) ((hregs .x16 (by decide)).trans ha6) ((hregs .x17 (by decide)).trans ha7)
      refine hrun.conseq le_rfl fun h_ret ans c ⟨hpc_r, hw0, hw1, hw2, hw3, hreg_p, hmem_p, hc⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe hmem_p (fun rng hr => by
        simp only [hashBufRange, List.mem_singleton] at hr; rw [hr]; left; unfold VM_LO; decide)
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨natPostGuest_ret hm0 hregs hmem hreg_p hmem_p,
          (natPostGuest_getMem_safe (Or.inl (by decide))).trans hw0,
          (natPostGuest_getMem_safe (Or.inl (by decide))).trans hw1,
          (natPostGuest_getMem_safe (Or.inl (by decide))).trans hw2,
          (natPostGuest_getMem_safe (Or.inl (by decide))).trans hw3,
          by simp [hc, ExecCost.add]; omega, by simp [hc, ExecCost.add], by simp [hc, ExecCost.add]⟩⟩

theorem hyb_hash64_go (g : MachineState) (hpc : g.pc = SG_PC_hash_merge_m + BitVec.ofNat 64 (4 * 12))
    (hgp : g.getReg .x3 = 0x1000#64) (ws : Nat → Word)
    (hbuf : ∀ j < 8, g.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = ws j) :
    HybRun g (hQuery (mkQuery 1 le_rfl ws)) 66 (fun u ans c =>
      Ret g u S2769.Machine.hash64GoClob [(0x1040, 0x1060)] ∧
      u.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
      u.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      u.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
      u.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
      c.cycles ≤ 65 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
  HybRun.of_nat_sim (idx := 768) (npc := NAT_PC_hash_merge_m + 48#64) (m := 6)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hbuf_n : ∀ j < 8, h_nat.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) = ws j := fun j hj => by
        have hsf : SafeWord (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) := Or.inl (by
          simp only [show ADDR_HBUF = 0x1000#64 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega)
        exact (h_nat_mem_safe hm0 hmem hsf).trans (hbuf j hj)
      have hrun := S2769.Machine.hash64Go_spec codeAt_NAT_hash_merge_m h_nat (hnpc.trans (by decide))
        ((hregs .x3 (by decide)).trans hgp) ws hbuf_n
      refine hrun.conseq le_rfl fun h_ret ans c ⟨hpc_r, _, _, _, _, hw0, hw1, hw2, hw3, hreg_p, hmem_p, hc⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe hmem_p (fun rng hr => by rw [List.mem_singleton.1 hr]; left; unfold VM_LO; decide)
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨natPostGuest_ret hm0 hregs hmem hreg_p hmem_p,
          (natPostGuest_getMem_safe (Or.inl (by decide))).trans hw0,
          (natPostGuest_getMem_safe (Or.inl (by decide))).trans hw1,
          (natPostGuest_getMem_safe (Or.inl (by decide))).trans hw2,
          (natPostGuest_getMem_safe (Or.inl (by decide))).trans hw3,
          by simp [hc, ExecCost.add]; omega, by simp [hc, ExecCost.add], by simp [hc, ExecCost.add]⟩⟩

theorem hyb_run_chain (g : MachineState) (hpc : g.pc = SG_PC_run_chain)
    (kind layer idx1 idx2 word1 start steps : Nat) (useStep1 : Bool) (nd : Node)
    (hbound : start + steps < 128)
    (ha0 : g.getReg .x10 = nodeLo0 nd) (ha1 : g.getReg .x11 = nodeLo1 nd) (ha2 : g.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3 : g.getReg .x13 = packHdr0 0 kind layer idx1 idx2 0 0) (ha4 : g.getReg .x14 = BitVec.ofNat 64 word1)
    (ha5 : g.getReg .x15 = BitVec.ofNat 64 start) (ha6 : g.getReg .x16 = BitVec.ofNat 64 steps)
    (ha7 : g.getReg .x17 = if useStep1 then 1#64 else 0#64) (hgp : g.getReg .x3 = 0x1000#64) :
    HybRun g (S2769.Machine.chainIdeal kind layer idx1 idx2 word1 useStep1 start steps nd) (42 + (26 + 21 * steps) + 18) (fun u res c =>
      Ret g u S2769.Machine.runChainClob hashBufRange ∧
      u.getReg .x10 = nodeLo0 res ∧ u.getReg .x11 = nodeLo1 res ∧ u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
      c.cycles ≤ 60 + 26 + (23 + ORACLE_QUERY_RISCV_CYCLES) * steps ∧ c.blocks = steps ∧ c.calls = steps) :=
  HybRun.of_nat_sim (idx := 2050) (npc := NAT_PC_run_chain) (m := 26 + 21 * steps)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hrun := S2769.Machine.runChain_spec codeAt_NAT_run_chain h_nat hnpc ((hregs .x3 (by decide)).trans hgp)
        kind layer idx1 idx2 word1 start steps useStep1 nd hbound
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
        ((hregs .x13 (by decide)).trans ha3) ((hregs .x14 (by decide)).trans ha4) ((hregs .x15 (by decide)).trans ha5)
        ((hregs .x16 (by decide)).trans ha6) ((hregs .x17 (by decide)).trans ha7)
      refine hrun.conseq le_rfl fun h_ret res c ⟨hpc_r, r10, r11, r12, hreg_p, hmem_p, _, hc_cyc, hc_bl, hc_ca⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hpc_r.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hreg_p (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe hmem_p (fun rng hr => by
        simp only [hashBufRange, List.mem_singleton] at hr; rw [hr]; left; unfold VM_LO; decide)
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨natPostGuest_ret hm0 hregs hmem hreg_p hmem_p,
          (natPostGuest_getReg_clob (by decide)).trans r10,
          (natPostGuest_getReg_clob (by decide)).trans r11,
          (natPostGuest_getReg_clob (by decide)).trans r12,
          by simp [ExecCost.add]; omega, by simp [ExecCost.add, hc_bl], by simp [ExecCost.add, hc_ca]⟩⟩

theorem hyb_run_fold_low (g : MachineState) (hpc : g.pc = SG_PC_run_fold) (hgp : g.getReg .x3 = 0x1000#64)
    (l tree lf c st n : Nat) (x : Node) (hl : l < 4) (hc_lt : c < foldA l) (hb : st + n < 128)
    (hargs : ChainArgs g l tree lf c st n x) :
    HybRun g (htChainM l tree lf c st n x) (42 + (31 + 21 * n) + 18) (fun u y cst =>
      NodeRegs u .x10 .x11 .x12 y ∧
      Ret g u leafClob [(0x1000, 0x1060)] ∧
      Cost cst (60 + 31 + 23 * n) n) :=
  HybRun.of_nat_sim (idx := 1998) (npc := NAT_PC_run_fold) (m := 31 + 21 * n)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hargs_n : ChainArgs h_nat l tree lf c st n x :=
        ⟨⟨(hregs .x10 (by decide)).trans hargs.node.1, (hregs .x11 (by decide)).trans hargs.node.2.1, (hregs .x12 (by decide)).trans hargs.node.2.2⟩,
         (hregs .x13 (by decide)).trans hargs.hdr, (hregs .x14 (by decide)).trans hargs.tree,
         (hregs .x15 (by decide)).trans hargs.st, (hregs .x16 (by decide)).trans hargs.n,
         (hregs .x17 (by decide)).trans hargs.z⟩
      have hrun := runFoldLow_nat h_nat l tree lf c st n x hnpc ((hregs .x3 (by decide)).trans hgp) hl hc_lt hb hargs_n
      refine hrun.conseq le_rfl fun h_ret y cst ⟨hn, hret, hcost⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe hret.2.2 (fun rng hr => by
        simp only [hashBufRange, List.mem_singleton] at hr; rw [hr]; left; unfold VM_LO; decide)
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨⟨(natPostGuest_getReg_clob (by decide)).trans hn.1,
          (natPostGuest_getReg_clob (by decide)).trans hn.2.1,
          (natPostGuest_getReg_clob (by decide)).trans hn.2.2⟩,
         natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2,
         ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩⟩⟩

theorem hyb_run_fold_high (g : MachineState) (hpc : g.pc = SG_PC_run_fold) (hgp : g.getReg .x3 = 0x1000#64)
    (l tree lf c st n : Nat) (x : Node) (es : List Node)
    (hl : l < 4) (hca : foldA l ≤ c) (hcl : c < htL l) (hb : st + n ≤ htW l - 1) (hes_len : es.length = foldA l)
    (hargs : ChainArgs g l tree lf c st n x)
    (hpre : if c = foldA l then EndsIn g l es else PairBlk g l tree es) :
    HybRun g (foldChainM l tree lf c es st n x) (42 + (foldC l c + 26 * n) + 18) (fun u y cst =>
      NodeRegs u .x10 .x11 .x12 y ∧
      Ret g u leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧
      PairBlk u l tree es ∧
      Cost cst (60 + foldC l c + 28 * n) n) :=
  HybRun.of_nat_sim (idx := 1998) (npc := NAT_PC_run_fold) (m := foldC l c + 26 * n)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hargs_n : ChainArgs h_nat l tree lf c st n x :=
        ⟨⟨(hregs .x10 (by decide)).trans hargs.node.1, (hregs .x11 (by decide)).trans hargs.node.2.1, (hregs .x12 (by decide)).trans hargs.node.2.2⟩,
         (hregs .x13 (by decide)).trans hargs.hdr, (hregs .x14 (by decide)).trans hargs.tree,
         (hregs .x15 (by decide)).trans hargs.st, (hregs .x16 (by decide)).trans hargs.n,
         (hregs .x17 (by decide)).trans hargs.z⟩
      have hfm : foldM l ≤ 10 := by interval_cases l <;> decide
      have hpre_n : if c = foldA l then EndsIn h_nat l es else PairBlk h_nat l tree es := by
        split_ifs with hceq
        · rw [if_pos hceq] at hpre
          exact ⟨fun i hi =>
            ⟨(h_nat_mem_safe hm0 hmem (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hpre.mem i hi).1,
             (h_nat_mem_safe hm0 hmem (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hpre.mem i hi).2⟩,
            (hregs .x24 (by decide)).trans hpre.hi⟩
        · rw [if_neg hceq] at hpre
          intro p hp
          have hpa : pairA p ≤ 0x3a80 := by unfold pairA; omega
          have hsf : ∀ o ≤ 64, SafeWord (BitVec.ofNat 64 (pairA p + o)) := fun o ho => Or.inl (by
            rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)
          obtain ⟨p0, p16, p40, p48, p56, p64⟩ := hpre p hp
          exact ⟨(h_nat_mem_safe hm0 hmem (by simpa using hsf 0 (by omega))).trans p0,
                 (h_nat_mem_safe hm0 hmem (hsf 16 (by omega))).trans p16,
                 (h_nat_mem_safe hm0 hmem (hsf 40 (by omega))).trans p40,
                 (h_nat_mem_safe hm0 hmem (hsf 48 (by omega))).trans p48,
                 (h_nat_mem_safe hm0 hmem (hsf 56 (by omega))).trans p56,
                 (h_nat_mem_safe hm0 hmem (hsf 64 (by omega))).trans p64⟩
      have hrun := runFoldHigh_nat h_nat l tree lf c st n x es hnpc ((hregs .x3 (by decide)).trans hgp) hl hca hcl hb hes_len hargs_n hpre_n
      refine hrun.conseq le_rfl fun h_ret y cst ⟨hn, hpb, hret, hcost⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe hret.2.2 (fun rng hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> (left; unfold VM_LO; decide))
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨⟨(natPostGuest_getReg_clob (by decide)).trans hn.1,
          (natPostGuest_getReg_clob (by decide)).trans hn.2.1,
          (natPostGuest_getReg_clob (by decide)).trans hn.2.2⟩,
         natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2,
         fun p hp => by
           have hpa : pairA p ≤ 0x3a80 := by unfold pairA; omega
           have hsf : ∀ o ≤ 64, SafeWord (BitVec.ofNat 64 (pairA p + o)) := fun o ho => Or.inl (by
             rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)
           obtain ⟨p0, p16, p40, p48, p56, p64⟩ := hpb p hp
           exact ⟨(natPostGuest_getMem_safe (by simpa using hsf 0 (by omega))).trans p0,
                  (natPostGuest_getMem_safe (hsf 16 (by omega))).trans p16,
                  (natPostGuest_getMem_safe (hsf 40 (by omega))).trans p40,
                  (natPostGuest_getMem_safe (hsf 48 (by omega))).trans p48,
                  (natPostGuest_getMem_safe (hsf 56 (by omega))).trans p56,
                  (natPostGuest_getMem_safe (hsf 64 (by omega))).trans p64⟩,
         ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩⟩⟩

theorem hyb_ms_search_3 (g : MachineState) (c : Ctx) (t : Tr) (H k w : Nat) (tab heap : Word)
    (hpc : g.pc = SG_PC_ms_search) (hgp : g.getReg .x3 = 0x1000#64) (hcase : MsCase c t H k w) (hk : k = 3)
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
  HybRun.of_nat_sim (idx := 191) (npc := NAT_PC_SG_ms_search) (m := msCyc k + t.hard)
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
      have hrun := ms_spec_nat h_nat c t H k w tab heap hnpc ((hregs .x3 (by decide)).trans hgp) hcase hk htab_n ht8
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
        simpa only [stk, hsp_eq] using natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2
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
    (hpc : g.pc = SG_PC_ms_search) (hgp : g.getReg .x3 = 0x1000#64) (hl : l < 3) (htr : tree < 2 ^ 64)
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
  HybRun.of_nat_sim_raw (idx := 191) (npc := NAT_PC_SG_ms_search) (m := msCyc l + PC_NAT * mTop l + (mTop l + (htShape l).hard))
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hst_n : StackMS h_nat 192 := by rwa [StackMS, hsp_eq]
      have hst_hi : VM_HI ≤ (g.getReg .x2).toNat - 192 := by have := hst.2.1; unfold VM_HI; omega
      have hms : MS_STATE = 0x110000 := rfl
      have hmb : MEMORY_BYTES = 2 ^ 24 := rfl
      have hsf_ub : ∀ o < 0xc0, SafeWord (ubA o) := fun o ho => Or.inl (by
        unfold ubA ADDR_UB VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      have hub_n : UBAt h_nat l tr lf cr m := {
        hdr := (h_nat_mem_safe hm0 hmem (hsf_ub 0 (by decide))).trans hub.hdr
        tree := (h_nat_mem_safe hm0 hmem (hsf_ub 8 (by decide))).trans hub.tree
        z0 := (h_nat_mem_safe hm0 hmem (hsf_ub 48 (by decide))).trans hub.z0
        z1 := (h_nat_mem_safe hm0 hmem (hsf_ub 56 (by decide))).trans hub.z1
        carry := (h_nat_mem_safe hm0 hmem (hsf_ub 96 (by decide))).trans hub.carry
        row := (h_nat_mem_safe hm0 hmem (hsf_ub 104 (by decide))).trans hub.row
        offers := (h_nat_mem_safe hm0 hmem (hsf_ub 112 (by decide))).trans hub.offers
        refused := (h_nat_mem_safe hm0 hmem (hsf_ub 120 (by decide))).trans hub.refused
        state := (h_nat_mem_safe hm0 hmem (hsf_ub 144 (by decide))).trans hub.state }
      have hup_n : UpAt h_nat l m := {
        row := fun i hi => (h_nat_mem_safe hm0 hmem (Or.inr (by
          have := hup.lo; have := hup.hi
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_HI at hst_hi ⊢; simp only [Nat.reducePow]; omega))).trans (hup.row i hi)
        al := hup.al
        lo := by rw [hsp_eq]; exact hup.lo
        hi := hup.hi
        dp := fun k hk x hx => (h_nat_mem_safe hm0 hmem (Or.inl (by
          have hdp_hi : dpA (l + 1) ≤ 0x28000 := by interval_cases l <;> decide
          have hv_hi : htV (l + 1) ≤ 444 := by interval_cases l <;> decide
          rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hup.dp k hk x hx) }
      have htab_n : MsTabAt h_nat tab l := fun i hi =>
        (h_nat_mem_safe hm0 hmem (Or.inr (by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_HI at hst_hi ⊢; simp only [Nat.reducePow]; omega))).trans (htab i hi)
      have hin_n : ∀ i, tip0 l ≤ i → i < 2 * tip0 l →
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i)) (msLv (htCtx l tree nds) (htHeight l) i).1 ∧
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx l tree nds) (htHeight l) i).2 := by
        intro i hi1 hi2
        obtain ⟨n1, n2⟩ := hin i hi1 hi2
        exact ⟨nodeAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega) n1,
               nodeAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega) n2⟩
      have huops_n : UopsAt h_nat := fun i u hi hu => (hmem _).trans (hm0.uopsH i u hi hu)
      have hcb0_n : h_nat.getMem SG_CB_REGS = 0#64 := (hmem _).trans hm0.cbZeroH
      have hrun := msU h_nat l tree tr lf cr nds m tab heap hnpc ((hregs .x3 (by decide)).trans hgp) hl htr htr2 hlf hcr
        hub_n hup_n htab_n ht8 (by rwa [hsp_eq]) hthi hh32 hhlo hhhi hin_n hst_n huops_n hcb0_n
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
      refine hrun.conseq le_rfl fun h_ret r cst ⟨hret, hcost, hres⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hte : MS_TAB_END = 0xdd3000 := rfl; have hub_a : ADDR_UB = 0x4900 := rfl
      have hvm_lt : ∀ a : Word, 0xe00000 ≤ a.toNat → a.toNat < 0xe08208 → h_ret.getMem a = h_nat.getMem a := fun a h1 h2 =>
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
        ⟨(natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2).1,
         (natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2).2.1, hret_mem_safe⟩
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
    (hpc : g.pc = SG_PC_ms_search) (hgp : g.getReg .x3 = 0x1000#64) (hu4 : 4 ≤ u) (hu6 : u ≤ 6) (hpos : pos < 2 ^ 40)
    (htr : tr < 2 ^ 64) (hlf : lf < htN 0) (hcr : cr < htCarryT 0)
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
  HybRun.of_nat_sim_raw (idx := 191) (npc := NAT_PC_SG_ms_search) (m := msCyc 4 + PC_NAT * mTop 4 + (mTop 4 + (ftsShape u).hard))
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hst_n : StackMS h_nat 192 := by rwa [StackMS, hsp_eq]
      have hst_hi : VM_HI ≤ (g.getReg .x2).toNat - 192 := by have := hst.2.1; unfold VM_HI; omega
      have hms : MS_STATE = 0x110000 := rfl
      have hmb : MEMORY_BYTES = 2 ^ 24 := rfl
      have hsf_ub : ∀ o < 0xc0, SafeWord (ubA o) := fun o ho => Or.inl (by
        unfold ubA ADDR_UB VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      have hub_n : UBFAt h_nat tr lf cr m := {
        hdr := (h_nat_mem_safe hm0 hmem (hsf_ub 0 (by decide))).trans hub.hdr
        tree := (h_nat_mem_safe hm0 hmem (hsf_ub 8 (by decide))).trans hub.tree
        z0 := (h_nat_mem_safe hm0 hmem (hsf_ub 48 (by decide))).trans hub.z0
        z1 := (h_nat_mem_safe hm0 hmem (hsf_ub 56 (by decide))).trans hub.z1
        carry := (h_nat_mem_safe hm0 hmem (hsf_ub 96 (by decide))).trans hub.carry
        row := (h_nat_mem_safe hm0 hmem (hsf_ub 104 (by decide))).trans hub.row
        offers := (h_nat_mem_safe hm0 hmem (hsf_ub 112 (by decide))).trans hub.offers
        refused := (h_nat_mem_safe hm0 hmem (hsf_ub 120 (by decide))).trans hub.refused
        state := (h_nat_mem_safe hm0 hmem (hsf_ub 144 (by decide))).trans hub.state }
      have hup_n : Up0At h_nat m := {
        row := fun i hi => (h_nat_mem_safe hm0 hmem (Or.inr (by
          have := hup.lo; have := hup.hi
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_HI at hst_hi ⊢; simp only [Nat.reducePow]; omega))).trans (hup.row i hi)
        al := hup.al
        lo := by rw [hsp_eq]; exact hup.lo
        hi := hup.hi
        dp := fun k hk x hx => (h_nat_mem_safe hm0 hmem (Or.inl (by
          have hdp_hi : dpA 0 ≤ 0x28000 := by decide
          have hv_hi : htV 0 ≤ 444 := by decide
          rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hup.dp k hk x hx) }
      have htab_n : MsTabAt h_nat tab u := fun i hi =>
        (h_nat_mem_safe hm0 hmem (Or.inr (by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_HI at hst_hi ⊢; simp only [Nat.reducePow]; omega))).trans (htab i hi)
      have hin_n : ∀ i, tip0 u ≤ i → i < 2 * tip0 u →
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i)) (msLv (ftsCtx pos tops) u i).1 ∧
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (ftsCtx pos tops) u i).2 := by
        intro i hi1 hi2
        obtain ⟨n1, n2⟩ := hin i hi1 hi2
        exact ⟨nodeAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega) n1,
               nodeAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega) n2⟩
      have huops_n : UopsAt h_nat := fun i u hi hu => (hmem _).trans (hm0.uopsH i u hi hu)
      have hcb0_n : h_nat.getMem SG_CB_REGS = 0#64 := (hmem _).trans hm0.cbZeroH
      have hrun := msUF h_nat pos tr lf cr u tops m tab heap hnpc ((hregs .x3 (by decide)).trans hgp) hu4 hu6 hpos htr hlf hcr
        hub_n hup_n htab_n ht8 (by rwa [hsp_eq]) hthi hh32 hhlo hhhi hin_n hst_n huops_n hcb0_n
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
      refine hrun.conseq le_rfl fun h_ret r cst ⟨hret, hcost, hres⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hte : MS_TAB_END = 0xdd3000 := rfl; have hub_a : ADDR_UB = 0x4900 := rfl
      have hvm_lt : ∀ a : Word, 0xe00000 ≤ a.toNat → a.toNat < 0xe08208 → h_ret.getMem a = h_nat.getMem a := fun a h1 h2 =>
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
        ⟨(natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2).1,
         (natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2).2.1, hret_mem_safe⟩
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


/-! ### Additional native wrappers (`hyb_hash_merge_m`, `hyb_hout_node_chain`) & cold `SgSave.pro_spec_cold` & `HybRun` combinators -/

theorem hyb_hash_merge_m (g : MachineState) (hpc : g.pc = SG_PC_hash_merge_m)
    (hgp : g.getReg .x3 = 0x1000#64)
    (kind layer word1 idx1 idx2 : Nat) (l r : Node)
    (ha0 : g.getReg .x10 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha1 : g.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : g.getReg .x12 = nodeLo0 l) (ha3 : g.getReg .x13 = nodeLo1 l) (ha4 : g.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : g.getReg .x15 = nodeLo0 r) (ha6 : g.getReg .x16 = nodeLo1 r) (ha7 : g.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 0 [l, r]
    HybRun g (hQuery q) 78 (fun u ans c =>
      Ret g u hashMergeMClob hashBufRange ∧
      u.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
      u.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
      u.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
      u.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
      c.cycles ≤ 77 + ORACLE_QUERY_RISCV_CYCLES ∧ c.blocks = 1 ∧ c.calls = 1) :=
  hyb_hash_merge_m_buf g hpc hgp kind layer word1 idx1 idx2 l r ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7

private theorem cold_save_step {s : MachineState} {j : Nat} (hj : j < 13)
    (hpc : s.pc = SG_PC_save + BitVec.ofNat 64 (4 * j))
    (h8 : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + (104 - 8 * j) ≤ MEMORY_BYTES)
    (hsafe : SafeWord (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j))) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = SG_PC_save + BitVec.ofNat 64 (4 * (j + 1)) ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      t.getMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j)) = s.getReg (SgSave.saveReg j) ∧
      (∀ a, a ≠ s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j) → t.getMem a = s.getMem a) := by
  have hcold : ColdPC s.pc := by
    rw [hpc]; exact coldRangeBool_spec (pc := SG_PC_save) (n := 14) (by decide) j (by omega)
  have hcode : ∃ w, CODE_save[j]? = some w ∧
      decodeInstruction w = some (.base (.SD .x2 (SgSave.saveReg j) (BitVec.ofNat 12 (96 - 8 * j)))) := by
    interval_cases j <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨w, hw, hd⟩ := hcode
  have hf : fetch signImage s = some (.base (.SD .x2 (SgSave.saveReg j) (BitVec.ofNat 12 (96 - 8 * j)))) := by
    rw [CodeAt.fetch_at codeAt_SG_save j w hw s hpc, hd]
  have hsx : signExtend12 (BitVec.ofNat 12 (96 - 8 * j)) = BitVec.ofNat 64 (96 - 8 * j) := by
    interval_cases j <;> rfl
  have hv : accessValid (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j)) 8 = true := by
    have hmb : MEMORY_BYTES = 0x1000000 := rfl
    have hadd_n : (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j)).toNat = (s.getReg .x2).toNat + (96 - 8 * j) := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    apply accessValid_of_nat
    · rw [hadd_n]; omega
    · rw [hadd_n]; omega
  have hs : ordinaryStep s (.base (.SD .x2 (SgSave.saveReg j) (BitVec.ofNat 12 (96 - 8 * j)))) =
      some ((s.setMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * j)) (s.getReg (SgSave.saveReg j))).setPC (s.pc + 4#64)) := by
    rw [classify_sound (m := .store .d .x2 (SgSave.saveReg j) (signExtend12 (BitVec.ofNat 12 (96 - 8 * j)))) rfl s]
    simp [Micro.exec, StoreKind.write, StoreKind.width, hsx, hv]
  refine ⟨_, PSteps.step hf hs (by change SafeWord (s.getReg .x2 + signExtend12 _); rw [hsx]; exact hsafe) hcold (PSteps.refl _),
    ?_, fun _ => rfl, ?_, fun a ha => ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1; exact (bv_ofNat_add (4 * j) 4).trans (congrArg _ (by omega))
  · simp [MachineState.setPC, MachineState.setMem, MachineState.getMem]
  · simp [MachineState.setPC, MachineState.setMem, MachineState.getMem, ha]

private theorem cold_save_loop : ∀ k j, j + k = 13 → ∀ s : MachineState,
    s.pc = SG_PC_save + BitVec.ofNat 64 (4 * j) →
    (s.getReg .x2).toNat % 8 = 0 → (s.getReg .x2).toNat + (104 - 8 * j) ≤ MEMORY_BYTES →
    (∀ i, j ≤ i → i < 13 → SafeWord (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i))) →
    ∃ t, ColdSteps s k k t ∧ t.pc = SG_PC_save + BitVec.ofNat 64 (4 * 13) ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      (∀ i, j ≤ i → i < 13 → t.getMem (s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) = s.getReg (SgSave.saveReg i)) ∧
      (∀ a, (∀ i, j ≤ i → i < 13 → a ≠ s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i)) → t.getMem a = s.getMem a) := by
  intro k; induction k with
  | zero => intro j hj s hpc _ _ _; obtain rfl : j = 13 := by omega
            exact ⟨s, PSteps.refl s, hpc, fun _ => rfl, fun _ h1 h2 => False.elim (by omega), fun _ _ => rfl⟩
  | succ k ih =>
    intro j hj s hpc h8 hhi hsf
    obtain ⟨u, st1, upc, ur, um1, umo⟩ := cold_save_step (by omega) hpc h8 hhi (hsf j le_rfl (by omega))
    obtain ⟨t, st2, tpc, tr, tm1, tmo⟩ := ih (j + 1) (by omega) u upc (by rw [ur]; exact h8) (by rw [ur]; omega)
      (fun i h1 h2 => by rw [ur]; exact hsf i (by omega) h2)
    refine ⟨t, PSteps.of_eq (st1.trans st2) (by omega) (by omega), tpc, fun r => (tr r).trans (ur r), fun i hi1 hi2 => ?_, fun a ha => ?_⟩
    · by_cases hje : i = j
      · subst hje
        have hne : ∀ i', i + 1 ≤ i' → i' < 13 → s.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i) ≠ u.getReg .x2 + BitVec.ofNat 64 (96 - 8 * i') := by
          intro i' h1 h2 heq; rw [ur] at heq
          have := congrArg BitVec.toNat heq
          have hmb : MEMORY_BYTES = 0x1000000 := rfl
          rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
          simp only [Nat.reducePow] at this; omega
        rw [tmo _ hne, um1]
      · have := tm1 i (by omega) hi2; rw [ur] at this; exact this.trans (ur _)
    · rw [tmo a (fun i h1 h2 => by rw [ur]; exact ha i (by omega) h2), umo a (ha j le_rfl (by omega))]

theorem pro_spec_cold {B : Word} {code : List (BitVec 32)} (hc : CodeAt signImage B code)
    (hB0 : ColdPC B) (hB1 : ColdPC (B + 4#64))
    (j : Nat) (hj : j ≤ 12) (immN : BitVec 12) (offJ : BitVec 21)
    (hw0 : ∃ w, code[0]? = some w ∧ decodeInstruction w = some (.base (.ADDI .x2 .x2 immN)))
    (hw1 : ∃ w, code[1]? = some w ∧ decodeInstruction w = some (.base (.JAL .x29 offJ)))
    (htgt : B + BitVec.ofNat 64 (4 * 1) + signExtend21 offJ = SG_PC_save + BitVec.ofNat 64 (4 * j))
    (s : MachineState) (hpc : s.pc = B) (F : Nat)
    (hF : s.getReg .x2 + signExtend12 immN = BitVec.ofNat 64 F) (hF8 : F % 8 = 0) (hFhi : F + (104 - 8 * j) ≤ MEMORY_BYTES)
    (hFsafe : ∀ i, j ≤ i → i < 13 → SafeWord (BitVec.ofNat 64 (F + (96 - 8 * i)))) :
    ∃ t, ColdSteps s (16 - j) (16 - j) t ∧
      t.pc = B + BitVec.ofNat 64 (4 * 2) ∧
      t.getReg .x2 = BitVec.ofNat 64 F ∧
      (∀ r, r ≠ .x2 → r ≠ .x29 → t.getReg r = s.getReg r) ∧
      (∀ i, j ≤ i → i < 13 → t.getMem (BitVec.ofNat 64 (F + (96 - 8 * i))) = s.getReg (SgSave.saveReg i)) ∧
      (∀ a, (∀ i, j ≤ i → i < 13 → a ≠ BitVec.ofNat 64 (F + (96 - 8 * i))) → t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  obtain ⟨w0, hw0, hd0⟩ := hw0
  obtain ⟨w1, hw1, hd1⟩ := hw1
  have hf0 : fetch signImage s = some (.base (.ADDI .x2 .x2 immN)) := by
    rw [CodeAt.fetch_at hc 0 w0 hw0 s (by rw [hpc]; simp), hd0]
  have hs0 : ordinaryStep s (.base (.ADDI .x2 .x2 immN)) =
      some ((s.setReg .x2 (s.getReg .x2 + signExtend12 immN)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  have hst0 : ColdSteps s 1 1 ((s.setReg .x2 (s.getReg .x2 + signExtend12 immN)).setPC (s.pc + 4#64)) :=
    PSteps.step hf0 hs0 trivial (hpc ▸ hB0) (PSteps.refl _)
  set s1 := (s.setReg .x2 (s.getReg .x2 + signExtend12 immN)).setPC (s.pc + 4#64) with hs1
  have hs1pc : s1.pc = B + BitVec.ofNat 64 (4 * 1) := by change s.pc + 4#64 = _; rw [hpc]
  have hs1r : ∀ r, r ≠ .x2 → s1.getReg r = s.getReg r := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs1sp : s1.getReg .x2 = BitVec.ofNat 64 F := by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hF]
  have hf1 : fetch signImage s1 = some (.base (.JAL .x29 offJ)) := by
    rw [CodeAt.fetch_at hc 1 w1 hw1 s1 hs1pc, hd1]
  have hst1 := PSteps.of_jal (P := ColdPC) hf1 (by rw [hs1pc]; exact hB1)
  set s2 := (s1.setReg .x29 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 offJ) with hs2
  have hs2pc : s2.pc = SG_PC_save + BitVec.ofNat 64 (4 * j) := by
    change s1.pc + signExtend21 offJ = _; rw [hs1pc]; exact htgt
  have hs2r : ∀ r, r ≠ .x29 → s2.getReg r = s1.getReg r := fun r hr => by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hs2t4 : s2.getReg .x29 = B + BitVec.ofNat 64 (4 * 2) := by
    rw [hs2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1pc, BitVec.add_assoc]; rfl
  have hs2sp : s2.getReg .x2 = BitVec.ofNat 64 F := by rw [hs2r _ (by decide), hs1sp]
  have hs2m : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2, MachineState.getMem_setPC, MachineState.getMem_setReg, hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hFn : (BitVec.ofNat 64 F).toNat = F := bv_ofNat_toNat_of_lt (by omega)
  have hadd : ∀ i, BitVec.ofNat 64 F + BitVec.ofNat 64 (96 - 8 * i) = BitVec.ofNat 64 (F + (96 - 8 * i)) := fun i => bv_ofNat_add _ _
  obtain ⟨s3, hstL, hs3pc, hs3r, hs3slot, hs3m⟩ :=
    cold_save_loop (13 - j) j (by omega) s2 hs2pc (by rw [hs2sp, hFn]; exact hF8) (by rw [hs2sp, hFn]; omega)
      (fun i h1 h2 => by rw [hs2sp, hadd]; exact hFsafe i h1 h2)
  have hfjr : fetch signImage s3 = some (.base (.JALR .x0 .x29 0#12)) := by
    rw [CodeAt.fetch_at codeAt_SG_save 13 0x000e8067#32 rfl s3 hs3pc]; rfl
  have hstJ := PSteps.of_jr (P := ColdPC) hfjr (by rw [hs3pc]; exact coldRangeBool_spec (pc := SG_PC_save) (n := 14) (by decide) 13 (by decide))
  have hsave_ne2 : ∀ i < 13, SgSave.saveReg i ≠ .x2 := by intro i hi; interval_cases i <;> decide
  have hsave_ne29 : ∀ i < 13, SgSave.saveReg i ≠ .x29 := by intro i hi; interval_cases i <;> decide
  have hal2 : (B + BitVec.ofNat 64 (4 * 2)) &&& ~~~1#64 = B + BitVec.ofNat 64 (4 * 2) :=
    bv_ret_align hc 2
  refine ⟨s3.setPC (s3.getReg .x29 &&& ~~~1#64), PSteps.of_eq (((hst0.trans hst1).trans hstL).trans hstJ) (by omega) (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · change s3.getReg .x29 &&& ~~~1#64 = _; rw [hs3r, hs2t4]; exact hal2
  · rw [MachineState.getReg_setPC, hs3r, hs2sp]
  · intro r h2 h29; rw [MachineState.getReg_setPC, hs3r, hs2r r h29, hs1r r h2]
  · intro i hi hi'; rw [MachineState.getMem_setPC, ← hadd, ← hs2sp, hs3slot i hi hi', hs2r _ (hsave_ne29 i hi'), hs1r _ (hsave_ne2 i hi')]
  · intro a ha; rw [MachineState.getMem_setPC, hs3m a (fun i hi hi' => by rw [hs2sp, hadd]; exact ha i hi hi'), hs2m]

/-- Drop-in `HybRun` combinators mirroring `srun`, `sdone`, `sbind`. -/
theorem hsrun {g g1 : MachineState} {k cyc m m' : Nat} {α : Type} {ideal : OracleComp HashSpec α}
    {Q : MachineState → α → ExecCost → Prop} (hs : ColdSteps g k cyc g1)
    (hr : HybRun g1 ideal m (fun u a c => ∀ c0 : ExecCost, c0.steps ≤ 29 * k → c0.cycles ≤ 30 * k → c0.blocks = 0 → c0.calls = 0 → Q u a (c0.add c)))
    (hm : 29 * k + m ≤ m') : HybRun g ideal m' Q :=
  (HybRun.steps_then hs hr).conseq hm fun u a c ⟨c0, c', hs0, hc0, hb0, hca0, hq, _, heq⟩ _ => by
    subst heq; exact hq c0 hs0 hc0 hb0 hca0

theorem hsdone {g g' : MachineState} {k cyc m : Nat} {α : Type} {v : α}
    {Q : MachineState → α → ExecCost → Prop} (hs : ColdSteps g k cyc g')
    (hq : ∀ c : ExecCost, c.steps ≤ 29 * k → c.cycles ≤ 30 * k → c.blocks = 0 → c.calls = 0 → Q g' v c)
    (hm : 29 * k ≤ m) : HybRun g (pure v) m Q :=
  (HybRun.of_cold_steps_val hs v).conseq hm fun _ _ c ⟨h1, h2, hs0, hc0, hb0, hca0⟩ _ => by
    subst h1 h2; exact hq c hs0 hc0 hb0 hca0

theorem hsbind {g : MachineState} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    {m₁ m₂ m : Nat} {P : MachineState → α → ExecCost → Prop} {Q : MachineState → β → ExecCost → Prop}
    (h : HybRun g p m₁ P) (hf : ∀ t a c, P t a c → HybRun t (f a) m₂ (fun u b c' => Q u b (c.add c')))
    (hm : m₁ + m₂ ≤ m) : HybRun g (p >>= f) m Q :=
  (h.bind fun t a c hp _ => hf t a c hp).conseq hm fun _ _ _ ⟨_, _, _, _, _, _, hq, _, heq⟩ _ => by
    subst heq; exact hq

end ShrincsGolfCandidate.S2769.Machine.SgNatWrap
