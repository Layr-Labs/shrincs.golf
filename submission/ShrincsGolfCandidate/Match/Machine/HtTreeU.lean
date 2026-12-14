import ShrincsGolfCandidate.Match.Machine.HtSignTools
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.TreeLeaf
import ShrincsGolfCandidate.Match.Machine.HtSignSearch

/-!
# `ht_tree` for trees 0 to 2 (hybrid guest VM calling native `ms_search`)

The leaves are those of `TreeAll.lean`; the joint search also finds the word of the leaf above.
-/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace TreeT

/-- Memory that the leaf loop and the search change (in guest view). -/
def treeUW (F l : Nat) (opn : Nat) : List (Nat × Nat) :=
  uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), opR l (some opn),
    (0x100000 + 64, 0x100000 + 64 * 2 ^ htHeight l), (MS_STATE, MS_TAB_END), (F - 192, F + 112)]

/-- Hybrid bridge for calling native `ms_search` (`MsUSpecNat`) at `SG_PC_ms_search` (`idx 222`). -/
private theorem hyb_ms_u (hMs : MsUSpecNat) (g : MachineState) (l tree tr lf cr : Nat) (nds : List Node)
    (mu tab heap : Word)
    (hpc : g.pc = SG_PC_ms_search) (hl3 : l < 3) (htr : tree < 2 ^ 64) (hrt : tr < 2 ^ 64)
    (hlf : lf < htN (l + 1)) (hcr : cr < htCarryT (l + 1))
    (hub : UBAt g l tr lf cr mu) (hup : UpAt g l mu)
    (htab : MsTabAt g tab l) (ht8 : tab.toNat % 8 = 0) (htlo : (g.getReg .x2).toNat ≤ tab.toNat) (hthi : tab.toNat + 640 ≤ MEMORY_BYTES)
    (hh32 : heap.toNat % 32 = 0) (hhlo : 0x5000 ≤ heap.toNat) (hhhi : heap.toNat + 128 * tip0 l ≤ MS_STATE)
    (htips : ∀ i, tip0 l ≤ i → i < 2 * tip0 l →
      NodeAt g (heap + BitVec.ofNat 64 (64 * i)) (msLv (htCtx l tree nds) (htHeight l) i).1 ∧
      NodeAt g (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx l tree nds) (htHeight l) i).2)
    (hsp : StackMS g 192) (hvm_sp : VM_HI + 192 ≤ (g.getReg .x2).toNat)
    (ha0 : g.getReg .x10 = tab) (ha1 : g.getReg .x11 = heap) (ha2 : g.getReg .x12 = BitVec.ofNat 64 tree) :
    HybRun g (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
      (42 + (msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + (mTop l + (htShape l).hard)) + 18) (fun u r c =>
      Ret g u callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk g 192]) ∧
      Cost c (msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + 60) (mTop l + (htShape l).hard) ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u heap (htShape l) p ∧ WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) :=
  HybRun.of_nat_sim_raw (idx := 222) (npc := NAT_PC_ms_search)
    (m := msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + (mTop l + (htShape l).hard))
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hl : l < 4 := by omega
      have hLu : htL (l + 1) ≤ 22 := by interval_cases l <;> decide
      have htip : tip0 l ≤ 512 := by interval_cases l <;> decide
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hsf_ub : ∀ o < 0xc0, SafeWord (ubA o) := fun o ho => Or.inl (by
        unfold ubA ADDR_UB VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      have hub_n : UBAt h_nat l tr lf cr mu :=
        ⟨(h_nat_mem_safe' hm0 hmem (hsf_ub 0 (by decide))).trans hub.hdr,
         (h_nat_mem_safe' hm0 hmem (hsf_ub 8 (by decide))).trans hub.tree,
         (h_nat_mem_safe' hm0 hmem (hsf_ub 48 (by decide))).trans hub.z0,
         (h_nat_mem_safe' hm0 hmem (hsf_ub 56 (by decide))).trans hub.z1,
         (h_nat_mem_safe' hm0 hmem (hsf_ub 96 (by decide))).trans hub.carry,
         (h_nat_mem_safe' hm0 hmem (hsf_ub 104 (by decide))).trans hub.row,
         (h_nat_mem_safe' hm0 hmem (hsf_ub 112 (by decide))).trans hub.offers,
         (h_nat_mem_safe' hm0 hmem (hsf_ub 120 (by decide))).trans hub.refused,
         (h_nat_mem_safe' hm0 hmem (hsf_ub 144 (by decide))).trans hub.state⟩
      have hup_n : UpAt h_nat l mu :=
        ⟨metaAt_safe' (fun w hw => h_nat_mem_safe' hm0 hmem hw) (by have := hup.lo; omega) hup.hi hup.row,
         hup.al, by rw [hsp_eq]; exact hup.lo, hup.hi,
         fun k hk x hx => (h_nat_mem_safe' hm0 hmem (Or.inl (by
           have hdp_hi : dpA (l + 1) ≤ 0x28000 := by interval_cases l <;> decide
           have hv_hi : htV (l + 1) ≤ 445 := by interval_cases l <;> decide
           rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hup.dp k hk x hx)⟩
      have htab_n := msTabAt_safe' (fun w hw => h_nat_mem_safe' hm0 hmem hw) (by omega) hthi htab
      have hms_lo : MS_STATE ≤ VM_LO := by unfold MS_STATE VM_LO; decide
      have htips_n : ∀ i, tip0 l ≤ i → i < 2 * tip0 l →
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i)) (msLv (htCtx l tree nds) (htHeight l) i).1 ∧
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (htCtx l tree nds) (htHeight l) i).2 := fun i h1 h2 => by
        obtain ⟨g1, g2⟩ := htips i h1 h2
        refine ⟨nodeAt_safe' (fun w hw => h_nat_mem_safe' hm0 hmem hw) ?_ g1,
                nodeAt_safe' (fun w hw => h_nat_mem_safe' hm0 hmem hw) ?_ g2⟩
        · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold MS_STATE at hhhi hms_lo; unfold VM_LO at hms_lo ⊢; omega
        · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold MS_STATE at hhhi hms_lo; unfold VM_LO at hms_lo ⊢; omega
      have huops_n : UopsAt h_nat := fun i u hi hu => (hmem _).trans (hm0.uopsH i u hi hu)
      have hcb0_n : h_nat.getMem SG_CB_REGS = 0#64 := (hmem _).trans hm0.cbZeroH
      have hrun := hMs h_nat l tree tr lf cr nds mu tab heap hnpc hl3 htr hrt hlf hcr hub_n hup_n
        htab_n ht8 (by rwa [hsp_eq]) hthi hh32 hhlo hhhi htips_n
        (by rwa [StackMS, hsp_eq]) (by rwa [hsp_eq]) huops_n hcb0_n
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
      refine hrun.conseq le_rfl fun h_ret r c ⟨hret, hcost, htop⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret' hret.2.1 (by decide) hs0 hs1 hs4
      have hvm_lt : ∀ a : Word, VM_LO ≤ a.toNat → a.toNat < 0xfd8208 → h_ret.getMem a = h_nat.getMem a := fun a hlo hhi => by
        apply hret.2.2 a
        intro rng hr
        have hte : MS_TAB_END = 0xdd3000 := rfl
        have hms : MS_STATE = 0x110000 := rfl
        simp only [uMem, ADDR_UB, stk, hsp_eq,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · left; unfold VM_HI at hvm_sp; omega
      have natExitClob_sub : ∀ r ∈ natExitClob, r ∈ natEntryRegs := by decide
      have hret_g : Ret g (natPostGuest g h_ret) callerClob
          (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk g 192]) := by
        refine ⟨natPostGuest_pc g h_ret, fun r' hr' => ?_, fun a ha => ?_⟩
        · by_cases hcl : r' ∈ natExitClob
          · rw [natPostGuest_getReg_clob hcl, hret.2.1 r' hr', hregs r' (natExitClob_sub r' hcl)]
          · exact natPostGuest_getReg_keep hcl
        · by_cases hsa : SafeWord a
          · rw [natPostGuest_getMem_safe hsa, hret.2.2 a (fun rng hr => ?_), hmem a, hm0.memH a hsa]
            rcases List.mem_cons.mp hr with rfl | hr'
            · rcases hsa with h1 | h2
              · left; unfold VM_LO at h1; omega
              · right; unfold VM_HI at h2; omega
            · exact ha rng (by change rng ∈ uMem ++ _ at hr'; simpa only [stk, hsp_eq] using hr')
          · exact natPostGuest_getMem_unsafe hsa
      refine ⟨natPostGuest g h_ret, hpc_ret, r8, r9, r20, ?_, ?_, ?_, ?_, ?_, ?_, fun ke hke => ?_⟩
      · intro i u hi hu
        rw [hvm_lt _ (by simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_LO; omega)
                     (by simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
            hmem, hm0.uopsH i u hi hu]
      · intro r' hr'
        have hlt32 : sgSlot r' < 32 := by cases r' <;> decide
        rw [hvm_lt _ (by simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_LO; omega)
                     (by simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
            hmem, natPostGuest_getReg_keep hr', hm0.regsH r']
      · intro r' hr'; exact (natPostGuest_getReg_clob hr').symm
      · rw [natPostGuest_pc, natPostGuest_getReg_keep (by decide)]
      · intro a ha; exact (natPostGuest_getMem_safe ha).symm
      · rw [hvm_lt _ (by unfold VM_LO SG_CB_REGS; decide) (by unfold SG_CB_REGS; decide), hmem, hm0.cbZeroH]
      · refine ⟨hret_g, ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩, ?_⟩
        rcases htop_eq : r with _ | ⟨p, a⟩ <;> rw [htop_eq] at htop
        · exact (natPostGuest_getReg_clob (by decide)).trans htop
        · exact ⟨(natPostGuest_getReg_clob (by decide)).trans htop.1,
            pairAt_safe' (fun w hw => natPostGuest_getMem_safe hw)
              (by unfold MS_STATE at hhhi hms_lo; unfold VM_LO at hms_lo ⊢; omega) (maxHT_ht l hl) htop.2.1,
            wdigs_safe' (fun w hw => natPostGuest_getMem_safe hw) hLu htop.2.2⟩

theorem treeU_run (hMs : MsUSpecNat) {s : MachineState} {F l tree M tr lf cr opn : Nat} {pr op mu tab : Word} {seed : BitVec 128} {pre : Option Pre} {ds : List Nat}
    (C : TreeCtx s F l tree 0x100000 M pr op seed pre (some opn) ds) (hl3 : l < 3) (hFs : MS_TAB_END + 192 ≤ F) (hFvm : VM_HI + 192 ≤ F)
    (htr : tree < 2 ^ 64) (hrt : tr < 2 ^ 64) (hlf : lf < htN (l + 1))
    (hcr : cr < htCarryT (l + 1)) (hub : UBAt s l tr lf cr mu) (hup : UpAt s l mu)
    (hpc : s.pc = SG_PC_ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112)) (htab : MsTabAt s tab l) (ht8 : tab.toNat % 8 = 0) (htlo : F + 112 ≤ tab.toNat)
    (hthi : tab.toNat + 640 ≤ MEMORY_BYTES) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 0x100000) (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) (ha6 : s.getReg .x16 = tab) :
    HybRun s (htTreeU fullUP seed l tree pre ds tr lf cr) (trCycHyb l + msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + (trBl l + mTop l)) (fun t r c =>
      Ret s t callerClob (treeUW F l opn) ∧
      Cost c (trCycHyb l + msCyc l + MS_CB_EXTRA + PC_NAT * mTop l) (trBl l + mTop l) ∧ LeavesAt t (BitVec.ofNat 64 0x100000) l r.nds ∧
      (∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD opn []).getD c 0)) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 0x100000) (htShape l) p ∧ WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) := by
  obtain ⟨H, hHdef⟩ : ∃ H, H = 0x100000 := ⟨_, rfl⟩
  rw [← hHdef] at C ha2 ⊢
  obtain ⟨n1, n2, n3⟩ := tree_nums C.hl
  have hF := C.Flo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hvmhi : VM_HI = 0xfe0000 := rfl
  have hoR := opR_bd C.hl (some opn)
  simp only [MS_TAB_END] at hFs
  obtain ⟨Y, hY⟩ : ∃ Y, Y = MS_CB_EXTRA + PC_NAT * mTop l := ⟨_, rfl⟩
  rw [Nat.add_assoc (trCycHyb l + msCyc l), ← hY]
  obtain ⟨t1, a1, p1, r1, m1, R1, S1, z1⟩ := trP_spec s hpc hsp C.F8 (by omega) C.Fhi ha0 ha1 ha2 ha3 ha4 ha5
  have I1 : LeavesInv F l tree H M pr op (some opn) s 0 [] t1 := ⟨R1, r1, fun b hb => m1 b (by
      simp only [treeW] at hb; rngs at hb ⊢; omega), S1, z1, rfl, by simp, fun j hj => absurd hj (by omega), fun _ _ h => absurd h (by omega)⟩
  have hRun : HybRun t1 (htTreeU fullUP seed l tree pre ds tr lf cr)
      ((nGrps l * 1276785 + 18500) + (25 * 4 + ((42 + (msCyc l + Y + (mTop l + (htShape l).hard)) + 18) + 25 * 13)))
      (fun t r c' =>
        Ret s t callerClob (treeUW F l opn) ∧
        Cost c' (nGrps l * 1476995 + 19200 + msCyc l + Y + 519) (trBl l + mTop l) ∧ LeavesAt t (BitVec.ofNat 64 H) l r.nds ∧
        (∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD opn []).getD c 0)) ∧
        match r.top with
        | none => t.getReg .x10 = 0#64
        | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t (BitVec.ofNat 64 H) (htShape l) p ∧ WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) := by
    unfold htTreeU
    refine HybRun.bind_flat (m₂ := 25 * 4 + ((42 + (msCyc l + Y + (mTop l + (htShape l).hard)) + 18) + 25 * 13))
      (leaves_run C (HtS.lowRoute hl3) t1 I1 p1) ?_
    rintro t2 xs c2 ⟨p2, I2, hc2⟩ _
    obtain ⟨t3, a3, p3, r3, m3, x10, x11, x12⟩ := trT_spec t2 p2 I2.regs C.F8 (by omega) C.Fhi
    obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := cold_call_step sg_tree_c3 (htTree_cold_all 73 (by decide)) t3 p3
    have M4 : ∀ b, t4.getMem b = t2.getMem b := fun b => (m4 b).trans (m3 b)
    have R4 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (by decide)
    have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
    have sp4 : t4.getReg .x2 = BitVec.ofNat 64 F := (R4 _ (by decide)).trans I2.regs.r2
    have sp4n : (t4.getReg .x2).toNat = F := by rw [sp4, BitVec.toNat_ofNat]; omega
    have hlen := I2.len
    obtain ⟨nds, hnds⟩ : ∃ nds, xs.map Prod.fst = nds := ⟨_, rfl⟩
    have hnl : nds.length = htN l := by rw [← hnds, List.length_map, hlen]
    have hnt : ∀ x ∈ nds, InLeaf l x := by
      rw [← hnds]; intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact I2.lt y hy
    have hnd : ∀ i < htN l, NodeAt t4 (BitVec.ofNat 64 (H + 32 * leafSlot l i)) (nds.getD i 0) := fun i hi => by
      have h := I2.nodes i hi
      rw [← fst_getD, hnds] at h
      exact ⟨(M4 _).trans h.1, (M4 _).trans h.2.1, (M4 _).trans h.2.2⟩
    have hHn : (BitVec.ofNat 64 H).toNat = H := by rw [BitVec.toNat_ofNat]; omega
    have htab4 : MsTabAt t4 tab l := fun i hi => by
      have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [M4, I2.mem _ (by
        simp only [treeW]; rngs; rw [hn]
        refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, ?_, by omega⟩
        · rcases hoR with ⟨_, e⟩ | ⟨e1, e2, _⟩
          · rw [e]; exact Or.inr (Nat.zero_le _)
          · omega
        · have : 2 ^ htHeight l ≤ 1024 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
          omega)]
      exact htab i hi
    have hmu := hup.lo
    rw [hsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hmu
    have hmh := hup.hi
    have out : ∀ b : Word, (0x4900 ≤ b.toNat ∧ b.toNat < 0x49b8 ∨ 0x10000 ≤ b.toNat ∧ b.toNat < 0x50000 ∨ F + 112 ≤ b.toNat) → t4.getMem b = s.getMem b := fun b hb => by
      rw [M4, I2.mem _ (by
        simp only [treeW]; rngs
        have : 2 ^ htHeight l ≤ 1024 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
        refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega⟩
        rcases hoR with ⟨h, _⟩ | ⟨e1, e2, _⟩
        · cases h
        · omega)]
    have ub : ∀ i < 0xb8, t4.getMem (ubA i) = s.getMem (ubA i) := fun i hi => out _ (by rw [ubA, BitVec.toNat_ofNat]; simp only [ADDR_UB]; omega)
    have hub4 : UBAt t4 l tr lf cr mu := ⟨(ub _ (by decide)).trans hub.hdr, (ub _ (by decide)).trans hub.tree, (ub _ (by decide)).trans hub.z0, (ub _ (by decide)).trans hub.z1,
      (ub _ (by decide)).trans hub.carry, (ub _ (by decide)).trans hub.row, (ub _ (by decide)).trans hub.offers, (ub _ (by decide)).trans hub.refused, (ub _ (by decide)).trans hub.state⟩
    have hup4 : UpAt t4 l mu := ⟨fun i hi => (out _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans (hup.row i hi), hup.al, by rw [sp4n]; omega, hmh, fun k hk x hx => by
      have := HtS.dp_addr (l := l + 1) (by omega) hk hx
      exact (out _ (by rw [BitVec.toNat_ofNat]; omega)).trans (hup.dp k hk x hx)⟩
    have run := hyb_ms_u hMs t4 l tree tr lf cr nds mu tab (BitVec.ofNat 64 H) p4 hl3 htr hrt hlf hcr hub4 hup4 htab4 ht8 (by rw [sp4n]; omega) hthi
      (by rw [hHn]; omega) (by rw [hHn]; omega) (by rw [hHn]; simp only [MS_STATE]; omega)
      (fun i h1 h2 => by
        obtain ⟨⟨b1, b2⟩, b3, b4⟩ := tipLeaf_slot C.hl h1 h2
        have g1 := hnd _ b1
        have g2 := hnd _ b3
        rw [b2, show 32 * (2 * i) = 64 * i by omega, BitVec.ofNat_add] at g1
        rw [b4, show 32 * (2 * i + 1) = 64 * i + 32 by omega, BitVec.ofNat_add] at g2
        exact ⟨g1, g2⟩)
      ⟨by rw [sp4n]; exact hF8, by rw [sp4n]; omega, by rw [sp4n]; omega⟩ (by rw [sp4n]; exact hFvm)
      ((k4 _ (by decide)).trans (x10.trans (I2.tab.trans ha6))) ((k4 _ (by decide)).trans x11) ((k4 _ (by decide)).trans x12)
    simp only [hnds]
    have run' := run.map (fun t => (⟨nds, xs.map Prod.snd, t⟩ : TreeU))
    rw [map_eq_bind_pure_comp, Nat.add_assoc (msCyc l), ← hY] at run'
    have hTail : HybRun t4 (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l) >>=
        pure ∘ fun t => (⟨nds, xs.map Prod.snd, t⟩ : TreeU))
        ((42 + (msCyc l + Y + (mTop l + (htShape l).hard)) + 18) + 25 * 13) (fun t6 r c5 =>
        Ret s t6 callerClob (treeUW F l opn) ∧
        Cost (c2.add c5) (nGrps l * 1476995 + 19200 + msCyc l + Y + 411) (trBl l + mTop l) ∧
        LeavesAt t6 (BitVec.ofNat 64 H) l r.nds ∧
        (∀ c < htL l, NodeAt t6 (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD opn []).getD c 0)) ∧
        match r.top with
        | none => t6.getReg .x10 = 0#64
        | some (p, a) => t6.getReg .x10 = 1#64 ∧ PairAt t6 (BitVec.ofNat 64 H) (htShape l) p ∧ WDigs t6 ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) := by
      refine HybRun.then_steps_var27 (M := 13) run' ?_
      rintro t5 r c5 ⟨top, ⟨⟨p5, r5, m5⟩, hc5, q5⟩, rfl⟩ _
      rw [hHn, stk, sp4n] at m5
      obtain ⟨t6, a6, p6, r6, m6, z2, zs⟩ := trX_spec t5 (by rw [p5, ra4]; decide) ((r5 _ (by decide)).trans sp4) C.F8 (by omega) C.Fhi
      have M6 : MemEqOutside (uMem ++ [(H + 64, H + 64 * tip0 l), (MS_STATE, MS_TAB_END), (F - 192, F)]) t2 t6 := fun b hb => by rw [m6, m5 b hb, M4]
      simp only [uMem, List.cons_append, List.nil_append, ADDR_UB, MS_STATE, MS_TAB_END] at M6 ⊢
      have sv : ∀ p ∈ treeSave, t6.getReg p.1 = s.getReg p.1 := fun p hp => by
        have h104 : p.2 ≤ 80 := by revert p; decide
        rw [zs p hp, ← m6, M6 _ (by rngs; natw; omega)]
        exact I2.saved p hp
      refine ⟨13, 13, t6, le_rfl, a6, fun hk hc_x _ hcy_x => ⟨⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ?_, ⟨hnl, hnt, fun i hi => ?_⟩, fun c hc => ?_, ?_⟩⟩
      · rw [p6, sv (.x1, 0) (by decide)]
      · by_cases h2 : r = .x2
        · rw [h2, z2, hsp]
        by_cases hs : r ∈ treeSave.map Prod.fst
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
          exact sv p hp
        · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
          have hA : r ∉ treeAll := fun h => (h1 r h).elim hr (fun h => h.elim h2 hs)
          rw [r6 r (by simp only [List.mem_cons, not_or]; exact ⟨h2, hs⟩), r5 r hr, R4 r hr, I2.keep r hA]
      · have hb' := hb
        simp only [treeUW, uMem, List.cons_append, List.nil_append, ADDR_UB, MS_STATE, MS_TAB_END, ← hHdef] at hb'
        rngs at hb'
        rw [M6 b (by rngs; omega), I2.mem b (by simp only [treeW]; rngs; obtain ⟨h1, _, _, h4, h5, h6, h7, h8, h9, _, h10⟩ := hb'; exact ⟨h1, h4, h5, h6, h7, h8, h9, by omega⟩)]
      · have h2c := hc2.1; have h2b := hc2.2; have h5c := hc5.1; have h5b := hc5.2
        unfold trBl
        refine ⟨?_, ?_⟩
        · simp only [ExecCost.add, Nat.add_zero]
          have : ORACLE_QUERY_RISCV_CYCLES * (c2.blocks + c5.blocks) =
              ORACLE_QUERY_RISCV_CYCLES * c2.blocks + ORACLE_QUERY_RISCV_CYCLES * c5.blocks := by ring
          omega
        · simp only [ExecCost.add, Nat.add_zero]; omega
      · have hb := leafSlot_bd C.hl hi
        have hb2 := leafSlot_tip C.hl hi
        have h := I2.nodes i hi
        rw [← fst_getD, hnds] at h
        rw [← BitVec.ofNat_add, show 2 ^ (htHeight l - shallow l i) + leafIdx l i = leafSlot l i from rfl]
        refine h.of_memEqOutside M6 ?_ ?_ ?_ <;> rngs <;> natw <;> omega
      · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
        have hsA : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
        have h := I2.opened opn rfl (C.hopn opn rfl).1 c hc
        rw [snd_getD]
        refine h.of_memEqOutside M6 ?_ ?_ ?_ <;> rw [hsA] <;> rngs <;> natw <;> omega
      · have x6 : t6.getReg .x10 = t5.getReg .x10 := r6 _ (by decide)
        cases top with
        | none => exact x6.trans q5
        | some p => exact ⟨x6.trans q5.1, q5.2.1.congr m6, fun k hk => (m6 _).trans (q5.2.2 k hk)⟩
    refine hybPre (a3.trans a4) hTail fun t6 r ca cb _ hca hba _ ⟨q1, q2, q3⟩ => ⟨q1, ?_, q3⟩
    have h2c := q2.1; have h2b := q2.2
    refine ⟨?_, ?_⟩
    · simp only [ExecCost.add, hba, Nat.zero_add] at h2c ⊢
      have : ORACLE_QUERY_RISCV_CYCLES * (c2.blocks + cb.blocks) =
          ORACLE_QUERY_RISCV_CYCLES * c2.blocks + ORACLE_QUERY_RISCV_CYCLES * cb.blocks := by ring
      omega
    · simp only [ExecCost.add, hba, Nat.zero_add] at h2b ⊢; omega
  have hStepBd : 25 * 20 + ((nGrps l * 1276785 + 18500) + (25 * 4 + ((42 + (msCyc l + Y + (mTop l + (htShape l).hard)) + 18) + 25 * 13))) ≤
      trCycHyb l + msCyc l + Y + (trBl l + mTop l) := by
    unfold trCycHyb trBl
    have : nGrps l * 1276785 ≤ nGrps l * 1476995 := Nat.mul_le_mul_left _ (by decide)
    omega
  refine (hybPre a1 hRun fun t r c0 c' _ hc0 hbl0 _ ⟨h1, h2, h3⟩ => ?_).conseq hStepBd (fun _ _ _ h _ => h)
  refine ⟨h1, ?_, h3⟩
  have h2c := h2.1; have h2b := h2.2
  unfold trCycHyb
  exact ⟨by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega, by simp only [ExecCost.add, hbl0, Nat.zero_add]; omega⟩

end TreeT

def HtTreeUSpecHyb : Prop :=
  ∀ (s : MachineState) (seed : BitVec 128) (l tree tr lf cr : Nat) (pre : Pre) (opn : Nat) (ds : List Nat) (m mu tab : Word),
    s.pc = SG_PC_ht_tree → l < 3 → tree < 2 ^ 64 →
    tr < 2 ^ 64 → lf < htN (l + 1) → cr < htCarryT (l + 1) → UBAt s l tr lf cr mu → UpAt s l mu →
    MetaAt s m l → m.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ m.toNat → m.toNat + 128 ≤ MEMORY_BYTES →
    MsTabAt s tab l → tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 640 ≤ MEMORY_BYTES → SkSeedInMem s seed →
    pre.lf < htN l → InLeaf l pre.nd → NodeAt s ADDR_AUTH0 pre.nd → CoefAt s coefBufB pre.coefs →
    opn < htN l → pre.lf ≠ opn → WDigs s ds (htL l) → (∀ c, ds.getD c 0 < htW l) →
    StackMS s 304 → VM_HI + 304 ≤ (s.getReg .x2).toNat →
    s.getReg .x10 = BitVec.ofNat 64 l → s.getReg .x11 = BitVec.ofNat 64 tree → s.getReg .x12 = ADDR_HT_HEAP → s.getReg .x13 = BitVec.ofNat 64 pre.lf →
    s.getReg .x14 = BitVec.ofNat 64 opn → s.getReg .x15 = m → s.getReg .x16 = tab →
    HybRun s (htTreeU fullUP seed l tree (some pre) ds tr lf cr) (trCycHyb l + msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + (trBl l + mTop l)) (fun t r c =>
      Ret s t callerClob (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28), (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1))),
        (ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * 2 ^ htHeight l), (MS_STATE, MS_TAB_END), stk s 304]) ∧
      Cost c (trCycHyb l + msCyc l + MS_CB_EXTRA + PC_NAT * mTop l) (trBl l + mTop l) ∧ LeavesAt t ADDR_HT_HEAP l r.nds ∧
      (∀ c < htL l, NodeAt t (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD opn []).getD c 0)) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_HT_HEAP (htShape l) p ∧ WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

/-- **`ht_tree` for trees 0 to 2 (hybrid guest VM on `emuSignImage`).** -/
theorem htTreeU_hyb (hMs : MsUSpecNat) : HtTreeUSpecHyb := by
  intro s seed l tree tr lf cr pre opn ds m mu tab hpc hl3 htr hrt hlf hcr hub hup hm hm8 hmlo hmhi htab ht8 htlo hthi hseed hp1 hp2 hp3 hp4 ho1 ho2 hwd hds hsp hvm ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have hl : l < 4 := by omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hN := TreeT.htN_bd hl
  have C : TreeT.TreeCtx s F l tree 0x100000 m.toNat (BitVec.ofNat 64 pre.lf) (BitVec.ofNat 64 opn) seed (some pre) (some opn) ds := by
    refine ⟨hl, by omega, by unfold VM_HI at hvm; omega, by omega, hm8, by omega, hmhi, Or.inr rfl, ?_, hseed, ?_, ?_, hds, fun i hi => ?_, fun g hg => ?_, fun i hi => ?_⟩
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · rintro p ⟨⟩
      exact ⟨hp1, hp2, hp3, hp4.pos, hp4.len, fun x hx => lt_of_lt_of_le (hp4.lt x hx) (by norm_num [P_F, S2795.P_F]), hp4.mem, hp4.last⟩
    · rintro x ⟨⟩
      exact ⟨ho1, by rintro p ⟨⟩; exact ho2, hwd⟩
    · refine ⟨fun h => ⟨pre, rfl, ?_⟩, by rintro ⟨q, h, rfl⟩; cases h; rfl⟩
      by_contra hne
      exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
    · rw [VfCommonHelpers.rv64_divu_ofNat pre.lf 12 (by omega) (by decide) (by decide)]
      refine ⟨fun h => ⟨pre, rfl, ?_⟩, by rintro ⟨q, h, rfl⟩; cases h; rfl⟩
      by_contra hne
      exact TreeT.ofNat_ne (by omega) (by omega) (Ne.symm hne) h
    · refine ⟨fun h => ?_, by rintro ⟨⟩; rfl⟩
      by_contra hne
      exact TreeT.ofNat_ne (by omega) (by omega) (fun e => hne (congrArg some e.symm)) h
  refine (TreeT.treeU_run hMs C hl3 (by simp only [MS_TAB_END]; omega) (by omega) htr hrt hlf hcr hub hup hpc hx2 htab ht8 (by omega) hthi ha0 ha1 ha2 ha3 ha4 (ha5.trans hMe.symm) ha6).conseq le_rfl ?_
  rintro t r c ⟨h1, h2⟩ _
  refine ⟨?_, h2⟩
  rw [stk, hF, show F + 112 - 304 = F - 192 by omega]
  exact h1

end ShrincsGolfCandidate.S2769.Machine
