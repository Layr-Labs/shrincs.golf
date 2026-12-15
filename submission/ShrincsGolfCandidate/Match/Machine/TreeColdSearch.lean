import ShrincsGolfCandidate.Match.Machine.TreeColdTree
import ShrincsGolfCandidate.Match.Machine.SgNat
import ShrincsGolfCandidate.Match.Machine.USearch

set_option Elab.async false

/-! # Native search wrappers for the cold `ht_tree` (`TreeColdSearch.lean`, LEAF)

`coldMsU : ColdMsU KmCold` (trees 0..2, SRCH's `Sr.UO.msU`) and `coldMs3 : ColdMs3 K3Cold` (top tree, `SgNat.ms_spec_natD`):
our pre-898 `hyb_ms_search_u` / `hyb_ms_search_3` on the new search statements (staged ends `EndsAt` instead of heap tips). -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeCold

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap ShrincsGolfCandidate.S2769.Machine.Open3
open ShrincsGolfCandidate.S2795.Machine.TreeT (Saved below_sp)
open ShrincsGolfCandidate.S2769.Machine.TreeT
open FtsOwn

set_option maxRecDepth 65536
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

/-! ### Section 1: Safe-Memory Lifts & Native Hot-Call Wrappers -/

private theorem  nodeAt_safe_l {s t : MachineState} {a : Word} {nd : Node}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : a.toNat + 24 ≤ VM_LO) (hnd : NodeAt s a nd) : NodeAt t a nd := by
  have hsf : ∀ o ≤ 16, SafeWord (a + W o) := fun o ho => Or.inl (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO at hlo ⊢; omega)
  exact ⟨(hmem a (Or.inl (by unfold VM_LO at hlo ⊢; omega))).trans hnd.1,
         (hmem (a + 8#64) (hsf 8 (by omega))).trans hnd.2.1,
         (hmem (a + 16#64) (hsf 16 (by omega))).trans hnd.2.2⟩

private theorem  coefAt_safe_l {s t : MachineState} {a : Word} {cs : List Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (ha : CBuf a) (hcs : CoefAt s a cs) : CoefAt t a cs := by
  have halo : a.toNat ≤ 0x6400 := by rcases ha with rfl | rfl | rfl <;> decide
  have hlen := hcs.len
  refine ⟨hcs.pos, hcs.len, hcs.lt, fun i hi => ?_, ?_⟩
  · apply nodeAt_safe_l hmem _ (hcs.mem i hi)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega
  · have hsf : SafeWord (a + 800#64) := Or.inl (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega)
    exact (hmem _ hsf).trans hcs.last

private theorem  wdigs_safe_l {s t : MachineState} {ds : List Nat} {n : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hn : n ≤ 22) (hwd : WDigs s ds n) : WDigs t ds n := fun c hc => by
  have hsf : SafeWord (ADDR_WOTS_DIGS + W (8 * c)) := Or.inl (by
    simp only [ADDR_WOTS_DIGS, W, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega)
  exact (hmem _ hsf).trans (hwd c hc)

private theorem  metaAt_safe_l {s t : MachineState} {m : Word} {l : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : VM_HI ≤ m.toNat) (hhi : m.toNat + 128 ≤ MEMORY_BYTES) (hm : MetaAt s m l) :
    MetaAt t m l := fun i hi =>
  (hmem _ (Or.inr (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]
    have : MEMORY_BYTES = 2 ^ 24 := rfl; unfold VM_HI at hlo ⊢; omega))).trans (hm i hi)

private theorem  msTabAt_safe_l {s t : MachineState} {tab : Word} {k : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : VM_HI ≤ tab.toNat) (hhi : tab.toNat + 8 * msCount k ≤ MEMORY_BYTES) (ht : MsTabAt s tab k) :
    MsTabAt t tab k := fun i hi =>
  (hmem _ (Or.inr (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]
    have : MEMORY_BYTES = 2 ^ 24 := rfl; unfold VM_HI at hlo ⊢; omega))).trans (ht i hi)

private def maxH_tr : Tr → Nat → Nat
  | .tip _, i => i
  | .join _ _ l r, i => max (maxH_tr l (2 * i)) (maxH_tr r (2 * i + 1))

private theorem  maxH_tr_ge : ∀ (t : Tr) (i : Nat), i ≤ maxH_tr t i
  | .tip _, _ => le_rfl
  | .join _ _ l _, i => Nat.le_trans (by omega) (Nat.le_trans (maxH_tr_ge l (2 * i)) (Nat.le_max_left _ _))

private theorem  maxH_ht_l (l : Nat) (hl : l < 4) : maxH_tr (htShape l) 1 < 4 * tip0 l := by
  interval_cases l <;> decide +kernel

private theorem  vtAt_safe_l {s t : MachineState} {heap : Word} {lim : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hhi : heap.toNat + 32 * lim ≤ VM_LO) :
    ∀ {tr : Tr} {x : VT} {i : Nat}, Fit tr x → maxH_tr tr i < lim → VTAt s heap x i → VTAt t heap x i
  | .tip _, .low v n _, i, _, hmax, ⟨hnd, hword⟩ => by
    simp only [maxH_tr] at hmax
    have h1 : (heap + BitVec.ofNat 64 (32 * i)).toNat + 24 ≤ VM_LO := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega
    have h2 : SafeWord (heap + BitVec.ofNat 64 (32 * i + 24)) := Or.inl (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega)
    exact ⟨nodeAt_safe_l hmem h1 hnd, (hmem _ h2).trans hword⟩
  | .join b n l r, .up v x y _, i, ⟨_, hfl, hfr⟩, hmax, ⟨hnd, hvx, hvy⟩ => by
    have hi : i ≤ maxH_tr (.join b n l r) i := maxH_tr_ge (.join b n l r) i
    have h1 : (heap + BitVec.ofNat 64 (32 * i)).toNat + 24 ≤ VM_LO := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega
    exact ⟨nodeAt_safe_l hmem h1 hnd,
      vtAt_safe_l hmem hhi hfl (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax) hvx,
      vtAt_safe_l hmem hhi hfr (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax) hvy⟩
  | .tip _, .up .., _, hfit, _, _ => False.elim hfit
  | .join .., .low .., _, hfit, _, _ => False.elim hfit

private theorem  pairAt_safe_l {s t : MachineState} {heap : Word} {T : Tr} {p : VT × VT} {lim : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hhi : heap.toNat + 32 * lim ≤ VM_LO) (hmax : maxH_tr T 1 < lim) (h : PairAt s heap T p) : PairAt t heap T p := by
  cases T with
  | tip _ => exact False.elim h.fit
  | join _ _ l r =>
    exact ⟨h.fit,
      vtAt_safe_l hmem hhi h.fit.1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax) h.left,
      vtAt_safe_l hmem hhi h.fit.2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax) h.right⟩

/-- The cold top-tree search: one native call of `ms_search` (`idx 222`) through SRCH's `SgNat.ms_spec_natD`. -/
def K3Cold : Nat := msCyc 3 + (htShape 3).hard + 60

theorem coldMs3 : ColdMs3 K3Cold := by
  intro g nds tab hpc htab ht8 htlo hthi hends hsp hvm_sp ha0 ha1 ha2
  unfold K3Cold
  refine (HybRun.of_nat_sim (idx := 222) (npc := NAT_PC_ms_search) (m := msCyc 3 + (htShape 3).hard)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => ?_).conseq
    (by omega) (fun _ _ _ h _ => h)
  have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
  have htab_n := msTabAt_safe_l (fun w hw => h_nat_mem_safe hm0 hmem hw) (by omega) hthi htab
  have hends_n : EndsAt h_nat 3 nds := by
    have hN := TreeT.htN_bd (show 3 < 4 by omega)
    have hroom := (staging_room.1 3 (by omega)).1
    refine ⟨hends.len, hends.size, hends.lt, fun lf hlf j hj => nodeAt_safe_l (fun w hw => h_nat_mem_safe hm0 hmem hw) ?_ (hends.mem lf hlf j hj)⟩
    rw [bv_ofNat_toNat_of_lt (show 0x70000 + 96 * lf + 32 * j < 2 ^ 64 by omega)]; unfold VM_LO; omega
  have hrun := SgNat.ms_spec_natD h_nat 0 nds tab ADDR_L3_HEAP hnpc (by decide) htab_n ht8 (by rwa [hsp_eq]) hthi
    (Or.inl rfl) hends_n (by rwa [StackMS, hsp_eq])
    ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
  refine hrun.conseq le_rfl fun h_ret r c ⟨hret, hcost, htop⟩ _ => ?_
  have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
  obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
  have hvm := memEqOutside_vm_safe hret.2.2 (fun rng hr => by
    have hte : MS_TAB_END = 0xdd3000 := rfl
    have hhp : ADDR_L3_HEAP.toNat = 0x50000 := rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · left; unfold VM_LO; decide
    · left; unfold VM_LO; rw [hhp]; decide
    · left; unfold VM_LO; omega
    · right; simp only [stk, hsp_eq]; omega)
  have hret_g : Ret g (natPostGuest g h_ret) callerClob [(0x1000, 0x1060), (0x50000 + 64, 0x50000 + 64 * tip0 3), (MS_STATE, MS_TAB_END), stk g 144] := by
    simpa only [stk, hsp_eq, show ADDR_L3_HEAP.toNat = 0x50000 from rfl] using natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2
  refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke => ⟨⟨hret_g, ?_⟩,
    by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩⟩
  rcases htop_eq : r with _ | p <;> rw [htop_eq] at htop
  · exact (natPostGuest_getReg_clob (by decide)).trans htop
  · exact ⟨(natPostGuest_getReg_clob (by decide)).trans htop.1,
      pairAt_safe_l (fun w hw => natPostGuest_getMem_safe hw)
        (by unfold VM_LO ADDR_L3_HEAP tip0; decide) (maxH_ht_l 3 (by decide)) htop.2⟩

/-- The cold offer search of trees 0..2: one native call of `ms_search` (`idx 222`) through SRCH's `Sr.UO.msU`. -/
def KmCold (l : Nat) : Nat := msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + (mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l)) + 60

theorem coldMsU : ColdMsU KmCold := by
  intro g l tree tr lf cr nds mu tab hpc hl3 htr hrt hlf hcr hub hup htab ht8 htlo hthi hends hsp hvm_sp ha0 ha1 ha2
  unfold KmCold
  refine (HybRun.of_nat_sim_raw (idx := 222) (npc := NAT_PC_ms_search)
    (m := msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + (mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l)))
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => ?_).conseq
    (by omega) (fun _ _ _ h _ => h)
  have hl : l < 4 := by omega
  have hLu : htL (l + 1) ≤ 22 := by interval_cases l <;> decide
  have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
  have hsf_ub : ∀ o < 0xc0, SafeWord (ubA o) := fun o ho => Or.inl (by
    unfold ubA ADDR_UB VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  have hub_n : UBAt h_nat l tr lf cr mu :=
    ⟨(h_nat_mem_safe hm0 hmem (hsf_ub 0 (by decide))).trans hub.hdr,
     (h_nat_mem_safe hm0 hmem (hsf_ub 8 (by decide))).trans hub.tree,
     (h_nat_mem_safe hm0 hmem (hsf_ub 48 (by decide))).trans hub.z0,
     (h_nat_mem_safe hm0 hmem (hsf_ub 56 (by decide))).trans hub.z1,
     (h_nat_mem_safe hm0 hmem (hsf_ub 96 (by decide))).trans hub.carry,
     (h_nat_mem_safe hm0 hmem (hsf_ub 104 (by decide))).trans hub.row,
     (h_nat_mem_safe hm0 hmem (hsf_ub 112 (by decide))).trans hub.offers,
     (h_nat_mem_safe hm0 hmem (hsf_ub 120 (by decide))).trans hub.refused,
     (h_nat_mem_safe hm0 hmem (hsf_ub 144 (by decide))).trans hub.state⟩
  have hup_n : UpAt h_nat l mu :=
    ⟨metaAt_safe_l (fun w hw => h_nat_mem_safe hm0 hmem hw) (by have := hup.lo; omega) hup.hi hup.row,
     hup.al, by rw [hsp_eq]; exact hup.lo, hup.hi,
     fun k hk x hx => (h_nat_mem_safe hm0 hmem (Or.inl (by
       have hdp_hi : dpA (l + 1) ≤ 0x28000 := by interval_cases l <;> decide
       have hv_hi : htV (l + 1) ≤ 445 := by interval_cases l <;> decide
       rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hup.dp k hk x hx)⟩
  have htab_n := msTabAt_safe_l (fun w hw => h_nat_mem_safe hm0 hmem hw) (by omega) hthi htab
  have hends_n : EndsAt h_nat l nds := by
    have hN := TreeT.htN_bd (show l < 4 by omega)
    have hroom := (staging_room.1 l (by omega)).1
    refine ⟨hends.len, hends.size, hends.lt, fun lf hlf j hj => nodeAt_safe_l (fun w hw => h_nat_mem_safe hm0 hmem hw) ?_ (hends.mem lf hlf j hj)⟩
    rw [bv_ofNat_toNat_of_lt (show 0x70000 + 96 * lf + 32 * j < 2 ^ 64 by omega)]; unfold VM_LO; omega
  have huops_n : UopsAt h_nat := fun i u hi hu => (hmem _).trans (hm0.uopsH i u hi hu)
  have hcb0_n : h_nat.getMem SG_CB_REGS = 0#64 := (hmem _).trans hm0.cbZeroH
  have hrun := Sr.UO.msU h_nat l tree tr lf cr nds mu tab ADDR_HT_HEAP hnpc hl3 htr hrt hlf hcr hub_n hup_n
    htab_n ht8 (by rwa [hsp_eq]) hthi rfl hends_n
    (by rwa [StackMS, hsp_eq]) (by rwa [hsp_eq]) huops_n hcb0_n
    ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
  refine hrun.conseq le_rfl fun h_ret r c ⟨hret, hcost, htop⟩ _ => ?_
  have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
  obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
  have hvm_lt : ∀ a : Word, VM_LO ≤ a.toNat → a.toNat < 0xfd9208 → h_ret.getMem a = h_nat.getMem a := fun a hlo hhi => by
    apply hret.2.2 a
    intro rng hr
    have hte : RETRY_END = 0x610000 := rfl
    have hhp : ADDR_HT_HEAP.toNat = 0x100000 := rfl
    have htp : tip0 l ≤ 1024 := by have := (staging_room.1 l (by omega)).2; omega
    simp only [uMem, ADDR_UB, stk, hsp_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; omega
    · right; unfold VM_LO at hlo; omega
    · right; unfold VM_LO at hlo; omega
    · right; unfold VM_LO at hlo; omega
    · right; unfold VM_LO at hlo; omega
    · right; unfold VM_LO at hlo; omega
    · left; unfold VM_HI at hvm_sp; omega
  have hret_g : Ret g (natPostGuest g h_ret) callerClob
      (uMem ++ [(ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * tip0 l), (MS_STATE, RETRY_END), stk g 192]) := by
    refine ⟨natPostGuest_pc g h_ret, fun r' hr' => ?_, fun a ha => ?_⟩
    · by_cases hcl : r' ∈ natExitClob
      · rw [natPostGuest_getReg_clob hcl, hret.2.1 r' hr', hregs r' (natExitClob_sub_entry r' hcl)]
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
  · refine ⟨⟨hret_g, ?_⟩, by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩
    rcases htop_eq : r with _ | ⟨p, a⟩ <;> rw [htop_eq] at htop
    · exact (natPostGuest_getReg_clob (by decide)).trans htop
    · exact ⟨(natPostGuest_getReg_clob (by decide)).trans htop.1,
        pairAt_safe_l (fun w hw => natPostGuest_getMem_safe hw)
          (by have htp : tip0 l ≤ 1024 := by have := (staging_room.1 l (by omega)).2; omega
              unfold VM_LO ADDR_HT_HEAP at *; simp only [BitVec.toNat_ofNat]; omega) (maxH_ht_l l hl) htop.2.1,
        wdigs_safe_l (fun w hw => natPostGuest_getMem_safe hw) hLu htop.2.2⟩


end ShrincsGolfCandidate.S2769.Machine.TreeCold
