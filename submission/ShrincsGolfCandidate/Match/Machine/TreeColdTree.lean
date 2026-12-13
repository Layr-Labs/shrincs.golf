import ShrincsGolfCandidate.Match.Machine.TreeColdLeaf
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.USearch

set_option Elab.async false

/-!
# Guest-VM `ht_tree` Proofs (`TreeColdTree.lean`)

Provides `GuestRun` / `HybRun` specifications for cold guest `CODE_ht_tree` (`SG_PC_ht_tree = 0x233c`):
- `hyb_coefs_g`: native `NAT_PC_coefs` (`idx 1014`)
- `hyb_ms_search_3`: native `NAT_PC_ms_search` (`idx 222`, layer 3 via `SgNat.ms_spec_nat`)
- `hyb_ms_search_u`: native `NAT_PC_ms_search` (`idx 222`, layers 0..2 via `Sr.UO.msU` + 1-level VM callbacks)
- `guest_ht_tree_3`: layer 3 top tree + sparse checkpoint cache (`Sparse.treeM searchP seed`)
- `guest_ht_tree_u`: layers 0..2 with 1-level VM callbacks (`htTreeU fullUP seed l tree (some pre) ds tr lf cr`)
-/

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

/-- Cold-guest `ht_tree` cycle budgets (replacing native `trCyc` for Sign). -/
def trCycCold (l : Nat) : Nat := nGrps l * 1620000 + 4000
def trCycCold3 : Nat := nGrps 3 * 2750000 + 4000

private theorem guestAndThen {α : Type} {s : MachineState} {K B c : Nat}
    {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop}
    (h : GuestRun s p K B P) (h' : ∀ t a, P t a → ∃ u k cy, k ≤ cy ∧ cy ≤ c ∧ ColdSteps t k cy u ∧ Q u a) :
    GuestRun s p (K + 30 * c) B Q := by
  have h2 : GuestRun s (p >>= pure) (K + 30 * c) (B + 0) Q := GuestRun.bind h fun t a ha => by
    obtain ⟨u, k, cy, hkc, hcy, hs, hq⟩ := h' t a ha
    exact (GuestRun.steps hs hkc (GuestRun.ret hq)).mono (by omega) le_rfl (fun _ _ x => x)
  rwa [bind_pure] at h2

/-! ### Section 1: Safe-Memory Lifts & Native Hot-Call Wrappers -/

private theorem nodeAt_safe_l {s t : MachineState} {a : Word} {nd : Node}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : a.toNat + 24 ≤ VM_LO) (hnd : NodeAt s a nd) : NodeAt t a nd := by
  have hsf : ∀ o ≤ 16, SafeWord (a + W o) := fun o ho => Or.inl (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO at hlo ⊢; omega)
  exact ⟨(hmem a (Or.inl (by unfold VM_LO at hlo ⊢; omega))).trans hnd.1,
         (hmem (a + 8#64) (hsf 8 (by omega))).trans hnd.2.1,
         (hmem (a + 16#64) (hsf 16 (by omega))).trans hnd.2.2⟩

private theorem coefAt_safe_l {s t : MachineState} {a : Word} {cs : List Nat}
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

private theorem wdigs_safe_l {s t : MachineState} {ds : List Nat} {n : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hn : n ≤ 22) (hwd : WDigs s ds n) : WDigs t ds n := fun c hc => by
  have hsf : SafeWord (ADDR_WOTS_DIGS + W (8 * c)) := Or.inl (by
    simp only [ADDR_WOTS_DIGS, W, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega)
  exact (hmem _ hsf).trans (hwd c hc)

private theorem metaAt_safe_l {s t : MachineState} {m : Word} {l : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : VM_HI ≤ m.toNat) (hhi : m.toNat + 128 ≤ MEMORY_BYTES) (hm : MetaAt s m l) :
    MetaAt t m l := fun i hi =>
  (hmem _ (Or.inr (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]
    have : MEMORY_BYTES = 2 ^ 24 := rfl; unfold VM_HI at hlo ⊢; omega))).trans (hm i hi)

private theorem msTabAt_safe_l {s t : MachineState} {tab : Word} {k : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : VM_HI ≤ tab.toNat) (hhi : tab.toNat + 640 ≤ MEMORY_BYTES) (ht : MsTabAt s tab k) :
    MsTabAt t tab k := fun i hi =>
  (hmem _ (Or.inr (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]
    have : MEMORY_BYTES = 2 ^ 24 := rfl; unfold VM_HI at hlo ⊢; omega))).trans (ht i hi)

private def maxH_tr : Tr → Nat → Nat
  | .tip _, i => i
  | .join _ _ l r, i => max (maxH_tr l (2 * i)) (maxH_tr r (2 * i + 1))

private theorem maxH_tr_ge : ∀ (t : Tr) (i : Nat), i ≤ maxH_tr t i
  | .tip _, _ => le_rfl
  | .join _ _ l _, i => Nat.le_trans (by omega) (Nat.le_trans (maxH_tr_ge l (2 * i)) (Nat.le_max_left _ _))

private theorem maxH_tr_shape (l nd n d i j : Nat) : maxH_tr (shape l nd n d i) j < (j + 1) * 2 ^ n := by
  induction n generalizing d i j with
  | zero => simp [shape, maxH_tr]
  | succ n ih =>
    rw [shape]; split
    · rw [maxH_tr]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (by positivity))
    · rw [maxH_tr, pow_succ]
      apply max_lt
      · exact lt_of_lt_of_le (ih (d + 1) (2 * i) (2 * j)) (le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (le_of_eq (by rw [Nat.succ_eq_add_one]; ring)))
      · exact lt_of_lt_of_eq (ih (d + 1) (2 * i + 1) (2 * j + 1)) (by ring)

private theorem maxH_ht_l (l : Nat) (hl : l < 4) : maxH_tr (htShape l) 1 < 4 * tip0 l :=
  lt_of_lt_of_le (maxH_tr_shape l (htDeep l / 2) (htHeight l - 1) 0 0 1) (by interval_cases l <;> decide)

private theorem vtAt_safe_l {s t : MachineState} {heap : Word} {lim : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hhi : heap.toNat + 32 * lim ≤ VM_LO) :
    ∀ {tr : Tr} {x : VT} {i : Nat}, Fit tr x → maxH_tr tr i < lim → VTAt s heap x i → VTAt t heap x i
  | .tip _, .low v n, i, _, hmax, ⟨hnd, hword⟩ => by
    simp only [maxH_tr] at hmax
    have h1 : (heap + BitVec.ofNat 64 (32 * i)).toNat + 24 ≤ VM_LO := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega
    have h2 : SafeWord (heap + BitVec.ofNat 64 (32 * i + 24)) := Or.inl (by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega)
    exact ⟨nodeAt_safe_l hmem h1 hnd, (hmem _ h2).trans hword⟩
  | .join b n l r, .up v x y, i, ⟨_, hfl, hfr⟩, hmax, ⟨hnd, hvx, hvy⟩ => by
    have hi : i ≤ maxH_tr (.join b n l r) i := maxH_tr_ge (.join b n l r) i
    have h1 : (heap + BitVec.ofNat 64 (32 * i)).toNat + 24 ≤ VM_LO := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO at hhi ⊢; omega
    exact ⟨nodeAt_safe_l hmem h1 hnd,
      vtAt_safe_l hmem hhi hfl (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax) hvx,
      vtAt_safe_l hmem hhi hfr (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax) hvy⟩
  | .tip _, .up .., _, hfit, _, _ => False.elim hfit
  | .join .., .low .., _, hfit, _, _ => False.elim hfit

private theorem pairAt_safe_l {s t : MachineState} {heap : Word} {T : Tr} {p : VT × VT} {lim : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hhi : heap.toNat + 32 * lim ≤ VM_LO) (hmax : maxH_tr T 1 < lim) (h : PairAt s heap T p) : PairAt t heap T p := by
  cases T with
  | tip _ => exact False.elim h.fit
  | join _ _ l r =>
    exact ⟨h.fit,
      vtAt_safe_l hmem hhi h.fit.1 (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hmax) h.left,
      vtAt_safe_l hmem hhi h.fit.2 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hmax) h.right⟩

/-- 1-way native call to `NAT_PC_coefs` (`idx 1014`, `SG_PC_mulmod + FIELD_coefs = 0x1fd8`). -/
theorem hyb_coefs_g (g : MachineState) (hpc : g.pc = SG_PC_mulmod + FIELD_coefs)
    (seed : BitVec 128) (l tree grp : Nat) (dst : Word) (hl : l < 4) (hg : grp < nGrps l) (hdst : CBuf dst)
    (hsp : StackOK g 80) (hvm_sp : VM_HI + 80 ≤ (g.getReg .x2).toNat) (hseed : SkSeedInMem g seed)
    (ha0 : g.getReg .x10 = W l) (ha1 : g.getReg .x11 = W tree)
    (ha2 : g.getReg .x12 = W grp) (ha3 : g.getReg .x13 = W (htN l)) (ha4 : g.getReg .x14 = dst) :
    GuestRun g (coefsM seed l tree grp) 210060 13 (fun u cs =>
      Ret g u callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk g 80] ∧
      CoefAt u dst cs ∧ cs.length = grpCoefs l grp) := by
  refine (HybRun.of_nat_sim (idx := 1014) (npc := NAT_PC_coefs) (m := 210000)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => ?_).conseq
    (by decide) (fun _ _ _ h _ => h)
  have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
  have hseed_n : SkSeedInMem h_nat seed :=
    ⟨(h_nat_mem_safe hm0 hmem (Or.inl (by unfold VM_LO; decide))).trans hseed.1,
     (h_nat_mem_safe hm0 hmem (Or.inl (by unfold VM_LO; decide))).trans hseed.2⟩
  have hrun := coefs_spec SgNat.fieldAt_nat h_nat (hnpc.trans (by decide)) seed l tree grp dst hl hg hdst
    (by rwa [StackOK, hsp_eq]) hseed_n
    ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
    ((hregs .x12 (by decide)).trans ha2) ((hregs .x13 (by decide)).trans ha3)
    ((hregs .x14 (by decide)).trans ha4)
  refine hrun.conseq le_rfl fun h_ret cs c ⟨hret, hco, hlen, hcost⟩ _ => ?_
  have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
  obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
  have hdst_lo : dst.toNat + 808 ≤ VM_LO := by
    have : dst.toNat ≤ 0x6400 := by rcases hdst with rfl | rfl | rfl <;> decide
    unfold VM_LO; omega
  have hvm := memEqOutside_vm_safe hret.2.2 (fun rng hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · left; unfold VM_LO; decide
    · left; unfold VM_LO; decide
    · left; exact hdst_lo
    · right; simp only [stk, hsp_eq]; omega)
  have hret_g : Ret g (natPostGuest g h_ret) callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk g 80] := by
    simpa only [stk, hsp_eq] using natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2
  refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
    ⟨⟨hret_g, coefAt_safe_l (fun w hw => natPostGuest_getMem_safe hw) hdst hco, hlen⟩,
      by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩⟩

/-- 1-way native call to `NAT_PC_ms_search` (`idx 222`, layer 3 via `SgNat.ms_spec_nat`). -/
theorem hyb_ms_search_3 (g : MachineState) (hpc : g.pc = SG_PC_ms_search)
    (nds : List Node) (tab : Word)
    (htab : MsTabAt g tab 3) (ht8 : tab.toNat % 8 = 0) (htlo : (g.getReg .x2).toNat ≤ tab.toNat) (hthi : tab.toNat + 640 ≤ MEMORY_BYTES)
    (htips : ∀ i, tip0 3 ≤ i → i < 2 * tip0 3 →
      NodeAt g (ADDR_L3_HEAP + W (64 * i)) (msLv (htCtx 3 0 nds) (htHeight 3) i).1 ∧
      NodeAt g (ADDR_L3_HEAP + W (64 * i + 32)) (msLv (htCtx 3 0 nds) (htHeight 3) i).2)
    (hsp : StackMS g 144) (hvm_sp : VM_HI + 144 ≤ (g.getReg .x2).toNat)
    (ha0 : g.getReg .x10 = tab) (ha1 : g.getReg .x11 = ADDR_L3_HEAP) (ha2 : g.getReg .x12 = 0#64) :
    GuestRun g (searchP (htCtx 3 0 nds) (htShape 3) (htHeight 3)) (msCyc 3 + (htShape 3).hard + 60) (htShape 3).hard (fun u r =>
      Ret g u callerClob [(0x1000, 0x1060), (0x50000 + 64, 0x50000 + 64 * tip0 3), (MS_STATE, MS_TAB_END), stk g 144] ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u ADDR_L3_HEAP (htShape 3) p) := by
  refine (HybRun.of_nat_sim (idx := 222) (npc := NAT_PC_ms_search) (m := msCyc 3 + (htShape 3).hard)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => ?_).conseq
    (by omega) (fun _ _ _ h _ => h)
  have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
  have htab_n := msTabAt_safe_l (fun w hw => h_nat_mem_safe hm0 hmem hw) (by omega) hthi htab
  have htips_n : ∀ i, tip0 3 ≤ i → i < 2 * tip0 3 →
      NodeAt h_nat (ADDR_L3_HEAP + W (64 * i)) (msLv (htCtx 3 0 nds) (htHeight 3) i).1 ∧
      NodeAt h_nat (ADDR_L3_HEAP + W (64 * i + 32)) (msLv (htCtx 3 0 nds) (htHeight 3) i).2 := fun i h1 h2 => by
    have ht3 : tip0 3 ≤ 256 := by decide
    have hhi1 : (ADDR_L3_HEAP + W (64 * i)).toNat + 24 ≤ VM_LO := by
      simp only [ADDR_L3_HEAP, W, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega
    have hhi2 : (ADDR_L3_HEAP + W (64 * i + 32)).toNat + 24 ≤ VM_LO := by
      simp only [ADDR_L3_HEAP, W, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega
    exact ⟨nodeAt_safe_l (fun w hw => h_nat_mem_safe hm0 hmem hw) hhi1 (htips i h1 h2).1,
           nodeAt_safe_l (fun w hw => h_nat_mem_safe hm0 hmem hw) hhi2 (htips i h1 h2).2⟩
  have hrun := SgNat.ms_spec_nat h_nat (htCtx 3 0 nds) (htShape 3) (htHeight 3) 3 0 tab ADDR_L3_HEAP hnpc
    (.ht 3 0 nds (by decide) (by decide)) rfl htab_n ht8 (by rwa [hsp_eq]) hthi
    (by decide) (by decide) (by decide) htips_n (by rwa [StackMS, hsp_eq])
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

/-- 1-way native call to `NAT_PC_ms_search` (`idx 222`, layers 0..2 via `Sr.UO.msU` + 1-level VM callbacks). -/
theorem hyb_ms_search_u (g : MachineState) (hpc : g.pc = SG_PC_ms_search)
    (l tree tr lf cr : Nat) (nds : List Node) (mu tab : Word)
    (hl3 : l < 3) (htr : tree < 2 ^ 64) (hrt : tr < 2 ^ 64) (hlf : lf < htN (l + 1)) (hcr : cr < htCarryT (l + 1))
    (hub : UBAt g l tr lf cr mu) (hup : UpAt g l mu)
    (htab : MsTabAt g tab l) (ht8 : tab.toNat % 8 = 0) (htlo : (g.getReg .x2).toNat ≤ tab.toNat) (hthi : tab.toNat + 640 ≤ MEMORY_BYTES)
    (htips : ∀ i, tip0 l ≤ i → i < 2 * tip0 l →
      NodeAt g (ADDR_HT_HEAP + W (64 * i)) (msLv (htCtx l tree nds) (htHeight l) i).1 ∧
      NodeAt g (ADDR_HT_HEAP + W (64 * i + 32)) (msLv (htCtx l tree nds) (htHeight l) i).2)
    (hsp : StackMS g 192) (hvm_sp : VM_HI + 192 ≤ (g.getReg .x2).toNat)
    (ha0 : g.getReg .x10 = tab) (ha1 : g.getReg .x11 = ADDR_HT_HEAP) (ha2 : g.getReg .x12 = W tree) :
    GuestRun g (fullUP (upCtx (htCtx l tree nds) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
      (msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + (mTop l + (htShape l).hard) + 60) (mTop l + (htShape l).hard) (fun u r =>
      Ret g u callerClob (uMem ++ [(ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk g 192]) ∧
      match r with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u ADDR_HT_HEAP (htShape l) p ∧
          WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) := by
  refine (HybRun.of_nat_sim_raw (idx := 222) (npc := NAT_PC_ms_search)
    (m := msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + (mTop l + (htShape l).hard))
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
  have htips_n : ∀ i, tip0 l ≤ i → i < 2 * tip0 l →
      NodeAt h_nat (ADDR_HT_HEAP + W (64 * i)) (msLv (htCtx l tree nds) (htHeight l) i).1 ∧
      NodeAt h_nat (ADDR_HT_HEAP + W (64 * i + 32)) (msLv (htCtx l tree nds) (htHeight l) i).2 := fun i h1 h2 => by
    have htp : tip0 l ≤ 512 := by interval_cases l <;> decide
    have hhi1 : (ADDR_HT_HEAP + W (64 * i)).toNat + 24 ≤ VM_LO := by
      simp only [ADDR_HT_HEAP, W, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega
    have hhi2 : (ADDR_HT_HEAP + W (64 * i + 32)).toNat + 24 ≤ VM_LO := by
      simp only [ADDR_HT_HEAP, W, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega
    exact ⟨nodeAt_safe_l (fun w hw => h_nat_mem_safe hm0 hmem hw) hhi1 (htips i h1 h2).1,
           nodeAt_safe_l (fun w hw => h_nat_mem_safe hm0 hmem hw) hhi2 (htips i h1 h2).2⟩
  have huops_n : UopsAt h_nat := fun i u hi hu => (hmem _).trans (hm0.uopsH i u hi hu)
  have hcb0_n : h_nat.getMem SG_CB_REGS = 0#64 := (hmem _).trans hm0.cbZeroH
  have htp_bd : ADDR_HT_HEAP.toNat + 128 * tip0 l ≤ MS_STATE := by interval_cases l <;> decide
  have hrun := Sr.UO.msU h_nat l tree tr lf cr nds mu tab ADDR_HT_HEAP hnpc hl3 htr hrt hlf hcr hub_n hup_n
    htab_n ht8 (by rwa [hsp_eq]) hthi (by decide) (by decide) htp_bd htips_n
    (by rwa [StackMS, hsp_eq]) (by rwa [hsp_eq]) huops_n hcb0_n
    ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
  refine hrun.conseq le_rfl fun h_ret r c ⟨hret, hcost, htop⟩ _ => ?_
  have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
  obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
  have hvm_lt : ∀ a : Word, VM_LO ≤ a.toNat → a.toNat < 0xfd8208 → h_ret.getMem a = h_nat.getMem a := fun a hlo hhi => by
    apply hret.2.2 a
    intro rng hr
    have hte : MS_TAB_END = 0xdd3000 := rfl
    have hhp : ADDR_HT_HEAP.toNat = 0x100000 := rfl
    have htp : tip0 l ≤ 512 := by interval_cases l <;> decide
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
      (uMem ++ [(ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk g 192]) := by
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
          (by have htp : tip0 l ≤ 512 := by interval_cases l <;> decide
              unfold VM_LO ADDR_HT_HEAP at *; simp only [BitVec.toNat_ofNat]; omega) (maxH_ht_l l hl) htop.2.1,
        wdigs_safe_l (fun w hw => natPostGuest_getMem_safe hw) hLu htop.2.2⟩

/-! ### Section 2: Cold `CODE_ht_tree` Straight-Line Blocks (`87w` @ `SG_PC_ht_tree = 0x233c`) -/

private abbrev trP (i : Nat) : Word := SG_PC_ht_tree + W (4 * i)
private abbrev trC (i n : Nat) : List (BitVec 32) := (CODE_ht_tree.drop i).take n

private theorem trBlock {i n : Nat} {r : Result} (b : symRun {} (trC i n) (trP i) 60 = some r)
    (len : i + n ≤ CODE_ht_tree.length) (s : MachineState) (hp : s.pc = trP i) (h : r.obligsSafe s)
    (hc : symRunConstSafe {} (trC i n) (trP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (trP i) (trC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound b (CodeAt.sub codeAt_SG_ht_tree i n len) s hp h hc hcold

private theorem trBlockNA {i n : Nat} {r : Result} (b : symRun { noAlias := true } (trC i n) (trP i) 60 = some r)
    (len : i + n ≤ CODE_ht_tree.length) (s : MachineState) (hp : s.pc = trP i) (h : r.obligsSafe s)
    (hc : symRunConstSafe { noAlias := true } (trC i n) (trP i) 60 SymState.init = true := by decide)
    (hcold : coldRangeBool (trP i) (trC i n).length = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_cold_sound b (CodeAt.sub codeAt_SG_ht_tree i n len) s hp h hc hcold

shrincs_block trProlSym := symRun { noAlias := true } (trC 0 20) (trP 0) 60
shrincs_block trASym    := symRun {} (trC 20 3) (trP 20) 60
shrincs_block trBSym    := symRun {} (trC 23 4) (trP 23) 60
shrincs_block trCSym    := symRun {} (trC 27 6) (trP 27) 60
shrincs_block trDSym    := symRun {} (trC 33 1) (trP 33) 60
shrincs_block trESym    := symRun {} (trC 34 6) (trP 34) 60
shrincs_block trFSym    := symRun {} (trC 40 2) (trP 40) 60
shrincs_block trGSym    := symRun {} (trC 42 1) (trP 42) 60
shrincs_block trHSym    := symRun {} (trC 43 8) (trP 43) 60
shrincs_block trRSym    := symRun {} (trC 51 6) (trP 51) 60
shrincs_block trSSym    := symRun { noAlias := true } (trC 57 13) (trP 57) 60
shrincs_block trTSym    := symRun {} (trC 70 4) (trP 70) 60
shrincs_block trExitSym := symRun {} (trC 74 13) (trP 74) 60

private theorem tr_prol {F l tree H M : Nat} {pr op : Word} (s : MachineState)
    (hpc : s.pc = SG_PC_ht_tree) (hsp : s.getReg .x2 = W (F + 112))
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ 2 ^ 24)
    (ha0 : s.getReg .x10 = W l) (ha1 : s.getReg .x11 = W tree) (ha2 : s.getReg .x12 = W H)
    (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = W M) :
    ∃ t, ColdSteps s 20 20 t ∧ t.pc = trP 20 ∧ RegsPreserved treeAll s t ∧ MemEqOutside [(F, F + 112)] s t ∧
      TreeRegs t F l tree H M pr op 0 ∧ Saved treeSave F s t ∧ t.getMem (W (F + 96)) = s.getReg .x16 := by
  obtain ⟨e0, e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e96⟩ := treeFrame F
  have h1 : ColdSteps s 20 20 (trProlSym.res.toState s) :=
    trBlockNA trProlSym (by decide) s (hpc.trans (by decide)) (by
      ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trProlSym.res, hsp, W,
          e0, e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e96]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega)))
  let t := trProlSym.res.toState s
  have hmem : MemEqOutside [(F, F + 112)] s t := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha _ List.mem_cons_self
    simp only [trProlSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;>
      simp only [Addr.eval, E.eval, hsp, W, e0, e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e96, BitVec.toNat_ofNat] at h0 <;> omega
  have hsaved : Saved treeSave F s t := by
    intro p hp
    simp only [treeSave, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
      simp only [t, Result.toState_getMem, trProlSym.res, memEval, Addr.eval, E.eval, hsp, W,
        e0, e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e96]
      memw)
  have htab : t.getMem (W (F + 96)) = s.getReg .x16 := by
    simp only [t, Result.toState_getMem, trProlSym.res, memEval, Addr.eval, E.eval, hsp, W,
      e0, e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e96]
    memw
  refine ⟨t, h1, rfl, (SymState.regsPreserved (clob := [.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22]) rfl s _).mono (by decide),
    hmem, ⟨by ev [t, trProlSym.res, hsp, W, e0, Nat.add_zero], ha0, ha1, ha2, ha3, ha4, ha5, rfl⟩, hsaved, htab⟩

private theorem tr_exit {F : Nat} (s : MachineState) (hpc : s.pc = trP 74)
    (hsp : s.getReg .x2 = W F) (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 13 13 t ∧ t.pc = s.getMem (W F) &&& ~~~1#64 ∧
      RegsPreserved (.x2 :: treeSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = W (F + 112) ∧ ∀ p ∈ treeSave, t.getReg p.1 = s.getMem (W (F + p.2)) := by
  have h1 : ColdSteps s 13 13 (trExitSym.res.toState s) :=
    trBlock trExitSym (by decide) s hpc (by
      ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trExitSym.res, hsp, W, BitVec.add_zero, bv_ofNat_add]
      repeat first
        | constructor
        | exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega)))
  let t := trExitSym.res.toState s
  refine ⟨t, h1,
    by simp only [t, Result.toState_pc, trExitSym.res, E.eval, BinOp.eval, hsp, W, BitVec.add_zero]; rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _,
    by simp only [t, Result.toState_getReg, trExitSym.res, RegFile.get, E.eval, BinOp.eval, hsp, W, bv_ofNat_add], ?_⟩
  intro p hp
  simp only [treeSave, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [t, Result.toState_getReg, trExitSym.res, RegFile.get, E.eval, BinOp.eval, hsp, W, BitVec.add_zero, bv_ofNat_add, Nat.add_zero]

private theorem tr_A {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 20)
    (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) :
    ∃ t, ColdSteps s 3 6 t ∧ t.pc = (if i % 12 = 0 then trP 23 else trP 33) ∧
      RegsPreserved [.x5, .x6] s t ∧ t.getReg .x6 = 12#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, trBlock trASym (by decide) s hpc trivial, ?_, SymState.regsPreserved rfl s _, rfl, SymState.memEq_of_nil rfl s _⟩
  ev [trASym.res, h.r22, rv64_remu_ofNat i 12 hi (by decide) (by decide)]
  by_cases h0 : i % 12 = 0
  · rw [h0]; decide
  · have hne : (BitVec.ofNat 64 (i % 12) != 0#64) = true := bne_iff_ne.mpr (ofNat_ne (by omega) (by decide) h0)
    rw [hne, if_neg h0]; decide

private theorem tr_B {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 23)
    (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) (h6 : s.getReg .x6 = 12#64) :
    ∃ t, ColdSteps s 4 10 t ∧ t.pc = (if W (i / 12) = rv64_divu pr 12#64 then trP 33 else trP 27) ∧
      RegsPreserved [.x5, .x12, .x23] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x12 = W (i / 12) ∧ t.getReg .x23 = coefBufB := by
  have e : rv64_divu (W i) 12#64 = W (i / 12) := rv64_divu_ofNat i 12 hi (by decide) (by decide)
  refine ⟨_, trBlock trBSym (by decide) s hpc trivial, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _,
    by ev [trBSym.res, h.r22, h6, e], rfl⟩
  ev [trBSym.res, h.r22, h.r19, h6, e]
  by_cases h0 : W (i / 12) = rv64_divu pr 12#64
  · rw [if_pos h0, if_pos (beq_iff_eq.mpr h0)]; decide
  · rw [if_neg h0, if_neg (fun h' => h0 (beq_iff_eq.mp h'))]; decide

private theorem tr_C {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 27)
    (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ 2 ^ 24) (h23 : s.getReg .x23 = coefBufB) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = SG_PC_mulmod + FIELD_coefs ∧ t.getReg .x1 = trP 33 ∧
      RegsPreserved [.x1, .x10, .x11, .x13, .x14, .x23] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = W l ∧ t.getReg .x11 = W tree ∧ t.getReg .x13 = W (htN l) ∧
      t.getReg .x14 = coefBufA ∧ t.getReg .x23 = coefBufA := by
  refine ⟨_, trBlock trCSym (by decide) s hpc (by
    ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trCSym.res, h.r21, W, bv_ofNat_add]
    exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hMlo; omega))),
    by simp only [Result.toState_pc, trCSym.res, E.eval]; decide, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _,
    h.r8, h.r9, by ev [trCSym.res, h.r21, hm.m8],
    by ev [trCSym.res, h23]; decide, by ev [trCSym.res, h23]; decide⟩

private theorem tr_D {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 33)
    (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = (if W i = pr then trP 34 else trP 40) ∧
      RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, trBlock trDSym (by decide) s hpc trivial, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  ev [trDSym.res, h.r22, h.r19]
  by_cases h0 : W i = pr
  · rw [if_pos h0, if_neg (fun h' => bne_iff_ne.mp h' h0)]; decide
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; decide

private theorem tr_E (s : MachineState) (hpc : s.pc = trP 34) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = trP 51 ∧ RegsPreserved [.x5, .x10, .x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem ADDR_AUTH0 ∧ t.getReg .x11 = s.getMem (ADDR_AUTH0 + 8#64) ∧ t.getReg .x12 = s.getMem (ADDR_AUTH0 + 16#64) :=
  ⟨_, trBlock trESym (by decide) s hpc (by ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trESym.res]),
    by simp only [Result.toState_pc, trESym.res, E.eval]; decide, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl, rfl, rfl⟩

private theorem tr_F {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 40)
    (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = (if W i = op then trP 42 else trP 43) ∧
      RegsPreserved [.x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = 0#64 := by
  refine ⟨_, trBlock trFSym (by decide) s hpc trivial, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl⟩
  ev [trFSym.res, h.r22, h.r20]
  by_cases h0 : W i = op
  · rw [if_pos h0, if_neg (fun h' => bne_iff_ne.mp h' h0)]; decide
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; decide

private theorem tr_G {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 42)
    (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = trP 43 ∧ RegsPreserved [.x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = W (slotA (1 + htChainOff l)) :=
  ⟨_, trBlock trGSym (by decide) s hpc (by
    ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trGSym.res, h.r21, W, bv_ofNat_add]
    exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hMlo; omega))),
    rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, by ev [trGSym.res, h.r21, hm.m112]⟩

private theorem tr_H {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 43)
    (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l) (hl : l < 4)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 8 8 t ∧ t.pc = SG_PC_ht_leaf ∧ t.getReg .x1 = trP 51 ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x14, .x15, .x16] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = W l ∧ t.getReg .x11 = W tree ∧ t.getReg .x12 = W i ∧
      t.getReg .x14 = W (htL l) ∧ t.getReg .x15 = W (htW l - 1) ∧ t.getReg .x16 = s.getReg .x23 := by
  refine ⟨_, trBlock trHSym (by decide) s hpc (by
    ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trHSym.res, h.r21, W, bv_ofNat_add]
    refine ⟨safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hMlo; omega)),
            safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hMlo; omega))⟩),
    by simp only [Result.toState_pc, trHSym.res, E.eval], rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _,
    h.r8, h.r9, h.r22, by ev [trHSym.res, h.r21, hm.m24], ?_, rfl⟩
  ev [trHSym.res, h.r21, hm.m32]
  interval_cases l <;> decide

private theorem tr_R {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 51)
    (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = SG_PC_leaf_pos ∧ t.getReg .x1 = trP 57 ∧
      RegsPreserved [.x1, .x10, .x11, .x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = W i ∧ t.getReg .x11 = W (htDeep l) ∧
      t.getReg .x13 = s.getReg .x10 ∧ t.getReg .x14 = s.getReg .x11 ∧ t.getReg .x15 = s.getReg .x12 :=
  ⟨_, trBlock trRSym (by decide) s hpc (by
    ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trRSym.res, h.r21, W, bv_ofNat_add]
    exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hMlo; omega))),
    by simp only [Result.toState_pc, trRSym.res, E.eval], rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _,
    h.r22, by ev [trRSym.res, h.r21, hm.m104], rfl, rfl, rfl⟩

private theorem tr_S {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 57)
    (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ 2 ^ 24)
    (hH8 : H % 8 = 0) (hH : H + 0x10000 ≤ 0x200000) (hq : leafSlot l i < 2048)
    (hhb : htHeight l ≤ 10) (hh : shallow l i ≤ htHeight l) (hi : i < 1000) (hN : htN l ≤ 992)
    (h10 : s.getReg .x10 = W (leafIdx l i)) (h11 : s.getReg .x11 = W (shallow l i)) :
    ∃ t, ColdSteps s 13 13 t ∧ t.pc = (if i + 1 < htN l then trP 20 else trP 70) ∧
      RegsPreserved [.x5, .x6, .x22] s t ∧ MemEqOutside [(H + 32 * leafSlot l i, H + 32 * leafSlot l i + 32)] s t ∧
      t.getReg .x22 = W (i + 1) ∧
      t.getMem (W (H + 32 * leafSlot l i)) = s.getReg .x13 ∧
      t.getMem (W (H + 32 * leafSlot l i) + 8#64) = s.getReg .x14 ∧
      t.getMem (W (H + 32 * leafSlot l i) + 16#64) = s.getReg .x15 := by
  have e1 : (1#64 <<< ((BitVec.ofNat 64 (htHeight l) - BitVec.ofNat 64 (shallow l i) : Word).toNat % 64) : Word) = BitVec.ofNat 64 (2 ^ (htHeight l - shallow l i)) := by
    rw [bv_ofNat_sub hh (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : htHeight l - shallow l i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega), show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, TreeT.shl_ofNat, Nat.one_mul]
  have e2 : (BitVec.ofNat 64 H + (BitVec.ofNat 64 (2 ^ (htHeight l - shallow l i)) + BitVec.ofNat 64 (leafIdx l i)) <<< ((5#64 : Word).toNat % 64) : Word) = BitVec.ofNat 64 (H + 32 * leafSlot l i) := by
    rw [← BitVec.ofNat_add, show (5#64 : Word).toNat % 64 = 5 from rfl, TreeT.shl_ofNat, ← BitVec.ofNat_add, Nat.mul_comm _ (2 ^ 5)]; rfl
  have e2' : (BitVec.ofNat 64 H + BitVec.ofNat 64 (2 ^ (htHeight l - shallow l i) + leafIdx l i) <<< 5 : Word) = BitVec.ofNat 64 (H + 32 * leafSlot l i) := by
    rw [← BitVec.ofNat_add, show (5#64 : Word).toNat % 64 = 5 from rfl] at e2; exact e2
  have e4 : (W i + 1#64 : Word) = W (i + 1) := (BitVec.ofNat_add _ _).symm
  generalize leafSlot l i = q at *
  have st : ColdSteps s 13 13 (trSSym.res.toState s) :=
    trBlockNA trSSym (by decide) s hpc (by
      ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trSSym.res, h.r21, h.r18, h10, h11, hm.m0, W, e1, e2, e2', BitVec.add_zero, bv_ofNat_add]
      repeat first
        | constructor
        | exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hMlo; omega))
        | exact safe8 (by omega) (by omega) (Or.inl (by omega))
        | exact ofNat_ne (by omega) (by omega) (by unfold VM_HI at hMlo; omega))
  let t := trSSym.res.toState s
  have hpc' : t.pc = if i + 1 < htN l then trP 20 else trP 70 := by
    ev [t, trSSym.res, h.r22, h.r21, hm.m8, e4, ult_ofNat (show i + 1 < 2 ^ 64 by omega) (show htN l < 2 ^ 64 by omega)]
    by_cases h0 : i + 1 < htN l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> decide
  have hmem : MemEqOutside [(H + 32 * q, H + 32 * q + 32)] s t := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have ha' := ha _ List.mem_cons_self
    simp only [trSSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> rintro rfl <;>
      simp only [Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, W, e1, show (5#64 : Word).toNat % 64 = 5 from rfl, e2, e2', BitVec.add_zero, bv_ofNat_add, BitVec.toNat_ofNat, Nat.reducePow] at ha' <;> omega
  refine ⟨t, st, hpc', SymState.regsPreserved rfl s _, hmem, (congrArg (· + 1#64) h.r22).trans e4, ?_, ?_, ?_⟩ <;>
    (simp only [t, Result.toState_getMem, trSSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, W, e1, show (5#64 : Word).toNat % 64 = 5 from rfl, e2, e2', BitVec.add_zero, bv_ofNat_add]; memw)

private theorem tr_T {F l tree H M i : Nat} {pr op : Word} (s : MachineState) (hpc : s.pc = trP 70)
    (h : TreeRegs s F l tree H M pr op i) (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = SG_PC_ms_search ∧ t.getReg .x1 = trP 74 ∧
      RegsPreserved [.x1, .x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem (W (F + 96)) ∧ t.getReg .x11 = W H ∧ t.getReg .x12 = W tree :=
  ⟨_, trBlock trTSym (by decide) s hpc (by
    ev [Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, trTSym.res, h.r2, W, bv_ofNat_add]
    exact safe8 (by omega) (by omega) (Or.inr (by unfold VM_HI at hFlo; omega))),
    by simp only [Result.toState_pc, trTSym.res, E.eval], rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _,
    by ev [trTSym.res, h.r2, W, bv_ofNat_add], h.r18, h.r9⟩

/-! ### Section 3: Low-Layer Tree Loop (`l < 3`) & `guest_ht_tree_u` -/

private theorem cold_group_head {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128}
    {pre : Option Pre} {opn : Option Nat} {ds : List Nat}
    (C : TreeCtx s F l tree H M pr op seed pre opn ds) (hFvm : VM_HI + 80 ≤ F)
    (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 12 * g < htN l)
    (I : LeavesInv F l tree H M pr op opn s (12 * g) xs t) (hpc : t.pc = trP 20) :
    GuestRun t (coM seed l tree pre g) 210720 13 (fun u co =>
      u.pc = trP 33 ∧ LeavesInv F l tree H M pr op opn s (12 * g) xs u ∧
      (∃ cb, (cb = coefBufA ∨ cb = coefBufB) ∧ u.getReg .x23 = cb ∧ CoefAt u cb co)) := by
  have hN := TreeT.htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hMhi := C.Mhi; rw [hmb] at hMhi
  have hMvm : VM_HI ≤ M := by omega
  have keepI : ∀ u : MachineState, RegsPreserved (.x23 :: callerClob) t u →
      MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (0x5c00, 0x5f28), (F - 160, F)] t u →
      LeavesInv F l tree H M pr op opn s (12 * g) xs u := by
    intro u hr hm
    have K : ∀ b : Word, (0x19c0 ≤ b.toNat ∧ b.toNat < 0x4000 ∨ 0x5f28 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) → u.getMem b = t.getMem b :=
      fun b h1 h2 => hm b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
    refine ⟨I.regs.keep hr (by decide), I.keep.trans hr (fun _ h => h) (by decide), fun b hb => ?_, fun p hp => ?_, ?_, I.len, I.lt, fun j hj => ?_, fun lf hlf hj c hc => ?_⟩
    · have hb'' := hb
      simp only [treeW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb''
      rw [hm b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), I.mem b hb]
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; omega) (by natw; omega)]; exact I.saved p hp
    · rw [K _ (by natw; omega) (by natw; omega)]; exact I.tab
    · have hbj := leafSlot_bd C.hl (by omega : j < htN l)
      obtain ⟨e0, e8, e16⟩ := I.nodes j hj
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega)] <;> assumption
    · have hso : htChainOff l + htL l ≤ 132 := by rcases TreeT.layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
      have hsl : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
      have e := I.opened lf hlf hj c hc; rw [hsl] at e ⊢
      obtain ⟨e0, e8, e16⟩ := e
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega)] <;> assumption
  obtain ⟨t1, a1, p1, r1, x6, m1⟩ := tr_A t hpc I.regs (by omega)
  rw [if_pos (by omega)] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x12, x23⟩ := tr_B t1 p1 R1 (by omega) x6
  rw [Nat.mul_div_cancel_left _ (by decide)] at p2 x12
  have R12 : RegsPreserved (.x23 :: callerClob) t t2 := r1.trans r2 (by decide) (by decide)
  have M2 : ∀ b, t2.getMem b = t.getMem b := fun b => (m2 b).trans (m1 b)
  have I2 := keepI t2 R12 (fun b _ => M2 b)
  by_cases hp : ∃ p, pre = some p ∧ p.lf / 12 = g
  · rw [if_pos ((C.hprg g (by omega)).mpr hp)] at p2
    obtain ⟨p, hp, hpg⟩ := hp
    rw [show coM seed l tree pre g = pure p.coefs by rw [hp]; exact if_pos hpg]
    exact (GuestRun.steps (a1.trans a2) (by decide) (GuestRun.ret ⟨p2, I2, _, Or.inr rfl, x23, ((C.still I2.mem).2.2.1 p hp).2⟩)).mono (by decide) (by decide) (fun _ _ h => h)
  · rw [if_neg (fun h => hp ((C.hprg g (by omega)).mp h))] at p2
    have hM : coM seed l tree pre g = coefsM seed l tree g := by
      unfold coM; cases pre with | none => rfl | some p => exact if_neg fun h => hp ⟨p, rfl, h⟩
    rw [hM]
    obtain ⟨t3, a3, p3, ra3, r3, m3, x10, x11, x13, x14, y23⟩ := tr_C t2 p2 I2.regs (C.still I2.mem).1 C.M8 hMvm (by omega) x23
    have R3 : RegsPreserved (.x23 :: callerClob) t t3 := R12.trans r3 (fun _ h => h) (by decide)
    have M3 : ∀ b, t3.getMem b = t.getMem b := fun b => (m3 b).trans (M2 b)
    have I3 := keepI t3 R3 (fun b _ => M3 b)
    have sp3 : (t3.getReg .x2).toNat = F := by rw [I3.regs.r2, BitVec.toNat_ofNat]; omega
    have hrun := hyb_coefs_g t3 p3 seed l tree g coefBufA C.hl (by unfold nGrps; omega) (Or.inl rfl)
      ⟨by rw [sp3]; exact hF8, by rw [sp3]; omega, by rw [sp3]; omega⟩ (by rw [sp3]; exact hFvm) (C.still I3.mem).2.1
      x10 x11 ((r3 _ (by decide)).trans x12) x13 x14
    refine (GuestRun.steps ((a1.trans a2).trans a3) (by decide) hrun).mono (by decide) le_rfl fun u co ⟨⟨q1, q2, q3⟩, q4, _⟩ => ?_
    refine ⟨q1.trans (by rw [ra3]; decide),
      keepI u (R3.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)) fun b hb => ?_,
      _, Or.inl rfl, (q2 _ (by decide)).trans y23, q4⟩
    rw [q3 b, M3]
    simp only [stk, sp3, show coefBufA.toNat = 0x5c00 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb ⊢
    omega

private theorem cold_leaf_step_low {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128}
    {pre : Option Pre} {opn : Option Nat} {ds : List Nat}
    (C : TreeCtx s F l tree H M pr op seed pre opn ds) (hl3 : l < 3) (hFvm : VM_HI + 160 ≤ F)
    (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB) (i : Nat) (xs : List (Node × List Node)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M pr op opn s i xs t) (hpc : t.pc = trP 33) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    GuestRun t (leaf1M l tree pre ds co i) 117140 (htL l * (htW l - 1) + 2 + dblN l) (fun u a =>
      u.pc = (if i + 1 < htN l then trP 20 else trP 70) ∧
      LeavesInv F l tree H M pr op opn s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) := by
  have hN := TreeT.htN_bd C.hl
  have hb := leafSlot_bd C.hl hi
  have hoR := opR_bd C.hl opn
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hMhi := C.Mhi; rw [hmb] at hMhi
  have hMvm : VM_HI ≤ M := by omega
  have hhb : htHeight l ≤ 10 := by interval_cases l <;> decide
  -- First get leaf `i` in `x10..x12` at `trP 51`
  have hget : GuestRun t (leaf1M l tree pre ds co i) 116360 (htL l * (htW l - 1) + 2 + dblN l) (fun u a =>
      u.pc = trP 51 ∧ NodeRegs u .x10 .x11 .x12 a.1 ∧ RegsPreserved callerClob t u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), if opn = some i then opR l opn else (0, 0), (F - 160, F)] t u ∧
      InLeaf l a.1 ∧ (opn = some i → ∀ c < htL l, NodeAt u (W (slotA (1 + htChainOff l + c))) (a.2.getD c 0))) := by
    obtain ⟨S1, _, S3, S4⟩ := C.still I.mem
    obtain ⟨t1, a1, p1, r1, m1⟩ := tr_D t hpc I.regs
    by_cases hp : ∃ p, pre = some p ∧ p.lf = i
    · rw [if_pos ((C.hpr i (by omega)).mpr hp)] at p1
      obtain ⟨p, hp, hpi⟩ := hp
      obtain ⟨t2, a2, p2, r2, m2, v0, v1, v2⟩ := tr_E t1 p1
      rw [show leaf1M l tree pre ds co i = pure (p.nd, []) by rw [hp]; exact if_pos hpi]
      obtain ⟨g1, g2, g3⟩ := (S3 p hp).1
      exact (GuestRun.steps (a1.trans a2) le_rfl (GuestRun.ret ⟨p2, ⟨v0.trans ((m1 _).trans g1), v1.trans ((m1 _).trans g2), v2.trans ((m1 _).trans g3)⟩,
        r1.trans r2 (by decide) (by decide), fun a _ => (m2 a).trans (m1 a), (C.hpre p hp).2.1, fun h => absurd hpi ((C.hopn i h).2.1 p hp)⟩)).mono
        (by decide) (Nat.zero_le _) (fun _ _ h => h)
    · rw [if_neg (fun h => hp ((C.hpr i (by omega)).mp h))] at p1
      have hM : leaf1M l tree pre ds co i = htLeafM l tree i co ds := by
        unfold leaf1M; cases pre with | none => rfl | some p => exact if_neg fun h => hp ⟨p, rfl, h⟩
      rw [hM]
      have R1 := I.regs.keep r1 (by decide)
      obtain ⟨t2, a2, p2, r2, m2, x13⟩ := tr_F t1 p1 R1
      have mk : ∀ {v : MachineState}, (∀ a, v.getMem a = t.getMem a) → MetaR v M l := fun hv =>
        ⟨(hv _).trans S1.m0, (hv _).trans S1.m8, (hv _).trans S1.m24, (hv _).trans S1.m32, (hv _).trans S1.m104, (hv _).trans S1.m112⟩
      obtain ⟨t3, kk, sv, hkk, a3, p3, r3, m3, y13, hsv⟩ : ∃ t3 kk sv, kk ≤ 1 ∧ ColdSteps t2 kk kk t3 ∧ t3.pc = trP 43 ∧ RegsPreserved [.x13] t2 t3 ∧
          (∀ a, t3.getMem a = t2.getMem a) ∧ t3.getReg .x13 = W sv ∧ sv = if opn = some i then slotA (1 + htChainOff l) else 0 := by
        by_cases ho : opn = some i
        · rw [if_pos ((C.hop i (by omega)).mpr ho)] at p2
          obtain ⟨t3, h1, h2, h3, h4, h5⟩ := tr_G t2 p2 (R1.keep r2 (by decide)) (mk fun a => (m2 a).trans (m1 a)) C.M8 hMvm (by omega)
          exact ⟨t3, 1, _, le_rfl, h1, h2, h3, h4, h5, (if_pos ho).symm⟩
        · rw [if_neg (fun h => ho ((C.hop i (by omega)).mp h))] at p2
          exact ⟨t2, 0, 0, by decide, PSteps.refl _, p2, RegsPreserved.refl _ _, fun _ => rfl, x13, (if_neg ho).symm⟩
      have M3 : ∀ a, t3.getMem a = t.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
      have R3 : RegsPreserved [.x13] t t3 := (r1.trans r2 (by decide) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)
      obtain ⟨t4, a4, p4, ra4, r4, m4, x10, x11, x12, x14, x15, x16⟩ := tr_H t3 p3 (I.regs.keep R3 (by decide)) (mk M3) C.hl C.M8 hMvm (by omega)
      have M4 : ∀ a, t4.getMem a = t.getMem a := fun a => (m4 a).trans (M3 a)
      have R4 : RegsPreserved callerClob t t4 := R3.trans r4 (by decide) (by decide)
      have sp4 : (t4.getReg .x2).toNat = F := by rw [(I.regs.keep R4 (by decide)).r2, BitVec.toNat_ofNat]; omega
      have hs0 : slotA (1 + htChainOff l) ≠ 0 := by simp [slotA]
      have hrun := guest_ht_leaf_low t4 p4 l tree i co ds cb sv hl3 hi (hcb.imp_right Or.inl)
        (TreeT.coef_keep (rs := []) (fun a _ => M4 a) hco (hcb.imp_right Or.inl) (by simp)) C.hds
        (by rw [hsv]; by_cases ho : opn = some i
            · right; exact ⟨if_pos ho, fun c hc => (M4 _).trans (S4 (by rw [ho]; simp) c hc)⟩
            · left; exact if_neg ho)
        ⟨by rw [sp4]; exact hF8, by rw [sp4]; omega, by rw [sp4]; omega⟩ (by rw [sp4]; exact hFvm)
        x10 x11 x12 ((r4 _ (by decide)).trans y13) x14 x15 (x16.trans ((R3 _ (by decide)).trans h23))
      refine (GuestRun.steps (((a1.trans a2).trans a3).trans a4) le_rfl hrun).mono (by omega) (by omega) fun u a ⟨⟨q1, q2, q3⟩, q4, q5, q6⟩ => ?_
      refine ⟨q1.trans (by rw [ra4]; decide), q4, R4.trans q2 (fun _ h => h) (fun _ h => h), fun b hb => ?_, q5, fun ho c hc => ?_⟩
      · rw [q3 b, M4]
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb ⊢
        refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, by rw [stk, sp4]; exact hb.2.2.2.2⟩
        have hb3 := hb.2.2.2.1
        by_cases ho : opn = some i
        · rw [if_pos ho] at hb3 hsv
          rcases hoR with ⟨e, _⟩ | ⟨_, _, e, _⟩
          · rw [ho] at e; exact absurd e (by simp)
          · rw [e] at hb3; rw [hsv, if_neg hs0]; exact hb3
        · rw [if_neg ho] at hb3 hsv; rw [if_pos hsv]; exact hb3
      · rw [if_pos ho] at hsv
        have := q6 (by rw [hsv]; exact hs0) c hc
        rwa [hsv, show slotA (1 + htChainOff l) + 32 * c = slotA (1 + htChainOff l + c) by simp only [slotA]; omega] at this
  -- Now run `tr_R`, `cold_leaf_pos`, `tr_S` (`6 + 7 + 13 = 26` cold steps -> `780` host cycles)
  refine (GuestRun.andThen (c := 26) hget fun t1 a ⟨p1, v1, r1, m1, lt1, o1⟩ => ?_).mono (by omega) le_rfl (fun _ _ h => h)
  have hiR : (if opn = some i then opR l opn else (0, 0)) = (0, 0) ∨ 0x2000 ≤ (if opn = some i then opR l opn else (0, 0)).1 ∧
      (if opn = some i then opR l opn else (0, 0)).2 ≤ 0x30a0 ∧ (if opn = some i then opR l opn else (0, 0)) = opR l opn ∧ opn = some i := by
    by_cases ho : opn = some i
    · rw [if_pos ho]
      rcases hoR with ⟨e, _⟩ | ⟨e1, e2, _⟩
      · rw [ho] at e; exact absurd e (by simp)
      · exact Or.inr ⟨e1, e2, rfl, ho⟩
    · exact Or.inl (if_neg ho)
  generalize (if opn = some i then opR l opn else (0, 0)) = iR at m1 hiR
  have kR : ∀ r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22], r ∉ callerClob := by decide
  have mem1 : MemEqOutside (treeW F l H opn) s t1 := fun b hb => by
    rw [m1 b, I.mem b hb]
    simp only [treeW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb ⊢
    refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, by omega⟩
    rcases hiR with e | ⟨_, _, e, _⟩
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · rw [e]; exact hb.2.2.2.2.2.1
  have R1 := I.regs.keep r1 kR
  obtain ⟨t2, a2, p2, ra2, r2, m2, x10, x11, x13, x14, x15⟩ := tr_R t1 p1 R1 (C.still mem1).1 C.M8 hMvm (by omega)
  obtain ⟨t3, a3, y10, y11, p3, r3, m3⟩ := cold_leaf_pos t2 p2 l i C.hl hi x10 x11
  have M3 : ∀ b, t3.getMem b = t1.getMem b := fun b => (m3 b (by simp)).trans (m2 b)
  have R3 : RegsPreserved callerClob t1 t3 := r2.trans r3 (by decide) (by decide)
  have hH8 : H % 8 = 0 := by rcases hH with rfl | rfl <;> decide
  have hHbd : H + 0x10000 ≤ 0x200000 := by rcases hH with rfl | rfl <;> decide
  obtain ⟨t4, a4, p4, r4, m4, z22, g0, g8, g16⟩ := tr_S t3 (p3.trans (by rw [ra2]; decide)) (R1.keep R3 kR)
    (C.still (fun b hb => (M3 b).trans (mem1 b hb))).1 C.M8 hMvm (by omega) hH8 hHbd hb.2.2.1 hhb hb.2.2.2 (by omega) hN y10 y11
  have k3 : ∀ r ∈ [Reg.x13, .x14, .x15], t3.getReg r = t2.getReg r := fun r hr => r3 r (by revert r hr; decide)
  have R4 : RegsPreserved (.x22 :: callerClob) t t4 :=
    (r1.trans R3 (fun _ h => h) (fun _ h => h)).trans r4 (c := .x22 :: callerClob) (fun _ h => List.mem_cons_of_mem _ h) (by decide)
  have M4 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), iR, (F - 160, F), (H + 32 * leafSlot l i, H + 32 * leafSlot l i + 32)] t t4 := fun b hb => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb
    rw [m4 b (by simp only [List.forall_mem_singleton]; exact hb.2.2.2.2.2), M3, m1 b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩)]
  have hlen := I.len
  have hiR' : iR = (0, 0) ∨ 0x2000 ≤ iR.1 ∧ iR.2 ≤ 0x30a0 := hiR.imp id fun h => ⟨h.1, h.2.1⟩
  have K : ∀ b : Word, (0x1780 ≤ b.toNat ∧ b.toNat < 0x2000 ∨ 0x30a0 ≤ b.toNat ∧ b.toNat < 0x3600 ∨ 0x38d0 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) →
      (b.toNat < H + 32 * leafSlot l i ∨ H + 32 * leafSlot l i + 32 ≤ b.toNat) → t4.getMem b = t.getMem b := fun b h1 h2 h3 => M4 b (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨by omega, by omega, by omega, ?_, h2, h3⟩
    rcases hiR' with e | e
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · omega)
  refine ⟨t4, 26, le_rfl, PSteps.of_eq ((a2.trans a3).trans a4) (by decide) (by decide), p4, ?_, (R4 _ (by decide)).trans h23, ?_⟩
  · have S := I.regs
    refine ⟨⟨(R4 _ (by decide)).trans S.r2, (R4 _ (by decide)).trans S.r8, (R4 _ (by decide)).trans S.r9, (R4 _ (by decide)).trans S.r18,
      (R4 _ (by decide)).trans S.r19, (R4 _ (by decide)).trans S.r20, (R4 _ (by decide)).trans S.r21, z22⟩,
      I.keep.trans R4 (fun _ h => h) (by decide), fun b hb' => ?_, fun p hp => ?_, ?_, by simp [hlen], ?_, fun j hj => ?_, fun lf hlf hj c hc => ?_⟩
    · have hb'' := hb'; simp only [treeW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb''
      rw [m4 b (by simp only [List.forall_mem_singleton]; omega), M3, mem1 b hb']
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)]; exact I.saved p hp
    · rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)]; exact I.tab
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact I.lt x h
      · rw [List.mem_singleton.mp h]; exact lt1
    · rw [TreeT.getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with hlt
      · have hne := leafSlot_inj C.hl (by omega : j < htN l) hi (by omega)
        have hbj := leafSlot_bd C.hl (by omega : j < htN l)
        obtain ⟨e0, e8, e16⟩ := I.nodes j hlt
        refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)] <;> assumption
      · obtain rfl : j = i := by omega
        exact ⟨g0.trans ((k3 _ (by decide)).trans (x13.trans v1.1)), g8.trans ((k3 _ (by decide)).trans (x14.trans v1.2.1)), g16.trans ((k3 _ (by decide)).trans (x15.trans v1.2.2))⟩
    · have hso : htChainOff l + htL l ≤ 132 := by interval_cases l <;> decide
      have hsl : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
      rw [TreeT.getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with hlt
      · have e : iR = (0, 0) := by
          rcases hiR with e | ⟨_, _, _, e⟩
          · exact e
          · rw [hlf] at e; exact absurd (Option.some.inj e) (by omega)
        refine (I.opened lf hlf hlt c hc).of_memEqOutside M4 ?_ ?_ ?_ <;> (rw [hsl, e]; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
      · obtain rfl : lf = i := by omega
        refine (o1 hlf c hc).of_memEqOutside (fun b hb => (m4 b hb).trans (M3 b)) ?_ ?_ ?_ <;> (rw [hsl]; simp only [List.forall_mem_singleton]; natw; omega)
  · have hcl := hco.len
    have hbn : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 := by rcases hcb with rfl | rfl <;> decide
    refine TreeT.coef_keep M4 hco (hcb.imp_right Or.inl) ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩
    rcases hiR' with e | e
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · omega

private theorem cold_group_step_low {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128}
    {pre : Option Pre} {opn : Option Nat} {ds : List Nat}
    (C : TreeCtx s F l tree H M pr op seed pre opn ds) (hl3 : l < 3) (hFvm : VM_HI + 160 ≤ F)
    (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 12 * g < htN l)
    (I : LeavesInv F l tree H M pr op opn s (12 * g) xs t) (hpc : t.pc = trP 20) :
    GuestRun t (coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0)
      1620000 (12 * (htL l * (htW l - 1) + 2 + dblN l) + 13) (fun u ys =>
      u.pc = (if 12 * g + grpLeaves l g < htN l then trP 20 else trP 70) ∧
      LeavesInv F l tree H M pr op opn s (12 * g + grpLeaves l g) (xs ++ ys) u) := by
  have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
  refine (GuestRun.bind (K' := 12 * 117320) (B' := 12 * (htL l * (htW l - 1) + 2 + dblN l))
    (cold_group_head C (by omega) g xs t hg I hpc) fun t1 co ⟨p1, I1, cb, hcb, h23, hco⟩ => ?_).mono
    (by decide) (by omega) (fun _ _ h => h)
  let J := fun j ys u => u.pc = (if j < grpLeaves l g then trP 33 else if 12 * g + j < htN l then trP 20 else trP 70) ∧
    LeavesInv F l tree H M pr op opn s (12 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co
  have hloop := GuestRun.seq (f := fun j => leaf1M l tree pre ds co (12 * g + j)) (n := grpLeaves l g)
    (K := 117320) (B := htL l * (htW l - 1) + 2 + dblN l) J (fun j ys u hj _ ⟨q1, q2, q3, q4⟩ => by
      rw [if_pos hj] at q1
      refine (guestAndThen (c := 6) (cold_leaf_step_low C hl3 hFvm co cb hcb (12 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4)
        fun v a ⟨e1, e2, e3, e4⟩ => ?_).mono (by decide) le_rfl (fun _ _ h => h)
      rw [List.append_assoc] at e2
      by_cases hj' : j + 1 < grpLeaves l g
      · rw [if_pos (by omega)] at e1
        obtain ⟨w, b1, b2, b3, _, b4⟩ := tr_A v e1 e2.regs (by have := TreeT.htN_bd C.hl; omega)
        rw [if_neg (by omega)] at b2
        have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
        exact ⟨w, 3, 6, by decide, le_rfl, b1, by rw [b2, if_pos hj'],
          ⟨e2.regs.keep b3 (by decide), e2.keep.trans b3 (fun _ h => h) (by decide), fun b hb => (b4 b).trans (e2.mem b hb),
           fun p hp => (b4 _).trans (e2.saved p hp), (b4 _).trans e2.tab, e2.len, e2.lt, fun j' hj'' => nk (e2.nodes j' hj''),
           fun lf h1 h2 c hc => nk (e2.opened lf h1 h2 c hc)⟩,
          (b3 _ (by decide)).trans e3, TreeT.coef_keep (rs := []) (fun a _ => b4 a) e4 (hcb.imp_right Or.inl) (by simp)⟩
      · exact ⟨v, 0, 0, le_rfl, by decide, PSteps.refl _, by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩)
    ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
  refine hloop.mono (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)) fun u ys ⟨_, q1, q2, _, _⟩ => ?_
  rw [if_neg (by omega)] at q1
  exact ⟨q1, by simpa using q2⟩

private theorem cold_leaves_low {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128}
    {pre : Option Pre} {opn : Option Nat} {ds : List Nat}
    (C : TreeCtx s F l tree H M pr op seed pre opn ds) (hl3 : l < 3) (hFvm : VM_HI + 160 ≤ F)
    (t : MachineState) (I : LeavesInv F l tree H M pr op opn s 0 [] t) (hpc : t.pc = trP 20) :
    GuestRun t (htLeavesM seed l tree pre ds) (nGrps l * 1620000) (nGrps l * (12 * (htL l * (htW l - 1) + 2 + dblN l) + 13))
      (fun u xs => u.pc = trP 70 ∧ LeavesInv F l tree H M pr op opn s (htN l) xs u) := by
  have e : htLeavesM seed l tree pre ds = List.flatten <$> seqM (fun g => coM seed l tree pre g >>= fun co =>
      seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0) (nGrps l) 0 := by
    rw [map_eq_bind_pure_comp]
    cases pre with
    | none => rfl
    | some p =>
      unfold htLeavesM
      refine congrArg (fun f => seqM f (nGrps l) 0 >>= pure ∘ List.flatten) (funext fun g => ?_)
      simp only [coM, leaf1M]; split_ifs <;> rfl
  have hN0 : 0 < htN l := by interval_cases l <;> decide
  have hgn : nGrps l = (htN l + 11) / 12 := rfl
  have hloop := GuestRun.seq (n := nGrps l) (K := 1620000) (B := 12 * (htL l * (htW l - 1) + 2 + dblN l) + 13)
    (f := fun g => coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0)
    (fun g xss u => u.pc = (if 12 * g < htN l then trP 20 else trP 70) ∧ LeavesInv F l tree H M pr op opn s (min (12 * g) (htN l)) xss.flatten u)
    (fun g xss u hg _ ⟨q1, q2⟩ => by
      have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
      rw [if_pos (by omega)] at q1; rw [Nat.min_eq_left (by omega)] at q2
      refine (cold_group_step_low C hl3 hFvm g _ u (by omega) q2 q1).mono le_rfl le_rfl fun v ys ⟨e1, e2⟩ => ?_
      refine ⟨?_, ?_⟩
      · rw [e1]
        by_cases h : 12 * g + grpLeaves l g < htN l
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      · rw [List.flatten_append, List.flatten_singleton, show min (12 * (g + 1)) (htN l) = 12 * g + grpLeaves l g by omega]; exact e2)
    ⟨by rw [hpc, if_pos (by omega)], by rw [Nat.mul_zero, Nat.zero_min]; exact I⟩
  rw [e]
  refine (guestRun_map List.flatten hloop).mono le_rfl le_rfl fun u ys ⟨xss, ⟨_, q1, q2⟩, hfl⟩ => ?_
  subst hfl; rw [if_neg (by omega)] at q1; rw [Nat.min_eq_right (by omega)] at q2; exact ⟨q1, q2⟩

/-- Cold guest `CODE_ht_tree` for layers `0..2` (`htTreeU fullUP seed l tree (some pre) ds tr lf cr`). -/
theorem guest_ht_tree_u (g : MachineState) (seed : BitVec 128) (l tree tr lf cr : Nat)
    (pre : Pre) (opn : Nat) (ds : List Nat) (m mu tab : Word)
    (hpc : g.pc = SG_PC_ht_tree) (hl3 : l < 3) (htr : tree < 2 ^ 64) (hrt : tr < 2 ^ 64)
    (hlf : lf < htN (l + 1)) (hcr : cr < htCarryT (l + 1))
    (hub : UBAt g l tr lf cr mu) (hup : UpAt g l mu)
    (hm : MetaAt g m l) (hm8 : m.toNat % 8 = 0) (hmlo : (g.getReg .x2).toNat ≤ m.toNat) (hmhi : m.toNat + 128 ≤ MEMORY_BYTES)
    (htab : MsTabAt g tab l) (ht8 : tab.toNat % 8 = 0) (htlo : (g.getReg .x2).toNat ≤ tab.toNat) (hthi : tab.toNat + 640 ≤ MEMORY_BYTES)
    (hseed : SkSeedInMem g seed)
    (hp1 : pre.lf < htN l) (hp2 : InLeaf l pre.nd) (hp3 : NodeAt g ADDR_AUTH0 pre.nd) (hp4 : CoefAt g coefBufB pre.coefs)
    (ho1 : opn < htN l) (ho2 : pre.lf ≠ opn) (hwd : WDigs g ds (htL l)) (hds : ∀ c, ds.getD c 0 < htW l)
    (hsp : StackMS g 304) (hvm_sp : VM_HI + 304 ≤ (g.getReg .x2).toNat)
    (ha0 : g.getReg .x10 = W l) (ha1 : g.getReg .x11 = W tree)
    (ha2 : g.getReg .x12 = ADDR_HT_HEAP) (ha3 : g.getReg .x13 = W pre.lf)
    (ha4 : g.getReg .x14 = W opn) (ha5 : g.getReg .x15 = m) (ha6 : g.getReg .x16 = tab) :
    GuestRun g (htTreeU fullUP seed l tree (some pre) ds tr lf cr)
      (trCycCold l + msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + (mTop l + (htShape l).hard)) (trBl l + mTop l) (fun u r =>
      Ret g u callerClob (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1))),
        (ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * 2 ^ htHeight l), (MS_STATE, MS_TAB_END), stk g 304]) ∧
      LeavesAt u ADDR_HT_HEAP l r.nds ∧
      (∀ c < htL l, NodeAt u (W (slotA (1 + htChainOff l + c))) ((r.mids.getD opn []).getD c 0)) ∧
      match r.top with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u ADDR_HT_HEAP (htShape l) p ∧
          WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) := by
  have hl : l < 4 := by omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (g.getReg .x2).toNat = F + 112 := ⟨(g.getReg .x2).toNat - 112, by omega⟩
  have hx2 : g.getReg .x2 = W (F + 112) := by rw [← hF, W, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : W m.toNat = m := by rw [W, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hN := TreeT.htN_bd hl
  have hFvm : VM_HI + 192 ≤ F := by omega
  have hFs : MS_TAB_END + 192 ≤ F := by simp only [MS_TAB_END] at hslo ⊢; omega
  have C : TreeCtx g F l tree 0x100000 m.toNat (W pre.lf) (W opn) seed (some pre) (some opn) ds := by
    refine ⟨hl, by omega, by unfold VM_HI at hFvm; omega, by omega, hm8, by omega, hmhi, Or.inr rfl, ?_, hseed, ?_, ?_, hds, fun i hi => ?_, fun grp hgrp => ?_, fun i hi => ?_⟩
    · rw [← hMe] at hm
      exact ⟨(congrArg g.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · rintro p ⟨⟩; exact ⟨hp1, hp2, hp3, hp4.pos, hp4.len, hp4.lt, hp4.mem, hp4.last⟩
    · rintro x ⟨⟩; exact ⟨ho1, by rintro p ⟨⟩; exact ho2, hwd⟩
    · refine ⟨fun h => ⟨pre, rfl, ?_⟩, by rintro ⟨q, h, rfl⟩; cases h; rfl⟩
      by_contra hne; exact ofNat_ne (by omega) (by omega) (Ne.symm hne) h
    · rw [rv64_divu_ofNat pre.lf 12 (by omega) (by decide) (by decide)]
      refine ⟨fun h => ⟨pre, rfl, ?_⟩, by rintro ⟨q, h, rfl⟩; cases h; rfl⟩
      by_contra hne; exact ofNat_ne (by omega) (by omega) (Ne.symm hne) h
    · refine ⟨fun h => ?_, by rintro ⟨⟩; rfl⟩
      by_contra hne; exact ofNat_ne (by omega) (by omega) (fun e => hne (congrArg some e.symm)) h
  obtain ⟨t1, a1, p1, r1, m1, R1, S1, z1⟩ := tr_prol g hpc hx2 C.F8 (by omega) C.Fhi ha0 ha1 ha2 ha3 ha4 (ha5.trans hMe.symm)
  have I1 : LeavesInv F l tree 0x100000 m.toNat (W pre.lf) (W opn) (some opn) g 0 [] t1 :=
    ⟨R1, r1, fun b hb => m1 b (by simp only [treeW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb ⊢; omega),
      S1, z1, rfl, by simp, fun _ hj => absurd hj (by omega), fun _ _ h => absurd h (by omega)⟩
  unfold htTreeU
  refine (GuestRun.steps a1 le_rfl (GuestRun.bind (cold_leaves_low C hl3 (by omega) t1 I1 p1)
    (K' := 120 + ((msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + (mTop l + (htShape l).hard) + 60) + 390))
    (B' := mTop l + (htShape l).hard) fun t2 xs ⟨p2, I2⟩ => ?_)).mono
    (by clear * -; generalize (htShape l).hard = H0; generalize msCyc l = M0; generalize mTop l = T0; unfold trCycCold; omega)
    (by clear * -; unfold trBl; omega) (fun _ _ h => h)
  obtain ⟨t3, a3, p3, ra3, r3, m3, x10, x11, x12⟩ := tr_T t2 p2 I2.regs C.F8 (by omega) C.Fhi
  have sp3 : t3.getReg .x2 = W F := (r3 _ (by decide)).trans I2.regs.r2
  have sp3n : (t3.getReg .x2).toNat = F := by rw [sp3, W, BitVec.toNat_ofNat]; omega
  have hlen := I2.len
  obtain ⟨nds, hnds⟩ : ∃ nds, xs.map Prod.fst = nds := ⟨_, rfl⟩
  have hnl : nds.length = htN l := by rw [← hnds, List.length_map, hlen]
  have hnt : ∀ x ∈ nds, InLeaf l x := by rw [← hnds]; intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact I2.lt y hy
  have hnd : ∀ i < htN l, NodeAt t3 (W (0x100000 + 32 * leafSlot l i)) (nds.getD i 0) := fun i hi => by
    have h := I2.nodes i hi; rw [← fst_getD, hnds] at h
    exact ⟨(m3 _).trans h.1, (m3 _).trans h.2.1, (m3 _).trans h.2.2⟩
  have hoR := opR_bd hl (some opn)
  have h2H : 2 ^ htHeight l ≤ 1024 := by interval_cases l <;> decide
  have htp : tip0 l ≤ 512 := by interval_cases l <;> decide
  have hFhi := C.Fhi; rw [hmb] at hFhi
  have hMhi := hup.hi; rw [hmb] at hMhi
  have out : ∀ b : Word, (0x4900 ≤ b.toNat ∧ b.toNat < 0x49b8 ∨ 0x10000 ≤ b.toNat ∧ b.toNat < 0x50000 ∨ F + 112 ≤ b.toNat) → t3.getMem b = g.getMem b := fun b hb => by
    rw [m3, I2.mem _ (by
      simp only [treeW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by omega, by omega⟩
      rcases hoR with ⟨h, _⟩ | ⟨e1, e2, _⟩
      · cases h
      · omega)]
  have htab3 : MsTabAt t3 tab l := fun i hi => (out _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega)).trans (htab i hi)
  have ub : ∀ i < 0xb8, t3.getMem (ubA i) = g.getMem (ubA i) := fun i hi => out _ (by rw [ubA, BitVec.toNat_ofNat]; simp only [ADDR_UB, Nat.reducePow]; omega)
  have hub3 : UBAt t3 l tr lf cr mu := ⟨(ub _ (by decide)).trans hub.hdr, (ub _ (by decide)).trans hub.tree, (ub _ (by decide)).trans hub.z0, (ub _ (by decide)).trans hub.z1,
    (ub _ (by decide)).trans hub.carry, (ub _ (by decide)).trans hub.row, (ub _ (by decide)).trans hub.offers, (ub _ (by decide)).trans hub.refused, (ub _ (by decide)).trans hub.state⟩
  have hmu := hup.lo; rw [hF] at hmu
  have hup3 : UpAt t3 l mu := ⟨fun i hi => (out _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega)).trans (hup.row i hi),
    hup.al, by rw [sp3n]; omega, hup.hi, fun k hk x hx => by have := HtS.dp_addr (l := l + 1) (by omega) hk hx; exact (out _ (by rw [BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega)).trans (hup.dp k hk x hx)⟩
  have hrun := hyb_ms_search_u t3 p3 l tree tr lf cr nds mu tab hl3 htr hrt hlf hcr hub3 hup3 htab3 ht8 (by rw [sp3n]; omega) hthi
    (fun i h1 h2 => by
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := tipLeaf_slot hl h1 h2
      have g1 := hnd _ b1; have g2 := hnd _ b3
      rw [b2, show 32 * (2 * i) = 64 * i by omega, W, BitVec.ofNat_add] at g1
      rw [b4, show 32 * (2 * i + 1) = 64 * i + 32 by omega, W, BitVec.ofNat_add] at g2
      exact ⟨g1, g2⟩)
    ⟨by rw [sp3n]; exact C.F8, by rw [sp3n]; omega, by rw [sp3n]; omega⟩ (by rw [sp3n]; exact hFvm)
    (x10.trans (I2.tab.trans ha6)) x11 x12
  simp only [hnds]
  refine (GuestRun.steps a3 le_rfl (GuestRun.bind (K' := 390) (B' := 0) hrun fun t4 top ⟨⟨p4, r4, m4⟩, q4⟩ => ?_)).mono
    le_rfl (Nat.le_of_eq (Nat.add_zero _)) (fun _ _ h => h)
  rw [stk, sp3n] at m4
  obtain ⟨t5, a5, p5, r5, m5, z2, zs⟩ := tr_exit t4 (p4.trans (by rw [ra3]; decide)) ((r4 _ (by decide)).trans sp3) C.F8 (by omega) C.Fhi
  have M5 : MemEqOutside (uMem ++ [(0x100000 + 64, 0x100000 + 64 * tip0 l), (MS_STATE, MS_TAB_END), (F - 192, F)]) t2 t5 := fun b hb => by
    rw [m5, m4 b (by simpa only [show ADDR_HT_HEAP.toNat = 0x100000 from rfl] using hb), m3]
  simp only [uMem, List.cons_append, List.nil_append, ADDR_UB, MS_STATE, MS_TAB_END] at M5 ⊢
  have sv : ∀ p ∈ treeSave, t5.getReg p.1 = g.getReg p.1 := fun p hp => by
    have h104 : p.2 ≤ 80 := by revert p; decide
    rw [zs p hp, ← m5, M5 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_HI at hFvm; natw; omega)]
    exact I2.saved p hp
  refine GuestRun.steps a5 le_rfl (GuestRun.ret ⟨⟨?_, fun reg hreg => ?_, fun b hb => ?_⟩, ⟨hnl, hnt, fun i hi => ?_⟩, fun c hc => ?_, ?_⟩)
  · rw [p5, ← m5, M5 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_HI at hFvm; natw; omega)]
    have := I2.saved (.x1, 0) (by decide)
    rw [Nat.add_zero] at this
    exact congrArg (· &&& ~~~1#64) this
  · by_cases h2 : reg = .x2
    · rw [h2, z2, hx2]
    by_cases hs : reg ∈ treeSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact sv p hp
    · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
      have hA : reg ∉ treeAll := fun h => (h1 reg h).elim hreg (fun h => h.elim h2 hs)
      have hcl3 : ∀ r : Reg, r ∉ callerClob → r ∉ [Reg.x1, .x10, .x11, .x12] := fun r => by cases r <;> decide
      rw [r5 reg (by simp only [List.mem_cons, not_or]; exact ⟨h2, hs⟩), r4 reg hreg, r3 reg (hcl3 reg hreg), I2.keep reg hA]
  · have hb' := hb
    have hso : slotA (1 + htChainOff l) + 32 * htL l = slotA (1 + htChainOff (l + 1)) := by
      interval_cases l <;> decide
    simp only [uMem, ADDR_UB, show ADDR_HT_HEAP.toNat = 0x100000 from rfl, MS_STATE, MS_TAB_END, stk, hF, List.cons_append, List.nil_append,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb'
    have htp2 : 2 * tip0 l ≤ 2 ^ htHeight l := (tree_nums hl).1
    rw [M5 b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
        I2.mem b (by simp only [treeW, opR, Option.some_ne_none, if_false, hso, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
  · have hb := leafSlot_bd hl hi; have hb2 := leafSlot_tip hl hi
    have h := I2.nodes i hi; rw [← fst_getD, hnds] at h
    rw [← BitVec.ofNat_add, show 2 ^ (htHeight l - shallow l i) + leafIdx l i = leafSlot l i from rfl]
    refine h.of_memEqOutside M5 ?_ ?_ ?_ <;> (simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
  · have hso : htChainOff l + htL l ≤ 132 := by interval_cases l <;> decide
    have hsA : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
    have h := I2.opened opn rfl (C.hopn opn rfl).1 c hc; rw [snd_getD]
    refine h.of_memEqOutside M5 ?_ ?_ ?_ <;> (rw [hsA]; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
  · have x5 : t5.getReg .x10 = t4.getReg .x10 := r5 _ (by decide)
    cases top with
    | none => exact x5.trans q4
    | some p => exact ⟨x5.trans q4.1, q4.2.1.congr m5, fun k hk => (m5 _).trans (q4.2.2 k hk)⟩

/-! ### Section 4: Layer 3 Top Tree (`Sparse.treeM searchP seed`) & `guest_ht_tree_3` -/

private abbrev TopRes := (Node × List Node) × Sparse.Slots
private abbrev topW (F : Nat) : List (Nat × Nat) := (0xde0000, 0xfcfb00) :: treeW F 3 0x50000 none
private abbrev TopCtx (s : MachineState) (F M : Nat) (seed : BitVec 128) :=
  TreeCtx s F 3 0 0x50000 M (optR none) (optR none) seed none none []

private structure ColdRows (F M : Nat) (s : MachineState) (i : Nat) (xs : List TopRes) (t : MachineState) : Prop where
  inv : LeavesInv F 3 0 0x50000 M (optR none) (optR none) none {s with mem := t.mem} i (xs.map Prod.fst) t
  mem : MemEqOutside (topW F) s t
  slots : ∀ j < i, SparseSlotsAt t j ((xs.getD j ((0, []), [])).2)

private theorem ColdRows.len {F M i : Nat} {s t : MachineState} {xs : List TopRes}
    (I : ColdRows F M s i xs t) : xs.length = i := by simpa using I.inv.len

private theorem topStill_l {s t : MachineState} {F M : Nat} {seed : BitVec 128}
    (C : TopCtx s F M seed) (hFvm : VM_HI + 160 ≤ F) (mem : MemEqOutside (topW F) s t) : TopCtx {s with mem := t.mem} F M seed := by
  have K : ∀ a : Word, a.toNat < 0x1000 ∨ F + 112 ≤ a.toNat → t.getMem a = s.getMem a := fun a ha =>
    mem a (by simp only [topW, treeW, opR, htHeight, if_true, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_HI at hFvm; omega)
  have hM := C.Mlo; have hi := C.Mhi; unfold MEMORY_BYTES at hi
  refine ⟨C.hl, C.F8, C.Flo, C.Fhi, C.M8, C.Mlo, C.Mhi, C.hH, ?_, ?_, by simp, by simp, C.hds, C.hpr, C.hprg, C.hop⟩
  · obtain ⟨a, b, c, d, e, f⟩ := C.row
    exact ⟨(K _ (by natw; omega)).trans a, (K _ (by natw; omega)).trans b, (K _ (by natw; omega)).trans c,
      (K _ (by natw; omega)).trans d, (K _ (by natw; omega)).trans e, (K _ (by natw; omega)).trans f⟩
  · exact ⟨(K _ (by left; decide)).trans C.seedm.1, (K _ (by left; decide)).trans C.seedm.2⟩

private theorem topRow {s t : MachineState} {F M : Nat} {seed : BitVec 128}
    (C : TopCtx s F M seed) (hFvm : VM_HI + 160 ≤ F) (mem : MemEqOutside (topW F) s t) : MetaR t M 3 :=
  let r := (topStill_l C hFvm mem).row
  ⟨r.m0, r.m8, r.m24, r.m32, r.m104, r.m112⟩

private theorem slotsKeep_l {s t : MachineState} {j : Nat} {cs : Sparse.Slots}
    (hj : j < htN 3) (old : SparseSlotsAt s j cs)
    (keep : ∀ a : Word, SparseAt.addr j 0 0 ≤ a.toNat → a.toNat < SparseAt.addr (j + 1) 0 0 → t.getMem a = s.getMem a) :
    SparseSlotsAt t j cs := fun c hc k hk => by
  obtain ⟨h, nd⟩ := old c hc k hk
  change j < 412 at hj; change c < 22 at hc
  refine ⟨h, (keep _ ?_ ?_).trans nd.1, (keep _ ?_ ?_).trans nd.2.1, (keep _ ?_ ?_).trans nd.2.2⟩ <;>
    (simp only [BitVec.toNat_ofNat, SparseAt.addr]; rw [Nat.mod_eq_of_lt (by omega)]; omega)

private theorem cold_row_step {s : MachineState} {F M : Nat} {seed : BitVec 128}
    (C : TopCtx s F M seed) (hFvm : VM_HI + 160 ≤ F) (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB)
    (i : Nat) (xs : List TopRes) (t : MachineState) (hi : i < htN 3) (J : ColdRows F M s i xs t)
    (hpc : t.pc = trP 33) (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    GuestRun t (Sparse.leafM i co) 211140 926 (fun u a =>
      u.pc = (if i + 1 < htN 3 then trP 20 else trP 70) ∧
      ColdRows F M s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) := by
  have I := J.inv
  have hN := TreeT.htN_bd C.hl
  have hb := leafSlot_bd C.hl hi
  have hi' : i < 412 := hi
  have hMh := C.Mhi; have hMl := C.Mlo; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl; rw [hmb] at hMh
  have hMvm : VM_HI ≤ M := by omega
  have hget : GuestRun t (Sparse.leafM i co) 210360 926 (fun u a =>
      u.pc = trP 51 ∧ NodeRegs u .x10 .x11 .x12 a.1.1 ∧ RegsPreserved callerClob t u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), sparseLeafArea i, (F - 160, F)] t u ∧
      InLeaf 3 a.1.1 ∧ SparseSlotsAt u i a.2) := by
    have S1 : MetaR t M 3 := topRow C hFvm J.mem
    have ne : W i ≠ optR none := fun h => by obtain ⟨_, no, _⟩ := (C.hpr i (by omega)).mp h; cases no
    obtain ⟨t1, a1, p1, r1, m1⟩ := tr_D t hpc I.regs; rw [if_neg ne] at p1
    obtain ⟨t2, a2, p2, r2, m2, x13⟩ := tr_F t1 p1 (I.regs.keep r1 (by decide)); rw [if_neg ne] at p2
    have M2 : ∀ a, t2.getMem a = t.getMem a := fun a => (m2 a).trans (m1 a)
    have R2 : RegsPreserved [.x13] t t2 := r1.trans r2 (by decide) (fun _ h => h)
    have mk : MetaR t2 M 3 := ⟨(M2 _).trans S1.m0, (M2 _).trans S1.m8, (M2 _).trans S1.m24, (M2 _).trans S1.m32, (M2 _).trans S1.m104, (M2 _).trans S1.m112⟩
    obtain ⟨t3, a3, p3, ra3, r3, m3, x10, x11, x12, x14, x15, x16⟩ := tr_H t2 p2 (I.regs.keep R2 (by decide)) mk C.hl C.M8 hMvm hMh
    have M3 : ∀ a, t3.getMem a = t.getMem a := fun a => (m3 a).trans (M2 a)
    have R3 : RegsPreserved callerClob t t3 := R2.trans r3 (by decide) (by decide)
    have sp3 : (t3.getReg .x2).toNat = F := by rw [(I.regs.keep R3 (by decide)).r2, BitVec.toNat_ofNat]; omega
    have hrun := guest_ht_leaf_sparse t3 p3 i co cb hi (hcb.imp_right Or.inl)
      (TreeT.coef_keep (rs := []) (fun a _ => M3 a) hco (hcb.imp_right Or.inl) (by simp))
      ⟨by rw [sp3]; exact hF8, by rw [sp3]; unfold VM_HI at hFvm; omega, by rw [sp3]; omega⟩ (by rw [sp3]; exact hFvm)
      x10 x11 x12 ((r3 _ (by decide)).trans x13) x14 x15 (x16.trans ((R2 _ (by decide)).trans h23))
    refine (GuestRun.steps ((a1.trans a2).trans a3) le_rfl hrun).mono (by decide) le_rfl fun u a ⟨⟨q1, q2, q3⟩, q4, q5, q6⟩ => ?_
    rw [stk, sp3] at q3
    exact ⟨q1.trans (by rw [ra3]; decide), q4, R3.trans q2 (fun _ h => h) (fun _ h => h), fun b hb => (q3 b hb).trans (M3 b), q5, q6⟩
  refine (GuestRun.andThen (c := 26) hget fun t1 a ⟨p1, v1, r1, m1, lt1, o1⟩ => ?_).mono (by decide) le_rfl (fun _ _ h => h)
  have kR : ∀ r ∈ [Reg.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22], r ∉ callerClob := by decide
  have mem1 : MemEqOutside (topW F) s t1 := fun b h => by
    rw [m1 b, J.mem b h]
    simp only [topW, treeW, sparseLeafArea, SparseAt.addr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h ⊢
    omega
  have R1 := I.regs.keep r1 kR
  obtain ⟨t2, a2, p2, ra2, r2, m2, x10, x11, x13, x14, x15⟩ := tr_R t1 p1 R1 (topRow C hFvm mem1) C.M8 hMvm hMh
  obtain ⟨t3, a3, y10, y11, p3, r3, m3⟩ := cold_leaf_pos t2 p2 3 i C.hl hi x10 x11
  have M3 : ∀ b, t3.getMem b = t1.getMem b := fun b => (m3 b (by simp)).trans (m2 b)
  have R3 : RegsPreserved callerClob t1 t3 := r2.trans r3 (by decide) (by decide)
  obtain ⟨t4, a4, p4, r4, m4, z22, g0, g8, g16⟩ := tr_S t3 (p3.trans (by rw [ra2]; decide)) (R1.keep R3 kR)
    (topRow C hFvm (fun b hb => (M3 b).trans (mem1 b hb))) C.M8 hMvm hMh (by decide) (by decide) hb.2.2.1 (by decide) hb.2.2.2 (by omega) hN y10 y11
  have k3 : ∀ r ∈ [Reg.x13, .x14, .x15], t3.getReg r = t2.getReg r := fun r hr => r3 r (by revert r hr; decide)
  have R4 : RegsPreserved (.x22 :: callerClob) t t4 :=
    (r1.trans R3 (fun _ h => h) (fun _ h => h)).trans r4 (c := .x22 :: callerClob) (fun _ h => List.mem_cons_of_mem _ h) (by decide)
  have M4 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), sparseLeafArea i, (F - 160, F), (0x50000 + 32 * leafSlot 3 i, 0x50000 + 32 * leafSlot 3 i + 32)] t t4 := fun b hb => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb
    rw [m4 b (by simp only [List.forall_mem_singleton]; exact hb.2.2.2.2.2), M3, m1 b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩)]
  have hlen := I.len
  have K : ∀ b : Word, 0x38d0 ≤ b.toNat → (b.toNat < 0xde0000 ∨ 0xfcfb00 ≤ b.toNat) →
      (b.toNat < 0x50000 + 32 * leafSlot 3 i ∨ 0x50000 + 32 * leafSlot 3 i + 32 ≤ b.toNat) →
      (b.toNat < F - 160 ∨ F ≤ b.toNat) → t4.getMem b = t.getMem b := fun b h1 h2 h3 h4 =>
    M4 b (by simp only [sparseLeafArea, SparseAt.addr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  refine ⟨t4, 26, le_rfl, PSteps.of_eq ((a2.trans a3).trans a4) (by decide) (by decide), p4, ?_, (R4 _ (by decide)).trans h23, ?_⟩
  · refine ⟨?_, fun b h => (M4 b ?_).trans (J.mem b h), ?_⟩
    · rw [List.map_append, List.map_singleton]
      have S := I.regs
      refine ⟨⟨(R4 _ (by decide)).trans S.r2, (R4 _ (by decide)).trans S.r8, (R4 _ (by decide)).trans S.r9, (R4 _ (by decide)).trans S.r18,
        (R4 _ (by decide)).trans S.r19, (R4 _ (by decide)).trans S.r20, (R4 _ (by decide)).trans S.r21, z22⟩,
        I.keep.trans R4 (fun _ h => h) (by decide), fun _ _ => rfl, fun p hp => ?_, ?_, by simp [hlen], ?_, fun j hj => ?_, by simp⟩
      · have h104 : p.2 ≤ 80 := by revert p; decide
        rw [K _ (by natw; unfold VM_HI at hFvm; omega) (by natw; unfold VM_HI at hFvm; omega) (by natw; unfold VM_HI at hFvm; omega) (by natw; omega)]; exact I.saved p hp
      · rw [K _ (by natw; unfold VM_HI at hFvm; omega) (by natw; unfold VM_HI at hFvm; omega) (by natw; unfold VM_HI at hFvm; omega) (by natw; omega)]; exact I.tab
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact I.lt x h
        · rw [List.mem_singleton.mp h]; exact lt1
      · rw [TreeT.getD_snoc _ _ _ _ (by omega), hlen]
        split_ifs with hlt
        · have hne := leafSlot_inj C.hl (by omega : j < htN 3) hi (by omega)
          have hbj := leafSlot_bd C.hl (by omega : j < htN 3)
          obtain ⟨e0, e8, e16⟩ := I.nodes j hlt
          refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold VM_HI at hFvm; omega)] <;> assumption
        · obtain rfl : j = i := by omega
          exact ⟨g0.trans ((k3 _ (by decide)).trans (x13.trans v1.1)), g8.trans ((k3 _ (by decide)).trans (x14.trans v1.2.1)), g16.trans ((k3 _ (by decide)).trans (x15.trans v1.2.2))⟩
    · have h512 : 2 ^ htHeight 3 = 512 := rfl
      have hls : leafSlot 3 i < 1024 := by have := hb.2.1; rw [h512] at this; omega
      simp only [topW, treeW, opR, if_true, sparseLeafArea, SparseAt.addr, h512, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h ⊢; omega
    · intro j hj
      have len := J.len
      rw [TreeT.getD_snoc _ _ _ _ (by omega), len]
      split_ifs with hlt
      · exact slotsKeep_l (by omega : j < htN 3) (J.slots j hlt) fun b h1 h2 => M4 b (by
          simp only [sparseLeafArea, SparseAt.addr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h1 h2 ⊢
          have hls := hb.2.2.1; unfold VM_HI at hFvm; omega)
      · obtain rfl : j = i := by omega
        exact slotsKeep_l hi o1 fun b h1 h2 => by rw [m4 b (by simp only [List.forall_mem_singleton, SparseAt.addr] at h1 h2 ⊢; omega), M3]
  · have hcl := hco.len
    have hbn : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 := by rcases hcb with rfl | rfl <;> decide
    refine TreeT.coef_keep M4 hco (hcb.imp_right Or.inl) ?_
    simp only [sparseLeafArea, SparseAt.addr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    unfold VM_HI at hFvm; omega

private theorem cold_rows_group {s : MachineState} {F M : Nat} {seed : BitVec 128}
    (C : TopCtx s F M seed) (hFvm : VM_HI + 160 ≤ F) (g : Nat) (xs : List TopRes) (t : MachineState)
    (hg : 12 * g < htN 3) (J : ColdRows F M s (12 * g) xs t) (hpc : t.pc = trP 20) :
    GuestRun t (coefsM seed 3 0 g >>= fun co => seqM (fun j => Sparse.leafM (12 * g + j) co) (grpLeaves 3 g) 0)
      2750000 (12 * 926 + 13) (fun u ys =>
      u.pc = (if 12 * g + grpLeaves 3 g < htN 3 then trP 20 else trP 70) ∧
      ColdRows F M s (12 * g + grpLeaves 3 g) (xs ++ ys) u) := by
  have hgl : grpLeaves 3 g = min 12 (htN 3 - 12 * g) := rfl
  refine (GuestRun.bind (K' := 12 * 211320) (B' := 12 * 926)
    (cold_group_head (topStill_l C hFvm J.mem) (by omega) g _ t hg J.inv hpc) fun t1 co ⟨p1, I0, cb, hcb, h23, hco⟩ => ?_).mono
    (by decide) (by omega) (fun _ _ h => h)
  have I1 : ColdRows F M s (12 * g) xs t1 := by
    refine ⟨⟨I0.regs, I0.keep, fun _ _ => rfl, I0.saved, I0.tab, I0.len, I0.lt, I0.nodes, I0.opened⟩,
      fun a ha => (I0.mem a (fun b hb => ha b (List.mem_cons_of_mem _ hb))).trans (J.mem a ha), fun j hj => ?_⟩
    exact slotsKeep_l (lt_trans hj hg) (J.slots j hj) fun a ha hb => I0.mem a (by
      have : 12 * g < 412 := hg
      simp only [treeW, opR, htHeight, if_true, SparseAt.addr, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha hb ⊢
      unfold VM_HI at hFvm; omega)
  let KInv := fun j ys u => u.pc = (if j < grpLeaves 3 g then trP 33 else if 12 * g + j < htN 3 then trP 20 else trP 70) ∧
    ColdRows F M s (12 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co
  have hloop := GuestRun.seq (f := fun j => Sparse.leafM (12 * g + j) co) (n := grpLeaves 3 g) (K := 211320) (B := 926) KInv
    (fun j ys u hj _ ⟨q1, q2, q3, q4⟩ => by
      rw [if_pos hj] at q1
      refine (guestAndThen (c := 6) (cold_row_step C hFvm co cb hcb (12 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4)
        fun v a ⟨e1, e2, e3, e4⟩ => ?_).mono (by decide) le_rfl (fun _ _ h => h)
      rw [List.append_assoc] at e2
      by_cases hj' : j + 1 < grpLeaves 3 g
      · rw [if_pos (by omega)] at e1
        obtain ⟨w, b1, b2, b3, _, b4⟩ := tr_A v e1 e2.inv.regs (by have := TreeT.htN_bd C.hl; omega)
        rw [if_neg (by omega)] at b2
        have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
        have E := e2.inv
        exact ⟨w, 3, 6, by decide, le_rfl, b1, by rw [b2, if_pos hj'],
          ⟨⟨E.regs.keep b3 (by decide), E.keep.trans b3 (fun _ h => h) (by decide), fun _ _ => rfl,
            fun p hp => (b4 _).trans (E.saved p hp), (b4 _).trans E.tab, E.len, E.lt, fun j' hj'' => nk (E.nodes j' hj''), by simp⟩,
           fun b hb => (b4 b).trans (e2.mem b hb), fun q hq => slotsKeep_l (by omega : q < htN 3) (e2.slots q hq) (fun a _ _ => b4 a)⟩,
          (b3 _ (by decide)).trans e3, TreeT.coef_keep (rs := []) (fun a _ => b4 a) e4 (hcb.imp_right Or.inl) (by simp)⟩
      · exact ⟨v, 0, 0, le_rfl, by decide, PSteps.refl _, by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩)
    ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
  refine hloop.mono (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)) fun u ys ⟨_, q1, q2, _, _⟩ => ?_
  rw [if_neg (by omega)] at q1; exact ⟨q1, by simpa using q2⟩

private theorem rowsCache_l {s : MachineState} {F M : Nat} {xs : List TopRes} {t : MachineState}
    (J : ColdRows F M s (htN 3) xs t) (nds : List Node) (p : VT × VT) : SparseCacheAt t ⟨nds, p, xs.map Prod.snd⟩ := by
  have E : ∀ i, (xs.map Prod.snd).getD i [] = (xs.getD i ((0, []), [])).2 := fun i => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases xs[i]? <;> rfl
  exact ⟨fun j hj c hc k hk => by simp only [E]; exact (J.slots j hj c hc k hk).1,
         fun j hj c hc k hk => by simp only [E]; exact FtsOwn.nd_iff.mpr (J.slots j hj c hc k hk).2⟩

/-- Cold guest `CODE_ht_tree` for layer 3 (`Sparse.treeM searchP seed`). -/
theorem guest_ht_tree_3 (g : MachineState) (seed : BitVec 128) (m tab : Word)
    (hpc : g.pc = SG_PC_ht_tree)
    (hm : MetaAt g m 3) (hm8 : m.toNat % 8 = 0) (hmlo : (g.getReg .x2).toNat ≤ m.toNat) (hmhi : m.toNat + 128 ≤ MEMORY_BYTES)
    (htab : MsTabAt g tab 3) (ht8 : tab.toNat % 8 = 0) (htlo : (g.getReg .x2).toNat ≤ tab.toNat) (hthi : tab.toNat + 640 ≤ MEMORY_BYTES)
    (hseed : SkSeedInMem g seed) (hsp : g.getReg .x2 = W RO_R0)
    (ha0 : g.getReg .x10 = 3#64) (ha1 : g.getReg .x11 = 0#64) (ha2 : g.getReg .x12 = ADDR_L3_HEAP)
    (ha3 : g.getReg .x13 = optR none) (ha4 : g.getReg .x14 = optR none) (ha5 : g.getReg .x15 = m) (ha6 : g.getReg .x16 = tab) :
    GuestRun g (Sparse.treeM searchP seed) (trCycCold3 + msCyc 3 + (htShape 3).hard) (trBl 3) (fun u r =>
      Ret g u callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x50040, 0x58000), (MS_STATE, MS_TAB_END), (0xde0000, 0xfcfb00), stk g 272] ∧
      LeavesAt u ADDR_L3_HEAP 3 r.1.nds ∧
      match r.1.top with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u ADDR_L3_HEAP (htShape 3) p ∧ SparseCacheAt u ⟨r.1.nds, p, r.2⟩) := by
  have hl : 3 < 4 := by decide
  have hs : (g.getReg .x2).toNat = RO_R0 := by rw [hsp]; rfl
  have hs8 : (g.getReg .x2).toNat % 8 = 0 := by rw [hs]; decide
  have hslo : 0xfe0000 + 272 ≤ (g.getReg .x2).toNat := by rw [hs]; decide
  have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (g.getReg .x2).toNat = F + 112 := ⟨(g.getReg .x2).toNat - 112, by omega⟩
  have hx2 : g.getReg .x2 = W (F + 112) := by rw [← hF, W, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : W m.toNat = m := by rw [W, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hFvm : VM_HI + 160 ≤ F := by unfold VM_HI; omega
  have hng : ∀ i < 1000, W i ≠ optR none := fun i hi e => by
    have := congrArg BitVec.toNat e
    rw [W, BitVec.toNat_ofNat, show (optR none).toNat = 18446744073709551615 from rfl] at this; omega
  have C : TopCtx g F m.toNat seed := by
    refine ⟨hl, by omega, by omega, by omega, hm8, by omega, hmhi, Or.inl rfl, ?_, hseed, by simp, by simp, ?_, fun i hi => ?_, fun grp hgrp => ?_, fun i hi => ?_⟩
    · rw [← hMe] at hm
      exact ⟨(congrArg g.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide), hm.get hl (i := 3) (by decide),
        hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · intro c; rw [List.getD_eq_default _ _ (by simp)]; decide
    · exact ⟨fun h => absurd h (hng i hi), by rintro ⟨p, h, _⟩; cases h⟩
    · refine ⟨fun h => ?_, by rintro ⟨p, h, _⟩; cases h⟩
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, show (rv64_divu (optR none) 12#64).toNat = 1537228672809129301 from rfl] at this; omega
    · exact ⟨fun h => absurd h (hng i hi), by rintro ⟨⟩⟩
  obtain ⟨t1, a1, p1, r1, m1, R1, S1, z1⟩ := tr_prol g hpc hx2 C.F8 (by omega) C.Fhi ha0 ha1 ha2 ha3 ha4 (ha5.trans hMe.symm)
  have I1 : ColdRows F m.toNat g 0 [] t1 :=
    ⟨⟨R1, r1, fun _ _ => rfl, S1, z1, rfl, by simp, fun _ h => absurd h (by omega), by simp⟩,
      fun b hb => m1 b (by simp only [topW, treeW, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb ⊢; omega),
      fun _ h => absurd h (by omega)⟩
  have hleaves : GuestRun t1 (Sparse.leavesM seed) (nGrps 3 * 2750000) (nGrps 3 * (12 * 926 + 13))
      (fun u xs => u.pc = trP 70 ∧ ColdRows F m.toNat g (htN 3) xs u) := by
    have hloop := GuestRun.seq (n := nGrps 3) (K := 2750000) (B := 12 * 926 + 13)
      (f := fun grp => coefsM seed 3 0 grp >>= fun co => seqM (fun j => Sparse.leafM (12 * grp + j) co) (grpLeaves 3 grp) 0)
      (fun grp xss u => u.pc = (if 12 * grp < htN 3 then trP 20 else trP 70) ∧ ColdRows F m.toNat g (min (12 * grp) (htN 3)) xss.flatten u)
      (fun grp xss u hg _ ⟨q1, q2⟩ => by
        have hgl : grpLeaves 3 grp = min 12 (htN 3 - 12 * grp) := rfl
        have hgn : nGrps 3 = 35 := rfl; have hn3 : htN 3 = 412 := rfl
        rw [if_pos (by omega)] at q1; rw [Nat.min_eq_left (by omega)] at q2
        refine (cold_rows_group C hFvm grp _ u (by omega) q2 q1).mono le_rfl le_rfl fun v ys ⟨e1, e2⟩ => ?_
        refine ⟨?_, ?_⟩
        · rw [e1]
          by_cases h : 12 * grp + grpLeaves 3 grp < htN 3
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
        · rw [List.flatten_append, List.flatten_singleton, show min (12 * (grp + 1)) (htN 3) = 12 * grp + grpLeaves 3 grp by omega]; exact e2)
      ⟨by rw [p1, if_pos (by decide)], by rw [Nat.mul_zero, Nat.zero_min]; exact I1⟩
    unfold Sparse.leavesM
    refine (GuestRun.bind (K' := 0) (B' := 0) hloop fun u xss ⟨_, q1, q2⟩ =>
      GuestRun.ret ⟨by rw [if_neg (by decide)] at q1; exact q1, by rw [Nat.min_eq_right (by decide)] at q2; exact q2⟩).mono
      (Nat.le_of_eq (Nat.add_zero _)) (Nat.le_of_eq (Nat.add_zero _)) (fun _ _ h => h)
  unfold Sparse.treeM
  refine (GuestRun.steps a1 le_rfl (GuestRun.bind hleaves
    (K' := 120 + ((msCyc 3 + (htShape 3).hard + 60) + 390)) (B' := (htShape 3).hard) fun t2 xs ⟨p2, J⟩ => ?_)).mono
    (by clear * -; generalize (htShape 3).hard = H3; unfold trCycCold3; omega)
    (by unfold trBl; exact Nat.add_le_add_right (Nat.mul_le_mul_left (nGrps 3) (by decide)) _) (fun _ _ h => h)
  have I2 := J.inv
  obtain ⟨t3, a3, p3, ra3, r3, m3, x10, x11, x12⟩ := tr_T t2 p2 I2.regs C.F8 (by omega) C.Fhi
  have sp3 : t3.getReg .x2 = W F := (r3 _ (by decide)).trans I2.regs.r2
  have sp3n : (t3.getReg .x2).toNat = F := by rw [sp3, W, BitVec.toNat_ofNat]; omega
  have hlen := I2.len
  obtain ⟨nds, hnds⟩ : ∃ nds, (xs.map Prod.fst).map Prod.fst = nds := ⟨_, rfl⟩
  have hnl : nds.length = htN 3 := by rw [← hnds, List.length_map, hlen]
  have hnt : ∀ x ∈ nds, InLeaf 3 x := by rw [← hnds]; intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx; exact I2.lt y hy
  have hnd : ∀ i < htN 3, NodeAt t3 (W (0x50000 + 32 * leafSlot 3 i)) (nds.getD i 0) := fun i hi => by
    have h := I2.nodes i hi; rw [← fst_getD, hnds] at h
    exact ⟨(m3 _).trans h.1, (m3 _).trans h.2.1, (m3 _).trans h.2.2⟩
  have h512 : 2 ^ htHeight 3 = 512 := rfl
  have htab3 : MsTabAt t3 tab 3 := fun i hi => by
    have hn : (tab + W (8 * i)).toNat = tab.toNat + 8 * i := by rw [W, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [m3, J.mem _ (by simp only [topW, treeW, opR, h512, if_true, hn, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
    exact htab i hi
  have hrun := hyb_ms_search_3 t3 p3 nds tab htab3 ht8 (by rw [sp3n]; omega) hthi
    (fun i h1 h2 => by
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := tipLeaf_slot hl h1 h2
      have g1 := hnd _ b1; have g2 := hnd _ b3
      rw [b2, show 32 * (2 * i) = 64 * i by omega, W, BitVec.ofNat_add] at g1
      rw [b4, show 32 * (2 * i + 1) = 64 * i + 32 by omega, W, BitVec.ofNat_add] at g2
      exact ⟨g1, g2⟩)
    ⟨by rw [sp3n]; exact C.F8, by rw [sp3n]; unfold VM_HI at hFvm; omega, by rw [sp3n]; omega⟩ (by rw [sp3n]; omega)
    (x10.trans (I2.tab.trans ha6)) x11 x12
  simp only [hnds]
  refine (GuestRun.steps a3 le_rfl (GuestRun.bind (K' := 390) (B' := 0) hrun fun t4 top ⟨⟨p4, r4, m4⟩, q4⟩ => ?_)).mono
    le_rfl (Nat.le_of_eq (Nat.add_zero _)) (fun _ _ h => h)
  rw [stk, sp3n] at m4
  obtain ⟨t5, a5, p5, r5, m5, z2, zs⟩ := tr_exit t4 (p4.trans (by rw [ra3]; decide)) ((r4 _ (by decide)).trans sp3) C.F8 (by omega) C.Fhi
  have htp3 : tip0 3 = 206 := rfl
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x50000 + 64, 0x50000 + 64 * 206), (MS_STATE, MS_TAB_END), (F - 144, F)] t2 t5 := fun b hb => by
    rw [m5, m4 b (by rwa [htp3]), m3]
  simp only [MS_STATE, MS_TAB_END] at M5 ⊢
  have sv : ∀ p ∈ treeSave, t5.getReg p.1 = g.getReg p.1 := fun p hp => by
    have h104 : p.2 ≤ 80 := by revert p; decide
    rw [zs p hp, ← m5, M5 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_HI at hFvm; natw; omega)]
    exact I2.saved p hp
  refine GuestRun.steps a5 le_rfl (GuestRun.ret ⟨⟨?_, fun reg hreg => ?_, fun b hb => ?_⟩, ⟨hnl, hnt, fun i hi => ?_⟩, ?_⟩)
  · rw [p5, ← m5, M5 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_HI at hFvm; natw; omega)]
    have := I2.saved (.x1, 0) (by decide)
    rw [Nat.add_zero] at this
    exact congrArg (· &&& ~~~1#64) this
  · by_cases h2 : reg = .x2
    · rw [h2, z2, hx2]
    by_cases hs : reg ∈ treeSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact sv p hp
    · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
      have hA : reg ∉ treeAll := fun h => (h1 reg h).elim hreg (fun h => h.elim h2 hs)
      have hcl3 : ∀ r : Reg, r ∉ callerClob → r ∉ [Reg.x1, .x10, .x11, .x12] := fun r => by cases r <;> decide
      rw [r5 reg (by simp only [List.mem_cons, not_or]; exact ⟨h2, hs⟩), r4 reg hreg, r3 reg (hcl3 reg hreg), I2.keep reg hA]; rfl
  · simp only [stk, hF, MS_STATE, MS_TAB_END, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hb
    rw [M5 b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
        J.mem b (by simp only [topW, treeW, opR, h512, if_true, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
  · have hb := leafSlot_bd hl hi; have hb2 := leafSlot_tip hl hi; rw [htp3] at hb2
    have h := I2.nodes i hi; rw [← fst_getD, hnds] at h
    rw [← BitVec.ofNat_add, show 2 ^ (htHeight 3 - shallow 3 i) + leafIdx 3 i = leafSlot 3 i from rfl]
    refine h.of_memEqOutside M5 ?_ ?_ ?_ <;> (simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
  · have x5 : t5.getReg .x10 = t4.getReg .x10 := r5 _ (by decide)
    cases top with
    | none => exact x5.trans q4
    | some p => exact ⟨x5.trans q4.1, q4.2.congr m5, (rowsCache_l J nds p).frame fun b hb => M5 b (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_HI at hFvm; omega)⟩

end ShrincsGolfCandidate.S2769.Machine.TreeCold
