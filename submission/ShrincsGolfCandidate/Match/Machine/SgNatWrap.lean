import ShrincsGolfCandidate.Match.Machine.UFts
import ShrincsGolfCandidate.Match.Machine.HtTreeU
import ShrincsGolfCandidate.Match.Machine.SparseTree
import ShrincsGolfCandidate.Match.Machine.HtOpenProof
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.FtsOwner2
import ShrincsGolfCandidate.Match.Machine.SignTopAtt
import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.BudGen

set_option Elab.async false

/-!
# Hybrid VM Wrappers for All Native Hot Routines & `NAT_try_loop` (`SgNatWrap.lean`)

Provides `HybRun` call wrappers on `emuSignImage` for all C4-Aligned native hot routines:
- `hyb_leaf_pos` (`idx 1115 -> NAT_PC_leaf_pos`)
- `hyb_coefs` (`idx 1014 -> NAT_PC_coefs`)
- `hyb_ht_leaf` (`idx 1122 -> NAT_PC_ht_leaf`)
- `hyb_ht_tree_3` (`idx 1231 -> NAT_PC_ht_tree`, top tree + sparse cache)
- `hyb_ht_tree_u` (`idx 1231 -> NAT_PC_ht_tree`, layers 0..2 with 1-level VM callbacks)
- `hyb_ht_open3` (`guest opening with native fold`, layer 3 sparse opening)
- `hyb_bgs_sign` (`idx 1964 -> NAT_PC_bgs_wrap -> NAT_PC_bgs_sign`, with `x14..x16` save)
- `scanLoopS`, `signLoopS_eq_scanLoopS`, `hyb_try_loop` (`idx 93 -> 96 -> 94 -> 95 -> NAT_PC_NAT_try_loop`)
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgNatWrap

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.Sr.UO
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.SgTop

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

/-! ### Universal `natPostGuest` frame & safe-memory lift helpers -/

theorem nodeAt_safe_lift {s t : MachineState} {a : Word} {nd : Node}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : a.toNat + 24 ≤ VM_LO) (hnd : NodeAt s a nd) : NodeAt t a nd := by
  have hsf : ∀ o ≤ 16, SafeWord (a + BitVec.ofNat 64 o) := fun o ho => Or.inl (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO at hlo ⊢; omega)
  exact ⟨(hmem a (Or.inl (by unfold VM_LO at hlo ⊢; omega))).trans hnd.1,
         (hmem (a + 8#64) (hsf 8 (by omega))).trans hnd.2.1,
         (hmem (a + 16#64) (hsf 16 (by omega))).trans hnd.2.2⟩

theorem coefAt_safe_lift {s t : MachineState} {a : Word} {cs : List Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (ha : CBuf a) (hcs : CoefAt s a cs) : CoefAt t a cs := by
  have halo : a.toNat ≤ 0x6400 := by rcases ha with rfl | rfl | rfl <;> decide
  have hlen := hcs.len
  refine ⟨hcs.pos, hcs.len, hcs.lt, fun i hi => ?_, ?_⟩
  · apply nodeAt_safe_lift hmem _ (hcs.mem i hi)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega
  · have hsf : SafeWord (a + 800#64) := Or.inl (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO; omega)
    exact (hmem _ hsf).trans hcs.last

theorem wdigs_safe_lift {s t : MachineState} {ds : List Nat} {n : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hn : n ≤ 22) (hwd : WDigs s ds n) : WDigs t ds n := fun c hc => by
  have hsf : SafeWord (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) := Or.inl (by
    simp only [ADDR_WOTS_DIGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega)
  exact (hmem _ hsf).trans (hwd c hc)

theorem leavesAt_safe_lift {s t : MachineState} {heap : Word} {l : Nat} {nds : List Node}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hl : l < 4) (hh : heap.toNat + 0x20000 ≤ VM_LO) (h : LeavesAt s heap l nds) :
    LeavesAt t heap l nds := by
  refine ⟨h.len, h.lt, fun lf hlf => ?_⟩
  have hslot : 2 ^ (htHeight l - shallow l lf) + leafIdx l lf < 2048 := by
    have hH : htHeight l ≤ 10 := by interval_cases l <;> decide
    have hD : htDeep l ≤ htN l := by interval_cases l <;> decide
    have hN : htN l ≤ 992 := by interval_cases l <;> decide
    have hbd : htDeep l / 2 + (htN l - htDeep l) ≤ 512 := by interval_cases l <;> decide
    unfold shallow leafIdx
    split_ifs with hge
    · have : 2 ^ (htHeight l - 1) ≤ 512 := by interval_cases l <;> decide
      omega
    · have : 2 ^ (htHeight l - 0) + htDeep l ≤ 2048 := by interval_cases l <;> decide
      omega
  apply nodeAt_safe_lift hmem _ (h.mem lf hlf)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO at hh ⊢; omega

def maxH : Tr → Nat → Nat
  | .tip _, i => i
  | .join _ _ l r, i => max (maxH l (2 * i)) (maxH r (2 * i + 1))

theorem maxH_ge : ∀ (t : Tr) (i : Nat), i ≤ maxH t i
  | .tip _, _ => le_rfl
  | .join _ _ l _, i => Nat.le_trans (by omega) (Nat.le_trans (maxH_ge l (2 * i)) (Nat.le_max_left _ _))

private theorem maxH_shape (l nd n d i j : Nat) :
    maxH (shape l nd n d i) j < (j+1) * 2^n := by
  induction n generalizing d i j with
  | zero => simp [shape, maxH]
  | succ n ih =>
    rw [shape]
    split
    · rw [maxH]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (by positivity))
    · rw [maxH, pow_succ]
      apply max_lt
      · apply lt_of_lt_of_le (ih (d+1) (2*i) (2*j))
        exact le_trans (Nat.mul_le_mul_right (2^n) (Nat.le_succ (2*j+1))) (le_of_eq (by rw [Nat.succ_eq_add_one]; ring))
      · apply lt_of_lt_of_eq (ih (d+1) (2*i+1) (2*j+1))
        ring

theorem maxH_ht : ∀ l < 4, maxH (htShape l) 1 < 4 * tip0 l := by
  intro l hl
  exact lt_of_lt_of_le (maxH_shape l (htDeep l / 2) (htHeight l - 1) 0 0 1) (by interval_cases l <;> decide)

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

theorem sparseCacheAt_safe_lift {s t : MachineState} {t3 : Scheme.Top}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (h : SparseCacheAt s t3) : SparseCacheAt t t3 :=
  h.frame fun a ha => hmem a (Or.inl (by unfold VM_LO; omega))

theorem metaAt_safe_lift {s t : MachineState} {m : Word} {l : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : VM_HI ≤ m.toNat) (hhi : m.toNat + 128 ≤ MEMORY_BYTES) (hm : MetaAt s m l) :
    MetaAt t m l := fun i hi =>
  (hmem _ (Or.inr (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]
    have : MEMORY_BYTES = 2 ^ 24 := rfl; unfold VM_HI at hlo ⊢; omega))).trans (hm i hi)

theorem msTabAt_safe_lift {s t : MachineState} {tab : Word} {k : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : VM_HI ≤ tab.toNat) (hhi : tab.toNat + 640 ≤ MEMORY_BYTES) (ht : MsTabAt s tab k) :
    MsTabAt t tab k := fun i hi =>
  (hmem _ (Or.inr (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]
    have : MEMORY_BYTES = 2 ^ 24 := rfl; unfold VM_HI at hlo ⊢; omega))).trans (ht i hi)

/-! ### 1. `hyb_leaf_pos` (`idx 1115 -> NAT_PC_leaf_pos`) -/

theorem hyb_leaf_pos (g : MachineState) (hpc : g.pc = SG_PC_leaf_pos) (l lf : Nat)
    (hl : l < 4) (hlf : lf < htN l) (ha0 : g.getReg .x10 = BitVec.ofNat 64 lf)
    (ha1 : g.getReg .x11 = BitVec.ofNat 64 (htDeep l)) :
    HybRun g (pure ()) 67 (fun u _ c =>
      c.cycles ≤ 67 ∧ c.blocks = 0 ∧ c.calls = 0 ∧
      u.getReg .x10 = BitVec.ofNat 64 (leafIdx l lf) ∧
      u.getReg .x11 = BitVec.ofNat 64 (shallow l lf) ∧
      Ret g u [.x5, .x10, .x11] []) :=
  HybRun.of_nat_steps (idx := 1115) (npc := NAT_PC_leaf_pos) (k := 7) (cyc := 7)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      obtain ⟨h_ret, st, r10, r11, hret⟩ :=
        leafPos_spec codeAt_NAT_leaf_pos h_nat hnpc l lf hl hlf
          ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe hret.2.2 (by simp)
      refine ⟨h_ret, 7, 7, le_rfl, le_rfl, st, hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨by simp; omega, rfl, rfl,
          (natPostGuest_getReg_clob (by decide)).trans r10,
          (natPostGuest_getReg_clob (by decide)).trans r11,
          natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2⟩⟩

/-! ### 2. `hyb_coefs` (`idx 1014 -> NAT_PC_coefs`) -/

theorem hyb_coefs (g : MachineState) (hpc : g.pc = SG_PC_mulmod + FIELD_coefs)
    (seed : BitVec 128) (l tree grp : Nat) (dst : Word) (hl : l < 4) (hg : grp < nGrps l) (hdst : CBuf dst)
    (hsp : StackOK g 80) (hvm_sp : VM_HI + 80 ≤ (g.getReg .x2).toNat)
    (hseed : SkSeedInMem g seed)
    (ha0 : g.getReg .x10 = BitVec.ofNat 64 l) (ha1 : g.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : g.getReg .x12 = BitVec.ofNat 64 grp) (ha3 : g.getReg .x13 = BitVec.ofNat 64 (htN l))
    (ha4 : g.getReg .x14 = dst) :
    HybRun g (coefsM seed l tree grp) (42 + 210000 + 18) (fun u cs c =>
      Ret g u callerClob [(0x1000, 0x1040), (0x4000, 0x41a0), (dst.toNat, dst.toNat + 808), stk g 80] ∧
      CoefAt u dst cs ∧ cs.length = grpCoefs l grp ∧ Cost c 210060 13) :=
  HybRun.of_nat_sim (idx := 1014) (npc := NAT_PC_coefs) (m := 210000)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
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
        ⟨hret_g, coefAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw) hdst hco, hlen,
          ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩⟩⟩

/-! ### 3. `hyb_ht_leaf` (`idx 1122 -> NAT_PC_ht_leaf`) -/

theorem hyb_ht_leaf (g : MachineState) (hpc : g.pc = SG_PC_ht_leaf)
    (l tree lf : Nat) (cs ds : List Nat) (cb : Word) (sv : Nat) (hl3 : l < 3)
    (hlf : lf < htN l) (hcb : CBuf cb) (hcs : CoefAt g cb cs)
    (hds : ∀ c, ds.getD c 0 < htW l) (hsv : sv = 0 ∨ sv = slotA (1 + htChainOff l) ∧ WDigs g ds (htL l))
    (hsp : StackOK g 160) (hvm_sp : VM_HI + 160 ≤ (g.getReg .x2).toNat)
    (ha0 : g.getReg .x10 = BitVec.ofNat 64 l) (ha1 : g.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : g.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : g.getReg .x13 = BitVec.ofNat 64 sv)
    (ha4 : g.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : g.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : g.getReg .x16 = cb) :
    HybRun g (htLeafM l tree lf cs ds) (42 + 58000 + 18) (fun u r c =>
      Ret g u callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0),
        if sv = 0 then (0, 0) else (sv, sv + 32 * htL l), stk g 160] ∧
      NodeRegs u .x10 .x11 .x12 r.1 ∧ InLeaf l r.1 ∧
      (sv ≠ 0 → ∀ c < htL l, NodeAt u (BitVec.ofNat 64 (sv + 32 * c)) (r.2.getD c 0)) ∧
      Cost c 74060 (htL l * (htW l - 1) + 1 + dblN l)) :=
  HybRun.of_nat_sim (idx := 1122) (npc := NAT_PC_ht_leaf) (m := 58000)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hl : l < 4 := by omega
      have hLle : htL l ≤ 22 := by interval_cases l <;> decide
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hsv_n : sv = 0 ∨ sv = slotA (1 + htChainOff l) ∧ WDigs h_nat ds (htL l) :=
        hsv.imp_right fun ⟨heq, hwd⟩ => ⟨heq, wdigs_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) hLle hwd⟩
      have hrun := htLeaf_layout treeAt_SG h_nat hnpc l tree lf cs ds cb sv hl (HtS.lowRoute hl3)
        hlf hcb (coefAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) hcb hcs) hds hsv_n
        (by rwa [StackOK, hsp_eq])
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
        ((hregs .x12 (by decide)).trans ha2) ((hregs .x13 (by decide)).trans ha3)
        ((hregs .x14 (by decide)).trans ha4) ((hregs .x15 (by decide)).trans ha5)
        ((hregs .x16 (by decide)).trans ha6)
      refine hrun.conseq le_rfl fun h_ret r c ⟨hret, hnr, hleaf, hsave, hcost⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hsv_lo : sv + 32 * htL l ≤ 0x3600 := by
        rcases hsv with rfl | ⟨rfl, _⟩
        · omega
        · have : htChainOff l + htL l ≤ 132 := by interval_cases l <;> decide
          unfold slotA; omega
      have hvm := memEqOutside_vm_safe hret.2.2 (fun rng hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · left; unfold VM_LO; decide
        · left; unfold VM_LO; decide
        · left; unfold VM_LO; decide
        · left; split_ifs <;> (unfold VM_LO; omega)
        · right; simp only [stk, hsp_eq]; omega)
      have hret_g : Ret g (natPostGuest g h_ret) callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0),
          if sv = 0 then (0, 0) else (sv, sv + 32 * htL l), stk g 160] := by
        simpa only [stk, hsp_eq] using natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨hret_g,
          ⟨(natPostGuest_getReg_clob (by decide)).trans hnr.1,
           (natPostGuest_getReg_clob (by decide)).trans hnr.2.1,
           (natPostGuest_getReg_clob (by decide)).trans hnr.2.2⟩,
          hleaf,
          fun hne cc hcc => nodeAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw)
            (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega) (hsave hne cc hcc),
          ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩⟩⟩

/-! ### 4. `hyb_ht_tree_3` (`idx 1231 -> NAT_PC_ht_tree`, layer 3 top tree + sparse cache) -/

theorem hyb_ht_tree_3 (g : MachineState) (seed : BitVec 128) (m tab : Word)
    (hpc : g.pc = SG_PC_ht_tree)
    (hm : MetaAt g m 3) (hm8 : m.toNat % 8 = 0) (hmlo : (g.getReg .x2).toNat ≤ m.toNat) (hmhi : m.toNat + 128 ≤ MEMORY_BYTES)
    (htab : MsTabAt g tab 3) (ht8 : tab.toNat % 8 = 0) (htlo : (g.getReg .x2).toNat ≤ tab.toNat) (hthi : tab.toNat + 640 ≤ MEMORY_BYTES)
    (hseed : SkSeedInMem g seed) (hsp : g.getReg .x2 = BitVec.ofNat 64 RO_R0)
    (ha0 : g.getReg .x10 = 3#64) (ha1 : g.getReg .x11 = 0#64) (ha2 : g.getReg .x12 = ADDR_L3_HEAP)
    (ha3 : g.getReg .x13 = optR none) (ha4 : g.getReg .x14 = optR none) (ha5 : g.getReg .x15 = m) (ha6 : g.getReg .x16 = tab) :
    HybRun g (Sparse.treeM searchP seed) (42 + (trCyc 3 + 500000 + msCyc 3 + trBl 3) + 18) (fun u r c =>
      Ret g u callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x50040, 0x58000), (MS_STATE, MS_TAB_END), (0xde0000, 0xfcfb00), stk g 272] ∧
      Cost c (trCyc 3 + 500000 + msCyc 3 + 60) (trBl 3) ∧ LeavesAt u ADDR_L3_HEAP 3 r.1.nds ∧
      match r.1.top with
      | none => u.getReg .x10 = 0#64
      | some p => u.getReg .x10 = 1#64 ∧ PairAt u ADDR_L3_HEAP (htShape 3) p ∧ SparseCacheAt u ⟨r.1.nds, p, r.2⟩) :=
  HybRun.of_nat_sim (idx := 1231) (npc := NAT_PC_ht_tree) (m := trCyc 3 + 500000 + msCyc 3 + trBl 3)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hsp_val : (g.getReg .x2).toNat = RO_R0 := by rw [hsp]; rfl
      have hro_vm : VM_HI + 272 ≤ RO_R0 := by unfold VM_HI RO_R0; decide
      have hm_n := metaAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by omega) hmhi hm
      have htab_n := msTabAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by omega) hthi htab
      have hseed_n : SkSeedInMem h_nat seed :=
        ⟨(h_nat_mem_safe hm0 hmem (Or.inl (by unfold VM_LO; decide))).trans hseed.1,
         (h_nat_mem_safe hm0 hmem (Or.inl (by unfold VM_LO; decide))).trans hseed.2⟩
      have hrun := sparseTree_spec h_nat seed m tab hnpc hm_n hm8 (by rwa [hsp_eq]) hmhi
        htab_n ht8 (by rwa [hsp_eq]) hthi hseed_n (hsp_eq.trans hsp)
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
        ((hregs .x12 (by decide)).trans ha2) ((hregs .x13 (by decide)).trans ha3)
        ((hregs .x14 (by decide)).trans ha4) ((hregs .x15 (by decide)).trans ha5)
        ((hregs .x16 (by decide)).trans ha6)
      refine hrun.conseq le_rfl fun h_ret r c ⟨hret, hcost, hlv, htop⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe hret.2.2 (fun rng hr => by
        have hte : MS_TAB_END = 0xdd3000 := rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; unfold VM_LO; decide
        · left; unfold VM_LO; decide
        · left; unfold VM_LO; decide
        · left; unfold VM_LO; decide
        · left; unfold VM_LO; decide
        · left; unfold VM_LO; decide
        · left; unfold VM_LO; omega
        · left; unfold VM_LO; decide
        · right; simp only [stk, hsp_eq]; omega)
      have hret_g : Ret g (natPostGuest g h_ret) callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
          (0x50040, 0x58000), (MS_STATE, MS_TAB_END), (0xde0000, 0xfcfb00), stk g 272] := by
        simpa only [stk, hsp_eq] using natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨hret_g, ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩,
          leavesAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw) (by decide) (by unfold VM_LO ADDR_L3_HEAP; decide) hlv, ?_⟩⟩
      rcases htop_eq : r.1.top with _ | p <;> rw [htop_eq] at htop
      · exact (natPostGuest_getReg_clob (by decide)).trans htop
      · exact ⟨(natPostGuest_getReg_clob (by decide)).trans htop.1,
          pairAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw) (by unfold VM_LO ADDR_L3_HEAP tip0; decide) (maxH_ht 3 (by decide)) htop.2.1,
          sparseCacheAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw) htop.2.2⟩

/-! ### 5. `hyb_ht_tree_u` (`idx 1231 -> NAT_PC_ht_tree`, layers 0..2 with 1-level VM callbacks) -/

theorem hyb_ht_tree_u (g : MachineState) (seed : BitVec 128) (l tree tr lf cr : Nat)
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
    (ha0 : g.getReg .x10 = BitVec.ofNat 64 l) (ha1 : g.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : g.getReg .x12 = ADDR_HT_HEAP) (ha3 : g.getReg .x13 = BitVec.ofNat 64 pre.lf)
    (ha4 : g.getReg .x14 = BitVec.ofNat 64 opn) (ha5 : g.getReg .x15 = m) (ha6 : g.getReg .x16 = tab) :
    HybRun g (htTreeU fullUP seed l tree (some pre) ds tr lf cr)
      (42 + (trCyc l + msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + (trBl l + mTop l)) + 18) (fun u r c =>
      Ret g u callerClob (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1))),
        (ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * 2 ^ htHeight l), (MS_STATE, MS_TAB_END), stk g 304]) ∧
      Cost c (trCyc l + msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + 60) (trBl l + mTop l) ∧
      LeavesAt u ADDR_HT_HEAP l r.nds ∧
      (∀ c < htL l, NodeAt u (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) ((r.mids.getD opn []).getD c 0)) ∧
      match r.top with
      | none => u.getReg .x10 = 0#64
      | some (p, a) => u.getReg .x10 = 1#64 ∧ PairAt u ADDR_HT_HEAP (htShape l) p ∧
          WDigs u ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) :=
  HybRun.of_nat_sim_raw (idx := 1231) (npc := NAT_PC_ht_tree)
    (m := trCyc l + msCyc l + MS_CB_EXTRA + PC_NAT * mTop l + (trBl l + mTop l))
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hl : l < 4 := by omega
      have hLle : htL l ≤ 22 := by interval_cases l <;> decide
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
        ⟨metaAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by have := hup.lo; omega) hup.hi hup.row,
         hup.al, by rw [hsp_eq]; exact hup.lo, hup.hi,
         fun k hk x hx => (h_nat_mem_safe hm0 hmem (Or.inl (by
           have hdp_hi : dpA (l + 1) ≤ 0x28000 := by interval_cases l <;> decide
           have hv_hi : htV (l + 1) ≤ 445 := by interval_cases l <;> decide
           rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hup.dp k hk x hx)⟩
      have hm_n := metaAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by omega) hmhi hm
      have htab_n := msTabAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by omega) hthi htab
      have hseed_n : SkSeedInMem h_nat seed :=
        ⟨(h_nat_mem_safe hm0 hmem (Or.inl (by unfold VM_LO; decide))).trans hseed.1,
         (h_nat_mem_safe hm0 hmem (Or.inl (by unfold VM_LO; decide))).trans hseed.2⟩
      have hp3_n := nodeAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (by unfold VM_LO ADDR_AUTH0; decide) hp3
      have hp4_n := coefAt_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) (Or.inr (Or.inl rfl)) hp4
      have hwd_n := wdigs_safe_lift (fun w hw => h_nat_mem_safe hm0 hmem hw) hLle hwd
      have huops_n : UopsAt h_nat := fun i u hi hu => (hmem _).trans (hm0.uopsH i u hi hu)
      have hcb0_n : h_nat.getMem SG_CB_REGS = 0#64 := (hmem _).trans hm0.cbZeroH
      have hrun := htTreeU_spec Sr.UO.msU h_nat seed l tree tr lf cr pre opn ds m mu tab
        hnpc hl3 htr hrt hlf hcr hub_n hup_n hm_n hm8 (by rwa [hsp_eq]) hmhi
        htab_n ht8 (by rwa [hsp_eq]) hthi hseed_n hp1 hp2 hp3_n hp4_n ho1 ho2 hwd_n hds
        (by rwa [StackMS, hsp_eq]) (by rwa [hsp_eq]) huops_n hcb0_n
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
        ((hregs .x12 (by decide)).trans ha2) ((hregs .x13 (by decide)).trans ha3)
        ((hregs .x14 (by decide)).trans ha4) ((hregs .x15 (by decide)).trans ha5)
        ((hregs .x16 (by decide)).trans ha6)
      refine hrun.conseq le_rfl fun h_ret r c ⟨hret, hcost, hlv, hmids, htop⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hvm_lt : ∀ a : Word, VM_LO ≤ a.toNat → a.toNat < 0xfd8208 → h_ret.getMem a = h_nat.getMem a := fun a hlo hhi => by
        apply hret.2.2 a
        intro rng hr
        have hte : MS_TAB_END = 0xdd3000 := rfl
        have hms : MS_STATE = 0x110000 := rfl
        have hhp : ADDR_HT_HEAP.toNat = 0x100000 := rfl
        have hH2 : 2 ^ htHeight l ≤ 1024 := by interval_cases l <;> decide
        have hso : htChainOff (l + 1) ≤ 132 := by interval_cases l <;> decide
        simp only [uMem, ADDR_UB, slotA, stk, hsp_eq,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · left; unfold VM_HI at hvm_sp; omega
      have hret_g : Ret g (natPostGuest g h_ret) callerClob
          (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
            (slotA (1 + htChainOff l), slotA (1 + htChainOff (l + 1))),
            (ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * 2 ^ htHeight l), (MS_STATE, MS_TAB_END), stk g 304]) := by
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
      · refine ⟨hret_g, ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩,
          leavesAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw) hl (by unfold VM_LO ADDR_HT_HEAP; decide) hlv,
          fun cc hcc => nodeAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw) (by
            have hso : htChainOff l + htL l ≤ 132 := by interval_cases l <;> decide
            unfold slotA VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (hmids cc hcc), ?_⟩
        rcases htop_eq : r.top with _ | ⟨p, a⟩ <;> rw [htop_eq] at htop
        · exact (natPostGuest_getReg_clob (by decide)).trans htop
        · have htip : tip0 l ≤ 512 := by interval_cases l <;> decide
          have hhp : ADDR_HT_HEAP.toNat = 0x100000 := rfl
          exact ⟨(natPostGuest_getReg_clob (by decide)).trans htop.1,
            pairAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw) (by unfold VM_LO; omega) (maxH_ht l hl) htop.2.1,
            wdigs_safe_lift (fun w hw => natPostGuest_getMem_safe hw) hLu htop.2.2⟩

/-! ### 6. `hyb_ht_open3` (`guest opening with native fold`, layer 3 sparse opening) -/

theorem hyb_ht_open3 (g : MachineState) (t3 : Scheme.Top) (lf : Nat) (ds : List Nat)
    (hpc : g.pc = SG_PC_ht_open3) (hlf : lf < htN 3) (hcache : SparseCacheAt g t3)
    (hds : ∀ c, ds.getD c 0 < htW 3) (hwd : WDigs g ds (htL 3))
    (hsp : StackOK g 160) (hvm_sp : VM_HI + 160 ≤ (g.getReg .x2).toNat)
    (ha0 : g.getReg .x10 = BitVec.ofNat 64 lf)
    (ha1 : g.getReg .x11 = BitVec.ofNat 64 (slotA (1 + htChainOff 3))) :
    HybRun g (Sparse.openM lf (t3.cache.getD lf []) ds) (42 + 39009 + 18) (fun u r c =>
      Ret g u callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0),
        (slotA (1 + htChainOff 3), slotA 133), stk g 160] ∧
      (∀ c < htL 3, NodeAt u (BitVec.ofNat 64 (slotA (1 + htChainOff 3 + c))) (r.getD c 0)) ∧
      Cost c 45569 154) :=
  (Open3.open_run g t3 lf ds hpc hlf hcache hds hwd hsp hvm_sp ha0 ha1).conseq
    (by decide) (fun _ _ _ h _ => ⟨h.1,h.2.1,by have := h.2.2.1; omega,h.2.2.2⟩)

/-! ### 7. Native helpers for `bgs_sign` (`hyb_unrank_cw`, `hyb_bbo`, `hyb_merge_pass`, `hyb_ms_search_fts`) & `hyb_bgs_sign` -/

theorem hyb_unrank_cw : FtsSignP.UnrankSpecHyb := by
  intro g r k hpc hr hk hro ha0 ha1 ha2
  refine HybRun.of_nat_steps (idx := 1361) (npc := NAT_PC_unrank_cw) (k := 300) (cyc := 300)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hro_n : RodataAt h_nat := fun i hi =>
        (h_nat_mem_safe hm0 hmem (Or.inr (by
          unfold RODATA_LO VM_HI; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hro i hi)
      obtain ⟨h_ret, n', cyc', hn', hcyc', st, hret, hdigs⟩ :=
        SgCW.unrankCw_run codeAt_NAT_unrank_cw h_nat hnpc r k hr hk hro_n
          ((hregs .x10 (by decide)).trans ha0)
          ((hregs .x11 (by decide)).trans ha1)
          ((hregs .x12 (by decide)).trans ha2)
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hvm := memEqOutside_vm_safe hret.2.2 (fun rng h => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h
        left; unfold VM_LO; decide)
      refine ⟨h_ret, n', cyc', hn', hcyc', st, hpc_ret, r8, r9, r20, hvm, fun ke hke => ?_⟩
      have hfd : FDigs (natPostGuest g h_ret) r (CodeW.plainDigitsOf r k) := fun d hd => by
        have hcm : ∀ j < 15, (S2795.caps j).length ≤ 4 := by decide
        have hd4 : d < 4 := Nat.lt_of_lt_of_le hd (hcm r hr)
        have hsf : SafeWord (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)) := Or.inl (by interval_cases d <;> decide)
        exact (natPostGuest_getMem_safe hsf).trans (hdigs d hd)
      exact ⟨by dsimp only; omega, rfl, rfl, natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2, hfd⟩

theorem hyb_bbo : FtsSignP.OwnerSpecHyb 11060 ownB := by
  intro g hpc seed gd r ow src dst tops mg act hr how hro hgd hseed hds hsd htp hmg hsp hvm_sp hhi ha0 ha1 ha2 ha3 ha4
  refine HybRun.of_nat_sim (idx := 1699) (npc := NAT_PC_bbo) (m := 11000)
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hsafe : ∀ a : Word, SafeWord a → h_nat.getMem a = g.getMem a := fun a ha => h_nat_mem_safe hm0 hmem ha
      have hro_n : RodataAt h_nat := fun i hi =>
        (hsafe _ (Or.inr (by unfold RODATA_LO VM_HI; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (hro i hi)
      have hgd_n : DigestInMem h_nat gd :=
        ⟨(hsafe _ (Or.inl (by unfold ADDR_POS VM_LO; decide))).trans hgd.pos,
         fun l hl => (hsafe _ (Or.inl (by rw [BitVec.toNat_add, show ADDR_POS.toNat = 0x10e0 from rfl, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hgd.leaf l hl),
         (hsafe _ (Or.inl (by unfold ADDR_UINIT VM_LO; decide))).trans hgd.own0,
         (hsafe _ (Or.inl (by unfold ADDR_UINIT VM_LO; decide))).trans hgd.uLog,
         fun r hr => (hsafe _ (Or.inl (by rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1400 from rfl, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hgd.leaves r hr),
         fun r hr => (hsafe _ (Or.inl (by rw [BitVec.toNat_add, show ADDR_OWNERS.toNat = 0x1480 from rfl, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hgd.owners r hr),
         fun r => (hsafe _ (Or.inl (by have := r.isLt; rw [BitVec.toNat_add, show ADDR_BGS_RK.toNat = 0x1500 from rfl, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hgd.words r)⟩
      have hseed_n : SkSeedInMem h_nat seed :=
        ⟨(hsafe _ (Or.inl (by unfold VM_LO; decide))).trans hseed.1,
         (hsafe _ (Or.inl (by unfold VM_LO; decide))).trans hseed.2⟩
      have hds_n : FDigs h_nat r (gd.ch.digits r) := fun d hd => by
        have hcm : ∀ j < 15, (S2795.caps j).length ≤ 4 := by decide
        have hd4 : d < 4 := Nat.lt_of_lt_of_le hd (hcm r hr)
        exact (hsafe _ (Or.inl (by interval_cases d <;> decide))).trans (hds d hd)
      have huLog : gd.pos.uLog ≤ 6 := (uLog_le gd.pos).2
      have hU_le : gd.pos.U ≤ 64 := by
        unfold HTPos.U
        calc 2 ^ gd.pos.uLog ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) huLog
          _ = 64 := rfl
      have hnow_le : ∀ q, nOwners gd.pos.U q ≤ 512 := fun q => by
        unfold nOwners; split_ifs <;> omega
      have htp_n : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt h_nat src tops :=
        htp.imp_right fun ⟨hl, tp⟩ => ⟨hl, fun i hi => by
          have hln := hnow_le (r + 1)
          have hlo1 : (BitVec.ofNat 64 (src + 64 * i)).toNat + 24 ≤ VM_LO := by
            rw [bv_ofNat_toNat_of_lt (by rcases hsd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)]
            unfold VM_LO; rcases hsd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          have hlo2 : (BitVec.ofNat 64 (src + 64 * i + 32)).toNat + 24 ≤ VM_LO := by
            rw [bv_ofNat_toNat_of_lt (by rcases hsd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega)]
            unfold VM_LO; rcases hsd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          exact ⟨nodeAt_safe_lift hsafe hlo1 (tp i hi).1, nodeAt_safe_lift hsafe hlo2 (tp i hi).2⟩⟩
      have hmg_n : RowAt h_nat r mg := fun h2 h14 t ht j hj =>
        nodeAt_safe_lift hsafe (by
          rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega) (hmg h2 h14 t ht j hj)
      have hrun := FtsOwn.buildOwner_spec h_nat hnpc seed gd r ow src dst tops mg act hr how
        hro_n hgd_n hseed_n hds_n hsd htp_n hmg_n (by rwa [StackOK, hsp_eq]) (by rwa [hsp_eq])
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
        ((hregs .x12 (by decide)).trans ha2) ((hregs .x13 (by decide)).trans ha3)
        ((hregs .x14 (by decide)).trans ha4)
      refine hrun.conseq le_rfl fun h_ret o c ⟨hret, ho1, ho2, hact, hcost⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hnow := hnow_le r
      have hdst_lo : dst + 64 * (ow + 1) ≤ VM_LO := by
        unfold VM_LO; rcases hsd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
      have hedg_lo : ∀ rng ∈ edgeRange r, rng.2 ≤ VM_LO ∨ VM_HI ≤ rng.1 := fun rng h => by
        unfold edgeRange at h
        have hf : ftsEdgeOff r + roundL r ≤ 51 := by interval_cases r <;> decide
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | h
        · left; unfold slotA VM_LO; omega
        · split_ifs at h with h14 <;> subst h <;> left <;> first | decide | (unfold slotA VM_LO; omega)
      have hvm := memEqOutside_vm_safe hret.2.2 (fun rng h => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with (rfl | rfl | rfl | rfl | rfl) | h
        · left; unfold VM_LO; decide
        · left; unfold VM_LO; decide
        · left; unfold VM_LO; decide
        · left; exact hdst_lo
        · right; simp only [stk, hsp_eq]; omega
        · split_ifs at h with hact_b
          · exact hedg_lo rng h
          · simp at h)
      have hret_g : Ret g (natPostGuest g h_ret) callerClob
          ([(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (dst + 64 * ow, dst + 64 * (ow + 1)), stk g 144] ++
            if act then edgeRange r else []) := by
        simpa only [stk, hsp_eq] using natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨hret_g,
         nodeAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw)
           (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO at hdst_lo ⊢; omega) ho1,
         nodeAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw)
           (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO at hdst_lo ⊢; omega) ho2,
         fun ha => ⟨fun h14 => nodeAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw)
             (by unfold slotA VM_LO; decide) ((hact ha).1 h14),
           fun d hd => nodeAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw) (by
             have hf : ftsEdgeOff r + roundL r ≤ 51 := by interval_cases r <;> decide
             rw [bv_ofNat_toNat_of_lt (by unfold slotA; omega)]; unfold slotA VM_LO; omega) ((hact ha).2 d hd)⟩,
         ⟨by simp [ExecCost.add]; have := hcost.1; omega, by simp [ExecCost.add]; exact hcost.2⟩⟩⟩

shrincs_block passWrapA := symRun {} (NAT_CODE_pass_wrap.take 3) NAT_PC_pass_wrap 20
shrincs_block passWrapB := symRun {} (NAT_CODE_pass_wrap.drop 3) (NAT_PC_pass_wrap + 12#64) 20
shrincs_block passBodyHead := symRun {} (NAT_CODE_pass_body.take 3) NAT_PC_pass_body 20
shrincs_block passBodyTail := symRun {} (NAT_CODE_pass_body.drop 3) NAT_PC_pass_ret 20

private theorem av8 {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ MEMORY_BYTES) :
    accessValid (BitVec.ofNat 64 a) 8 = true := by
  have hmb : MEMORY_BYTES = 2 ^ 24 := rfl
  simp only [accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq,
    BitVec.toNat_ofNat, Nat.reducePow]
  rw [Nat.mod_eq_of_lt (by omega)]
  repeat' apply And.intro
  all_goals omega

private theorem natExitClob_sub_callerClob : ∀ r : Reg, r ∈ natExitClob → r ∈ callerClob := by decide

private theorem passWrapA_steps {h_nat : MachineState} {sp : Nat}
    (hnpc : h_nat.pc = NAT_PC_pass_wrap)
    (hx2 : h_nat.getReg .x2 = BitVec.ofNat 64 sp)
    (hs0 : h_nat.getReg .x8 = 0xfce000#64) (hs1 : h_nat.getReg .x9 = SG_VM_REGS)
    (hs4 : h_nat.getReg .x20 = SG_PC_HANDLERS_BASE)
    (hal : sp % 8 = 0) (hlo : VM_HI + 160 ≤ sp) (hhi : sp ≤ MEMORY_BYTES) :
    ∃ hwa : MachineState,
      Steps emuSignImage h_nat 3 3 hwa ∧
      hwa.pc = NAT_PC_pass_wrap + 12#64 ∧
      hwa.getReg .x2 = BitVec.ofNat 64 (sp - 16) ∧
      hwa.getReg .x9 = SG_VM_REGS ∧
      hwa.getMem (BitVec.ofNat 64 (sp - 16)) = 0xfce000#64 ∧
      hwa.getMem (BitVec.ofNat 64 (sp - 8)) = SG_PC_HANDLERS_BASE ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (sp - 16) → a ≠ BitVec.ofNat 64 (sp - 8) →
        hwa.getMem a = h_nat.getMem a) := by
  have hmb : MEMORY_BYTES = 2 ^ 24 := rfl
  have h16z : (16#64 : Word) + 18446744073709551600#64 = 0#64 := by decide
  have h8z : (8#64 : Word) + 18446744073709551608#64 = 0#64 := by decide
  have hsp16 : h_nat.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (sp - 16) := by
    have h1 : BitVec.ofNat 64 sp = BitVec.ofNat 64 (sp - 16) + 16#64 :=
      (congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel (by unfold VM_HI at hlo; omega)).symm).trans (BitVec.ofNat_add (sp - 16) 16)
    rw [hx2, h1, BitVec.add_assoc, h16z, BitVec.add_zero]
  have hsp8 : h_nat.getReg .x2 + 18446744073709551608#64 = BitVec.ofNat 64 (sp - 8) := by
    have h1 : BitVec.ofNat 64 sp = BitVec.ofNat 64 (sp - 8) + 8#64 :=
      (congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel (by unfold VM_HI at hlo; omega)).symm).trans (BitVec.ofNat_add (sp - 8) 8)
    rw [hx2, h1, BitVec.add_assoc, h8z, BitVec.add_zero]
  have hne_s : BitVec.ofNat 64 (sp - 8) ≠ BitVec.ofNat 64 (sp - 16) := fun eq => by
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
    unfold VM_HI at hlo; omega
  have st_wa : Steps emuSignImage h_nat 3 3 (passWrapA.res.toState h_nat) :=
    symRun_sound passWrapA (CodeAt.sub codeAt_NAT_pass_wrap 0 3 (by decide)) h_nat hnpc (by
      simp only [Result.obligs, passWrapA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp16, hsp8]
      exact ⟨av8 (by omega) (by omega), av8 (by omega) (by omega)⟩)
  set hwa := passWrapA.res.toState h_nat with hhwa
  have hwa_r : ∀ r' : Reg, r' ≠ .x2 → hwa.getReg r' = h_nat.getReg r' := fun r' hr' =>
    SymState.regsPreserved (clob := [.x2]) rfl h_nat _ r' (by simpa using hr')
  refine ⟨hwa, st_wa, by simp only [hhwa, Result.toState_pc, passWrapA.res, E.eval]; decide,
    by simp only [hhwa, Result.toState_getReg, passWrapA.res, RegFile.get, E.eval, BinOp.eval, hsp16],
    (hwa_r .x9 (by decide)).trans hs1, ?_, ?_, ?_⟩
  · simp only [hhwa, Result.toState_getMem, memEval, passWrapA.res, Addr.eval, E.eval, BinOp.eval, hsp16, hsp8]
    rw [if_neg hne_s.symm]; simp [hs0]
  · simp only [hhwa, Result.toState_getMem, memEval, passWrapA.res, Addr.eval, E.eval, BinOp.eval, hsp8]
    simp [hs4]
  · intro a h1 h2
    simp only [hhwa, Result.toState_getMem, memEval, passWrapA.res, Addr.eval, E.eval, BinOp.eval, hsp16, hsp8]
    rw [if_neg h2, if_neg h1]

private theorem passWrapB_steps {hwa : MachineState} {sp : Nat}
    (hpc : hwa.pc = NAT_PC_pass_wrap + 12#64)
    (hx2 : hwa.getReg .x2 = BitVec.ofNat 64 (sp - 16))
    (hx9 : hwa.getReg .x9 = SG_VM_REGS) :
    ∃ hw : MachineState,
      Steps emuSignImage hwa 2 2 hw ∧
      hw.pc = NAT_PC_pass_body ∧
      hw.getReg .x2 = BitVec.ofNat 64 (sp - 16) ∧
      hw.getReg .x9 = SG_VM_REGS ∧
      hw.getReg .x8 = hwa.getMem (SG_VM_REGS + 200#64) ∧
      (∀ a : Word, hw.getMem a = hwa.getMem a) := by
  have st_wb : Steps emuSignImage hwa 2 2 (passWrapB.res.toState hwa) :=
    symRun_sound passWrapB (CodeAt.sub codeAt_NAT_pass_wrap 3 2 (by decide)) hwa hpc (by
      simp only [Result.obligs, passWrapB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx9, SG_VM_REGS, accessValid, rangeValid, MEMORY_BYTES]; decide)
  set hw := passWrapB.res.toState hwa with hhw
  have hw_r : ∀ r' : Reg, r' ≠ .x8 → hw.getReg r' = hwa.getReg r' := fun r' hr' =>
    SymState.regsPreserved (clob := [.x8]) rfl hwa _ r' (by simpa using hr')
  refine ⟨hw, st_wb, by simp only [hhw, Result.toState_pc, passWrapB.res, E.eval],
    (hw_r .x2 (by decide)).trans hx2, (hw_r .x9 (by decide)).trans hx9,
    by simp only [hhw, Result.toState_getReg, passWrapB.res, RegFile.get, E.eval, BinOp.eval, hx9],
    fun _ => rfl⟩

private theorem passBodyHead_steps {hw : MachineState} {sp : Nat}
    (hpc : hw.pc = NAT_PC_pass_body)
    (hx2 : hw.getReg .x2 = BitVec.ofNat 64 (sp - 16))
    (hx9 : hw.getReg .x9 = SG_VM_REGS) :
    ∃ h1 : MachineState,
      Steps emuSignImage hw 3 3 h1 ∧
      h1.pc = 0x2100#64 ∧
      h1.getReg .x2 = BitVec.ofNat 64 (sp - 16) ∧
      h1.getReg .x9 = SG_VM_REGS ∧
      h1.getReg .x8 = hw.getReg .x8 ∧
      h1.getReg .x21 = hw.getMem (SG_VM_REGS + 32#64) ∧
      h1.getReg .x22 = hw.getMem (SG_VM_REGS + 40#64) ∧
      (∀ a : Word, h1.getMem a = hw.getMem a) := by
  have st_h : Steps emuSignImage hw 3 3 (passBodyHead.res.toState hw) :=
    symRun_sound passBodyHead (CodeAt.sub codeAt_NAT_pass_body 0 3 (by decide)) hw hpc (by
      simp only [Result.obligs, passBodyHead.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx9, SG_VM_REGS, accessValid, rangeValid, MEMORY_BYTES]; decide)
  set h1 := passBodyHead.res.toState hw with hh1
  have h1_r : ∀ r' : Reg, r' ∉ ([.x21, .x22] : List Reg) → h1.getReg r' = hw.getReg r' := fun r' hr' =>
    SymState.regsPreserved (clob := [.x21, .x22]) rfl hw _ r' (by simpa using hr')
  refine ⟨h1, st_h, by simp only [hh1, Result.toState_pc, passBodyHead.res, E.eval],
    (h1_r .x2 (by decide)).trans hx2, (h1_r .x9 (by decide)).trans hx9, h1_r .x8 (by decide),
    by simp only [hh1, Result.toState_getReg, passBodyHead.res, RegFile.get, E.eval, BinOp.eval, hx9],
    by simp only [hh1, Result.toState_getReg, passBodyHead.res, RegFile.get, E.eval, BinOp.eval, hx9],
    fun _ => rfl⟩

private theorem passWrap_steps {h0 h_nat g : MachineState}
    (hm0 : SgHostMatches h0 g) (hnpc : h_nat.pc = NAT_PC_pass_wrap)
    (hs0 : h_nat.getReg .x8 = 0xfce000#64) (hs1 : h_nat.getReg .x9 = SG_VM_REGS)
    (hs4 : h_nat.getReg .x20 = SG_PC_HANDLERS_BASE)
    (hregs : ∀ r ∈ natEntryRegs, h_nat.getReg r = g.getReg r)
    (hmem : ∀ a, h_nat.getMem a = h0.getMem a)
    (hsp : StackOK g 160) (hvm_sp : VM_HI + 160 ≤ (g.getReg .x2).toNat) :
    ∃ h1 : MachineState,
      Steps emuSignImage h_nat 8 8 h1 ∧
      h1.pc = 0x2100#64 ∧
      h1.getReg .x2 = BitVec.ofNat 64 ((g.getReg .x2).toNat - 16) ∧
      h1.getReg .x9 = SG_VM_REGS ∧
      h1.getReg .x8 = g.getReg .x8 ∧
      h1.getReg .x21 = g.getReg .x21 ∧
      h1.getReg .x22 = g.getReg .x22 ∧
      h1.getMem (h1.getReg .x2) = 0xfce000#64 ∧
      h1.getMem (h1.getReg .x2 + 8#64) = SG_PC_HANDLERS_BASE ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 ((g.getReg .x2).toNat - 16) →
        a ≠ BitVec.ofNat 64 ((g.getReg .x2).toNat - 8) → h1.getMem a = h_nat.getMem a) := by
  have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
  have hsp_bv : h_nat.getReg .x2 = BitVec.ofNat 64 (g.getReg .x2).toNat := by simp [hsp_eq]
  obtain ⟨sp8, splo, sphi⟩ := hsp
  obtain ⟨hwa, st_wa, hwa_pc, hwa_x2, hwa_x9, hwa_m0, hwa_m8, hwa_m_ne⟩ :=
    passWrapA_steps hnpc hsp_bv hs0 hs1 hs4 sp8 hvm_sp sphi
  obtain ⟨hw, st_wb, hw_pc, hw_x2, hw_x9, hw_x8, hw_m⟩ :=
    passWrapB_steps hwa_pc hwa_x2 hwa_x9
  obtain ⟨h1, st_h, h1_pc, h1_x2, h1_x9, h1_x8, h1_x21, h1_x22, h1_m⟩ :=
    passBodyHead_steps hw_pc hw_x2 hw_x9
  have hdisj_reg : ∀ k < 32, BitVec.ofNat 64 ((g.getReg .x2).toNat - 16) ≠ SG_VM_REGS + BitVec.ofNat 64 (8 * k) ∧
      BitVec.ofNat 64 ((g.getReg .x2).toNat - 8) ≠ SG_VM_REGS + BitVec.ofNat 64 (8 * k) := fun k hk => by
    refine ⟨?_, ?_⟩ <;> intro eq <;> have := congrArg BitVec.toNat eq <;>
      simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this <;>
      unfold VM_HI at hvm_sp <;> omega
  have hm_ne : ∀ a : Word, a ≠ BitVec.ofNat 64 ((g.getReg .x2).toNat - 16) →
      a ≠ BitVec.ofNat 64 ((g.getReg .x2).toNat - 8) → h1.getMem a = h_nat.getMem a := fun a ha1 ha2 =>
    (h1_m a).trans ((hw_m a).trans (hwa_m_ne a ha1 ha2))
  have h8 : BitVec.ofNat 64 ((g.getReg .x2).toNat - 16) + 8#64 = BitVec.ofNat 64 ((g.getReg .x2).toNat - 8) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
  refine ⟨h1, (st_wa.trans st_wb).trans st_h, h1_pc, h1_x2, h1_x9, ?_, ?_, ?_, ?_, ?_, hm_ne⟩
  · rw [h1_x8, hw_x8, show (200#64 : Word) = BitVec.ofNat 64 (8 * sgSlot .x8) from rfl]
    have hd := hdisj_reg (sgSlot .x8) (by decide)
    rw [hwa_m_ne _ hd.1.symm hd.2.symm, hmem]; exact hm0.regsH .x8
  · rw [h1_x21, hw_m, show (32#64 : Word) = BitVec.ofNat 64 (8 * sgSlot .x21) from rfl]
    have hd := hdisj_reg (sgSlot .x21) (by decide)
    rw [hwa_m_ne _ hd.1.symm hd.2.symm, hmem]; exact hm0.regsH .x21
  · rw [h1_x22, hw_m, show (40#64 : Word) = BitVec.ofNat 64 (8 * sgSlot .x22) from rfl]
    have hd := hdisj_reg (sgSlot .x22) (by decide)
    rw [hwa_m_ne _ hd.1.symm hd.2.symm, hmem]; exact hm0.regsH .x22
  · rw [h1_x2, h1_m, hw_m]; exact hwa_m0
  · rw [h1_x2, h8, h1_m, hw_m]; exact hwa_m8

private theorem passTail_steps {h_m : MachineState} {sp16 : Nat}
    (hm_pc : h_m.pc = 0x2d9c#64) (hm_x2 : h_m.getReg .x2 = BitVec.ofNat 64 sp16)
    (hm_x9 : h_m.getReg .x9 = SG_VM_REGS) (hal : sp16 % 8 = 0) (hhi : sp16 + 16 ≤ MEMORY_BYTES)
    (hm_s0 : h_m.getMem (h_m.getReg .x2) = 0xfce000#64)
    (hm_s8 : h_m.getMem (h_m.getReg .x2 + 8#64) = SG_PC_HANDLERS_BASE) :
    ∃ h_ret : MachineState,
      Steps emuSignImage h_m 5 5 h_ret ∧
      h_ret.pc = SG_PC_NAT_RET ∧
      h_ret.getReg .x8 = 0xfce000#64 ∧
      h_ret.getReg .x9 = SG_VM_REGS ∧
      h_ret.getReg .x20 = SG_PC_HANDLERS_BASE ∧
      h_ret.getMem (SG_VM_REGS + 24#64) = 0#64 ∧
      (∀ a : Word, a ≠ SG_VM_REGS + 24#64 → h_ret.getMem a = h_m.getMem a) := by
  have hmb : MEMORY_BYTES = 2 ^ 24 := rfl
  have hm8 : BitVec.ofNat 64 sp16 + 8#64 = BitVec.ofNat 64 (sp16 + 8) := by
    rw [← BitVec.ofNat_add]
  have hm_s8' : h_m.getMem (BitVec.ofNat 64 (sp16 + 8)) = SG_PC_HANDLERS_BASE := by
    rw [← hm8, ← hm_x2]; exact hm_s8
  have st_t : Steps emuSignImage h_m 5 5 (passBodyTail.res.toState h_m) :=
    symRun_sound passBodyTail (CodeAt.sub codeAt_NAT_pass_body 3 5 (by decide)) h_m hm_pc (by
      simp only [Result.obligs, passBodyTail.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hm_x2, hm8, BitVec.add_zero, hm_x9, SG_VM_REGS]
      exact ⟨by decide, ⟨av8 (by omega) (by omega), av8 hal (by omega)⟩⟩)
  set h_ret := passBodyTail.res.toState h_m with hh_ret
  have hr_r : ∀ r' : Reg, r' ∉ ([.x2, .x8, .x20] : List Reg) → h_ret.getReg r' = h_m.getReg r' := fun r' hr' =>
    SymState.regsPreserved (clob := [.x2, .x8, .x20]) rfl h_m _ r' (by simpa using hr')
  refine ⟨h_ret, st_t, by simp only [hh_ret, Result.toState_pc, passBodyTail.res, E.eval],
    by simp only [hh_ret, Result.toState_getReg, passBodyTail.res, RegFile.get, E.eval, hm_s0],
    (hr_r .x9 (by decide)).trans hm_x9,
    by simp only [hh_ret, Result.toState_getReg, passBodyTail.res, RegFile.get, E.eval, BinOp.eval, hm_x2, hm8, hm_s8'],
    by simp only [hh_ret, Result.toState_getMem, memEval, passBodyTail.res, Addr.eval, E.eval, BinOp.eval, hm_x9]; simp,
    fun a ha => by
      simp only [hh_ret, Result.toState_getMem, memEval, passBodyTail.res, Addr.eval, E.eval, BinOp.eval, hm_x9]
      rw [if_neg ha]⟩

theorem hyb_merge_pass : FtsSignP.PassSpecHyb := by
  unfold FtsSignP.PassSpecHyb
  intro g r src tops gd hpc hr hsd htp hsp hro hvm_sp hx8 hx21 hx22 hpos
  refine HybRun.conseq (HybRun.of_nat_sim_raw (idx := 3291) (npc := NAT_PC_pass_wrap) (m := 8 + SgRow.passK r + 5)
    (P := fun u mg c =>
      u.pc = g.getReg .x1 &&& ~~~1#64 ∧ u.getReg .x20 = 0#64 ∧
      RegsPreserved (callerClob ++ [.x20]) g u ∧ MemEqOutside (FtsSignP.passRHyb g) g u ∧
      RowAt u r mg ∧ Cost c (SgRow.passK r + 73) (SgRow.passB r))
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc _ hs0 hs1 _ hs4 hregs hmem => by
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hsafe : ∀ a : Word, SafeWord a → h_nat.getMem a = g.getMem a := fun a ha => h_nat_mem_safe hm0 hmem ha
      obtain ⟨sp8, splo, sphi⟩ := hsp
      obtain ⟨h1, st_1, h1_pc, h1_x2, h1_x9, h1_x8, h1_x21, h1_x22, h1_m0, h1_m8, h1_m_ne⟩ :=
        passWrap_steps hm0 hnpc hs0 hs1 hs4 hregs hmem ⟨sp8, splo, sphi⟩ hvm_sp
      have h1_lo : ∀ a : Word, a.toNat < VM_LO → h1.getMem a = g.getMem a := fun a hlo => by
        have hne1 : a ≠ BitVec.ofNat 64 ((g.getReg .x2).toNat - 16) := fun eq => by
          have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
          unfold VM_LO at hlo; unfold VM_HI at hvm_sp; omega
        have hne2 : a ≠ BitVec.ofNat 64 ((g.getReg .x2).toNat - 8) := fun eq => by
          have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
          unfold VM_LO at hlo; unfold VM_HI at hvm_sp; omega
        exact (h1_m_ne a hne1 hne2).trans (hsafe a (Or.inl hlo))
      have nodeAt_lo : ∀ {a : Word} {nd : Node}, a.toNat + 24 ≤ VM_LO → NodeAt g a nd → NodeAt h1 a nd := fun {a nd} hlo hnd =>
        ⟨(h1_lo a (by unfold VM_LO at hlo ⊢; omega)).trans hnd.1,
         (h1_lo (a + 8#64) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO at hlo ⊢; omega)).trans hnd.2.1,
         (h1_lo (a + 16#64) (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO at hlo ⊢; omega)).trans hnd.2.2⟩
      have huLog : gd.pos.uLog ≤ 6 := (uLog_le gd.pos).2
      have hU_le : gd.pos.U ≤ 64 := by
        unfold HTPos.U
        calc 2 ^ gd.pos.uLog ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) huLog
          _ = 64 := rfl
      have hnow_le : ∀ q, nOwners gd.pos.U q ≤ 512 := fun q => by
        unfold nOwners; split_ifs <;> omega
      have htp_1 : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt h1 src tops :=
        htp.imp_right fun ⟨hl, tp⟩ => ⟨hl, fun i hi => by
          have hln := hnow_le (r + 1)
          have hlo1 : (BitVec.ofNat 64 (src + 64 * i)).toNat + 24 ≤ VM_LO := by
            rw [bv_ofNat_toNat_of_lt (by rcases hsd with rfl | rfl <;> omega)]
            unfold VM_LO; rcases hsd with rfl | rfl <;> omega
          have hlo2 : (BitVec.ofNat 64 (src + 64 * i + 32)).toNat + 24 ≤ VM_LO := by
            rw [bv_ofNat_toNat_of_lt (by rcases hsd with rfl | rfl <;> omega)]
            unfold VM_LO; rcases hsd with rfl | rfl <;> omega
          exact ⟨nodeAt_lo hlo1 (tp i hi).1, nodeAt_lo hlo2 (tp i hi).2⟩⟩
      have h1_pos : h1.getMem 0x10e0#64 = SgRow.W gd.pos.nat := (h1_lo 0x10e0#64 (by unfold VM_LO; decide)).trans hpos
      have h1_sp_nat : (h1.getReg .x2).toNat = (g.getReg .x2).toNat - 16 := by
        rw [h1_x2, bv_ofNat_toNat_of_lt (by omega)]
      have h1_sp_ok : StackOK h1 144 := ⟨by omega, by omega, by omega⟩
      have hmp := SgRow.mergePass hr hsd htp_1 h1_pc h1_sp_ok (by rw [h1_sp_nat]; omega)
        (h1_x8.trans hx8) (h1_x21.trans hx21) (h1_x22.trans hx22) h1_pos
      refine SimRun.conseq (SimRun.steps_then st_1
        (hmp.then_steps_var (M := 5) (Q := fun h_ret mg c_m =>
          ∃ g',
            h_ret.pc = SG_PC_NAT_RET ∧ h_ret.getReg .x8 = 0xfce000#64 ∧
            h_ret.getReg .x9 = SG_VM_REGS ∧ h_ret.getReg .x20 = SG_PC_HANDLERS_BASE ∧
            (∀ (i : Nat) (u : Word), i < 3567 → sgUopsOpt[i]? = some (some u) →
              h_ret.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = u) ∧
            (∀ r' : Reg, r' ∉ natExitClob → h_ret.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r')) = g'.getReg r') ∧
            (∀ r' ∈ natExitClob, h_ret.getReg r' = g'.getReg r') ∧
            g'.pc = g'.getReg .x1 &&& ~~~1#64 ∧
            (∀ a : Word, SafeWord a → h_ret.getMem a = g'.getMem a) ∧
            h_ret.getMem SG_CB_REGS = 0#64 ∧
            ∀ ke, ke ≤ 42 →
              g'.pc = g.getReg .x1 &&& ~~~1#64 ∧ g'.getReg .x20 = 0#64 ∧
              RegsPreserved (callerClob ++ [.x20]) g g' ∧ MemEqOutside (FtsSignP.passRHyb g) g g' ∧
              RowAt g' r mg ∧ Cost ((ExecCost.mk ke ke 0 0).add (((ExecCost.mk 8 8 0 0).add c_m).add (ExecCost.mk 8 8 0 0))) (SgRow.passK r + 73) (SgRow.passB r))
          ?_)) (by omega) fun _ _ _ h _ => by rcases h with ⟨c_m, hq, _, hc_eq⟩; rw [hc_eq]; exact hq
      rintro h_m mg c ⟨⟨hm_pc, _, hfr, hrow⟩, hm_cyc, hm_bl⟩ _
      have hmb : MEMORY_BYTES = 2 ^ 24 := rfl
      have hm_x2 : h_m.getReg .x2 = h1.getReg .x2 := hfr.1 .x2 (by decide)
      have hm_x9 : h_m.getReg .x9 = SG_VM_REGS := (hfr.1 .x9 (by decide)).trans h1_x9
      have hm_hi : ∀ a : Word, ¬SafeWord a → h_m.getMem a = h_nat.getMem a := fun a hns => by
        have hns' : a.toNat ≥ VM_LO ∧ a.toNat < VM_HI := by unfold SafeWord at hns; omega
        rw [hfr.2 a (fun rng hr' => by
          have hhb : FtsOwn.hbR = (0x1000, 0x1060) := rfl
          simp only [SgRow.passR, stk, h1_sp_nat, List.mem_cons, List.not_mem_nil, or_false] at hr'
          unfold VM_LO VM_HI at *
          rcases hr' with rfl | rfl | rfl
          · rw [hhb]; right; omega
          · right; omega
          · left; omega)]
        exact h1_m_ne a (fun eq => by
          have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat, Nat.reducePow] at this; unfold VM_LO VM_HI at *; omega)
          (fun eq => by
          have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat, Nat.reducePow] at this; unfold VM_LO VM_HI at *; omega)
      have hm_s0 : h_m.getMem (h_m.getReg .x2) = 0xfce000#64 := by
        rw [hm_x2, h1_x2, hfr.2 _ (fun rng hr' => by
          simp only [SgRow.passR, FtsOwn.hbR, stk, h1_sp_nat, List.mem_cons, List.not_mem_nil, or_false] at hr'
          rw [bv_ofNat_toNat_of_lt (by omega)]
          rcases hr' with rfl | rfl | rfl <;> (right; unfold VM_HI at hvm_sp; omega))]
        rw [← h1_x2]; exact h1_m0
      have hm_s8 : h_m.getMem (h_m.getReg .x2 + 8#64) = SG_PC_HANDLERS_BASE := by
        rw [hm_x2, h1_x2, hfr.2 _ (fun rng hr' => by
          simp only [SgRow.passR, FtsOwn.hbR, stk, h1_sp_nat, List.mem_cons, List.not_mem_nil, or_false] at hr'
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), show (8#64 : Word).toNat = 8 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          rcases hr' with rfl | rfl | rfl <;> (right; unfold VM_HI at hvm_sp; omega))]
        rw [← h1_x2]; exact h1_m8
      obtain ⟨h_ret, st_t, hr_pc, hr_r8, hr_r9, hr_r20, hr_m24, hr_m_ne⟩ :=
        passTail_steps hm_pc (hm_x2.trans h1_x2) hm_x9 (by omega) (by omega) hm_s0 hm_s8
      let g' : MachineState := (natPostGuest g h_ret).setReg .x20 0#64
      have hg'_pc : g'.pc = (g'.getReg .x1) &&& ~~~1#64 := by
        change (natPostGuest g h_ret).pc = (((natPostGuest g h_ret).setReg .x20 0#64).getReg .x1) &&& ~~~1#64
        rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), natPostGuest_getReg_keep (by decide)]
        exact natPostGuest_pc g h_ret
      have hg'_mem_safe : ∀ a : Word, SafeWord a → g'.getMem a = h_m.getMem a := fun a ha => by
        have hne : a ≠ SG_VM_REGS + 24#64 := fun eq => by
          have := congrArg BitVec.toNat eq
          simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this
          unfold SafeWord VM_LO VM_HI at ha; omega
        simp only [g', MachineState.getMem_setReg, natPostGuest_getMem_safe ha, hr_m_ne a hne]
      have hmem_safe : ∀ a : Word, SafeWord a → h_ret.getMem a = g'.getMem a := fun a ha => by
        simp only [g', MachineState.getMem_setReg, natPostGuest_getMem_safe ha]
      have hg'_r20 : g'.getReg .x20 = 0#64 := by simp [g', MachineState.setReg, MachineState.getReg]
      have hg'_rclob : ∀ r' ∈ natExitClob, g'.getReg r' = h_ret.getReg r' := fun r' hr' => by
        have h20 : r' ≠ .x20 := fun h => by subst h; revert hr'; decide
        simp only [g', MachineState.getReg_setReg_ne _ _ _ _ h20.symm, natPostGuest_getReg_clob hr']
      have huops_ret : ∀ (i : Nat) (u : Word), i < 3567 → sgUopsOpt[i]? = some (some u) →
          h_ret.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = u := fun i u hi hu => by
        have hne : SG_VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ SG_VM_REGS + 24#64 := fun eq => by
          have := congrArg BitVec.toNat eq
          simp only [SG_VM_UOPS, SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this; omega
        have hns : ¬SafeWord (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) := by
          unfold SafeWord VM_LO VM_HI SG_VM_UOPS; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        rw [hr_m_ne _ hne, hm_hi _ hns, hmem, hm0.uopsH i u hi hu]
      have hregs_keep : ∀ r' : Reg, r' ∉ natExitClob →
          h_ret.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r')) = g'.getReg r' := fun r' hr' => by
        by_cases h20 : r' = .x20
        · subst h20; rw [show SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot Reg.x20) = SG_VM_REGS + 24#64 from rfl, hr_m24, hg'_r20]
        · have hne20 : sgSlot r' ≠ 3 := fun h => h20 (by (cases r' <;> simp [sgSlot] at h); rfl)
          have hnea : SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r') ≠ SG_VM_REGS + 24#64 := fun h => by
            have hlt32 : sgSlot r' < 32 := by cases r' <;> decide
            have := congrArg BitVec.toNat h
            simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this; omega
          have hns : ¬SafeWord (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r')) := by
            have hlt32 : sgSlot r' < 32 := by cases r' <;> decide
            unfold SafeWord VM_LO VM_HI SG_VM_REGS; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          rw [hr_m_ne _ hnea, hm_hi _ hns, hmem, hm0.regsH r']
          simp only [g', MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h20), natPostGuest_getReg_keep hr']
      have hcb0_ret : h_ret.getMem SG_CB_REGS = 0#64 := by
        have hns : ¬SafeWord SG_CB_REGS := by unfold SafeWord VM_LO VM_HI SG_CB_REGS; decide
        rw [hr_m_ne _ (by decide), hm_hi _ hns, hmem, hm0.cbZeroH]
      have hpres_g : RegsPreserved (callerClob ++ [.x20]) g g' := fun r' hr' => by
        have hne20 : r' ≠ .x20 := fun h => hr' (by rw [h]; decide)
        have hncl : r' ∉ callerClob := fun h => hr' (List.mem_append_left _ h)
        simp only [g', MachineState.getReg_setReg_ne _ _ _ _ hne20.symm]
        by_cases hcl : r' ∈ natExitClob
        · exact absurd (natExitClob_sub_callerClob r' hcl) hncl
        · exact natPostGuest_getReg_keep hcl
      have hmem_g : MemEqOutside (FtsSignP.passRHyb g) g g' := fun a ha => by
        by_cases hsa : SafeWord a
        · have hha1 : a.toNat < FtsOwn.hbR.1 ∨ FtsOwn.hbR.2 ≤ a.toNat := ha FtsOwn.hbR (by simp [FtsSignP.passRHyb])
          have hha2 : a.toNat < 0xb0000 ∨ 0xd0100 ≤ a.toNat := ha (0xb0000, 0xd0100) (by simp [FtsSignP.passRHyb])
          have hha3 : a.toNat < (g.getReg .x2).toNat - 160 ∨ (g.getReg .x2).toNat ≤ a.toNat := ha (stk g 160) (by simp [FtsSignP.passRHyb])
          have hne1 : a ≠ BitVec.ofNat 64 ((g.getReg .x2).toNat - 16) := fun eq => by
            have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat, Nat.reducePow] at this; omega
          have hne2 : a ≠ BitVec.ofNat 64 ((g.getReg .x2).toNat - 8) := fun eq => by
            have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat, Nat.reducePow] at this; omega
          rw [hg'_mem_safe a hsa, hfr.2 a (fun rng hr' => ?_), h1_m_ne a hne1 hne2, hsafe a hsa]
          simp only [SgRow.passR, stk, h1_sp_nat, List.mem_cons, List.not_mem_nil, or_false] at hr'
          rcases hr' with rfl | rfl | rfl
          · exact hha1
          · exact hha2
          · rcases hha3 with h1 | h2 <;> [left; right] <;> omega
        · simp only [g', MachineState.getMem_setReg, natPostGuest_getMem_unsafe hsa]
      have hrow_g : RowAt g' r mg := fun h2 h14 t ht j hj =>
        nodeAt_safe_lift hg'_mem_safe (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega) (hrow h2 h14 t ht j hj)
      refine ⟨5, 5, h_ret, le_rfl, st_t, g', hr_pc, hr_r8, hr_r9, hr_r20, huops_ret, hregs_keep,
        fun r' hr' => (hg'_rclob r' hr').symm, hg'_pc, hmem_safe, hcb0_ret, fun ke hke =>
        ⟨hg'_pc.trans (by rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), natPostGuest_getReg_keep (by decide)]),
         hg'_r20, hpres_g, hmem_g, hrow_g,
         ⟨by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero]; omega,
         by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero]; exact hm_bl⟩⟩⟩)
    (by omega) fun _ _ _ h _ => h

theorem hyb_ms_search_fts : FtsSignP.MsUFSpecHyb := by
  intro g pos tr lf cr u tops m tab heap hpc hu4 hu6 hp htr hlf hcr hub hup htab ht8 htlo hthi
    hh8 hhlo hhhi hin hsp hvm_sp ha0 ha1 ha2
  exact HybRun.of_nat_sim_raw (idx := 222) (npc := NAT_PC_ms_search)
    (m := msCyc 4 + MS_CB_EXTRA + PC_NAT * mTop 4 + (mTop 4 + (ftsShape u).hard))
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc hx1 hs0 hs1 _ hs4 hregs hmem => by
      have hL0 : htL 0 ≤ 22 := by decide
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hsafe : ∀ a : Word, SafeWord a → h_nat.getMem a = g.getMem a := fun a ha => h_nat_mem_safe hm0 hmem ha
      have hsf_ub : ∀ o < 0xc0, SafeWord (ubA o) := fun o ho => Or.inl (by
        unfold ubA ADDR_UB VM_LO; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      have hub_n : UBFAt h_nat tr lf cr m :=
        ⟨(hsafe _ (hsf_ub 0 (by decide))).trans hub.hdr,
         (hsafe _ (hsf_ub 8 (by decide))).trans hub.tree,
         (hsafe _ (hsf_ub 48 (by decide))).trans hub.z0,
         (hsafe _ (hsf_ub 56 (by decide))).trans hub.z1,
         (hsafe _ (hsf_ub 96 (by decide))).trans hub.carry,
         (hsafe _ (hsf_ub 104 (by decide))).trans hub.row,
         (hsafe _ (hsf_ub 112 (by decide))).trans hub.offers,
         (hsafe _ (hsf_ub 120 (by decide))).trans hub.refused,
         (hsafe _ (hsf_ub 144 (by decide))).trans hub.state⟩
      have hup_n : Up0At h_nat m :=
        ⟨metaAt_safe_lift hsafe (by have := hup.lo; omega) hup.hi hup.row,
         hup.al, by rw [hsp_eq]; exact hup.lo, hup.hi,
         fun k hk x hx => (hsafe _ (Or.inl (by
           have : dpA 0 = 0x28000 := rfl; have : htV 0 = 441 := rfl
           rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hup.dp k hk x hx)⟩
      have htab_n := msTabAt_safe_lift hsafe (by omega) hthi htab
      have htip : tip0 u ≤ 64 := by interval_cases u <;> decide
      have hin_n : ∀ i, tip0 u ≤ i → i < 2 * tip0 u →
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i)) (msLv (ftsCtx pos tops) u i).1 ∧
          NodeAt h_nat (heap + BitVec.ofNat 64 (64 * i + 32)) (msLv (ftsCtx pos tops) u i).2 := fun i hi1 hi2 =>
        ⟨nodeAt_safe_lift hsafe (by
          have : MS_STATE = 0x110000 := rfl
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega) (hin i hi1 hi2).1,
         nodeAt_safe_lift hsafe (by
          have : MS_STATE = 0x110000 := rfl
          rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega) (hin i hi1 hi2).2⟩
      have huops_n : UopsAt h_nat := fun i u' hi hu => (hmem _).trans (hm0.uopsH i u' hi hu)
      have hcb0_n : h_nat.getMem SG_CB_REGS = 0#64 := (hmem _).trans hm0.cbZeroH
      have hrun := Sr.UO.msUF h_nat pos tr lf cr u tops m tab heap hnpc hu4 hu6 hp htr hlf hcr hub_n hup_n
        htab_n ht8 (by rwa [hsp_eq]) hthi hh8 hhlo hhhi hin_n (by rwa [StackMS, hsp_eq]) (by rwa [hsp_eq])
        huops_n hcb0_n ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
      refine hrun.conseq le_rfl fun h_ret r c ⟨hret, hcost, hres⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hvm_lt : ∀ a : Word, VM_LO ≤ a.toNat → a.toNat < 0xfd8208 → h_ret.getMem a = h_nat.getMem a := fun a hlo hhi => by
        apply hret.2.2 a
        intro rng hr'
        have hte : MS_TAB_END = 0xdd3000 := rfl
        have hms : MS_STATE = 0x110000 := rfl
        simp only [uMem, ADDR_UB, stk, hsp_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
        rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · left; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · right; unfold VM_LO at hlo; omega
        · left; unfold VM_HI at hvm_sp; omega
      have hret_g : Ret g (natPostGuest g h_ret) callerClob
          (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 u), (MS_STATE, MS_TAB_END), stk g 192]) := by
        refine ⟨natPostGuest_pc g h_ret, fun r' hr' => ?_, fun a ha => ?_⟩
        · by_cases hcl : r' ∈ natExitClob
          · rw [natPostGuest_getReg_clob hcl, hret.2.1 r' hr', hregs r' (natExitClob_sub_entry r' hcl)]
          · exact natPostGuest_getReg_keep hcl
        · by_cases hsa : SafeWord a
          · rw [natPostGuest_getMem_safe hsa, hret.2.2 a (fun rng hr' => ?_), hmem a, hm0.memH a hsa]
            rcases List.mem_cons.mp hr' with rfl | hr''
            · rcases hsa with h1 | h2
              · left; unfold VM_LO at h1; omega
              · right; unfold VM_HI at h2; omega
            · exact ha rng (by change rng ∈ uMem ++ _ at hr''; simpa only [stk, hsp_eq] using hr'')
          · exact natPostGuest_getMem_unsafe hsa
      refine ⟨natPostGuest g h_ret, hpc_ret, r8, r9, r20, ?_, ?_, ?_, ?_, ?_, ?_, fun ke hke => ?_⟩
      · intro i u' hi hu
        rw [hvm_lt _ (by simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; unfold VM_LO; omega)
                     (by simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
            hmem, hm0.uopsH i u' hi hu]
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
        cases r with
        | none => exact (natPostGuest_getReg_clob (by decide)).trans hres
        | some pa =>
          obtain ⟨p, a⟩ := pa
          obtain ⟨hx10, hp', hwd⟩ := hres
          have hmax_f : maxH (ftsShape u) 1 < 4 * tip0 u := by interval_cases u <;> decide
          have hms : MS_STATE = 0x110000 := rfl
          exact ⟨(natPostGuest_getReg_clob (by decide)).trans hx10,
            pairAt_safe_lift (fun w hw => natPostGuest_getMem_safe hw) (by unfold VM_LO; omega) hmax_f hp',
            wdigs_safe_lift (fun w hw => natPostGuest_getMem_safe hw) hL0 hwd⟩

theorem hyb_bgs_sign : FtsSignP.BgsSpecHyb :=
  FtsSignP.bgsSign_hyb hyb_ms_search_fts hyb_bbo hyb_merge_pass hyb_unrank_cw

/-! ### 8. Native `NAT_try_loop` (`idx 93 -> 96 -> 94 -> 95`) & `scanLoopS` Equivalence -/

def scanLoopS (t3 : Scheme.Top) (msg : Message) (r0 : MRVal) (b3 : List Nat) (b2 : List (Nat × Nat)) :
    Nat → Nat → OracleComp HashSpec (Option (Nat × Nat × BitVec 256 × GoodDigest))
  | 0, _ => pure none
  | fuel + 1, trial => do
      let ans ← hQuery (wireHMsg (widen (rAtM r0 trial)) msg)
      match decodeHMsgTarget (tgt t3) ans with
      | none => scanLoopS t3 msg r0 b3 b2 fuel (trial + 1)
      | some gd =>
          if (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true then
            scanLoopS t3 msg r0 b3 b2 fuel (trial + 1)
          else
            pure (some (trial, fuel, ans, gd))

theorem signLoopS_eq_scanLoopS (seed : BitVec 128) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal)
    (fuel trial rej : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) :
    signLoopS searchP (againU fullUP) seed msg t3 r0 fuel trial rej b3 b2 =
    (scanLoopS t3 msg r0 b3 b2 fuel trial >>= fun
      | none => pure none
      | some (trial', fuel', _ans, gd) => do
          match ← signAttemptS searchP (againU fullUP) seed t3 (rAtM r0 trial') gd with
          | .inr sig => pure (some sig)
          | .inl l =>
              let b3' := if l = 3 then gd.pos.lf3.val :: b3 else b3
              let b2' := if l = 2 then (gd.pos.lf3.val, gd.pos.lf2.val) :: b2 else b2
              if 3 < l then pure none
              else if rej + 1 > REJ_CAP then pure none
              else signLoopS searchP (againU fullUP) seed msg t3 r0 fuel' (trial' + 1) (rej + 1) b3' b2') := by
  induction fuel generalizing trial with
  | zero => simp [signLoopS, scanLoopS]
  | succ fuel ih =>
    simp only [signLoopS, scanLoopS, bind_assoc]
    congr 1; funext ans
    cases hd : decodeHMsgTarget (tgt t3) ans with
    | none => exact ih (trial + 1)
    | some gd =>
      dsimp only
      by_cases hm : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hm, if_pos hm]; exact ih (trial + 1)
      · rw [if_neg hm, if_neg hm]; simp only [pure_bind]; rfl

abbrev nP (i : Nat) : Word := NAT_PC_NAT_try_loop + BitVec.ofNat 64 (4 * i)
abbrev nC (i n : Nat) : List (BitVec 32) := (NAT_CODE_NAT_try_loop.drop i).take n

private theorem n_steps (i n : Nat) {r : Result} (h : symRun {} (nC i n) (nP i) 60 = some r)
    (hin : i + n ≤ NAT_CODE_NAT_try_loop.length) (s : MachineState)
    (hpc : s.pc = nP i) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound h (CodeAt.sub codeAt_NAT_NAT_try_loop i n hin) s hpc ho

shrincs_block ntPro  := symRun {} (nC 0 10)  (nP 0)  60
shrincs_block ntSalt := symRun {} (nC 10 11) (nP 10) 60
shrincs_block ntCkA  := symRun {} (nC 22 4)  (nP 22) 60
shrincs_block ntCkB  := symRun {} (nC 26 4)  (nP 26) 60
shrincs_block ntCkC  := symRun {} (nC 30 4)  (nP 30) 60
shrincs_block ntCkD  := symRun {} (nC 34 9)  (nP 34) 60
shrincs_block ntCkE  := symRun {} (nC 43 16) (nP 43) 60
shrincs_block ntCkF  := symRun {} (nC 59 2)  (nP 59) 60
shrincs_block ntCkG  := symRun {} (nC 61 1)  (nP 61) 60
shrincs_block ntGate := symRun {} (nC 62 2)  (nP 62) 60
shrincs_block ntG1   := symRun {} (nC 64 1)  (nP 64) 60
shrincs_block ntG2   := symRun {} (nC 65 1)  (nP 65) 60
shrincs_block ntG3   := symRun {} (nC 66 1)  (nP 66) 60
shrincs_block ntM3a  := symRun {} (nC 67 3)  (nP 67) 60
shrincs_block ntM3b  := symRun {} (nC 70 2)  (nP 70) 60
shrincs_block ntM2a  := symRun {} (nC 72 4)  (nP 72) 60
shrincs_block ntM2b  := symRun {} (nC 76 2)  (nP 76) 60
shrincs_block ntHit  := symRun {} (nC 78 2)  (nP 78) 60
shrincs_block ntNext := symRun {} (nC 80 2)  (nP 80) 60
shrincs_block ntExh  := symRun {} (nC 82 1)  (nP 82) 60
shrincs_block ntEpi  := symRun {} (nC 83 6)  (nP 83) 60
shrincs_block ntBm   := symRun {} (nC 89 7)  (nP 89) 60

structure LoopRegs (s : MachineState) (t3 : Scheme.Top) (r0 : MRVal) (trial : Nat) : Prop where
  x3  : s.getReg .x3 = 0x1000#64
  x4  : s.getReg .x4 = 0x1000000#64
  x8  : s.getReg .x8 = BitVec.ofNat 64 (r0.toNat % 2 ^ 64)
  x9  : s.getReg .x9 = BitVec.ofNat 64 (r0.toNat / 2 ^ 64)
  x18 : s.getReg .x18 = BitVec.ofNat 64 trial
  x19 : s.getReg .x19 = BitVec.ofNat 64 (2 ^ 26)
  x22 : s.getReg .x22 = BitVec.ofNat 64 (TA t3 0 % HMSG_T)
  x23 : s.getReg .x23 = BitVec.ofNat 64 (TA t3 1 % HMSG_T)

private theorem LoopRegs.frame {s t : MachineState} {t3 : Scheme.Top} {r0 : MRVal} {trial : Nat}
    (h : LoopRegs s t3 r0 trial) (hr : RegsPreserved bClob s t) : LoopRegs t t3 r0 trial :=
  ⟨(hr .x3 (by decide)).trans h.x3, (hr .x4 (by decide)).trans h.x4,
   (hr .x8 (by decide)).trans h.x8, (hr .x9 (by decide)).trans h.x9,
   (hr .x18 (by decide)).trans h.x18, (hr .x19 (by decide)).trans h.x19,
   (hr .x22 (by decide)).trans h.x22, (hr .x23 (by decide)).trans h.x23⟩

structure LoopEnv (s : MachineState) (msg : Message) (t3 : Scheme.Top) (r0 : MRVal)
    (trial : Nat) (b3 : List Nat) (b2 : List (Nat × Nat)) : Prop where
  ro  : RodataAt s
  m3  : Bits s 0x60000 512 (fun i => b3.contains i)
  m2  : Bits s 0x61000 262144 (fun i => b2.contains (i / 512, i % 512))
  rg  : LoopRegs s t3 r0 trial
  buf : BufAt s msg

private theorem LoopEnv.frame {s t : MachineState} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {trial : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h : LoopEnv s msg t3 r0 trial b3 b2) (hr : RegsPreserved bClob s t)
    (hm : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t) : LoopEnv t msg t3 r0 trial b3 b2 := by
  have hro : RodataAt t := fun i hi => (hm _ (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    have : RODATA_LO = 0xfffa70 := rfl
    rw [BitVec.toNat_ofNat]; simp only [Nat.reducePow]; omega)).trans (h.ro i hi)
  have hm3 : Bits t 0x60000 512 (fun i => b3.contains i) := h.m3.frame (by decide) fun a ha1 ha2 =>
    hm a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have hm2 : Bits t 0x61000 262144 (fun i => b2.contains (i / 512, i % 512)) := h.m2.frame (by decide) fun a ha1 ha2 =>
    hm a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have hbuf : BufAt t msg := h.buf.frame fun a ha =>
    hm a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  exact ⟨hro, hm3, hm2, h.rg.frame hr, hbuf⟩

private theorem bit_test_mask (w : Word) (i : Nat) :
    ((w &&& (1#64 <<< ((BitVec.ofNat 64 i).toNat % 64))) != 0#64) = w.getLsbD (i % 64) := by
  have hk : (BitVec.ofNat 64 i).toNat % 64 = i % 64 := by rw [BitVec.toNat_ofNat]; omega
  rw [hk, BitVec.getLsbD]
  have hlt : i % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize i % 64 = k at hlt
  rw [Bool.eq_iff_iff, bne_iff_ne, Ne, ← BitVec.toNat_inj]
  have hp : 2 ^ k < 18446744073709551616 := Nat.pow_lt_pow_right (by decide) hlt
  simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
    Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq, Nat.one_mul]
  rw [Nat.mod_eq_of_lt hp, Nat.and_two_pow]
  cases htb : w.toNat.testBit k <;> simp [Nat.two_pow_pos]

private theorem nat_bm_run (s : MachineState) (hpc : s.pc = nP 89) {i base : Nat} (hi : i < 2 ^ 18)
    (hb : base ≤ 0x100000) (h8 : base % 8 = 0)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 i) (h7 : s.getReg .x7 = BitVec.ofNat 64 base) :
    ∃ t, Steps emuSignImage s 7 7 t ∧ t.pc = s.getReg .x30 &&& ~~~1#64 ∧
      t.getReg .x28 = s.getMem (BitVec.ofNat 64 (base + 8 * (i / 64))) ∧
      t.getReg .x31 = 1#64 <<< ((BitVec.ofNat 64 i).toNat % 64) ∧
      RegsPreserved [.x6, .x28, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hA : BitVec.ofNat 64 base + (BitVec.ofNat 64 i >>> 6) <<< 3 = BitVec.ofNat 64 (base + 8 * (i / 64)) := by
    rw [BitVec.add_comm]; exact bitA i base (by omega)
  refine ⟨_, n_steps 89 7 ntBm (by decide) s hpc ?_, rfl, ?_, ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  · simp only [Result.obligs, ntBm.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, RegFile.get,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h5, h7, hA, BitVec.add_zero]
    exact accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)
  · simp only [Result.toState_getReg, ntBm.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, h5, h7, hA, BitVec.add_zero]
  · simp only [Result.toState_getReg, ntBm.res, RegFile.get, E.eval, BinOp.eval, h5]

private theorem nat_memo3_run (s : MachineState) (hpc : s.pc = nP 67) {i : Nat} (hi : i < 512)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 i) {f : Nat → Bool} (hb : Bits s 0x60000 512 f) :
    ∃ t, Steps emuSignImage s 12 12 t ∧ t.pc = (if f i then nP 80 else nP 72) ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := n_steps 67 3 ntM3a (by decide) s hpc trivial
  have r1 : RegsPreserved [.x5, .x7, .x30] s (ntM3a.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (ntM3a.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have p1 : (ntM3a.res.toState s).pc = nP 89 := by simp [Result.toState_pc, ntM3a.res, E.eval]; decide
  obtain ⟨u, s2, p2, u28, u31, r2, m2⟩ := nat_bm_run (ntM3a.res.toState s) p1 (i := i) (base := 0x60000) (by omega) (by decide) (by decide) h12 rfl
  have p2' : u.pc = nP 70 := p2.trans (by
    simp [Result.toState_getReg, ntM3a.res, RegFile.get, E.eval]; decide)
  have s3 := n_steps 70 2 ntM3b (by decide) u p2' trivial
  have r3 : RegsPreserved [.x28] u (ntM3b.res.toState u) := SymState.regsPreserved rfl u _
  refine ⟨_, (s1.trans s2).trans s3, ?_,
    (r1.trans r2 (c := [.x5, .x6, .x7, .x28, .x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide),
    fun a => (m2 a).trans (m1 a)⟩
  change (if (u.getReg .x28 &&& u.getReg .x31) != 0#64 then nP 80 else nP 72) = _
  rw [u28, m1, u31, bit_test_mask, hb i hi]

private theorem nat_memo2_run (s : MachineState) (hpc : s.pc = nP 72) {i j : Nat} (hi : i < 512) (hj : j < 512)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 i) (h13 : s.getReg .x13 = BitVec.ofNat 64 j)
    {f : Nat → Bool} (hb : Bits s 0x61000 262144 f) :
    ∃ t, Steps emuSignImage s 13 13 t ∧ t.pc = (if f (i * 512 + j) then nP 80 else nP 78) ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 := n_steps 72 4 ntM2a (by decide) s hpc trivial
  have r1 : RegsPreserved [.x5, .x7, .x30] s (ntM2a.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (ntM2a.res.toState s).getMem a = s.getMem a := fun _ => rfl
  have p1 : (ntM2a.res.toState s).pc = nP 89 := by simp [Result.toState_pc, ntM2a.res, E.eval]; decide
  have h5 : (ntM2a.res.toState s).getReg .x5 = BitVec.ofNat 64 (i * 512 + j) := by
    change s.getReg .x12 <<< 9 ||| s.getReg .x13 = _; rw [h12, h13, idx2 hi hj]
  obtain ⟨u, s2, p2, u28, u31, r2, m2⟩ := nat_bm_run (ntM2a.res.toState s) p1 (i := i * 512 + j) (base := 0x61000) (by omega) (by decide) (by decide) h5 rfl
  have p2' : u.pc = nP 76 := p2.trans (by
    simp [Result.toState_getReg, ntM2a.res, RegFile.get, E.eval]; decide)
  have s3 := n_steps 76 2 ntM2b (by decide) u p2' trivial
  have r3 : RegsPreserved [.x28] u (ntM2b.res.toState u) := SymState.regsPreserved rfl u _
  refine ⟨_, (s1.trans s2).trans s3, ?_,
    (r1.trans r2 (c := [.x5, .x6, .x7, .x28, .x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide),
    fun a => (m2 a).trans (m1 a)⟩
  change (if (u.getReg .x28 &&& u.getReg .x31) != 0#64 then nP 80 else nP 78) = _
  rw [u28, m1, u31, bit_test_mask, hb _ (by omega)]

private theorem nat_gate_run (s : MachineState) (hpc : s.pc = nP 62) {t3 : Scheme.Top} {r0 : MRVal} {trial : Nat}
    (h : LoopRegs s t3 r0 trial) {lf c : Nat} (hlf : lf < 412)
    (hc : c < 2 ^ 64) (h11 : s.getReg .x11 = BitVec.ofNat 64 c) (h12 : s.getReg .x12 = BitVec.ofNat 64 lf) :
    ∃ t k, k ≤ 4 ∧ Steps emuSignImage s k k t ∧
      t.pc = (if c = (authTopStrip (topSib t3 lf)).2 then nP 67 else nP 80) ∧
      RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hT : ∀ x : Nat, x % HMSG_T < 2 ^ 64 := fun x => lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have tr : ∀ (σ : SymState) (v : MachineState) (pc : Word), regFilePreserved [] σ.regs = true →
      RegsPreserved [.x5] s v → RegsPreserved [.x5] s (σ.toState v pc) :=
    fun σ v pc h hv => hv.trans (SymState.regsPreserved h v pc) (fun _ h => h) (by decide)
  have s1 := n_steps 62 2 ntGate (by decide) s hpc trivial
  have p1 : (ntGate.res.toState s).pc = if lf / 256 = 0 then nP 64 else nP 66 := by
    change (if s.getReg .x12 >>> 8 != 0#64 then nP 66 else nP 64) = _
    rw [h12, bv_shr_ofNat_eq lf 8 (by omega)]
    by_cases h0 : lf / 256 = 0
    · rw [if_pos h0, if_neg (by rw [bne_iff_ne, show lf / 2 ^ 8 = 0 from h0]; exact fun h => h rfl)]
    · rw [if_neg h0, if_pos (by rw [bne_iff_ne]; exact ofNat_ne (by omega) (by decide) h0)]
  have r1 : RegsPreserved [.x5] s (ntGate.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (ntGate.res.toState s).getMem a = s.getMem a := fun _ => rfl
  generalize ntGate.res.toState s = u at *
  rw [topStrip t3 hlf]
  by_cases h0 : lf / 256 = 0
  · rw [if_pos h0] at p1 ⊢
    have s2 := n_steps 64 1 ntG1 (by decide) u p1 trivial
    have p2 : (ntG1.res.toState u).pc = if c = TA t3 1 % HMSG_T then nP 65 else nP 80 := by
      change (if u.getReg .x11 != u.getReg .x23 then nP 80 else nP 65) = _
      rw [r1 _ (by decide), r1 _ (by decide), h11, h.x23]
      by_cases h1 : c = TA t3 1 % HMSG_T
      · rw [if_pos h1, if_neg (by rw [bne_iff_ne, h1]; exact fun h => h rfl)]
      · rw [if_neg h1, if_pos (by rw [bne_iff_ne]; exact ofNat_ne hc (hT _) h1)]
    by_cases h1 : c = TA t3 1 % HMSG_T
    · rw [if_pos h1] at p2 ⊢
      exact ⟨_, 4, le_rfl, (s1.trans s2).trans (n_steps 65 1 ntG2 (by decide) _ p2 trivial), rfl, tr _ _ _ rfl (tr _ _ _ rfl r1), m1⟩
    · rw [if_neg h1] at p2 ⊢
      exact ⟨_, 3, by decide, s1.trans s2, p2, tr _ _ _ rfl r1, m1⟩
  · rw [if_neg h0] at p1 ⊢
    refine ⟨_, 3, by decide, s1.trans (n_steps 66 1 ntG3 (by decide) u p1 trivial), ?_, tr _ _ _ rfl r1, m1⟩
    change (if u.getReg .x11 != u.getReg .x22 then nP 80 else nP 67) = _
    rw [r1 _ (by decide), r1 _ (by decide), h11, h.x22]
    by_cases h1 : c = TA t3 0 % HMSG_T
    · rw [if_pos h1, if_neg (by rw [bne_iff_ne, h1]; exact fun h => h rfl)]
    · rw [if_neg h1, if_pos (by rw [bne_iff_ne]; exact ofNat_ne hc (hT _) h1)]

private theorem nat_ck_good (s : MachineState) (hpc : s.pc = nP 43)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (a : BitVec 256) (hro : RodataAt s) (hout : HoutAt s a)
    (hG : CodeW.Dig.M.dgGate a < 2 ^ 64)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (CodeW.Dig.M.dgF1 a))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (CodeW.Dig.M.dgGate a)) :
    ∃ t k cyc, k ≤ 19 ∧ cyc ≤ 32 ∧ Steps emuSignImage s k cyc t ∧
      t.pc = nP 62 ∧ RegsPreserved leafClob s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      t.getReg .x11 = BitVec.ofNat 64 (CodeW.Dig.M.dgGate a % CodeW.Dig.M.HMSG_T) ∧
      t.getReg .x12 = BitVec.ofNat 64 (CodeW.Dig.pick 312 (CodeW.Dig.M.dgV3 a)) ∧
      t.getReg .x13 = BitVec.ofNat 64 (CodeW.Dig.M.dgRaw a / 2 ^ 9 % 512) := by
  obtain ⟨-, -, -, -, -, -, c6, -⟩ := constAt_of hro
  obtain ⟨f1, -, -, fr⟩ := CodeW.Dig.M.dg_fields a
  have l0 := CodeW.Dig.M.dw_lt a 0
  have l1 := CodeW.Dig.M.dw_lt a 1
  have w0 := CodeW.Dig.M.hout_dw hout 0 (by decide)
  have s5 := n_steps 43 16 ntCkE (by decide) s hpc (by
    simp only [Result.obligs, ntCkE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, htp]; decide)
  set t5 := ntCkE.res.toState s
  have r5 : RegsPreserved leafClob s t5 := SymState.regsPreserved rfl s _
  have m5 : ∀ m, t5.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have e11 : t5.getReg .x11 = BitVec.ofNat 64 (CodeW.Dig.M.dgGate a % CodeW.Dig.M.HMSG_T) := by
    simp only [t5, Result.toState_getReg, ntCkE.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, memEval, htp, h28]
    rw [show (16777216#64 : Word) + 18446744073709550752#64 = 0xfffca0#64 from rfl, c6,
        rv64_remu_ofNat _ _ hG (by decide) (by decide)]
  have e13 : t5.getReg .x13 = BitVec.ofNat 64 (CodeW.Dig.M.dgRaw a / 2 ^ 9 % 512) := by
    simp only [t5, Result.toState_getReg, ntCkE.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, memEval, hgp]
    rw [show (4096#64 : Word) + 64#64 = BitVec.ofNat 64 (0x1040 + 8 * 0) from rfl, w0,
        show (9#64 : Word).toNat % 64 = 9 from rfl, CodeW.Dig.M.shr_nat 9 l0]
    refine (CodeW.Dig.M.and_nat 9 (by decide) (by omega)).trans (congrArg _ ?_)
    omega
  have hV : CodeW.Dig.M.dgV3 a = CodeW.Dig.M.dgF1 a / 39 % 135 * 2 ^ 4 + CodeW.Dig.M.dw a 0 / 2 ^ 25 % 2 ^ 4 := by
    unfold CodeW.Dig.M.dgV3; omega
  have hV3 := CodeW.Dig.M.dgV3_lt a
  have eV3 : rv64_remu (rv64_divu (s.getReg .x14) 39#64) 135#64 <<< 4 +
      (s.getMem (s.getReg .x3 + 64#64) >>> 25 &&& 15#64) = BitVec.ofNat 64 (CodeW.Dig.M.dgV3 a) := by
    rw [h14, hgp, show (4096#64 : Word) + 64#64 = BitVec.ofNat 64 (0x1040 + 8 * 0) from rfl, w0,
        CodeW.Dig.M.shr_nat 25 l0,
        rv64_divu_ofNat _ 39 (by omega) (by decide) (by decide),
        rv64_remu_ofNat _ 135 (by omega) (by decide) (by decide),
        CodeW.Dig.M.shl_nat 4 (by decide) (by omega),
        show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl,
        CodeW.Dig.M.and_nat 4 (by decide) (by omega), bv_ofNat_add, hV]
  have f28 : t5.getReg .x28 = BitVec.ofNat 64 (CodeW.Dig.M.dgV3 a) := by
    simp only [t5, Result.toState_getReg, ntCkE.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, memEval, BitVec.reduceToNat, Nat.reduceMod]
    exact eV3
  have f7 : t5.getReg .x7 = 5#64 := rfl
  have p5 : t5.pc = if CodeW.Dig.M.dgV3 a < 1560 then nP 61 else nP 59 := by
    have hult : (BitVec.ofNat 64 (CodeW.Dig.M.dgV3 a)).ult 1560#64 = decide (CodeW.Dig.M.dgV3 a < 1560) :=
      Dig.bv_ult_nat (by omega) (by decide)
    simp only [t5, Result.toState_pc, ntCkE.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, memEval, BitVec.reduceToNat, Nat.reduceMod, eV3, hult]
    by_cases h : CodeW.Dig.M.dgV3 a < 1560
    · rw [if_pos h, decide_eq_true h]; rfl
    · rw [if_neg h, decide_eq_false h]; rfl
  clear_value t5
  obtain ⟨t6, k6, hk6, s6, p6, r6, m6, N, D, h28_6, h7_6, hNlt, hD0, hDlt, hpk⟩ :
      ∃ t6 k6, k6 ≤ 2 ∧ Steps emuSignImage t5 k6 k6 t6 ∧ t6.pc = nP 61 ∧
        RegsPreserved [.x7, .x28] t5 t6 ∧ (∀ m, t6.getMem m = t5.getMem m) ∧
        ∃ N D, t6.getReg .x28 = BitVec.ofNat 64 N ∧ t6.getReg .x7 = BitVec.ofNat 64 D ∧
          N < 2 ^ 64 ∧ 0 < D ∧ D < 7 ∧ CodeW.Dig.pick 312 (CodeW.Dig.M.dgV3 a) = N / D := by
    have hpk_def : CodeW.Dig.pick 312 (CodeW.Dig.M.dgV3 a) =
        if CodeW.Dig.M.dgV3 a < 1560 then CodeW.Dig.M.dgV3 a / 5 else 312 + (CodeW.Dig.M.dgV3 a - 1560) / 6 := rfl
    rw [hpk_def]
    by_cases hlt : CodeW.Dig.M.dgV3 a < 1560
    · rw [if_pos hlt] at p5 ⊢
      exact ⟨t5, 0, by omega, Steps.refl _, p5, fun _ _ => rfl, fun _ => rfl,
        CodeW.Dig.M.dgV3 a, 5, f28, f7, by omega, by decide, by decide, rfl⟩
    · rw [if_neg hlt] at p5 ⊢
      have sF := n_steps 59 2 ntCkF (by decide) t5 p5 trivial
      refine ⟨ntCkF.res.toState t5, 2, le_rfl, sF, rfl, SymState.regsPreserved rfl t5 _, fun _ => rfl,
        CodeW.Dig.M.dgV3 a + 312, 6, ?_, rfl, by omega, by decide, by decide, by omega⟩
      simp only [Result.toState_getReg, ntCkF.res, RegFile.get, E.eval, BinOp.eval, f28, bv_ofNat_add]
  have s7 := n_steps 61 1 ntCkG (by decide) t6 p6 trivial
  set t7 := ntCkG.res.toState t6
  have r7 : RegsPreserved [.x12] t6 t7 := SymState.regsPreserved rfl t6 _
  have r07 : RegsPreserved leafClob s t7 := (r5.trans r6 (fun _ h => h) (by decide)).trans r7 (fun _ h => h) (by decide)
  have m07 : ∀ m, t7.getMem m = s.getMem m := fun m => (m6 m).trans (m5 m)
  refine ⟨t7, _, _, ?_, ?_, (s5.trans s6).trans s7, rfl, r07, m07,
    (r7 .x11 (by decide)).trans ((r6 .x11 (by decide)).trans e11), ?_,
    (r7 .x13 (by decide)).trans ((r6 .x13 (by decide)).trans e13)⟩
  · simp only [ntCkE.res, ntCkG.res]; omega
  · simp only [ntCkE.res, ntCkG.res]; omega
  · simp only [t7, Result.toState_getReg, ntCkG.res, RegFile.get, E.eval, BinOp.eval, h28_6, h7_6]
    rw [rv64_divu_ofNat _ _ hNlt hD0 (by omega), ← hpk]

/-- Inline `check_hmsg` inside `NAT_CODE_NAT_try_loop[22..61]`:
    jumps directly to `nP 80` on reject, or falls through to `nP 62` with `a1=carry, a2=lf3, a3=lf2` on accept. -/
private theorem nat_check_hmsg (s : MachineState) (hpc : s.pc = nP 22)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (a : BitVec 256) (hro : RodataAt s) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 40 ∧ cyc ≤ 62 ∧ Steps emuSignImage s k cyc t ∧
      RegsPreserved leafClob s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      match decodeHMsg a with
      | none => t.pc = nP 80
      | some (gd, carry) => t.pc = nP 62 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧
          t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨c0, c1, c2, c3, c4, c5, _, c7⟩ := constAt_of hro
  obtain ⟨f1, f2, f3, fr⟩ := CodeW.Dig.M.dg_fields a
  have l1 := CodeW.Dig.M.dw_lt a 1
  have l2 := CodeW.Dig.M.dw_lt a 2
  have l3 := CodeW.Dig.M.dw_lt a 3
  have w1 := CodeW.Dig.M.hout_dw hout 1 (by decide)
  have w2 := CodeW.Dig.M.hout_dw hout 2 (by decide)
  have w3 := CodeW.Dig.M.hout_dw hout 3 (by decide)
  have hbad : ∀ t k cyc, k ≤ 21 → cyc ≤ 30 → Steps emuSignImage s k cyc t → t.pc = nP 80 →
      RegsPreserved leafClob s t → (∀ m, t.getMem m = s.getMem m) → ¬ CodeW.Dig.M.dgOK a →
      ∃ t k cyc, k ≤ 40 ∧ cyc ≤ 62 ∧ Steps emuSignImage s k cyc t ∧
        RegsPreserved leafClob s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
        match decodeHMsg a with
        | none => t.pc = nP 80
        | some (gd, carry) => t.pc = nP 62 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧
            t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
    intro t k cyc hk hcyc st pt rt mt hno
    refine ⟨t, k, cyc, by omega, by omega, st, rt, mt, ?_⟩
    rw [decodeHMsg_eq, CodeW.Dig.dec, if_neg fun h => hno ((CodeW.Dig.M.ok_iff a).1 h)]
    exact pt
  -- Check 1: `dgF1 a < HMSG_Q1 * HMSG_BASE`
  have s1 := n_steps 22 4 ntCkA (by decide) s hpc (by
    simp only [Result.obligs, ntCkA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, htp]; decide)
  have r1 : RegsPreserved leafClob s (ntCkA.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ m, (ntCkA.res.toState s).getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  have e14 : (ntCkA.res.toState s).getReg .x14 = BitVec.ofNat 64 (CodeW.Dig.M.dgF1 a) := by
    simp only [Result.toState_getReg, ntCkA.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, memEval, hgp, BitVec.reduceToNat, Nat.reduceMod]
    rw [show (4096#64 : Word) + 72#64 = BitVec.ofNat 64 (0x1040 + 8 * 1) from rfl, w1, f1, CodeW.Dig.M.shr_nat 14 l1]
  have p1 : (ntCkA.res.toState s).pc = if CodeW.Dig.M.dgF1 a < CodeW.Dig.M.HMSG_Q1 * CodeW.Dig.M.HMSG_BASE then nP 26 else nP 80 := by
    have hult : (BitVec.ofNat 64 (CodeW.Dig.M.dgF1 a)).ult (BitVec.ofNat 64 (CodeW.Dig.M.HMSG_Q1 * CodeW.Dig.M.HMSG_BASE)) =
        decide (CodeW.Dig.M.dgF1 a < CodeW.Dig.M.HMSG_Q1 * CodeW.Dig.M.HMSG_BASE) :=
      Dig.bv_ult_nat (by omega) (by decide)
    simp only [Result.toState_pc, ntCkA.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, memEval, hgp, htp, BitVec.reduceToNat, Nat.reduceMod]
    rw [show (4096#64 : Word) + 72#64 = BitVec.ofNat 64 (0x1040 + 8 * 1) from rfl, w1,
        show (16777216#64 : Word) + 18446744073709550704#64 = 0xfffc70#64 from rfl, c0,
        CodeW.Dig.M.shr_nat 14 l1, ← f1, hult]
    by_cases h : CodeW.Dig.M.dgF1 a < CodeW.Dig.M.HMSG_Q1 * CodeW.Dig.M.HMSG_BASE
    · rw [if_pos h, decide_eq_true h]; rfl
    · rw [if_neg h, decide_eq_false h]; rfl
  generalize ntCkA.res.toState s = t1 at *
  by_cases h1 : CodeW.Dig.M.dgF1 a < CodeW.Dig.M.HMSG_Q1 * CodeW.Dig.M.HMSG_BASE
  swap
  · rw [if_neg h1] at p1; exact hbad t1 _ _ (by decide) (by decide) s1 p1 r1 m1 fun h => h1 h.1
  rw [if_pos h1] at p1
  have g3_1 : t1.getReg .x3 = 0x1000#64 := (r1 .x3 (by decide)).trans hgp
  have g4_1 : t1.getReg .x4 = 0x1000000#64 := (r1 .x4 (by decide)).trans htp
  -- Check 2: `dgF2 a < HMSG_Q2 * HMSG_MID`
  have s2 := n_steps 26 4 ntCkB (by decide) t1 p1 (by
    simp only [Result.obligs, ntCkB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g3_1, g4_1]; decide)
  have r2 : RegsPreserved [.x7, .x15] t1 (ntCkB.res.toState t1) := SymState.regsPreserved rfl t1 _
  have m2 : ∀ m, (ntCkB.res.toState t1).getMem m = t1.getMem m := SymState.memEq_of_nil rfl t1 _
  have p2 : (ntCkB.res.toState t1).pc = if CodeW.Dig.M.dgF2 a < CodeW.Dig.M.HMSG_Q2 * CodeW.Dig.M.HMSG_MID then nP 30 else nP 80 := by
    have hult : (BitVec.ofNat 64 (CodeW.Dig.M.dgF2 a)).ult (BitVec.ofNat 64 (CodeW.Dig.M.HMSG_Q2 * CodeW.Dig.M.HMSG_MID)) =
        decide (CodeW.Dig.M.dgF2 a < CodeW.Dig.M.HMSG_Q2 * CodeW.Dig.M.HMSG_MID) :=
      Dig.bv_ult_nat (by omega) (by decide)
    simp only [Result.toState_pc, ntCkB.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, memEval, g3_1, g4_1, m1, BitVec.reduceToNat, Nat.reduceMod]
    rw [show (4096#64 : Word) + 80#64 = BitVec.ofNat 64 (0x1040 + 8 * 2) from rfl, w2,
        show (16777216#64 : Word) + 18446744073709550712#64 = 0xfffc78#64 from rfl, c1,
        CodeW.Dig.M.shr_nat 2 l2, ← f2, hult]
    by_cases h : CodeW.Dig.M.dgF2 a < CodeW.Dig.M.HMSG_Q2 * CodeW.Dig.M.HMSG_MID
    · rw [if_pos h, decide_eq_true h]; rfl
    · rw [if_neg h, decide_eq_false h]; rfl
  generalize ntCkB.res.toState t1 = t2 at *
  have r02 : RegsPreserved leafClob s t2 := r1.trans r2 (fun _ h => h) (by decide)
  have m02 : ∀ m, t2.getMem m = s.getMem m := fun m => (m2 m).trans (m1 m)
  by_cases h2 : CodeW.Dig.M.dgF2 a < CodeW.Dig.M.HMSG_Q2 * CodeW.Dig.M.HMSG_MID
  swap
  · rw [if_neg h2] at p2; exact hbad t2 _ _ (by decide) (by decide) (s1.trans s2) p2 r02 m02 fun h => h2 h.2.1
  rw [if_pos h2] at p2
  have g3_2 : t2.getReg .x3 = 0x1000#64 := (r02 .x3 (by decide)).trans hgp
  have g4_2 : t2.getReg .x4 = 0x1000000#64 := (r02 .x4 (by decide)).trans htp
  have e14_2 : t2.getReg .x14 = BitVec.ofNat 64 (CodeW.Dig.M.dgF1 a) := (r2 .x14 (by decide)).trans e14
  -- Check 3: `dgF3 a < HMSG_Q3 * HMSG_MID`
  have s3 := n_steps 30 4 ntCkC (by decide) t2 p2 (by
    simp only [Result.obligs, ntCkC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g3_2, g4_2]; decide)
  have r3 : RegsPreserved [.x7, .x16] t2 (ntCkC.res.toState t2) := SymState.regsPreserved rfl t2 _
  have m3 : ∀ m, (ntCkC.res.toState t2).getMem m = t2.getMem m := SymState.memEq_of_nil rfl t2 _
  have e16 : (ntCkC.res.toState t2).getReg .x16 = BitVec.ofNat 64 (CodeW.Dig.M.dgF3 a) := by
    simp only [Result.toState_getReg, ntCkC.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, memEval, g3_2, m02, BitVec.reduceToNat, Nat.reduceMod]
    rw [show (4096#64 : Word) + 88#64 = BitVec.ofNat 64 (0x1040 + 8 * 3) from rfl, w3, f3, CodeW.Dig.M.shr_nat 1 l3]
  have p3 : (ntCkC.res.toState t2).pc = if CodeW.Dig.M.dgF3 a < CodeW.Dig.M.HMSG_Q3 * CodeW.Dig.M.HMSG_MID then nP 34 else nP 80 := by
    have hult : (BitVec.ofNat 64 (CodeW.Dig.M.dgF3 a)).ult (BitVec.ofNat 64 (CodeW.Dig.M.HMSG_Q3 * CodeW.Dig.M.HMSG_MID)) =
        decide (CodeW.Dig.M.dgF3 a < CodeW.Dig.M.HMSG_Q3 * CodeW.Dig.M.HMSG_MID) :=
      Dig.bv_ult_nat (by omega) (by decide)
    simp only [Result.toState_pc, ntCkC.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, memEval, g3_2, g4_2, m02, BitVec.reduceToNat, Nat.reduceMod]
    rw [show (4096#64 : Word) + 88#64 = BitVec.ofNat 64 (0x1040 + 8 * 3) from rfl, w3,
        show (16777216#64 : Word) + 18446744073709550760#64 = 0xfffca8#64 from rfl, c7,
        CodeW.Dig.M.shr_nat 1 l3, ← f3, hult]
    by_cases h : CodeW.Dig.M.dgF3 a < CodeW.Dig.M.HMSG_Q3 * CodeW.Dig.M.HMSG_MID
    · rw [if_pos h, decide_eq_true h]; rfl
    · rw [if_neg h, decide_eq_false h]; rfl
  generalize ntCkC.res.toState t2 = t3 at *
  have r03 : RegsPreserved leafClob s t3 := r02.trans r3 (fun _ h => h) (by decide)
  have m03 : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (m02 m)
  by_cases h3 : CodeW.Dig.M.dgF3 a < CodeW.Dig.M.HMSG_Q3 * CodeW.Dig.M.HMSG_MID
  swap
  · rw [if_neg h3] at p3; exact hbad t3 _ _ (by decide) (by decide) ((s1.trans s2).trans s3) p3 r03 m03 fun h => h3 h.2.2.1
  rw [if_pos h3] at p3
  have g3_3 : t3.getReg .x3 = 0x1000#64 := (r03 .x3 (by decide)).trans hgp
  have g4_3 : t3.getReg .x4 = 0x1000000#64 := (r03 .x4 (by decide)).trans htp
  have e14_3 : t3.getReg .x14 = BitVec.ofNat 64 (CodeW.Dig.M.dgF1 a) := (r3 .x14 (by decide)).trans e14_2
  -- Check 4: `dgGate a < HMSG_K * HMSG_T`
  have hG : CodeW.Dig.M.dgGate a < 2 ^ 64 := by
    have a1 : CodeW.Dig.M.dgF1 a / CodeW.Dig.M.HMSG_BASE < 2 ^ 30 :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (by decide)))
    have a2 : CodeW.Dig.M.dgF3 a / CodeW.Dig.M.HMSG_MID < 2 ^ 63 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have a3 : CodeW.Dig.M.HMSG_Q3 < 2 ^ 30 := by decide
    have a4 := Nat.mul_le_mul a1.le a3.le
    unfold CodeW.Dig.M.dgGate; omega
  have s4 := n_steps 34 9 ntCkD (by decide) t3 p3 (by
    simp only [Result.obligs, ntCkD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g4_3]; decide)
  have r4 : RegsPreserved [.x7, .x28, .x29] t3 (ntCkD.res.toState t3) := SymState.regsPreserved rfl t3 _
  have m4 : ∀ m, (ntCkD.res.toState t3).getMem m = t3.getMem m := SymState.memEq_of_nil rfl t3 _
  have e28_val : rv64_divu (t3.getReg .x14) (t3.getMem (t3.getReg .x4 + 18446744073709550720#64)) *
      t3.getMem (t3.getReg .x4 + 18446744073709550736#64) +
      rv64_divu (t3.getReg .x16) (t3.getMem (t3.getReg .x4 + 18446744073709550728#64)) =
      BitVec.ofNat 64 (CodeW.Dig.M.dgGate a) := by
    rw [g4_3, m03, m03, m03,
        show (16777216#64 : Word) + 18446744073709550720#64 = 0xfffc80#64 from rfl, c2,
        show (16777216#64 : Word) + 18446744073709550736#64 = 0xfffc90#64 from rfl, c4,
        show (16777216#64 : Word) + 18446744073709550728#64 = 0xfffc88#64 from rfl, c3,
        e14_3, e16,
        rv64_divu_ofNat _ CodeW.Dig.M.HMSG_BASE (by omega) (by decide) (by decide),
        rv64_divu_ofNat _ CodeW.Dig.M.HMSG_MID (by omega) (by decide) (by decide),
        bv_ofNat_mul, bv_ofNat_add]; rfl
  have e28 : (ntCkD.res.toState t3).getReg .x28 = BitVec.ofNat 64 (CodeW.Dig.M.dgGate a) := by
    simp only [Result.toState_getReg, ntCkD.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, memEval]
    exact e28_val
  have p4 : (ntCkD.res.toState t3).pc = if CodeW.Dig.M.dgGate a < CodeW.Dig.M.HMSG_K * CodeW.Dig.M.HMSG_T then nP 43 else nP 80 := by
    have hult : (BitVec.ofNat 64 (CodeW.Dig.M.dgGate a)).ult (BitVec.ofNat 64 (CodeW.Dig.M.HMSG_K * CodeW.Dig.M.HMSG_T)) =
        decide (CodeW.Dig.M.dgGate a < CodeW.Dig.M.HMSG_K * CodeW.Dig.M.HMSG_T) :=
      Dig.bv_ult_nat hG (by decide)
    have hcmp : t3.getMem (t3.getReg .x4 + 18446744073709550744#64) = BitVec.ofNat 64 (CodeW.Dig.M.HMSG_K * CodeW.Dig.M.HMSG_T) := by
      rw [g4_3, m03, show (16777216#64 : Word) + 18446744073709550744#64 = 0xfffc98#64 from rfl, c5]
    simp only [Result.toState_pc, ntCkD.res, E.eval, BinOp.eval, CmpOp.eval, Addr.eval, memEval, e28_val, hcmp, hult]
    by_cases h : CodeW.Dig.M.dgGate a < CodeW.Dig.M.HMSG_K * CodeW.Dig.M.HMSG_T
    · rw [if_pos h, decide_eq_true h]; rfl
    · rw [if_neg h, decide_eq_false h]; rfl
  generalize ntCkD.res.toState t3 = t4 at *
  have r04 : RegsPreserved leafClob s t4 := r03.trans r4 (fun _ h => h) (by decide)
  have m04 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (m03 m)
  have s04 := ((s1.trans s2).trans s3).trans s4
  by_cases h4 : CodeW.Dig.M.dgGate a < CodeW.Dig.M.HMSG_K * CodeW.Dig.M.HMSG_T
  swap
  · rw [if_neg h4] at p4; exact hbad t4 _ _ (by decide) (by decide) s04 p4 r04 m04 fun h => h4 h.2.2.2
  rw [if_pos h4] at p4
  obtain ⟨u, kg, cg, hkg, hcg, sg, pg, rg, mg, e11, e12, e13⟩ :=
    nat_ck_good t4 p4 ((r04 .x3 (by decide)).trans hgp) ((r04 .x4 (by decide)).trans htp) a
      (fun i hi => (m04 _).trans (hro i hi)) (fun i hi => (m04 _).trans (hout i hi))
      hG ((r4 .x14 (by decide)).trans e14_3) e28
  refine ⟨u, _, _, ?_, ?_, s04.trans sg, r04.trans rg (fun _ h => h) (fun _ h => h),
    fun m => (mg m).trans (m04 m), ?_⟩
  · simp only [ntCkA.res, ntCkB.res, ntCkC.res, ntCkD.res]; omega
  · simp only [ntCkA.res, ntCkB.res, ntCkC.res, ntCkD.res]; omega
  · rw [decodeHMsg_eq, CodeW.Dig.dec, if_pos ((CodeW.Dig.M.ok_iff a).2 ⟨h1, h2, h3, h4⟩), CodeW.Dig.M.gate_eq]
    exact ⟨pg, e11, e12, e13⟩

private def NatVerdict (t : MachineState) (t3 : Scheme.Top) (b3 : List Nat) (b2 : List (Nat × Nat)) (ans : BitVec 256) : Prop :=
  match decodeHMsgTarget (tgt t3) ans with
  | none => t.pc = nP 80
  | some gd =>
      if (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true then t.pc = nP 80
      else t.pc = nP 78 ∧ HoutAt t ans ∧ (∃ c, decodeHMsg ans = some (gd, c)) ∧
           t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val

private theorem nat_one_try (s : MachineState) (hpc : s.pc = nP 10) {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {trial : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (h : LoopEnv s msg t3 r0 trial b3 b2) (ht : trial < 2 ^ 64) :
    SimRun emuSignImage s (hQuery (wireHMsg (widen (rAtM r0 trial)) msg)) 86
      (fun t ans c =>
        NatVerdict t t3 b3 b2 ans ∧
        LoopEnv t msg t3 r0 trial b3 b2 ∧
        t.getMem 0x1008#64 = saltLo r0 trial ∧
        t.getMem 0x1010#64 = saltHi r0 trial ∧
        RegsPreserved bClob s t ∧
        MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t ∧
        c.cycles ≤ 235) := by
  obtain ⟨e1, e2⟩ := rAt_words r0 trial ht
  have s1 := n_steps 10 11 ntSalt (by decide) s hpc (by
    simp [Result.obligs, ntSalt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h.rg.x3, accessValid, rangeValid, MEMORY_BYTES])
  set u := ntSalt.res.toState s with hu
  have p1 : u.pc = nP 21 := by simp only [hu, Result.toState_pc, ntSalt.res, E.eval]; decide
  have u5 : u.getReg .x5 = 0#64 := rfl
  have u10 : u.getReg .x10 = 0x1000#64 := by simp only [hu, Result.toState_getReg, ntSalt.res, RegFile.get, E.eval, BinOp.eval, h.rg.x3]
  have u11 : u.getReg .x11 = 64#64 := rfl
  have u12 : u.getReg .x12 = 0x1040#64 := by simp only [hu, Result.toState_getReg, ntSalt.res, RegFile.get, E.eval, BinOp.eval, h.rg.x3]; decide
  have r1 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s u := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1008, 0x1018)] s u := SymState.memEqOutside s _ fun kv hkv a ha => by
    have h0 := ha _ (List.mem_singleton.2 rfl)
    simp only [ntSalt.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> rintro rfl <;> simp [Addr.eval, E.eval, h.rg.x3] at h0
  have w1 : u.getMem 0x1008#64 = saltLo r0 trial := by
    simp only [hu, Result.toState_getMem, memEval, ntSalt.res, Addr.eval, E.eval, BinOp.eval, RegFile.get, h.rg.x3]
    simp only [show (4096#64 : Word) + 16#64 = 4112#64 from rfl, show (4096#64 : Word) + 8#64 = 4104#64 from rfl,
      show (4104#64 : Word) = 4112#64 ↔ False from by decide, ite_false, ite_true]
    rw [h.rg.x8, h.rg.x18]; exact e1
  have w2 : u.getMem 0x1010#64 = saltHi r0 trial := by
    simp only [hu, Result.toState_getMem, memEval, ntSalt.res, Addr.eval, E.eval, BinOp.eval, RegFile.get, h.rg.x3]
    rw [show (4096#64 : Word) + 16#64 = 0x1010#64 from rfl, if_pos rfl]
    rw [saltHi, ← e2, ← h.rg.x8, ← h.rg.x18, ← h.rg.x9]; rfl
  have b1 : BufAt u msg := h.buf.frame fun a ha => m1 a (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have hf : fetch emuSignImage u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_NAT_NAT_try_loop 21 0x00000073#32 rfl u p1, decode_ecall]
  have hva : hashArgumentsValid u = true := hashArgumentsValid_of u _ _ 1 u10 u11 u12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = wireHMsg (widen (rAtM r0 trial)) msg := by
    unfold wireHMsg
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ u10 u11 (by decide) (by decide)
    obtain ⟨t1, t2, t3⟩ := b1
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [t1, w1.trans (widen_lo _).symm, w2.trans (widen_hi _).symm,
      t2 0 (by decide), t2 1 (by decide), t2 2 (by decide), t2 3 (by decide), t3]
  refine srun (m := 75) s1 ?_ (by decide)
  refine (SimRun.of_hash hf u5 hva hq).then_steps_var (M := 74) ?_
  rintro _ ans _ ⟨rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [u12] at hw
  have hwo : MemEqOutside [(0x1040, 0x1060)] u (writeHash u ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [u12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash u ans).pc = nP 22 := by rw [writeHash_pc, p1]; decide
  have hzr : ∀ r, (writeHash u ans).getReg r = u.getReg r := writeHash_getReg u ans
  generalize writeHash u ans = z at *
  have rY : RegsPreserved bClob s z := fun r hr => (hzr r).trans (r1.mono (c₂ := bClob) (by decide) r hr)
  have mY : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s z := fun a ha => by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha
    rw [hwo a (by simpa using ha.2), m1 a (by simpa using ha.1)]
  have wy1 : z.getMem 0x1008#64 = saltLo r0 trial := by rw [hwo _ (by decide), w1]
  have wy2 : z.getMem 0x1010#64 = saltHi r0 trial := by rw [hwo _ (by decide), w2]
  have eY : LoopEnv z msg t3 r0 trial b3 b2 := h.frame rY mY
  have oY : HoutAt z ans := fun i hi => by interval_cases i; exacts [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
  obtain ⟨x, k, cyc, hk, hcyc, s3, r3, m3, hd⟩ := nat_check_hmsg z hzp eY.rg.x3 eY.rg.x4 ans eY.ro oY
  have eX : LoopEnv x msg t3 r0 trial b3 b2 := eY.frame (r3.mono (by decide)) (fun a _ => m3 a)
  have hblocks : (wireHMsg (widen (rAtM r0 trial)) msg).blocks = 1 := blocks_wireHMsg ..
  cases hdec : decodeHMsg ans with
  | none =>
    rw [hdec] at hd
    have rAll : RegsPreserved bClob s x := rY.trans (r3.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have mAll : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s x := fun a ha => (m3 a).trans (mY a ha)
    refine ⟨k, cyc, x, by omega, s3, ?_, eX, (m3 _).trans wy1, (m3 _).trans wy2, rAll, mAll, ?_⟩
    · unfold NatVerdict decodeHMsgTarget; rw [hdec]; exact hd
    · change 11 + (ORACLE_QUERY_RISCV_CYCLES * (wireHMsg (widen (rAtM r0 trial)) msg).blocks + cyc) ≤ 235
      rw [hblocks]; unfold ORACLE_QUERY_RISCV_CYCLES; omega
  | some p =>
    obtain ⟨gd, carry⟩ := p
    rw [hdec] at hd
    obtain ⟨px, x11, x12, x13⟩ := hd
    have hc : carry < 2 ^ 64 := by
      unfold decodeHMsg at hdec; split at hdec
      · cases hdec; exact lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
      · cases hdec
    have hlf3 : gd.pos.lf3.val < 412 := gd.pos.lf3.isLt
    have hlf2 : gd.pos.lf2.val < 512 := gd.pos.lf2.isLt
    obtain ⟨v1, kg, hkg, sg, pv1, rg, mg⟩ := nat_gate_run x px eX.rg hlf3 hc x11 x12
    have r3g : RegsPreserved bClob z v1 := (r3.mono (by decide)).trans rg (fun _ h => h) (by decide)
    have m3g : ∀ a, v1.getMem a = z.getMem a := fun a => (mg a).trans (m3 a)
    by_cases htg : carry = tgt t3 gd.pos.lf3.val
    · rw [if_pos htg] at pv1
      obtain ⟨v2, sm3, pv2, rm3, mm3⟩ := nat_memo3_run v1 pv1 (by omega) ((rg .x12 (by decide)).trans x12)
        (eX.m3.frame (by decide) fun a _ _ => mg a)
      have r3m : RegsPreserved bClob z v2 := r3g.trans rm3 (fun _ h => h) (by decide)
      have m3m : ∀ a, v2.getMem a = z.getMem a := fun a => (mm3 a).trans (m3g a)
      by_cases hb3 : b3.contains gd.pos.lf3.val = true
      · rw [if_pos hb3] at pv2
        refine ⟨k + kg + 12, cyc + kg + 12, v2, by omega, (s3.trans sg).trans sm3, ?_,
          eY.frame r3m (fun a _ => m3m a), (m3m _).trans wy1, (m3m _).trans wy2,
          rY.trans r3m (fun _ h => h) (fun _ h => h), fun a ha => (m3m a).trans (mY a ha), ?_⟩
        · unfold NatVerdict decodeHMsgTarget; rw [hdec]; dsimp only; rw [if_pos htg]; simp only [hb3, Bool.true_or, ↓reduceIte]; exact pv2
        · change 11 + (ORACLE_QUERY_RISCV_CYCLES * (wireHMsg (widen (rAtM r0 trial)) msg).blocks + (cyc + kg + 12)) ≤ 235
          rw [hblocks]; unfold ORACLE_QUERY_RISCV_CYCLES; omega
      · simp only [Bool.not_eq_true] at hb3
        rw [hb3, if_neg (by decide)] at pv2
        obtain ⟨v3, sm2, pv3, rm2, mm2⟩ := nat_memo2_run v2 pv2 (by omega) hlf2
          ((rm3 .x12 (by decide)).trans ((rg .x12 (by decide)).trans x12))
          ((rm3 .x13 (by decide)).trans ((rg .x13 (by decide)).trans x13))
          (eY.m2.frame (by decide) fun a _ _ => m3m a)
        have r32 : RegsPreserved bClob z v3 := r3m.trans rm2 (fun _ h => h) (by decide)
        have m32 : ∀ a, v3.getMem a = z.getMem a := fun a => (mm2 a).trans (m3m a)
        have hidx : (gd.pos.lf3.val * 512 + gd.pos.lf2.val) / 512 = gd.pos.lf3.val ∧
            (gd.pos.lf3.val * 512 + gd.pos.lf2.val) % 512 = gd.pos.lf2.val := by omega
        rw [hidx.1, hidx.2] at pv3
        refine ⟨k + kg + 12 + 13, cyc + kg + 12 + 13, v3, by omega, ((s3.trans sg).trans sm3).trans sm2, ?_,
          eY.frame r32 (fun a _ => m32 a), (m32 _).trans wy1, (m32 _).trans wy2,
          rY.trans r32 (fun _ h => h) (fun _ h => h), fun a ha => (m32 a).trans (mY a ha), ?_⟩
        · unfold NatVerdict decodeHMsgTarget; rw [hdec]; dsimp only; rw [if_pos htg]; simp only [hb3, Bool.false_or]
          by_cases hb2 : b2.contains (gd.pos.lf3.val, gd.pos.lf2.val) = true
          · rw [if_pos hb2] at pv3 ⊢; exact pv3
          · rw [if_neg hb2] at pv3 ⊢
            exact ⟨pv3, fun i hi => (m32 _).trans (oY i hi), ⟨carry, rfl⟩,
              (rm2 .x12 (by decide)).trans ((rm3 .x12 (by decide)).trans ((rg .x12 (by decide)).trans x12)),
              (rm2 .x13 (by decide)).trans ((rm3 .x13 (by decide)).trans ((rg .x13 (by decide)).trans x13))⟩
        · change 11 + (ORACLE_QUERY_RISCV_CYCLES * (wireHMsg (widen (rAtM r0 trial)) msg).blocks + (cyc + kg + 12 + 13)) ≤ 235
          rw [hblocks]; unfold ORACLE_QUERY_RISCV_CYCLES; omega
    · rw [if_neg htg] at pv1
      refine ⟨k + kg, cyc + kg, v1, by omega, s3.trans sg, ?_,
        eY.frame r3g (fun a _ => m3g a), (m3g _).trans wy1, (m3g _).trans wy2,
        rY.trans r3g (fun _ h => h) (fun _ h => h), fun a ha => (m3g a).trans (mY a ha), ?_⟩
      · unfold NatVerdict decodeHMsgTarget; rw [hdec]; dsimp only; rw [if_neg htg]; exact pv1
      · change 11 + (ORACLE_QUERY_RISCV_CYCLES * (wireHMsg (widen (rAtM r0 trial)) msg).blocks + (cyc + kg)) ≤ 235
        rw [hblocks]; unfold ORACLE_QUERY_RISCV_CYCLES; omega

private theorem nat_scan_body {msg : Message} {t3 : Scheme.Top} {r0 : MRVal} {b3 : List Nat} {b2 : List (Nat × Nat)} :
    ∀ fuel trial s, fuel > 0 → trial + fuel = 2 ^ 26 → s.pc = nP 10 →
      LoopEnv s msg t3 r0 trial b3 b2 →
      SimRun emuSignImage s (scanLoopS t3 msg r0 b3 b2 fuel trial) (fuel * 89 + 2)
        (fun t res c =>
          t.pc = nP 83 ∧
          RegsPreserved (bClob ++ [.x18]) s t ∧
          MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t ∧
          match res with
          | none => t.getReg .x10 = 0#64 ∧ t.getReg .x18 = BitVec.ofNat 64 (2 ^ 26) ∧ c.cycles ≤ fuel * 237 + 2
          | some (trial', fuel', ans, gd) =>
              trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
              t.getReg .x10 = 1#64 ∧ t.getReg .x18 = BitVec.ofNat 64 trial' ∧
              t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
              t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
              HoutAt t ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
              t.getMem 0x1008#64 = saltLo r0 trial' ∧ t.getMem 0x1010#64 = saltHi r0 trial' ∧
              c.cycles ≤ (fuel - fuel') * 237 + 2 ∧ c.steps ≤ (fuel - fuel') * 89 + 2) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h0; omega
  | succ fuel ih =>
    intro trial s _ hf hpc he
    have ht : trial < 2 ^ 64 := by omega
    have skip : ∀ t (c : ExecCost), t.pc = nP 80 → LoopEnv t msg t3 r0 trial b3 b2 →
        RegsPreserved bClob s t → MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s t →
        c.cycles ≤ 235 → c.steps ≤ 86 →
        SimRun emuSignImage t (scanLoopS t3 msg r0 b3 b2 fuel (trial + 1)) (3 + fuel * 89 + 2)
          (fun u res c' =>
            u.pc = nP 83 ∧
            RegsPreserved (bClob ++ [.x18]) s u ∧
            MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s u ∧
            match res with
            | none => u.getReg .x10 = 0#64 ∧ u.getReg .x18 = BitVec.ofNat 64 (2 ^ 26) ∧ (c.add c').cycles ≤ (fuel + 1) * 237 + 2
            | some (trial', fuel', ans, gd) =>
                trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel + 1 ∧
                u.getReg .x10 = 1#64 ∧ u.getReg .x18 = BitVec.ofNat 64 trial' ∧
                u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
                HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
                u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
                (c.add c').cycles ≤ ((fuel + 1) - fuel') * 237 + 2 ∧ (c.add c').steps ≤ ((fuel + 1) - fuel') * 89 + 2) := by
      intro t c pt et rt mt hc hcs
      have sn := n_steps 80 2 ntNext (by decide) t pt trivial
      set v := ntNext.res.toState t with hv
      have e18 : t.getReg .x18 + 1#64 = BitVec.ofNat 64 (trial + 1) := by rw [et.rg.x18]; exact bv_ofNat_add ..
      have v18 : v.getReg .x18 = BitVec.ofNat 64 (trial + 1) := e18
      have rn : RegsPreserved [.x18] t v := SymState.regsPreserved rfl t _
      have mn : ∀ a, v.getMem a = t.getMem a := fun _ => rfl
      have pv : v.pc = if trial + 1 < 2 ^ 26 then nP 10 else nP 82 := by
        change (if (t.getReg .x18 + 1#64).ult (t.getReg .x19) then nP 10 else nP 82) = _
        rw [e18, et.rg.x19, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by decide)]
        by_cases hlt : trial + 1 < 2 ^ 26
        · rw [if_pos hlt, if_pos (decide_eq_true hlt)]
        · rw [if_neg hlt, if_neg (by rw [decide_eq_true_eq]; exact hlt)]
      cases fuel with
      | zero =>
        rw [if_neg (by omega)] at pv
        have sx := n_steps 82 1 ntExh (by decide) v pv trivial
        set w := ntExh.res.toState v with hw
        have rx : RegsPreserved [.x10] v w := SymState.regsPreserved rfl v _
        have rAll : RegsPreserved (bClob ++ [.x18]) s w :=
          (rt.trans rn (c := bClob ++ [.x18]) (by decide) (by decide)).trans rx (fun _ h => h) (by decide)
        have mAll : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s w := fun a ha => (mn a).trans (mt a ha)
        have w18 : w.getReg .x18 = BitVec.ofNat 64 (2 ^ 26) := by
          rw [rx .x18 (by decide), v18]; exact congrArg (BitVec.ofNat 64) (by omega)
        exact sdone (sn.trans sx) ⟨rfl, rAll, mAll,
          rfl, w18, by simp only [ExecCost.add, ntNext.res, ntExh.res]; omega⟩ (by simp only [ntNext.res, ntExh.res]; omega)
      | succ fuel' =>
        rw [if_pos (by omega)] at pv
        have ev : LoopEnv v msg t3 r0 (trial + 1) b3 b2 :=
          ⟨fun i hi => (mn _).trans (et.ro i hi), et.m3.frame (by decide) fun a _ _ => mn a,
           et.m2.frame (by decide) fun a _ _ => mn a,
           ⟨(rn .x3 (by decide)).trans et.rg.x3, (rn .x4 (by decide)).trans et.rg.x4,
            (rn .x8 (by decide)).trans et.rg.x8, (rn .x9 (by decide)).trans et.rg.x9,
            v18, (rn .x19 (by decide)).trans et.rg.x19,
            (rn .x22 (by decide)).trans et.rg.x22, (rn .x23 (by decide)).trans et.rg.x23⟩,
           et.buf.frame fun a _ => mn a⟩
        refine srun sn ((ih (trial + 1) v (by omega) (by omega) pv ev).conseq le_rfl ?_) (by simp only [ntNext.res]; omega)
        rintro u res c' ⟨pu, ru, mu, hres⟩ _
        have rAll : RegsPreserved (bClob ++ [.x18]) s u :=
          (rt.trans rn (c := bClob ++ [.x18]) (by decide) (by decide)).trans ru (fun _ h => h) (fun _ h => h)
        have mAll : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s u := fun a ha => (mu a ha).trans ((mn a).trans (mt a ha))
        refine ⟨pu, rAll, mAll, ?_⟩
        cases res with
        | none =>
          obtain ⟨u10, u18, hc'⟩ := hres
          exact ⟨u10, u18, by simp only [ExecCost.add, ntNext.res] at hc' ⊢; omega⟩
        | some quad =>
          rcases quad with ⟨trial', fuel'', ans, gd⟩
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hc', hcs'⟩ := hres
          exact ⟨h1, by omega, h3, h4, h5, h6, h7, h8, h9, h10, by simp only [ExecCost.add, ntNext.res] at hc' ⊢; omega, by simp only [ExecCost.add, ntNext.res] at hcs' ⊢; omega⟩
    unfold scanLoopS
    refine ((nat_one_try s hpc he ht).bind (m₂ := 3 + fuel * 89 + 2)
      (P₂ := fun _ _ c u res c' =>
        u.pc = nP 83 ∧
        RegsPreserved (bClob ++ [.x18]) s u ∧
        MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s u ∧
        match res with
        | none => u.getReg .x10 = 0#64 ∧ u.getReg .x18 = BitVec.ofNat 64 (2 ^ 26) ∧ (c.add c').cycles ≤ (fuel + 1) * 237 + 2
        | some (trial', fuel', ans, gd) =>
            trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel + 1 ∧
            u.getReg .x10 = 1#64 ∧ u.getReg .x18 = BitVec.ofNat 64 trial' ∧
            u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
            HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
            u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
            (c.add c').cycles ≤ ((fuel + 1) - fuel') * 237 + 2 ∧ (c.add c').steps ≤ ((fuel + 1) - fuel') * 89 + 2)
      ?_).conseq (by omega) (by rintro _ _ _ ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)
    rintro t ans c ⟨hV, et, w1, w2, rt, mt, hc⟩ hcs
    unfold NatVerdict at hV
    cases hd : decodeHMsgTarget (tgt t3) ans with
    | none => rw [hd] at hV; exact skip t c hV et rt mt hc hcs
    | some gd =>
      rw [hd] at hV; dsimp only at hV ⊢
      by_cases hm : (b3.contains gd.pos.lf3.val || b2.contains (gd.pos.lf3.val, gd.pos.lf2.val)) = true
      · rw [if_pos hm] at hV ⊢; exact skip t c hV et rt mt hc hcs
      · rw [if_neg hm] at hV ⊢
        obtain ⟨pt, ho, hcr, t12, t13⟩ := hV
        have sh := n_steps 78 2 ntHit (by decide) t pt trivial
        set w := ntHit.res.toState t with hw
        have rh : RegsPreserved [.x10] t w := SymState.regsPreserved rfl t _
        have rAll : RegsPreserved (bClob ++ [.x18]) s w :=
          (rt.mono (by decide)).trans rh (fun _ h => h) (by decide)
        exact sdone sh ⟨by simp only [hw, Result.toState_pc, ntHit.res, E.eval]; decide,
          rAll, mt,
          by omega, by omega, rfl, (rh .x18 (by decide)).trans et.rg.x18,
          (rh .x12 (by decide)).trans t12, (rh .x13 (by decide)).trans t13,
          ho, hcr, w1, w2, by simp only [ExecCost.add, ntHit.res]; omega, by simp only [ExecCost.add, ntHit.res]; omega⟩ (by simp only [ntHit.res]; omega)

private theorem mem_vm_disjoint {a b : Word} (ha : a.toNat < VM_LO ∨ VM_HI ≤ a.toNat)
    (hb : VM_LO ≤ b.toNat ∧ b.toNat < VM_HI) : a ≠ b := fun h => by subst h; omega

private theorem natExitClob_not_pro : ∀ r : Reg, r ∈ natExitClob → r ∉ ([.x3, .x4, .x8, .x9, .x18, .x19, .x22, .x23] : List Reg) := by decide
private theorem x1_mem_bClob : Reg.x1 ∈ bClob := by decide

theorem hyb_try_loop (g : MachineState) {seed : BitVec 128} {msg : Message} {t3 : Scheme.Top} {r0 : MRVal}
    {fuel trial rej : Nat} {b3 : List Nat} {b2 : List (Nat × Nat)}
    (hfuel : fuel > 0) (hf : trial + fuel = 2 ^ 26)
    (hpc : g.pc = mP 93) (he : Env g seed msg t3 r0 trial rej b3 b2) (hb : BufAt g msg) :
    HybRun g (scanLoopS t3 msg r0 b3 b2 fuel trial) (30 + (42 + (10 + (fuel * 89 + 2) + 8) + 18) + 60)
      (fun u res c =>
        match res with
        | none => u.pc = mP 195 ∧ c.cycles ≤ fuel * 237 + 180
        | some (trial', fuel', ans, gd) =>
            trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
            u.pc = mP 131 ∧
            Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
            HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
            u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
            u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
            u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
            c.cycles ≤ (fuel - fuel') * 237 + 210 ∧ c.steps ≤ (fuel - fuel') * 89 + 210) := by
  -- Step 1: cold stub 93 (`mP 93 = 0x1174`: `jal x1, +12` -> `pc = 0x1180`, `x1 = 0x1178`)
  have h93 : HybRun g (pure ()) 30 (fun g1 _ c1 =>
      g1 = (g.setReg .x1 0x1178#64).setPC 0x1180#64 ∧ c1.cycles ≤ 30 ∧ c1.steps ≤ 30) :=
    (HybRun.of_stub_93 (g := g) hpc).conseq (by omega) (fun _ _ _ ⟨h1, hst, hcy, _, _⟩ _ => ⟨h1, by omega, by omega⟩)
  rw [show scanLoopS t3 msg r0 b3 b2 fuel trial = (pure () >>= fun _ => scanLoopS t3 msg r0 b3 b2 fuel trial) from by simp]
  refine (h93.bind (m₂ := (42 + (10 + (fuel * 89 + 2) + 8) + 18) + 60)
    (P₂ := fun _ _ c1 u res c23 =>
      match res with
      | none => u.pc = mP 195 ∧ (c1.add c23).cycles ≤ fuel * 237 + 180
      | some (trial', fuel', ans, gd) =>
          trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
          u.pc = mP 131 ∧
          Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
          HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
          u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
          u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
          (c1.add c23).cycles ≤ (fuel - fuel') * 237 + 210 ∧ (c1.add c23).steps ≤ (fuel - fuel') * 89 + 210)
    fun g1 _ c1 ⟨hg1, hc1, hcs1⟩ _ => ?_).conseq (by omega)
    (fun u res c ⟨_, _, c1, c2, _, _, hres, _, hc_eq⟩ _ => by subst hc_eq; exact hres)
  -- Step 2: native call `idx 96` (`0x1180` -> `NAT_PC_NAT_try_loop = 0x2848`)
  have hg1_pc : g1.pc = 0x1180#64 := by rw [hg1]; rfl
  have hg1_x1 : g1.getReg .x1 = 0x1178#64 := by rw [hg1]; rfl
  have hg1_r : ∀ r : Reg, r ≠ .x1 → g1.getReg r = g.getReg r := fun r hr => by
    rw [hg1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hg1_m : ∀ a, g1.getMem a = g.getMem a := fun a => by rw [hg1]; rfl
  have hnat : HybRun g1 (scanLoopS t3 msg r0 b3 b2 fuel trial) (42 + (10 + (fuel * 89 + 2) + 8) + 18)
      (fun g2 res c2 =>
        g2.pc = 0x1178#64 ∧
        match res with
        | none => g2.getReg .x10 = 0#64 ∧ c2.cycles ≤ fuel * 237 + 120
        | some (trial', fuel', ans, gd) =>
            trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
            g2.getReg .x10 = 1#64 ∧
            Env g2 seed msg t3 r0 trial' rej b3 b2 ∧ BufAt g2 msg ∧
            HoutAt g2 ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
            g2.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
            g2.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
            g2.getMem 0x1008#64 = saltLo r0 trial' ∧ g2.getMem 0x1010#64 = saltHi r0 trial' ∧
            c2.cycles ≤ (fuel - fuel') * 237 + 120 ∧ c2.steps ≤ (fuel - fuel') * 89 + 120) :=
    HybRun.of_nat_sim_raw (idx := 96) (npc := NAT_PC_NAT_try_loop) (m := 10 + (fuel * 89 + 2) + 8)
      (by rw [hg1_pc]; decide) (by decide) rfl (by decide)
      fun h0 h_nat hm0 hnpc hx1 hs0 hs1 hs2 hs4 hregs hmem => by
        have spro := n_steps 0 10 ntPro (by decide) h_nat hnpc (by
          simp [Result.obligs, ntPro.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs1, SG_VM_REGS, accessValid, rangeValid, MEMORY_BYTES])
        set h1 := ntPro.res.toState h_nat with hh1
        have h1_pc : h1.pc = nP 10 := by simp only [hh1, Result.toState_pc, ntPro.res, E.eval]; decide
        have h1_r : RegsPreserved [.x3, .x4, .x8, .x9, .x18, .x19, .x22, .x23] h_nat h1 := SymState.regsPreserved rfl h_nat _
        have h1_m : ∀ a : Word, a ≠ SG_VM_REGS + 288#64 → a ≠ SG_VM_REGS + 296#64 → h1.getMem a = h_nat.getMem a := by
          intro a ha1 ha2
          simp only [hh1, Result.toState_getMem, memEval, ntPro.res, Addr.eval, E.eval, BinOp.eval, hs1]
          rw [if_neg ha2, if_neg ha1]
        have h1_s288 : h1.getMem (SG_VM_REGS + 288#64) = SG_PC_NAT_RET := by
          simp only [hh1, Result.toState_getMem, memEval, ntPro.res, Addr.eval, E.eval, BinOp.eval, RegFile.get, hs1, hx1, SG_VM_REGS]
          rw [if_neg (by decide), if_pos trivial]
        have h1_load : ∀ r : Reg, r ∈ [.x8, .x9, .x18, .x19, .x22, .x23] → h1.getReg r = g.getReg r := by
          intro r hr
          have hgr : g1.getReg r = g.getReg r := hg1_r r (by intro h; subst h; simp at hr)
          have hmr : h_nat.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)) = g.getReg r := by
            rw [hmem, hm0.regsH r, hgr]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (simp only [hh1, Result.toState_getReg, ntPro.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, memEval, hs1];
             simpa [SG_VM_REGS, sgSlot] using hmr)
        have h1_safe : ∀ a : Word, SafeWord a → h1.getMem a = g.getMem a := fun a ha => by
          rw [h1_m a (mem_vm_disjoint ha (by unfold VM_LO VM_HI SG_VM_REGS; decide))
                     (mem_vm_disjoint ha (by unfold VM_LO VM_HI SG_VM_REGS; decide)),
              hmem, hm0.memH a ha, hg1_m a]
        have he1 : LoopEnv h1 msg t3 r0 trial b3 b2 :=
          ⟨fun i hi => (h1_safe _ (Or.inr (by
              have : RODATA_LO = 0xfffa70 := rfl
              rw [BitVec.toNat_ofNat]; unfold VM_HI; simp only [Nat.reducePow]; omega))).trans (he.fx.ro i hi),
           he.m3.frame (by decide) fun a ha1 ha2 => h1_safe a (Or.inl (by unfold VM_LO; omega)),
           he.m2.frame (by decide) fun a ha1 ha2 => h1_safe a (Or.inl (by unfold VM_LO; omega)),
           ⟨rfl, rfl,
            (h1_load .x8 (by decide)).trans he.rg.x8,
            (h1_load .x9 (by decide)).trans he.rg.x9,
            (h1_load .x18 (by decide)).trans he.rg.x18,
            (h1_load .x19 (by decide)).trans he.rg.x19,
            (h1_load .x22 (by decide)).trans he.rg.x22,
            (h1_load .x23 (by decide)).trans he.rg.x23⟩,
           hb.frame fun a ha => h1_safe a (Or.inl (by unfold VM_LO; omega))⟩
        have hbody := nat_scan_body fuel trial h1 hfuel hf h1_pc he1
        refine srun spro (hbody.then_steps_var (M := 8) fun h2 res cb ⟨h2pc, h2r, h2m, h2res⟩ _ => ?_) le_rfl
        have sepi := n_steps 83 6 ntEpi (by decide) h2 h2pc (by
          simp [Result.obligs, ntEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, accessValid, rangeValid, MEMORY_BYTES])
        set h_ret := ntEpi.res.toState h2 with hh_ret
        have h2_vm : ∀ a : Word, VM_LO ≤ a.toNat → h2.getMem a = h1.getMem a := fun a ha =>
          h2m a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; unfold VM_LO at ha; omega)
        have hr_pc : h_ret.pc = SG_PC_NAT_RET := by
          simp only [hh_ret, Result.toState_pc, ntEpi.res, E.eval, Addr.eval, BinOp.eval, memEval]
          rw [show (0xfd8120#64 : Word) = SG_VM_REGS + 288#64 from rfl,
              h2_vm _ (by unfold VM_LO SG_VM_REGS; decide), h1_s288]; decide
        have hr_s0 : h_ret.getReg .x8 = 0xfce000#64 := by
          simp only [hh_ret, Result.toState_getReg, ntEpi.res, RegFile.get, E.eval]
        have hr_s1 : h_ret.getReg .x9 = SG_VM_REGS := by
          simp only [hh_ret, Result.toState_getReg, ntEpi.res, RegFile.get, E.eval]
        have hr_s4 : h_ret.getReg .x20 = SG_PC_HANDLERS_BASE := by
          change h2.getReg .x20 = SG_PC_HANDLERS_BASE
          rw [h2r .x20 (by decide), h1_r .x20 (by decide)]; exact hs4
        have hr_m_ne : ∀ a : Word, a ≠ SG_VM_REGS + 8#64 → h_ret.getMem a = h2.getMem a := by
          intro a ha
          simp only [hh_ret, Result.toState_getMem, memEval, ntEpi.res, Addr.eval, E.eval, BinOp.eval]
          exact if_neg ha
        have hr_m_144 : h_ret.getMem (SG_VM_REGS + 8#64) = h2.getReg .x18 := by
          simp only [hh_ret, Result.toState_getMem, memEval, ntEpi.res, Addr.eval, E.eval, BinOp.eval, RegFile.get]
          exact if_pos rfl
        have hr_r_clob : ∀ r ∈ natExitClob, h_ret.getReg r = h2.getReg r := by
          have hrp : RegsPreserved [.x1, .x8, .x9, .x18] h2 h_ret := SymState.regsPreserved rfl h2 _
          intro r hr; exact hrp r (by revert r hr; decide)
        let g' : MachineState := (natPostGuest g1 h_ret).setReg .x18 (h2.getReg .x18)
        have hg'_pc : g'.pc = (g'.getReg .x1) &&& ~~~1#64 := by
          change (natPostGuest g1 h_ret).pc = ((natPostGuest g1 h_ret).setReg .x18 _).getReg .x1 &&& ~~~1#64
          rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          exact rfl
        have hg'_pc_val : g'.pc = 0x1178#64 := by
          rw [hg'_pc, show g'.getReg .x1 = g1.getReg .x1 from by
            rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact natPostGuest_getReg_keep (by decide), hg1_x1]
          decide
        have huops : ∀ (i : Nat) (u : Word), i < 3567 → sgUopsOpt[i]? = some (some u) →
            h_ret.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = u := by
          intro i u hi hu_eq
          have hlo : VM_LO ≤ (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)).toNat := by
            simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega
          have hlt : (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)).toNat < SG_VM_REGS.toNat := by
            simp only [SG_VM_UOPS, SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
          have hne144 : SG_VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ SG_VM_REGS + 8#64 := fun h => by
            have := congrArg BitVec.toNat h; simp [SG_VM_REGS] at this hlt; omega
          have hne288 : SG_VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ SG_VM_REGS + 288#64 := fun h => by
            have := congrArg BitVec.toNat h; simp [SG_VM_REGS] at this hlt; omega
          have hne296 : SG_VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ SG_VM_REGS + 296#64 := fun h => by
            have := congrArg BitVec.toNat h; simp [SG_VM_REGS] at this hlt; omega
          rw [hr_m_ne _ hne144, h2_vm _ hlo, h1_m _ hne288 hne296, hmem, hm0.uopsH i u hi hu_eq]
        have hregs_pres : ∀ r : Reg, r ∉ natExitClob →
            h_ret.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)) = g'.getReg r := by
          intro r hr
          by_cases h18 : r = .x18
          · subst h18
            rw [show SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot Reg.x18) = SG_VM_REGS + 8#64 from rfl, hr_m_144]
            simp [g', MachineState.setReg, MachineState.getReg]
          · have hlt32 : sgSlot r < 32 := by cases r <;> decide
            have hne18 : sgSlot r ≠ 1 := fun h => h18 (by (cases r <;> simp [sgSlot] at h); rfl)
            have hlo : VM_LO ≤ (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r)).toNat := by
              simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega
            have hne144 : SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r) ≠ SG_VM_REGS + 8#64 := fun h => by
              have := congrArg BitVec.toNat h
              simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this; omega
            have hne288 : SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r) ≠ SG_VM_REGS + 288#64 := fun h => by
              have := congrArg BitVec.toNat h
              simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this; omega
            have hne296 : SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r) ≠ SG_VM_REGS + 296#64 := fun h => by
              have := congrArg BitVec.toNat h
              simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this; omega
            rw [hr_m_ne _ hne144, h2_vm _ hlo, h1_m _ hne288 hne296, hmem, hm0.regsH r]
            simp only [g', MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h18), natPostGuest_getReg_keep hr]
        have hregs_clob : ∀ r ∈ natExitClob, h_ret.getReg r = g'.getReg r := by
          intro r hr
          have hne18 : r ≠ .x18 := fun h => by subst h; simp [natExitClob] at hr
          simp only [g', MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hne18), natPostGuest_getReg_clob hr]
        have hmem_safe : ∀ a : Word, SafeWord a → h_ret.getMem a = g'.getMem a := fun a ha => by
          simp only [g', MachineState.getMem_setReg, natPostGuest_getMem_safe ha]
        have hg'_m_out : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] g g' := by
          intro a ha
          by_cases hsf : SafeWord a
          · rw [← hmem_safe a hsf, hr_m_ne a (mem_vm_disjoint hsf (by unfold VM_LO VM_HI SG_VM_REGS; decide)),
                h2m a ha, h1_safe a hsf]
          · simp only [g', MachineState.getMem_setReg, natPostGuest_getMem_unsafe hsf, hg1_m a]
        have hg'_r_out : ∀ r : Reg, r ∉ bClob → r ≠ .x18 → g'.getReg r = g.getReg r := by
          intro r hr h18
          have hne1 : r ≠ .x1 := fun h => hr (h ▸ x1_mem_bClob)
          simp only [g', MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h18)]
          by_cases hc : r ∈ natExitClob
          · rw [natPostGuest_getReg_clob hc, hr_r_clob r hc,
                h2r r (by intro hm; simp at hm; rcases hm with hm | rfl; exact hr hm; exact h18 rfl),
                h1_r r (natExitClob_not_pro r hc),
                hregs r (natExitClob_sub_entry r hc), hg1_r r hne1]
          · rw [natPostGuest_getReg_keep hc, hg1_r r hne1]
        have hcb0_ret : h_ret.getMem SG_CB_REGS = 0#64 := by
          rw [hr_m_ne _ (by decide), h2_vm _ (by unfold VM_LO SG_CB_REGS; decide),
              h1_m _ (by decide) (by decide), hmem, hm0.cbZeroH]
        refine ⟨6, 6, h_ret, by omega, sepi, g', hr_pc, hr_s0, hr_s1, hr_s4,
          huops, hregs_pres, hregs_clob, hg'_pc, hmem_safe, hcb0_ret, fun ke hke => ⟨hg'_pc_val, ?_⟩⟩
        cases res with
        | none =>
          obtain ⟨h2_10, _, hcb⟩ := h2res
          exact ⟨(hregs_clob .x10 (by decide)).symm.trans ((hr_r_clob .x10 (by decide)).trans h2_10),
                 by simp only [ExecCost.add, ntPro.res] at hcb ⊢; omega⟩
        | some quad =>
          rcases quad with ⟨trial', fuel', ans, gd⟩
          obtain ⟨h1', h2', h2_10, h2_18, h2_12, h2_13, h2_out, h2_cr, h2_w1, h2_w2, hcb, hcsb⟩ := h2res
          have hg'_env : Env g' seed msg t3 r0 trial' rej b3 b2 := by
            have hprot : ∀ a : Word, Prot a.toNat → g'.getMem a = g.getMem a := fun a ha =>
              hg'_m_out a (by
                have hR : RODATA_LO = 0xfffa70 := rfl; have hM : RO_R0 = 0xffe4f0 := rfl
                unfold Prot at ha
                simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
            exact ⟨he.fx.frame hprot,
              he.m3.frame (by decide) fun a ha1 ha2 => hg'_m_out a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
              he.m2.frame (by decide) fun a ha1 ha2 => hg'_m_out a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega),
              ⟨(hg'_r_out .x2 (by decide) (by decide)).trans he.rg.x2,
               (hg'_r_out .x8 (by decide) (by decide)).trans he.rg.x8,
               (hg'_r_out .x9 (by decide) (by decide)).trans he.rg.x9,
               by have : g'.getReg .x18 = h2.getReg .x18 := by simp [g', MachineState.setReg, MachineState.getReg]
                  exact this.trans h2_18,
               (hg'_r_out .x19 (by decide) (by decide)).trans he.rg.x19,
               (hg'_r_out .x20 (by decide) (by decide)).trans he.rg.x20,
               (hg'_r_out .x21 (by decide) (by decide)).trans he.rg.x21,
               (hg'_r_out .x22 (by decide) (by decide)).trans he.rg.x22,
               (hg'_r_out .x23 (by decide) (by decide)).trans he.rg.x23⟩⟩
          have hg'_buf : BufAt g' msg := hb.frame fun a ha =>
            hg'_m_out a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
          have hg'_out : HoutAt g' ans := fun i hi => by
            have hsf : SafeWord (ADDR_HOUT + BitVec.ofNat 64 (8 * i)) := Or.inl (by
              simp only [show ADDR_HOUT = 0x1040#64 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega)
            rw [← hmem_safe _ hsf, hr_m_ne _ (mem_vm_disjoint hsf (by unfold VM_LO VM_HI SG_VM_REGS; decide))]
            exact h2_out i hi
          have hg'_w1 : g'.getMem 0x1008#64 = saltLo r0 trial' := by
            rw [← hmem_safe _ (Or.inl (by unfold VM_LO; decide)), hr_m_ne _ (by unfold SG_VM_REGS; decide)]; exact h2_w1
          have hg'_w2 : g'.getMem 0x1010#64 = saltHi r0 trial' := by
            rw [← hmem_safe _ (Or.inl (by unfold VM_LO; decide)), hr_m_ne _ (by unfold SG_VM_REGS; decide)]; exact h2_w2
          refine ⟨h1', h2', (hregs_clob .x10 (by decide)).symm.trans ((hr_r_clob .x10 (by decide)).trans h2_10),
            hg'_env, hg'_buf, hg'_out, h2_cr,
            (hregs_clob .x12 (by decide)).symm.trans ((hr_r_clob .x12 (by decide)).trans h2_12),
            (hregs_clob .x13 (by decide)).symm.trans ((hr_r_clob .x13 (by decide)).trans h2_13),
            hg'_w1, hg'_w2, by simp only [ExecCost.add, ntPro.res] at hcb ⊢; omega, by simp only [ExecCost.add, ntPro.res] at hcsb ⊢; omega⟩
  -- Step 3: stub 94 (`0x1178`: `beq x10, x0, +404` -> `0x130c = mP 195` if `x10 = 0`, else `0x117c`)
  --         and on hit stub 95 (`0x117c`: `jal x0, +144` -> `0x120c = mP 131`)
  rw [show scanLoopS t3 msg r0 b3 b2 fuel trial = (scanLoopS t3 msg r0 b3 b2 fuel trial >>= fun r => pure r) from by simp]
  refine (hnat.bind (m₂ := 60)
    (P₂ := fun _ _ c2 u res c3 =>
      match res with
      | none => u.pc = mP 195 ∧ (c1.add (c2.add c3)).cycles ≤ fuel * 237 + 180
      | some (trial', fuel', ans, gd) =>
          trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
          u.pc = mP 131 ∧
          Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
          HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
          u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
          u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
          (c1.add (c2.add c3)).cycles ≤ (fuel - fuel') * 237 + 210 ∧ (c1.add (c2.add c3)).steps ≤ (fuel - fuel') * 89 + 210)
    fun g2 res c2 ⟨hg2_pc, hres⟩ _ => ?_).conseq (by omega)
    (fun u r c ⟨_, _, _, _, _, _, hu, _, hc_eq⟩ _ => by subst hc_eq; exact hu)
  cases res with
  | none =>
    obtain ⟨h10, hc2⟩ := hres
    rw [show (pure none : OracleComp HashSpec (Option (Nat × Nat × BitVec 256 × GoodDigest))) = (pure () >>= fun _ => pure none) from by simp]
    refine ((HybRun.of_stub_94 hg2_pc).bind (m₂ := 0)
      (P₂ := fun _ _ c3 u r c4 => r = none ∧ u.pc = mP 195 ∧ (c1.add (c2.add (c3.add c4))).cycles ≤ fuel * 237 + 180)
      fun g3 _ c3 ⟨hg3, _, hc3, _, _⟩ _ => ?_).conseq (by decide)
      (fun u r c ⟨_, _, _, _, _, _, ⟨hr_eq, hu⟩, _, hc_eq⟩ _ => by subst hr_eq hc_eq; exact hu)
    rw [if_pos h10] at hg3
    exact (HybRun.ret none).conseq le_rfl fun _ _ c4 ⟨rfl, rfl, hc4⟩ _ => ⟨rfl, by rw [hg3]; simp [MachineState.setPC]; decide, by rw [hc4]; simp only [ExecCost.add]; omega⟩
  | some quad =>
    rcases quad with ⟨trial', fuel', ans, gd⟩
    obtain ⟨h1', h2', h10, henv, hbuf, hout, hcr, h12, h13, hw1, hw2, hc2, hcs2⟩ := hres
    have h10_ne : g2.getReg .x10 ≠ 0#64 := by rw [h10]; decide
    rw [show (pure (some (trial', fuel', ans, gd)) : OracleComp HashSpec _) = (pure () >>= fun _ => pure (some (trial', fuel', ans, gd))) from by simp]
    refine ((HybRun.of_stub_94 hg2_pc).bind (m₂ := 30)
      (P₂ := fun _ _ c3 u r c4 =>
        r = some (trial', fuel', ans, gd) ∧
        trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
        u.pc = mP 131 ∧
        Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
        HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
        u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
        u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
        u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
        (c1.add (c2.add (c3.add c4))).cycles ≤ (fuel - fuel') * 237 + 210 ∧ (c1.add (c2.add (c3.add c4))).steps ≤ (fuel - fuel') * 89 + 210)
      fun g3 _ c3 ⟨hg3, hcs3, hc3, _, _⟩ _ => ?_).conseq (by decide)
      (fun u r c ⟨_, _, _, _, _, _, ⟨hr_eq, hu⟩, _, hc_eq⟩ _ => by subst hr_eq hc_eq; exact hu)
    rw [if_neg h10_ne] at hg3
    have hg3_pc : g3.pc = 0x117c#64 := by rw [hg3]; rfl
    rw [show (pure (some (trial', fuel', ans, gd)) : OracleComp HashSpec _) = (pure () >>= fun _ => pure (some (trial', fuel', ans, gd))) from by simp]
    refine ((HybRun.of_stub_95 hg3_pc).bind (m₂ := 0)
      (P₂ := fun _ _ c4 u r c5 =>
        r = some (trial', fuel', ans, gd) ∧
        trial' + fuel' + 1 = 2 ^ 26 ∧ fuel' < fuel ∧
        u.pc = mP 131 ∧
        Env u seed msg t3 r0 trial' rej b3 b2 ∧ BufAt u msg ∧
        HoutAt u ans ∧ (∃ cr, decodeHMsg ans = some (gd, cr)) ∧
        u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
        u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧
        u.getMem 0x1008#64 = saltLo r0 trial' ∧ u.getMem 0x1010#64 = saltHi r0 trial' ∧
        (c1.add (c2.add (c3.add (c4.add c5)))).cycles ≤ (fuel - fuel') * 237 + 210 ∧ (c1.add (c2.add (c3.add (c4.add c5)))).steps ≤ (fuel - fuel') * 89 + 210)
      fun u _ c4 ⟨hu, hcs4, hc4, _, _⟩ _ => ?_).conseq (by decide)
      (fun u r c ⟨_, _, _, _, _, _, hu, _, hc_eq⟩ _ => by subst hc_eq; exact hu)
    have hu_eq : u = g2.setPC 0x120c#64 := by rw [hu, hg3]; simp [MachineState.setPC]
    refine (HybRun.ret (some (trial', fuel', ans, gd))).conseq le_rfl fun _ _ c5 ⟨rfl, rfl, hc5⟩ _ => ⟨rfl, h1', h2', by rw [hu_eq]; simp [MachineState.setPC]; decide, ?_, ?_, ?_, hcr, ?_, ?_, ?_, ?_, by rw [hc5]; simp only [ExecCost.add]; omega, by rw [hc5]; simp only [ExecCost.add]; omega⟩
    · exact henv.frame (fun r _ => by rw [hu_eq]; rfl) (fun a _ => by rw [hu_eq]; rfl)
    · exact hbuf.frame (fun a _ => by rw [hu_eq]; rfl)
    · exact fun i hi => by rw [hu_eq]; exact hout i hi
    · rw [hu_eq]; exact h12
    · rw [hu_eq]; exact h13
    · rw [hu_eq]; exact hw1
    · rw [hu_eq]; exact hw2

end ShrincsGolfCandidate.S2769.Machine.SgNatWrap
