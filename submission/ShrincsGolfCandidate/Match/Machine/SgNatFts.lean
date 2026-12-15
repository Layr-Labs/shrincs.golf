import ShrincsGolfCandidate.Match.Machine.USearch
import ShrincsGolfCandidate.Match.Machine.FtsSign
import ShrincsGolfCandidate.Match.Machine.FtsOwner2
import ShrincsGolfCandidate.Match.Machine.SgRowBank
import ShrincsGolfCandidate.Match.Machine.GuestRun

set_option Elab.async false

/-!
# Hybrid VM wrappers of the `bgs_sign` natives (FTSG, PR 898 port)

Split out of `SgNatWrap` section 7 so that `bgs_sign` builds without the HT files:
- `hyb_unrank_cw` (`idx 1361 -> NAT_PC_unrank_cw`)
- `hyb_bbo` (`idx 1699 -> NAT_PC_bbo`, FTSN's `FtsOwn.buildOwner_spec`)
- `hyb_merge_pass` (`idx 3291 -> NAT_PC_pass_wrap -> 0x2100`, `SgRow.rowPassB` = FTSN's `rowPass` + bank kept for r ≠ 0)
- `hyb_ms_search_fts` (`idx 222 -> NAT_PC_ms_search`, SRCH's `Sr.UO.msUF`)
- `hyb_bgs_sign : FtsSignP.BgsSpecHyb`
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgNatFts

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgNat
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

/-! ### Safe-memory lifts -/

theorem nodeAt_safe_lift {s t : MachineState} {a : Word} {nd : Node}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : a.toNat + 24 ≤ VM_LO) (hnd : NodeAt s a nd) : NodeAt t a nd := by
  have hsf : ∀ o ≤ 16, SafeWord (a + BitVec.ofNat 64 o) := fun o ho => Or.inl (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]; unfold VM_LO at hlo ⊢; omega)
  exact ⟨(hmem a (Or.inl (by unfold VM_LO at hlo ⊢; omega))).trans hnd.1,
         (hmem (a + 8#64) (hsf 8 (by omega))).trans hnd.2.1,
         (hmem (a + 16#64) (hsf 16 (by omega))).trans hnd.2.2⟩

theorem nodeAt_lift_nat {s t : MachineState} {a : Nat} {nd : Node}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : a + 24 ≤ VM_LO) (hnd : NodeAt s (BitVec.ofNat 64 a) nd) : NodeAt t (BitVec.ofNat 64 a) nd :=
  nodeAt_safe_lift hmem (by rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at hlo; omega)]; exact hlo) hnd

theorem wdigs_safe_lift {s t : MachineState} {ds : List Nat} {n : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hn : n ≤ 22) (hwd : WDigs s ds n) : WDigs t ds n := fun c hc => by
  have hsf : SafeWord (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) := Or.inl (by
    simp only [ADDR_WOTS_DIGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; unfold VM_LO; omega)
  exact (hmem _ hsf).trans (hwd c hc)

theorem metaAt_safe_lift {s t : MachineState} {m : Word} {l : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : VM_HI ≤ m.toNat) (hhi : m.toNat + 128 ≤ MEMORY_BYTES) (hm : MetaAt s m l) :
    MetaAt t m l := fun i hi =>
  (hmem _ (Or.inr (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]
    have : MEMORY_BYTES = 2 ^ 24 := rfl; unfold VM_HI at hlo ⊢; omega))).trans (hm i hi)

theorem msTabAt_safe_lift {s t : MachineState} {tab : Word} {k : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (hlo : VM_HI ≤ tab.toNat) (hhi : tab.toNat + 8 * msCount k ≤ MEMORY_BYTES) (ht : MsTabAt s tab k) :
    MsTabAt t tab k := fun i hi =>
  (hmem _ (Or.inr (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp only [Nat.reducePow]
    have : MEMORY_BYTES = 2 ^ 24 := rfl; unfold VM_HI at hlo ⊢; omega))).trans (ht i hi)

theorem w2_lift {s t : MachineState} {a v : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (ha : a + 16 ≤ VM_LO) (h : W2At s (BitVec.ofNat 64 a) v) : W2At t (BitVec.ofNat 64 a) v := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨(hmem _ (Or.inl ?_)).trans h1, (hmem _ (Or.inl ?_)).trans h2⟩
  · rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at ha; omega)]; unfold VM_LO at ha ⊢; omega
  · rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold VM_LO at ha; omega)]; unfold VM_LO at ha ⊢; omega

theorem seedsAt_lift {s t : MachineState} {seeds : List Node}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w) (h : SeedsAt s seeds) : SeedsAt t seeds :=
  fun i hi => ⟨w2_lift hmem (by unfold VM_LO; omega) (h i hi).1, (h i hi).2⟩

theorem topsAt_lift {s t : MachineState} {a : Nat} {tops : List (Node × Node)}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w)
    (ha : a + 64 * tops.length ≤ VM_LO) (h : TopsAt s a tops) : TopsAt t a tops := fun i hi =>
  ⟨nodeAt_lift_nat hmem (by omega) (h i hi).1, nodeAt_lift_nat hmem (by omega) (h i hi).2⟩

/-- Height of a value tree. -/
def vh : VT → Nat
  | .low .. => 0
  | .up _ x y _ => max (vh x) (vh y) + 1

theorem vtAt_lift {s t : MachineState} {heap : Nat}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w) :
    ∀ (x : VT) (i : Nat), heap + 32 * ((i + 1) * 2 ^ vh x) ≤ VM_LO →
      VTAt s (BitVec.ofNat 64 heap) x i → VTAt t (BitVec.ofNat 64 heap) x i
  | .low v n m, i, hb, ⟨hn, hw⟩ => by
    simp only [vh, pow_zero, Nat.mul_one] at hb
    refine ⟨?_, (hmem _ (Or.inl ?_)).trans hw⟩
    · rw [bv_ofNat_add] at hn ⊢; exact nodeAt_lift_nat hmem (by omega) hn
    · rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold VM_LO at hb; omega)]; unfold VM_LO at hb ⊢; omega
  | .up v x y m, i, hb, ⟨hn, hx, hy⟩ => by
    have p1 : 2 ^ vh x * 2 ≤ 2 ^ vh (.up v x y m) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by simp only [vh]; omega)
    have p2 : 2 ^ vh y * 2 ≤ 2 ^ vh (.up v x y m) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by simp only [vh]; omega)
    have q0 : 1 ≤ 2 ^ vh (.up v x y m) := Nat.one_le_two_pow
    have r1 : (2 * i + 1) * 2 ^ vh x ≤ (i + 1) * 2 ^ vh (.up v x y m) := by nlinarith
    have r2 : (2 * i + 1 + 1) * 2 ^ vh y ≤ (i + 1) * 2 ^ vh (.up v x y m) := by nlinarith
    have r0 : i + 1 ≤ (i + 1) * 2 ^ vh (.up v x y m) := Nat.le_mul_of_pos_right _ q0
    refine ⟨?_, vtAt_lift hmem x (2 * i) (by nlinarith) hx, vtAt_lift hmem y (2 * i + 1) (by nlinarith) hy⟩
    rw [bv_ofNat_add] at hn ⊢; exact nodeAt_lift_nat hmem (by omega) hn

theorem midAt_lift {s t : MachineState}
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w) :
    ∀ (x : VT) (k i : Nat), 0x730000 + 32 * ((i + 1) * 2 ^ vh x) ≤ VM_LO → MidAt s x k i → MidAt t x k i
  | .low v n m, k, i, hb, h => by
    simp only [vh, pow_zero, Nat.mul_one] at hb
    exact nodeAt_lift_nat hmem (by omega) h
  | .up v x y m, k, i, hb, ⟨hm, hx, hy⟩ => by
    have p1 : 2 ^ vh x * 2 ≤ 2 ^ vh (.up v x y m) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by simp only [vh]; omega)
    have p2 : 2 ^ vh y * 2 ≤ 2 ^ vh (.up v x y m) := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) (by simp only [vh]; omega)
    have q0 : 1 ≤ 2 ^ vh (.up v x y m) := Nat.one_le_two_pow
    have r0 : i + 1 ≤ (i + 1) * 2 ^ vh (.up v x y m) := Nat.le_mul_of_pos_right _ q0
    exact ⟨fun e => nodeAt_lift_nat hmem (by omega) (hm e), midAt_lift hmem x _ (2 * i) (by nlinarith) hx,
      midAt_lift hmem y _ (2 * i + 1) (by nlinarith) hy⟩

theorem ffit_vh : ∀ (n : Nat) (t : Tr) (x : VT), FFit n t x → vh x ≤ n
  | 0, .tip _, .low .., _ => by simp [vh]
  | h + 1, .join _ _ a b, .up _ x y _, hf => by
    have := ffit_vh h a x hf.2.1
    have := ffit_vh h b y hf.2.2
    simp only [vh]; omega
  | 0, .tip _, .up .., hf => hf.elim
  | 0, .join .., _, hf => hf.elim
  | _ + 1, .tip _, _, hf => hf.elim
  | _ + 1, .join .., .low .., hf => hf.elim

theorem pairF_lift {s t : MachineState} {u : Nat} {p : VT × VT} (hu : u ≤ 6)
    (hmem : ∀ w : Word, SafeWord w → t.getMem w = s.getMem w) (h : PairFAt s 0xb0000#64 u p) : PairFAt t 0xb0000#64 u p := by
  have hf := h.fit
  obtain ⟨v1, v2⟩ : vh p.1 ≤ u + 1 ∧ vh p.2 ≤ u + 1 := by
    revert hf; cases ftsShape u with
    | tip => intro hf; exact hf.elim
    | join _ _ a b => intro hf; exact ⟨ffit_vh _ _ _ hf.1, ffit_vh _ _ _ hf.2⟩
  have e1 : 2 ^ vh p.1 ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
  have e2 : 2 ^ vh p.2 ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨hf, vtAt_lift (heap := 0xb0000) hmem _ _ (by unfold VM_LO; omega) h.left,
    vtAt_lift (heap := 0xb0000) hmem _ _ (by unfold VM_LO; omega) h.right,
    midAt_lift hmem _ _ _ (by unfold VM_LO; omega) h.mids.1, midAt_lift hmem _ _ _ (by unfold VM_LO; omega) h.mids.2⟩

/-! ### 7. Native helpers for `bgs_sign` -/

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


theorem uLog_six (p : HTPos) : p.uLog ≤ 6 := by rcases FtsSignP.uLog_mem p with h | h | h <;> omega

theorem hyb_bbo : FtsSignP.OwnerSpecHyb 11060 ownB := by
  intro g hpc seeds gd r ow src dst tops mg act hr how hro hgd hseed hds hbuf htp hlen hmg hsp hhi ha0 ha1 ha2 ha3 ha4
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
      have hds_n : FDigs h_nat r (gd.ch.digits r) := fun d hd => by
        have hcm : ∀ j < 15, (S2795.caps j).length ≤ 4 := by decide
        have hd4 : d < 4 := Nat.lt_of_lt_of_le hd (hcm r hr)
        exact (hsafe _ (Or.inl (by interval_cases d <;> decide))).trans (hds d hd)
      have hU_le : gd.pos.U ≤ 64 := by
        unfold HTPos.U
        calc 2 ^ gd.pos.uLog ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (uLog_six gd.pos)
          _ = 64 := rfl
      have hnow_le : ∀ q, nOwners gd.pos.U q ≤ 512 := fun q => by
        unfold nOwners; split_ifs <;> omega
      have hsrc : src = 0xa0000 ∨ src = 0xa8000 := hbuf.1
      have htp_n : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt h_nat src tops :=
        htp.imp_right fun ⟨hl, tp⟩ => ⟨hl, topsAt_lift hsafe (by
          have := hnow_le (r + 1); rw [hl]; unfold VM_LO; rcases hsrc with rfl | rfl <;> omega) tp⟩
      have hu3 : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
        unfold HTPos.U; rcases FtsSignP.uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
      have hmg_n : RowAt h_nat r mg := fun h2 h14 t ht j hj => by
        have := (owner_room hu3 r hr).2.1
        have ht' := ht
        rw [hlen] at ht'
        exact nodeAt_lift_nat hsafe (by unfold VM_LO; omega) (hmg h2 h14 t ht j hj)
      have hseed_n : r = 14 → SeedsAt h_nat seeds := fun h14 => seedsAt_lift hsafe (hseed h14)
      have hsp_n : StackSign h_nat 144 := by
        refine ⟨by unfold StackMS; rw [hsp_eq]; exact hsp, ?_⟩
        rw [hsp_eq]; have := hsp.2.1; omega
      have hrun := FtsOwn.buildOwner_spec h_nat hnpc seeds gd r ow src dst tops mg act hr how
        hro_n hgd_n hseed_n hds_n hbuf htp_n hlen hmg_n hsp_n (by rwa [hsp_eq])
        ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1)
        ((hregs .x12 (by decide)).trans ha2) ((hregs .x13 (by decide)).trans ha3)
        ((hregs .x14 (by decide)).trans ha4)
      refine hrun.conseq le_rfl fun h_ret o c ⟨hret, hlen1, htops, hact, hcost⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      have hdst : dst ≤ 0xc0000 := by
        obtain ⟨_, h2⟩ := hbuf; split_ifs at h2 <;> omega
      have hob : ownerBase dst r (ow + 1) ≤ 0xc8000 := by
        have := FtsSignP.owner_room_at (gd := gd) (dst := dst) (r := r) (i := ow + 1) (by omega)
        omega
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
        · left; unfold VM_LO; omega
        · right; simp only [stk, hsp_eq]; have := hsp.2.1; unfold VM_HI; omega
        · split_ifs at h with hact_b
          · exact hedg_lo rng h
          · simp at h)
      have hret_g : Ret g (natPostGuest g h_ret) callerClob
          ([(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (ownerBase dst r ow, ownerBase dst r (ow + 1)), stk g 144] ++
            if act then edgeRange r else []) := by
        simpa only [stk, hsp_eq] using natPostGuest_ret hm0 hregs hmem hret.2.1 hret.2.2
      have hpost : ∀ w : Word, SafeWord w → (natPostGuest g h_ret).getMem w = h_ret.getMem w := fun w hw => natPostGuest_getMem_safe hw
      have hpp : ownerPairs r ≤ 4 := by unfold ownerPairs; split <;> omega
      have hob1 : ownerBase dst r (ow + 1) = ownerBase dst r ow + 64 * ownerPairs r := by
        unfold ownerBase; rw [Nat.mul_succ, Nat.add_assoc]
      refine ⟨hpc_ret, r8, r9, r20, hvm, fun ke hke =>
        ⟨hret_g, hlen1, topsAt_lift hpost (by rw [hlen1]; unfold VM_LO; omega) htops,
         fun ha => ⟨fun h14 => nodeAt_lift_nat hpost (by unfold slotA VM_LO; decide) ((hact ha).1 h14),
           fun d hd => nodeAt_lift_nat hpost (by
             have hf : ftsEdgeOff r + roundL r ≤ 51 := by interval_cases r <;> decide
             have : edgeStart r ≤ ftsEdgeOff r + 2 := by unfold edgeStart; split <;> omega
             have : d < roundL r := by split at hd <;> omega
             unfold slotA VM_LO; omega) ((hact ha).2 d hd)⟩,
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
    (hm_pc : h_m.pc = 0x2a88#64) (hm_x2 : h_m.getReg .x2 = BitVec.ofNat 64 sp16)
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


theorem bank9 : SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot .x9) = 0xfd90d0#64 := rfl
theorem bank23 : SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot .x23) = 0xfd9030#64 := rfl

theorem hyb_merge_pass : FtsSignP.PassSpecHyb := by
  unfold FtsSignP.PassSpecHyb
  intro g seed r src dst tops gd hpc hr hbuf htp hsp hro hx8 hx9 hx21 hx22 hx23 hpos hsk
  have hsd : src = 0xa0000 ∨ src = 0xa8000 := by unfold FtsSignP.Bufs at hbuf; omega
  have hdst : dst = 0xa0000 ∨ dst = 0xa8000 := by unfold FtsSignP.Bufs at hbuf; omega
  have hvm_sp : VM_HI + 160 ≤ (g.getReg .x2).toNat := by have := hsp.2.1; unfold VM_HI; omega
  refine HybRun.conseq (HybRun.of_nat_sim_raw (idx := 3291) (npc := NAT_PC_pass_wrap) (m := 8 + SgRow.rowK r + 5)
    (P := fun u p c =>
      u.pc = g.getReg .x1 &&& ~~~1#64 ∧ u.getReg .x20 = 0#64 ∧
      u.getReg .x9 = BitVec.ofNat 64 (FtsSignP.roundDst r dst) ∧ u.getReg .x23 = BitVec.ofNat 64 (FtsSignP.ownerShift r) ∧
      RegsPreserved (.x9 :: .x20 :: .x23 :: callerClob) g u ∧ MemEqOutside (FtsSignP.passRHyb g) g u ∧
      (r = 14 → SeedsAt u p.1) ∧ p.2.length = smGroups gd.pos.U r ∧ RowAt u r p.2 ∧ Cost c (SgRow.rowK r + 73) (SgRow.rowB r))
    (by rw [hpc]; decide) (by decide) rfl (by decide) fun h0 h_nat hm0 hnpc _ hs0 hs1 _ hs4 hregs hmem => by
      have hsp_eq : h_nat.getReg .x2 = g.getReg .x2 := hregs .x2 (by decide)
      have hsafe : ∀ a : Word, SafeWord a → h_nat.getMem a = g.getMem a := fun a ha => h_nat_mem_safe hm0 hmem ha
      obtain ⟨sp8, splo, sphi⟩ := hsp
      obtain ⟨h1, st_1, h1_pc, h1_x2, h1_x9, h1_x8, h1_x21, h1_x22, h1_m0, h1_m8, h1_m_ne⟩ :=
        passWrap_steps hm0 hnpc hs0 hs1 hs4 hregs hmem ⟨sp8, by unfold VM_HI at hvm_sp; omega, sphi⟩ hvm_sp
      have h1_lo : ∀ a : Word, a.toNat < VM_LO → h1.getMem a = g.getMem a := fun a hlo => by
        have hne1 : a ≠ BitVec.ofNat 64 ((g.getReg .x2).toNat - 16) := fun eq => by
          have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
          unfold VM_LO at hlo; unfold VM_HI at hvm_sp; omega
        have hne2 : a ≠ BitVec.ofNat 64 ((g.getReg .x2).toNat - 8) := fun eq => by
          have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat, Nat.reducePow] at this
          unfold VM_LO at hlo; unfold VM_HI at hvm_sp; omega
        exact (h1_m_ne a hne1 hne2).trans (hsafe a (Or.inl hlo))
      have h1_safe : ∀ a : Word, SafeWord a → a.toNat < VM_LO → h1.getMem a = g.getMem a := fun a _ h => h1_lo a h
      have hlo_lift : ∀ w : Word, SafeWord w → w.toNat < VM_LO → h1.getMem w = g.getMem w := h1_safe
      have h1_lift : ∀ w : Word, w.toNat < VM_LO → h1.getMem w = g.getMem w := h1_lo
      have hU_le : gd.pos.U ≤ 64 := by
        unfold HTPos.U
        calc 2 ^ gd.pos.uLog ≤ 2 ^ 6 := Nat.pow_le_pow_right (by omega) (uLog_six gd.pos)
          _ = 64 := rfl
      have hnow_le : ∀ q, nOwners gd.pos.U q ≤ 512 := fun q => by
        unfold nOwners; split_ifs <;> omega
      have nodeAt_lo : ∀ {a : Nat} {nd : Node}, a + 24 ≤ VM_LO → NodeAt g (BitVec.ofNat 64 a) nd → NodeAt h1 (BitVec.ofNat 64 a) nd :=
        fun {a nd} hlo hnd => by
          have e : ∀ k ≤ 16, (BitVec.ofNat 64 a + BitVec.ofNat 64 k).toNat < VM_LO := fun k hk => by
            rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by unfold VM_LO at hlo; omega)]; unfold VM_LO at hlo ⊢; omega
          exact ⟨(h1_lo _ (by rw [bv_ofNat_toNat_of_lt (by unfold VM_LO at hlo; omega)]; unfold VM_LO at hlo ⊢; omega)).trans hnd.1,
            (h1_lo _ (e 8 (by decide))).trans hnd.2.1, (h1_lo _ (e 16 (by decide))).trans hnd.2.2⟩
      have htp_1 : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt h1 src tops :=
        htp.imp_right fun ⟨hl, tp⟩ => ⟨hl, fun i hi => by
          have hln := hnow_le (r + 1)
          rw [hl] at hi
          exact ⟨nodeAt_lo (by unfold VM_LO; rcases hsd with rfl | rfl <;> omega) (tp i (by rw [hl]; exact hi)).1,
            nodeAt_lo (by unfold VM_LO; rcases hsd with rfl | rfl <;> omega) (tp i (by rw [hl]; exact hi)).2⟩⟩
      have h1_pos : h1.getMem 0x10e0#64 = SgRow.W gd.pos.nat := (h1_lo 0x10e0#64 (by unfold VM_LO; decide)).trans hpos
      have h1_sk : SkSeedInMem h1 seed := ⟨(h1_lo _ (by unfold VM_LO; decide)).trans hsk.1, (h1_lo _ (by unfold VM_LO; decide)).trans hsk.2⟩
      have h1_sp_nat : (h1.getReg .x2).toNat = (g.getReg .x2).toNat - 16 := by
        rw [h1_x2, bv_ofNat_toNat_of_lt (by omega)]
      have h1_sp_ok : StackMS h1 144 := ⟨by rw [h1_sp_nat]; omega, by rw [h1_sp_nat]; omega, by rw [h1_sp_nat]; omega⟩
      have hmp := SgRow.rowPassB (seed := seed) hr hsd htp_1 h1_pc h1_sp_ok (by rw [h1_sp_nat]; omega)
        (h1_x8.trans hx8) h1_x9 (h1_x21.trans hx21) (h1_x22.trans hx22) h1_pos h1_sk
      refine SimRun.conseq (SimRun.steps_then st_1
        (hmp.then_steps_var (M := 5) (Q := fun h_ret p c_m =>
          ∃ g',
            h_ret.pc = SG_PC_NAT_RET ∧ h_ret.getReg .x8 = 0xfce000#64 ∧
            h_ret.getReg .x9 = SG_VM_REGS ∧ h_ret.getReg .x20 = SG_PC_HANDLERS_BASE ∧
            (∀ (i : Nat) (u : Word), i < 4336 → sgUopsOpt[i]? = some (some u) →
              h_ret.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = u) ∧
            (∀ r' : Reg, r' ∉ natExitClob → h_ret.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r')) = g'.getReg r') ∧
            (∀ r' ∈ natExitClob, h_ret.getReg r' = g'.getReg r') ∧
            g'.pc = g'.getReg .x1 &&& ~~~1#64 ∧
            (∀ a : Word, SafeWord a → h_ret.getMem a = g'.getMem a) ∧
            h_ret.getMem SG_CB_REGS = 0#64 ∧
            ∀ ke, ke ≤ 42 →
              g'.pc = g.getReg .x1 &&& ~~~1#64 ∧ g'.getReg .x20 = 0#64 ∧
              g'.getReg .x9 = BitVec.ofNat 64 (FtsSignP.roundDst r dst) ∧ g'.getReg .x23 = BitVec.ofNat 64 (FtsSignP.ownerShift r) ∧
              RegsPreserved (.x9 :: .x20 :: .x23 :: callerClob) g g' ∧ MemEqOutside (FtsSignP.passRHyb g) g g' ∧
              (r = 14 → SeedsAt g' p.1) ∧ p.2.length = smGroups gd.pos.U r ∧ RowAt g' r p.2 ∧
              Cost ((ExecCost.mk ke ke 0 0).add (((ExecCost.mk 8 8 0 0).add c_m).add (ExecCost.mk 8 8 0 0))) (SgRow.rowK r + 73) (SgRow.rowB r))
          ?_)) (by omega) fun _ _ _ h _ => by rcases h with ⟨c_m, hq, _, hc_eq⟩; rw [hc_eq]; exact hq
      rintro h_m ⟨seeds, mg⟩ c ⟨⟨⟨hm_pc, hfr, hr0, hseeds, hlen, hrow⟩, hkeep⟩, hm_cyc, hm_bl⟩ _
      have hmb : MEMORY_BYTES = 2 ^ 24 := rfl
      have hm_x2 : h_m.getReg .x2 = h1.getReg .x2 := hfr.1 .x2 (by decide)
      have hm_x9 : h_m.getReg .x9 = SG_VM_REGS := (hfr.1 .x9 (by decide)).trans h1_x9
      have hpr : ∀ a : Word, (VM_LO ≤ a.toNat ∧ a.toNat < VM_HI) ∨ (g.getReg .x2).toNat - 16 ≤ a.toNat →
          (a.toNat < 0xfd9030 ∨ 0xfd9038 ≤ a.toNat) → (a.toNat < 0xfd90d0 ∨ 0xfd90d8 ≤ a.toNat) →
          h_m.getMem a = h1.getMem a := fun a ha h23 h9 => by
        apply hfr.2 a
        intro rng hr'
        simp only [SgRow.passR, SgRow.bankR, FtsOwn.hbR, stk, h1_sp_nat, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hr'
        unfold VM_LO VM_HI at ha
        rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
        · right; omega
        · right; omega
        · right; omega
        · rcases ha with ha | ha
          · left; omega
          · right; omega
        · simpa using h23
        · simpa using h9
      have hm_hi : ∀ a : Word, ¬SafeWord a → (a.toNat < 0xfd9030 ∨ 0xfd9038 ≤ a.toNat) → (a.toNat < 0xfd90d0 ∨ 0xfd90d8 ≤ a.toNat) →
          h_m.getMem a = h_nat.getMem a := fun a hns h23 h9 => by
        have hns' : VM_LO ≤ a.toNat ∧ a.toNat < VM_HI := by unfold SafeWord at hns; omega
        rw [hpr a (Or.inl hns') h23 h9]
        exact h1_m_ne a (fun eq => by
          have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat, Nat.reducePow] at this; unfold VM_LO VM_HI at *; omega)
          (fun eq => by
          have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat, Nat.reducePow] at this; unfold VM_LO VM_HI at *; omega)
      have hm_s0 : h_m.getMem (h_m.getReg .x2) = 0xfce000#64 := by
        rw [hm_x2, h1_x2, hpr _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]))
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI at hvm_sp; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI at hvm_sp; omega)]
        rw [← h1_x2]; exact h1_m0
      have e8 : BitVec.ofNat 64 ((g.getReg .x2).toNat - 16) + 8#64 = BitVec.ofNat 64 ((g.getReg .x2).toNat - 8) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
      have hm_s8 : h_m.getMem (h_m.getReg .x2 + 8#64) = SG_PC_HANDLERS_BASE := by
        rw [hm_x2, h1_x2, e8, hpr _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI at hvm_sp; omega)
          (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_HI at hvm_sp; omega), ← e8, ← h1_x2]
        exact h1_m8
      obtain ⟨h_ret, st_t, hr_pc, hr_r8, hr_r9, hr_r20, hr_m24, hr_m_ne⟩ :=
        passTail_steps hm_pc (hm_x2.trans h1_x2) hm_x9 (by omega) (by omega) hm_s0 hm_s8
      have hne24_9 : (0xfd90d0#64 : Word) ≠ SG_VM_REGS + 24#64 := by decide
      have hne24_23 : (0xfd9030#64 : Word) ≠ SG_VM_REGS + 24#64 := by decide
      let g' : MachineState := (((natPostGuest g h_ret).setReg .x20 0#64).setReg .x9 (h_ret.getMem 0xfd90d0#64)).setReg .x23 (h_ret.getMem 0xfd9030#64)
      have gx9 : g'.getReg .x9 = h_ret.getMem 0xfd90d0#64 := by
        simp only [g']; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; simp [MachineState.setReg, MachineState.getReg]
      have gx23 : g'.getReg .x23 = h_ret.getMem 0xfd9030#64 := by simp [g', MachineState.setReg, MachineState.getReg]
      have gx20 : g'.getReg .x20 = 0#64 := by
        simp only [g']; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
        simp [MachineState.setReg, MachineState.getReg]
      have gother : ∀ r' : Reg, r' ≠ .x9 → r' ≠ .x20 → r' ≠ .x23 → g'.getReg r' = (natPostGuest g h_ret).getReg r' := fun r' a b c => by
        simp only [g']; rw [MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm c), MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm a),
          MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm b)]
      have gmem : ∀ a, g'.getMem a = (natPostGuest g h_ret).getMem a := fun _ => rfl
      have gpc : g'.pc = (natPostGuest g h_ret).pc := rfl
      have hg'_pc : g'.pc = (g'.getReg .x1) &&& ~~~1#64 := by
        rw [gpc, gother .x1 (by decide) (by decide) (by decide), natPostGuest_getReg_keep (by decide)]
        exact natPostGuest_pc g h_ret
      have hg'_mem_safe : ∀ a : Word, SafeWord a → g'.getMem a = h_m.getMem a := fun a ha => by
        have hne : a ≠ SG_VM_REGS + 24#64 := fun eq => by
          have := congrArg BitVec.toNat eq
          simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this
          unfold SafeWord VM_LO VM_HI at ha; omega
        rw [gmem, natPostGuest_getMem_safe ha, hr_m_ne a hne]
      have hmem_safe : ∀ a : Word, SafeWord a → h_ret.getMem a = g'.getMem a := fun a ha => by
        rw [gmem, natPostGuest_getMem_safe ha]
      have hg'_rclob : ∀ r' ∈ natExitClob, g'.getReg r' = h_ret.getReg r' := fun r' hr' => by
        have h9 : r' ≠ .x9 := fun h => by subst h; revert hr'; decide
        have h20 : r' ≠ .x20 := fun h => by subst h; revert hr'; decide
        have h23 : r' ≠ .x23 := fun h => by subst h; revert hr'; decide
        rw [gother r' h9 h20 h23, natPostGuest_getReg_clob hr']
      have huops_ret : ∀ (i : Nat) (u : Word), i < 4336 → sgUopsOpt[i]? = some (some u) →
          h_ret.getMem (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) = u := fun i u hi hu => by
        have ht : (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)).toNat = 0xfd0000 + 8 * i := by
          simp only [SG_VM_UOPS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
        have hne : SG_VM_UOPS + BitVec.ofNat 64 (8 * i) ≠ SG_VM_REGS + 24#64 := fun eq => by
          have := congrArg BitVec.toNat eq; rw [ht] at this
          simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this; omega
        have hns : ¬SafeWord (SG_VM_UOPS + BitVec.ofNat 64 (8 * i)) := by
          unfold SafeWord VM_LO VM_HI; rw [ht]; omega
        rw [hr_m_ne _ hne, hm_hi _ hns (by rw [ht]; omega) (by rw [ht]; omega), hmem, hm0.uopsH i u hi hu]
      have bankv : ∀ r' : Reg, sgSlot r' ≠ 3 →
          h_ret.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r')) = h_m.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r')) := fun r' h3 => by
        have hlt32 : sgSlot r' < 32 := by cases r' <;> decide
        apply hr_m_ne
        intro h
        have := congrArg BitVec.toNat h
        simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow] at this; omega
      have hregs_keep : ∀ r' : Reg, r' ∉ natExitClob →
          h_ret.getMem (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r')) = g'.getReg r' := fun r' hr' => by
        by_cases h20 : r' = .x20
        · subst h20; rw [show SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot Reg.x20) = SG_VM_REGS + 24#64 from rfl, hr_m24, gx20]
        by_cases h9 : r' = .x9
        · subst h9; rw [bank9, gx9]
        by_cases h23 : r' = .x23
        · subst h23; rw [bank23, gx23]
        have hs : sgSlot r' ≠ 3 ∧ sgSlot r' ≠ 6 ∧ sgSlot r' ≠ 26 := by
          revert h20 h9 h23; cases r' <;> decide
        have hlt32 : sgSlot r' < 32 := by cases r' <;> decide
        have ht : (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r')).toNat = 0xfd9000 + 8 * sgSlot r' := by
          simp only [SG_VM_REGS, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]; omega
        have hns : ¬SafeWord (SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot r')) := by
          unfold SafeWord VM_LO VM_HI; rw [ht]; omega
        rw [bankv r' hs.1, hm_hi _ hns (by rw [ht]; omega) (by rw [ht]; omega), hmem, hm0.regsH r',
          gother r' h9 h20 h23, natPostGuest_getReg_keep hr']
      have hcb0_ret : h_ret.getMem SG_CB_REGS = 0#64 := by
        have hns : ¬SafeWord SG_CB_REGS := by unfold SafeWord VM_LO VM_HI SG_CB_REGS; decide
        rw [hr_m_ne _ (by decide), hm_hi _ hns (by decide) (by decide), hmem, hm0.cbZeroH]
      have hpres_g : RegsPreserved (.x9 :: .x20 :: .x23 :: callerClob) g g' := fun r' hr' => by
        have h9 : r' ≠ .x9 := fun h => hr' (by rw [h]; decide)
        have h20 : r' ≠ .x20 := fun h => hr' (by rw [h]; decide)
        have h23 : r' ≠ .x23 := fun h => hr' (by rw [h]; decide)
        have hncl : r' ∉ callerClob := fun h => hr' (by simp [h])
        rw [gother r' h9 h20 h23]
        by_cases hcl : r' ∈ natExitClob
        · exact absurd (natExitClob_sub_callerClob r' hcl) hncl
        · exact natPostGuest_getReg_keep hcl
      have hmem_g : MemEqOutside (FtsSignP.passRHyb g) g g' := fun a ha => by
        by_cases hsa : SafeWord a
        · have hha1 : a.toNat < FtsOwn.hbR.1 ∨ FtsOwn.hbR.2 ≤ a.toNat := ha FtsOwn.hbR (by simp [FtsSignP.passRHyb])
          have hha2 : a.toNat < 0xb0000 ∨ 0xf0000 ≤ a.toNat := ha (0xb0000, 0xf0000) (by simp [FtsSignP.passRHyb])
          have hha3 : a.toNat < 0x610000 ∨ 0x620000 ≤ a.toNat := ha (0x610000, 0x620000) (by simp [FtsSignP.passRHyb])
          have hha4 : a.toNat < (g.getReg .x2).toNat - 160 ∨ (g.getReg .x2).toNat ≤ a.toNat := ha (stk g 160) (by simp [FtsSignP.passRHyb])
          have hne1 : a ≠ BitVec.ofNat 64 ((g.getReg .x2).toNat - 16) := fun eq => by
            have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat, Nat.reducePow] at this; omega
          have hne2 : a ≠ BitVec.ofNat 64 ((g.getReg .x2).toNat - 8) := fun eq => by
            have := congrArg BitVec.toNat eq; simp only [BitVec.toNat_ofNat, Nat.reducePow] at this; omega
          rw [hg'_mem_safe a hsa, hfr.2 a (fun rng hr' => ?_), h1_m_ne a hne1 hne2, hsafe a hsa]
          simp only [SgRow.passR, SgRow.bankR, stk, h1_sp_nat, List.cons_append, List.nil_append,
            List.mem_cons, List.not_mem_nil, or_false] at hr'
          unfold SafeWord VM_LO VM_HI at hsa
          rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hha1
          · exact hha2
          · exact hha3
          · rcases hha4 with h1 | h2 <;> [left; right] <;> omega
          · rcases hsa with h | h <;> [left; right] <;> omega
          · rcases hsa with h | h <;> [left; right] <;> omega
        · rw [gmem, natPostGuest_getMem_unsafe hsa]
      have hlow_g : ∀ a : Word, a.toNat < 0x620000 → g'.getMem a = h_m.getMem a := fun a ha =>
        hg'_mem_safe a (Or.inl (by unfold VM_LO; omega))
      have hrow_g : RowAt g' r mg := fun h2 h14 t ht j hj => by
        have hu3 : gd.pos.U = 16 ∨ gd.pos.U = 32 ∨ gd.pos.U = 64 := by
          unfold HTPos.U; rcases FtsSignP.uLog_mem gd.pos with h | h | h <;> rw [h] <;> decide
        have := (owner_room hu3 r hr).2.1
        have ht' := ht
        rw [hlen] at ht'
        exact nodeAt_lift_nat hg'_mem_safe (by unfold VM_LO; omega) (hrow h2 h14 t ht j hj)
      have hspl := (g.getReg .x2).isLt
      have hne_s : ∀ c : Nat, c < VM_HI → (BitVec.ofNat 64 c : Word) ≠ BitVec.ofNat 64 ((g.getReg .x2).toNat - 16) ∧
          (BitVec.ofNat 64 c : Word) ≠ BitVec.ofNat 64 ((g.getReg .x2).toNat - 8) := fun c hc => by
        unfold VM_HI at hc hvm_sp
        refine ⟨fun e => ?_, fun e => ?_⟩ <;> have := congrArg BitVec.toNat e <;>
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this <;> omega
      have h9v : g'.getReg .x9 = BitVec.ofNat 64 (FtsSignP.roundDst r dst) := by
        rw [gx9, hr_m_ne _ hne24_9]
        by_cases r0 : r = 0
        · subst r0; rw [(hr0 rfl).1]; rfl
        · rw [hkeep r0 _ (fun rng hr' => by
              simp only [SgRow.passR, FtsOwn.hbR, stk, h1_sp_nat, List.mem_cons, List.not_mem_nil, or_false] at hr'
              unfold VM_HI at hvm_sp
              rcases hr' with rfl | rfl | rfl | rfl <;> first | (right; decide) | (left; simp; omega)),
            show (0xfd90d0#64 : Word) = BitVec.ofNat 64 0xfd90d0 from rfl,
            h1_m_ne _ (hne_s _ (by decide)).1 (hne_s _ (by decide)).2, hmem,
            show (BitVec.ofNat 64 0xfd90d0 : Word) = SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot .x9) from rfl, hm0.regsH .x9, hx9]
          simp [FtsSignP.roundDst, r0]
      have h23v : g'.getReg .x23 = BitVec.ofNat 64 (FtsSignP.ownerShift r) := by
        rw [gx23, hr_m_ne _ hne24_23]
        by_cases r0 : r = 0
        · subst r0; rw [(hr0 rfl).2]; rfl
        · rw [hkeep r0 _ (fun rng hr' => by
              simp only [SgRow.passR, FtsOwn.hbR, stk, h1_sp_nat, List.mem_cons, List.not_mem_nil, or_false] at hr'
              unfold VM_HI at hvm_sp
              rcases hr' with rfl | rfl | rfl | rfl <;> first | (right; decide) | (left; simp; omega)),
            show (0xfd9030#64 : Word) = BitVec.ofNat 64 0xfd9030 from rfl,
            h1_m_ne _ (hne_s _ (by decide)).1 (hne_s _ (by decide)).2, hmem,
            show (BitVec.ofNat 64 0xfd9030 : Word) = SG_VM_REGS + BitVec.ofNat 64 (8 * sgSlot .x23) from rfl, hm0.regsH .x23, hx23]
          simp [FtsSignP.ownerShift, r0]
      refine ⟨5, 5, h_ret, le_rfl, st_t, g', hr_pc, hr_r8, hr_r9, hr_r20, huops_ret, hregs_keep,
        fun r' hr' => (hg'_rclob r' hr').symm, hg'_pc, hmem_safe, hcb0_ret, fun ke hke =>
        ⟨hg'_pc.trans (by rw [gother .x1 (by decide) (by decide) (by decide), natPostGuest_getReg_keep (by decide)]),
         gx20, h9v, h23v, hpres_g, hmem_g,
         fun h14 => seedsAt_lift hg'_mem_safe (hseeds h14), hlen, hrow_g,
         ⟨by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero]; omega,
         by simp only [ExecCost.add, Nat.zero_add, Nat.add_zero]; exact hm_bl⟩⟩⟩)
    (by omega) fun _ _ _ h _ => h


theorem hyb_ms_search_fts : FtsSignP.MsUFSpecHyb := by
  intro g pos tr lf cr u tops ds m tab heap hpc hu4 hu6 hp htr hlf hcr hub hup htab ht8 htlo hthi
    hheap hds hin hsp ha0 ha1 ha2
  have hvm_sp : VM_HI + 192 ≤ (g.getReg .x2).toNat := by have := hsp.2.1; unfold VM_HI; omega
  exact HybRun.of_nat_sim_raw (idx := 222) (npc := NAT_PC_ms_search) (m := fOwnNat + fCost u)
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
           have : dpA 0 = 0x28000 := rfl; have : htV 0 ≤ 441 := by decide
           rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))).trans (hup.dp k hk x hx)⟩
      have htab_n := msTabAt_safe_lift hsafe (by omega) hthi htab
      have hds_n : ∀ d < 2, ds.getD d 0 ≤ cap 0 d ∧ h_nat.getMem (ubA (152 + 8 * d)) = BitVec.ofNat 64 (ds.getD d 0) :=
        fun d hd => ⟨(hds d hd).1, (hsafe _ (hsf_ub _ (by omega))).trans (hds d hd).2⟩
      have htip : tip0 u ≤ 256 := by interval_cases u <;> decide
      have hin_n : ∀ i < tip0 u, NodeAt h_nat (BitVec.ofNat 64 (0xc0000 + 64 * i)) (tops.getD i 0).1 ∧
          NodeAt h_nat (BitVec.ofNat 64 (0xc0020 + 64 * i)) (tops.getD i 0).2 := fun i hi =>
        ⟨nodeAt_lift_nat hsafe (by unfold VM_LO; omega) (hin i hi).1, nodeAt_lift_nat hsafe (by unfold VM_LO; omega) (hin i hi).2⟩
      have huops_n : UopsAt h_nat := fun i u' hi hu => (hmem _).trans (hm0.uopsH i u' hi hu)
      have hcb0_n : h_nat.getMem SG_CB_REGS = 0#64 := (hmem _).trans hm0.cbZeroH
      have hrun := Sr.UO.msUF h_nat pos tr lf cr u tops ds m tab heap hnpc hu4 hu6 hp htr hlf hcr hub_n hup_n
        htab_n ht8 (by rwa [hsp_eq]) hthi hheap hds_n hin_n (by rwa [StackMS, hsp_eq]) (by rwa [hsp_eq])
        huops_n hcb0_n ((hregs .x10 (by decide)).trans ha0) ((hregs .x11 (by decide)).trans ha1) ((hregs .x12 (by decide)).trans ha2)
      refine hrun.conseq le_rfl fun h_ret r c ⟨hret, hcost, hres⟩ _ => ?_
      have hpc_ret : h_ret.pc = SG_PC_NAT_RET := hret.1.trans (by rw [hx1]; decide)
      obtain ⟨r8, r9, r20⟩ := vm_regs_of_ret hret.2.1 (by decide) hs0 hs1 hs4
      subst hheap
      have hvm_lt : ∀ a : Word, VM_LO ≤ a.toNat → a.toNat < 0xfd9208 → h_ret.getMem a = h_nat.getMem a := fun a hlo hhi => by
        apply hret.2.2 a
        intro rng hr'
        have hms : MS_STATE = 0x110000 := rfl
        simp only [uMem, ADDR_UB, stk, hsp_eq, RETRY_END, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr'
        unfold VM_LO at hlo
        unfold VM_HI at hvm_sp
        rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | (left; simp; omega) | (right; simp; omega) | (left; omega) | (right; omega)
      have hret_g : Ret g (natPostGuest g h_ret) callerClob
          (uMem ++ [((0xb0000#64 : Word).toNat + 64, (0xb0000#64 : Word).toNat + 64 * tip0 u), (MS_STATE, RETRY_END), (0x640000, 0x740000), stk g 192]) := by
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
          exact ⟨(natPostGuest_getReg_clob (by decide)).trans hx10,
            pairF_lift (by omega) (fun w hw => natPostGuest_getMem_safe hw) hp',
            wdigs_safe_lift (fun w hw => natPostGuest_getMem_safe hw) hL0 hwd⟩

theorem hyb_bgs_sign : FtsSignP.BgsSpecHyb :=
  FtsSignP.bgsSign_hyb hyb_ms_search_fts hyb_bbo hyb_merge_pass hyb_unrank_cw

end ShrincsGolfCandidate.S2769.Machine.SgNatFts
