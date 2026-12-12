import ShrincsGolfCandidate.Match.Machine.TreeLeafBlocks

/-! # Lane T1: entry, leaf hash and exit of `ht_leaf` -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine

open ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000

def lfP2 : List (BitVec 32) := (leafC0.drop 0).take 10
def lfZ2 : List (BitVec 32) := (leafC0.drop 13).take 4
shrincs_block lfP2Sym := symRun {} lfP2 0x1000#64 30
shrincs_block lfZ2Sym := symRun {} lfZ2 0x1000#64 30
def lfN : List (BitVec 32) := (leafC4.drop 8).take 1
def lfR : List (BitVec 32) := (leafC5.drop 0).take 8
shrincs_block lfNSym := symRun {} lfN 0x1000#64 30
shrincs_block lfRSym := symRun {} lfR 0x1000#64 30

private theorem zeroLoop_safe {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_zeroLoop)
    (lo hi : Nat) (hlo8 : lo % 8 = 0) (hhi8 : hi % 8 = 0) (hle : lo < hi) (hhiM : hi ≤ VM_LO) :
    ∀ (cnt : Nat) (cur : Nat) (_hcur8 : cur % 8 = 0) (_hlo_cur : lo ≤ cur)
      (_hcnt : cur + 8 * (cnt + 1) = hi) (s : MachineState),
      s.pc = base →
      s.getReg .x5 = BitVec.ofNat 64 cur →
      s.getReg .x6 = BitVec.ofNat 64 hi →
      ∃ t : MachineState,
        SafeSteps image s (3 * (cnt + 1)) (3 * (cnt + 1)) t ∧
        t.pc = base + 12#64 ∧
        RegsPreserved [.x5] s t ∧
        (∀ j, cur ≤ j → j < hi → j % 8 = 0 → t.getMem (BitVec.ofNat 64 j) = 0#64) ∧
        MemEqOutside [(cur, hi)] s t := by
  have hvl : VM_LO = 0xe00000 := rfl
  intro cnt
  induction cnt with
  | zero =>
    intro cur hcur8 hlo_cur hcnt s hpc hx5 hx6
    have hobl : zeroLoopSym.res.obligsSafe s := by
      simp only [Result.obligsSafe, zeroLoopSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx5, BitVec.add_zero, and_true]
      exact safeAccessValid_of_accessValid (accessValid_of_nat (BitVec.ofNat 64 cur) 8
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES VM_LO at *; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hcur8)) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    have hst := symRun_safe_reloc zeroLoopSym rfl hcode s hpc hobl
    set u := zeroLoopSym.res.st.toState s (zeroLoopSym.res.pc.eval s + (base - 0x1000#64)) with hu
    have hadd8 : BitVec.ofNat 64 cur + 8#64 = BitVec.ofNat 64 hi := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hultF : (BitVec.ofNat 64 hi).ult (BitVec.ofNat 64 hi) = false := by simp [BitVec.ult]
    refine ⟨u, SafeSteps.of_eq hst (by simp [zeroLoopSym.res]) (by simp [zeroLoopSym.res]), ?_, SymState.regsPreserved rfl s _, ?_, ?_⟩
    · simp only [hu, SymState.toState_pc, zeroLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, hadd8, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    · intro j hj1 hj2 hj8; obtain rfl : j = cur := by omega
      simp [hu, SymState.toState_getMem, zeroLoopSym.res, memEval, Addr.eval, E.eval, hx5]
    · exact SymState.memEqOutside s _ fun kv hkv a ha => by
        have h0 := ha (cur, hi) (List.mem_singleton.mpr rfl)
        simp only [zeroLoopSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        subst hkv; rintro rfl; simp only [Addr.eval, E.eval, hx5, BitVec.add_zero] at h0; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
  | succ cnt ih =>
    intro cur hcur8 hlo_cur hcnt s hpc hx5 hx6
    have hobl : zeroLoopSym.res.obligsSafe s := by
      simp only [Result.obligsSafe, zeroLoopSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx5, BitVec.add_zero, and_true]
      exact safeAccessValid_of_accessValid (accessValid_of_nat (BitVec.ofNat 64 cur) 8
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES VM_LO at *; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hcur8)) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    have hst := symRun_safe_reloc zeroLoopSym rfl hcode s hpc hobl
    set u := zeroLoopSym.res.st.toState s (zeroLoopSym.res.pc.eval s + (base - 0x1000#64)) with hu
    have hadd8 : BitVec.ofNat 64 cur + 8#64 = BitVec.ofNat 64 (cur + 8) := by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    have hultT : (BitVec.ofNat 64 (cur + 8)).ult (BitVec.ofNat 64 hi) = true := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : cur + 8 < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : hi < 2 ^ 64), decide_eq_true_eq]; omega
    have hupc : u.pc = base := by
      simp only [hu, SymState.toState_pc, zeroLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, hadd8, hultT, ↓reduceIte]
      have h : (0x1000#64 : Word) + (base - 0x1000#64) = base + 0#64 := bv_reloc_eq base 0x1000#64 0#64 rfl; simpa using h
    have hu5 : u.getReg .x5 = BitVec.ofNat 64 (cur + 8) := by simp only [hu, SymState.toState_getReg, zeroLoopSym.res, RegFile.get, E.eval, BinOp.eval, hx5, hadd8]
    have hreg1 : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
    have hu6 : u.getReg .x6 = BitVec.ofNat 64 hi := (hreg1 .x6 (by decide)).trans hx6
    have huCur : u.getMem (BitVec.ofNat 64 cur) = 0#64 := by simp [hu, SymState.toState_getMem, zeroLoopSym.res, memEval, Addr.eval, E.eval, hx5]
    have hmem1 : MemEqOutside [(cur, cur + 8)] s u := SymState.memEqOutside s _ fun kv hkv a ha => by
      have h0 := ha (cur, cur + 8) (List.mem_singleton.mpr rfl)
      simp only [zeroLoopSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; rintro rfl; simp only [Addr.eval, E.eval, hx5, BitVec.add_zero] at h0; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
    obtain ⟨t, hst2, htpc, hreg2, htzero, hmem2⟩ := ih (cur + 8) (by omega) (by omega) (by omega) u hupc hu5 hu6
    refine ⟨t, SafeSteps.of_eq (hst.trans hst2) (by simp [zeroLoopSym.res]; omega) (by simp [zeroLoopSym.res]; omega), htpc,
      fun r hr => (hreg2 r hr).trans (hreg1 r hr), ?_, ?_⟩
    · intro j hj1 hj2 hj8
      by_cases hje : j = cur
      · subst hje; rw [hmem2 _ (fun r hr => by rw [List.mem_singleton.mp hr]; left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega), huCur]
      · exact htzero j (by omega) hj2 hj8
    · intro a ha; have ha' := ha (cur, hi) (List.mem_singleton.mpr rfl)
      rw [hmem2 a (fun r hr => by rw [List.mem_singleton.mp hr]; dsimp only at ha' ⊢; omega),
        hmem1 a (fun r hr => by rw [List.mem_singleton.mp hr]; dsimp only at ha' ⊢; omega)]

section
variable {T : TreeEnt} (hT : TreeAt hybridSignImage T) {F l tree lf sv : Nat} {cb : Word}
include hT

theorem lfP_spec (s : MachineState) (hpc : s.pc = T.leaf_in) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128))
    (hgp : s.getReg .x3 = 0x1000#64)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    ∃ t k, k ≤ 176 ∧ SafeSteps coldSignImage s k k t ∧ t.pc = T.ht_leaf + 0x70#64 ∧ RegsPreserved (leafAll ++ [.x23, .x25, .x26]) s t ∧ MemEqOutside [(0x1600, 0x1780), (F, F + 104)] s t ∧
      LeafRegs t F l tree lf sv cb 0 ∧ t.getReg .x24 = 0#64 ∧ Saved leafSave F s t ∧ Saved (lxL T.lx) F s t ∧
      ∀ n, 0x1600 ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64 := by
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hFlo20 : 0x200000 ≤ F := by dsimp only [VM_HI] at hFlo; omega
  -- [yG] the frame (cold VM shared save block)
  obtain ⟨t0, n0, hn0, st0, pc0, sp0, rg0, mu0, sv0, sx0⟩ := hT.lpro s F hpc hsp hF8 hFlo hFhi
  have r0 : RegsPreserved (leafAll ++ [.x23, .x25, .x26]) s t0 := fun r hr =>
    rg0 r (by rintro rfl; exact hr (by decide)) (by rintro rfl; exact hr (by decide))
  -- register moves and the bounds of the zero loop
  have st1 := symRun_safe_reloc lfP2Sym rfl (piece (off' := 0x2c#64) hT.ht_leaf_s0 0 10 (by decide) rfl) t0 pc0
    (by simp [Result.obligsSafe, lfP2Sym.res, Oblig.allSafe])
  generalize hq : lfP2Sym.res.pc.eval t0 + (T.ht_leaf + 0x2c#64 - 0x1000#64) = q at st1
  have p1 : q = T.ht_leaf + 0x54#64 := hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfP2Sym.res, E.eval]))
  have r1' : RegsPreserved [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x24] t0 (lfP2Sym.res.st.toState t0 q) :=
    SymState.regsPreserved rfl t0 _
  have r1 : RegsPreserved (leafAll ++ [.x23, .x25, .x26]) s (lfP2Sym.res.st.toState t0 q) := r0.trans r1' (fun _ h => h) (by decide)
  have mq : ∀ a, (lfP2Sym.res.st.toState t0 q).getMem a = t0.getMem a := SymState.memEq_of_nil rfl t0 q
  have m1 : MemEqOutside [(F, F + 104)] s (lfP2Sym.res.st.toState t0 q) := fun a ha => (mq a).trans (mu0 a ha)
  have v1 : (lfP2Sym.res.st.toState t0 q).getReg .x2 = BitVec.ofNat 64 F := (r1' .x2 (by decide)).trans sp0
  have v3 : (lfP2Sym.res.st.toState t0 q).getReg .x3 = 0x1000#64 := (r1' .x3 (by decide)).trans ((rg0 .x3 (by decide) (by decide)).trans hgp)
  have sv1 : Saved leafSave F s (lfP2Sym.res.st.toState t0 q) := fun p hp => (mq _).trans (sv0 p hp)
  have sx1 : Saved (lxL T.lx) F s (lfP2Sym.res.st.toState t0 q) := fun p hp => (mq _).trans (sx0 p hp)
  have k0 : ∀ r, r ≠ .x2 → r ≠ .x29 → t0.getReg r = s.getReg r := rg0
  have t0_gp : t0.getReg .x3 = 0x1000#64 := (k0 .x3 (by decide) (by decide)).trans hgp
  have w1 : (lfP2Sym.res.st.toState t0 q).getReg .x8 = s.getReg .x10 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x9 = s.getReg .x11 ∧
      (lfP2Sym.res.st.toState t0 q).getReg .x18 = s.getReg .x12 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x19 = s.getReg .x13 ∧
      (lfP2Sym.res.st.toState t0 q).getReg .x20 = s.getReg .x14 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x21 = s.getReg .x15 ∧
      (lfP2Sym.res.st.toState t0 q).getReg .x22 = s.getReg .x16 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x24 = 0#64 ∧
      (lfP2Sym.res.st.toState t0 q).getReg .x5 = BitVec.ofNat 64 0x1600 ∧ (lfP2Sym.res.st.toState t0 q).getReg .x6 = BitVec.ofNat 64 0x1780 :=
    ⟨(show _ = t0.getReg .x10 from rfl).trans (k0 _ (by decide) (by decide)), (show _ = t0.getReg .x11 from rfl).trans (k0 _ (by decide) (by decide)),
      (show _ = t0.getReg .x12 from rfl).trans (k0 _ (by decide) (by decide)), (show _ = t0.getReg .x13 from rfl).trans (k0 _ (by decide) (by decide)),
      (show _ = t0.getReg .x14 from rfl).trans (k0 _ (by decide) (by decide)), (show _ = t0.getReg .x15 from rfl).trans (k0 _ (by decide) (by decide)),
      (show _ = t0.getReg .x16 from rfl).trans (k0 _ (by decide) (by decide)), rfl,
      by simp only [SymState.toState_getReg, lfP2Sym.res, RegFile.get, E.eval, BinOp.eval, t0_gp]; rfl,
      by simp only [SymState.toState_getReg, lfP2Sym.res, RegFile.get, E.eval, BinOp.eval, t0_gp]; rfl⟩
  have pc1 : (lfP2Sym.res.st.toState t0 q).pc = T.ht_leaf + 0x54#64 := p1
  have st1' : SafeSteps coldSignImage t0 10 10 (lfP2Sym.res.st.toState t0 q) := st1
  clear st1 hq
  generalize lfP2Sym.res.st.toState t0 q = t1 at *
  obtain ⟨w8, w9, w18, w19, w20, w21, w22, w24, w5, w6⟩ := w1
  -- zero loop
  have hz : CodeAt coldSignImage (T.ht_leaf + 0x54#64) CODE_zeroLoop := piece (off' := 0x54#64) hT.ht_leaf_s0 10 3 (by decide) rfl
  obtain ⟨t2, st2, pc2, r2, z2, m2⟩ := zeroLoop_safe hz 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide)
    47 0x1600 (by decide) le_rfl (by decide) t1 pc1 w5 w6
  have st3 := symRun_safe_reloc lfZ2Sym rfl (piece (off' := 0x60#64) hT.ht_leaf_s0 13 4 (by decide) rfl) t2 (by rw [pc2, BitVec.add_assoc]; rfl)
    (by simp [Result.obligsSafe, lfZ2Sym.res, Oblig.allSafe])
  generalize hq : lfZ2Sym.res.pc.eval t2 + (T.ht_leaf + 0x60#64 - 0x1000#64) = q3 at st3
  have r3 : RegsPreserved [.x5, .x23, .x27] t2 (lfZ2Sym.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 := SymState.memEq_of_nil (st := lfZ2Sym.res.st) rfl t2 q3
  have k : ∀ r, r ∉ [Reg.x27, .x23, .x5] → (lfZ2Sym.res.st.toState t2 q3).getReg r = t1.getReg r := fun r hr =>
    (r3 r (fun h => hr (by simp_all))).trans (r2 r (fun h => hr (by simp_all)))
  have t2_8 : t2.getReg .x8 = BitVec.ofNat 64 l := (r2 .x8 (by decide)).trans (w8.trans ha0)
  have t2_18 : t2.getReg .x18 = BitVec.ofNat 64 lf := (r2 .x18 (by decide)).trans (w18.trans ha2)
  have w23 : (lfZ2Sym.res.st.toState t2 q3).getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := by
    simp only [SymState.toState_getReg, lfZ2Sym.res, RegFile.get, E.eval, BinOp.eval, t2_8, t2_18]; rfl
  refine ⟨_, n0 + 158, by omega, SafeSteps.of_eq ((st0.trans (st1'.trans st2)).trans st3) (by simp [lfZ2Sym.res] <;> omega) (by simp [lfZ2Sym.res] <;> omega),
    hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfZ2Sym.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide), fun a ha => ?_,
    ⟨(k _ (by decide)).trans v1, (k _ (by decide)).trans v3, (k _ (by decide)).trans (w8.trans ha0), (k _ (by decide)).trans (w9.trans ha1), (k _ (by decide)).trans (w18.trans ha2),
      (k _ (by decide)).trans (w19.trans ha3), (k _ (by decide)).trans (w20.trans ha4), (k _ (by decide)).trans (w21.trans ha5),
      (k _ (by decide)).trans (w22.trans ha6), w23, rfl⟩, (k _ (by decide)).trans w24,
    (sv1.keep m2 (by decide) (by omega) (by simp only [List.forall_mem_singleton]; omega) (by decide)).keep (rs := []) (fun a _ => m3 a) (by decide) (by omega)
      (by simp) (by decide),
    (sx1.keep m2 (fun p hp => by have := (lxL_ok T.lx p hp).2.2; omega) (by omega) (by simp only [List.forall_mem_singleton]; omega)
      (fun p hp => by have := (lxL_ok T.lx p hp).2.2; omega)).keep (rs := []) (fun a _ => m3 a)
      (fun p hp => by have := (lxL_ok T.lx p hp).2.2; omega) (by omega) (by simp) (fun p hp => by have := (lxL_ok T.lx p hp).2.2; omega),
    fun n h1 h2 h3 => (m3 _).trans (z2 n h1 h2 h3)⟩
  rw [m3, m2 a (by intro r hr; exact ha r (by simp_all)), m1 a (by intro r hr; exact ha r (by simp_all))]

/-- `fold_buf` (native escape preserving/returning `s8`), then the header of the leaf hash (cold VM). -/
theorem lfQ_spec (s : MachineState) (hpc : s.pc = T.ht_leaf + 0x110#64) (h : LeafRegs s F l tree lf sv cb (htL l)) (hl : l < 4) (hlf : lf < 4096)
    (hm : Nat) (hhm : hm < 2 ^ 24) (h24 : s.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 hm) :
    HybridSimRun s (pure ()) 330 (fun t _ c =>
      t.pc = T.ht_leaf + 0x138#64 ∧ RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)] s t ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) ∧ t.getReg .x11 = BitVec.ofNat 64 (64 * 1) ∧ t.getReg .x12 = ADDR_HOUT ∧
      t.getMem (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 hm ∧ t.getMem (BitVec.ofNat 64 (0x15d8 + 16 * htL l)) = BitVec.ofNat 64 tree ∧
      Cost c 330 0) := by
  obtain ⟨hL1, hL2, -⟩ := htL_bd hl
  have a1 := symRun_safe_reloc lfNSym rfl (piece (off' := 0x110#64) hT.ht_leaf_s4 8 1 (by decide) rfl) s hpc (by simp [Result.obligsSafe, lfNSym.res, Oblig.allSafe])
  have c1 : lfNSym.res.steps = 1 ∧ lfNSym.res.cycles = 1 := ⟨rfl, rfl⟩
  rw [c1.1, c1.2] at a1
  have p1 : lfNSym.res.pc.eval s + (T.ht_leaf + 0x110#64 - 0x1000#64) = T.ht_leaf + 0x114#64 := bv_reloc_off _ _ _ _ (by simp [lfNSym.res, E.eval])
  rw [p1] at a1
  have r1 : RegsPreserved [.x10] s (lfNSym.res.st.toState s (T.ht_leaf + 0x114#64)) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (lfNSym.res.st.toState s (T.ht_leaf + 0x114#64)).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x1 : (lfNSym.res.st.toState s (T.ht_leaf + 0x114#64)).getReg .x10 = BitVec.ofNat 64 (htL l) := by
    simp only [SymState.toState_getReg, lfNSym.res, RegFile.get, E.eval, BinOp.eval, h.r20, BitVec.add_zero]
  have q1 : (lfNSym.res.st.toState s (T.ht_leaf + 0x114#64)).pc = T.ht_leaf + 0x114#64 := rfl
  generalize lfNSym.res.st.toState s (T.ht_leaf + 0x114#64) = s1 at *
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := safeCall_step hT.ht_leaf_c5 s1 q1
  have hret_al : PC_SG_VM_NATIVE_RET &&& ~~~1#64 = PC_SG_VM_NATIVE_RET := by decide
  have hcall : HybridSimRun s2 (pure ()) (6 + 24) (fun s3 _ c3 =>
      s3.pc = T.ht_leaf + 0x118#64 ∧ s3.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) ∧
      s3.getReg .x24 = BitVec.ofNat 64 hm ∧ RegsPreserved (.x24 :: callerClob) s2 s3 ∧
      (∀ a, s3.getMem a = s2.getMem a) ∧ Cost c3 30 0) := by
    refine HybridSimRun.of_native_s8 (p2 ▸ hT.fold.buf_lt) fun h_nat hp_n h1_n _ h3_n _ hin_n hmem_n => ?_
    obtain ⟨t_nat, st, tx10, tx24, tp, tr, tm⟩ := hT.fold.buf h_nat (htL l) (hp_n.trans p2)
      (h3_n.trans ((r2 _ (by decide)).trans ((r1 _ (by decide)).trans h.r3))) (by omega) hL2
      ((hin_n .x10 (by decide)).trans ((r2 _ (by decide)).trans x1))
    refine (SimRun.of_steps st.toSteps).conseq le_rfl ?_
    rintro t_nat' _ c' ⟨ht_eq, hc_eq⟩ _
    rw [ht_eq, hc_eq]
    refine ⟨by rw [tp, h1_n, hret_al], tr.mono (by decide), fun a _ => tm a,
      by rw [guestAfterNativeS8_pc, ra2, BitVec.add_assoc]; rfl,
      (guestAfterNativeS8_getReg_out s2 t_nat (r := .x10) (Or.inl (by decide))).trans tx10,
      (guestAfterNativeS8_getReg_out s2 t_nat (r := .x24) (Or.inr rfl)).trans (tx24.trans (by rw [hin_n .x24 (by decide), r2 _ (by decide), r1 _ (by decide), h24])),
      guestAfterNativeS8_regsPreserved s2 t_nat (.x24 :: callerClob) (fun r hr => by cases hr with | inl hr => (revert hr; cases r <;> decide) | inr h => subst h; decide),
      fun a => guestAfterNativeS8_memEqOutside s2 h_nat t_nat [] hmem_n (fun b _ => tm b) a (by simp),
      by simp [Cost]⟩
  refine HybridSimRun.steps_run (a1.trans a2) (m := 30 + 28 * 8) (hcall.then_steps_var (M := 8) ?_) (by omega)
  rintro s3 _ c3 ⟨p3, x10, y24, r3, m3, hc3⟩ _
  have R3 : RegsPreserved (.x24 :: callerClob) s s3 := ((r1.trans r2 (by decide) (by decide) : RegsPreserved (.x24 :: callerClob) s s2)).trans r3 (fun _ h => h) (fun _ h => h)
  have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have y3 : s3.getReg .x3 = 0x1000#64 := (R3 _ (by decide)).trans h.r3
  have y9 : s3.getReg .x9 = BitVec.ofNat 64 tree := (R3 _ (by decide)).trans h.r9
  have y23 : s3.getReg .x23 = (BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := (R3 _ (by decide)).trans h.r23
  have e8 : (BitVec.ofNat 64 (0x15d0 + 16 * htL l) + 8#64 : Word) = BitVec.ofNat 64 (0x15d8 + 16 * htL l) := by rw [← BitVec.ofNat_add]; congr 1; omega
  have a4 := symRun_safe_reloc lfRSym rfl (piece (off' := 0x118#64) hT.ht_leaf_s6 0 8 (by decide) rfl) s3 p3 (by
    simp only [Result.obligsSafe, lfRSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]
    oblwSafe)
  have c4 : lfRSym.res.steps = 8 ∧ lfRSym.res.cycles = 8 := ⟨rfl, rfl⟩
  rw [c4.1, c4.2] at a4
  refine ⟨8, 8, _, le_rfl, a4, bv_reloc_off _ _ _ _ (by simp [lfRSym.res, E.eval]), R3.trans (SymState.regsPreserved (clob := callerClob) rfl s3 _) (fun _ h => h) (by decide), fun a ha => ?_,
    rfl, ?_, rfl, by simp only [SymState.toState_getReg, lfRSym.res, RegFile.get, E.eval, BinOp.eval, y3, ADDR_HOUT]; rfl, ?_, ?_, ?_⟩
  · rw [← M3]
    refine SymState.memEqOutside (ranges := [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)]) s3 _ ?_ a ha
    intro kv hkv a ha
    simp only [lfRSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x10, e8, BitVec.add_zero] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, lfRSym.res, RegFile.get, E.eval, x10]
  · rw [← packHdr0_wotsLeaf l lf hm (by omega) hlf hhm, ← y24]
    simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, x10, e8, y23, BitVec.add_zero]
    rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega), if_pos trivial]
    rw [BitVec.or_comm ((BitVec.ofNat 64 l <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) 256#64, ← BitVec.or_assoc, show (40#64 : Word).toNat % 64 = 40 from rfl]
  · simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, y9, x10, e8, BitVec.add_zero]
    memw
  · unfold Cost at hc3 ⊢
    have hb0 : c3.blocks = 0 := by omega
    simp only [ExecCost.add, hb0, Nat.mul_zero, Nat.add_zero] at hc3 ⊢
    omega

end

end ShrincsGolfCandidate.S2769.Machine.TreeT
