import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.TreeAllAt
import ShrincsGolfCandidate.Match.Machine.SgFieldHyb

/-! # Hybrid VM specs for `ht_leaf` and `ht_tree` leaf loop (`SgTreeHyb.lean`) -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (wireFoldLeaf foldChainM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (lfBSym lfCSym lfDSym lfESym lfGSym lfZSym lfXSym leafFrame piece Saved leafSave leafAll layer_cases shl_ofNat below_sp cost_add cost_mono simRun_ghost)
open ShrincsGolfCandidate.S2769.Machine ShrincsGolfCandidate.S2769.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe ShrincsGolfCandidate.S2769.Machine.SgNatWrap
open ShrincsGolfCandidate.S2769.Machine.SgFieldHyb

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

/-! ### Cold helpers and combinators -/

theorem sgLeaf_cold : ∀ i < 109, ColdPC (entSG.ht_leaf + BitVec.ofNat 64 (4 * i)) :=
  coldRangeFast_spec (pc := entSG.ht_leaf) (n := 109) (by decide +kernel)

theorem sgTree_cold : ∀ i < 87, ColdPC (entSG.ht_tree + BitVec.ofNat 64 (4 * i)) :=
  coldRangeFast_spec (pc := entSG.ht_tree) (n := 87) (by decide +kernel)

theorem sgLeaf_cold_off {off : Word} (h : ColdPC (entSG.ht_leaf + off)) : ColdPC (entSG.ht_leaf + off) := h

theorem av8_hi {a : Word} (h8 : a.toNat % 8 = 0) (hlo : VM_HI ≤ a.toNat) (hhi : a.toNat + 8 ≤ MEMORY_BYTES) :
    safeAccessValid a 8 = true := by
  unfold safeAccessValid
  rw [accessValid_of_nat a 8 hhi h8, Bool.true_and, safeWordBool_iff]; exact Or.inr hlo

theorem av8_lo {a : Word} (h8 : a.toNat % 8 = 0) (hhi : a.toNat + 8 ≤ VM_LO) :
    safeAccessValid a 8 = true := by
  unfold safeAccessValid
  have hmb : VM_LO ≤ MEMORY_BYTES := by decide
  rw [accessValid_of_nat a 8 (by omega) h8, Bool.true_and, safeWordBool_iff]; exact Or.inl (by omega)

private theorem av8_nat_lo {n : Nat} (h8 : n % 8 = 0) (hhi : n + 8 ≤ VM_LO) :
    safeAccessValid (BitVec.ofNat 64 n) 8 = true := by
  have hlt : n < 2 ^ 64 := by unfold VM_LO at hhi; omega
  apply av8_lo <;> (rw [bv_ofNat_toNat_of_lt hlt]; omega)

macro "oblw_safe" : tactic => `(tactic| (
  repeat' apply And.intro
  all_goals first
    | trivial
    | solve | (apply av8_nat_lo <;> (try simp only [VM_LO, VM_HI, MEMORY_BYTES] at *; omega))
    | solve | (apply av8_lo <;> (simp only [VM_LO, VM_HI, MEMORY_BYTES, ADDR_WOTS_DIGS] at *; (first | rw [bv_ofNat_toNat_of_lt (by omega)] | natw); omega))
    | solve | (apply av8_hi <;> (simp only [VM_LO, VM_HI, MEMORY_BYTES] at *; (first | rw [bv_ofNat_toNat_of_lt (by omega)] | natw); omega))
    | solve | (intro hne; have hto := congrArg BitVec.toNat hne; simp only [VM_LO, VM_HI, MEMORY_BYTES] at *; natw at hto; omega)))

theorem call_step_cold {pc target : Word} (h : CallAt signImage pc target) (hc : ColdPC pc)
    (s : MachineState) (hp : s.pc = pc) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = target ∧ t.getReg .x1 &&& ~~~1#64 = pc + 4#64 ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w, off, hc_at, hdec, htgt⟩ := h
  have hf : fetch signImage s = some (.base (.JAL .x1 off)) := by
    have h0 : CodeAt.fetch_at hc_at 0 w rfl s (by rw [hp, BitVec.add_zero]) = _ := rfl
    rw [CodeAt.fetch_at hc_at 0 w rfl s (by rw [hp, BitVec.add_zero]), hdec]
  have st := PSteps.of_jal (P := ColdPC) hf (hp ▸ hc)
  have hpc4_ev : (pc + 4#64).toNat % 2 = 0 := by
    have hev := hc.unpack.2.1
    rw [BitVec.toNat_add, show (4#64 : Word).toNat = 4 from rfl]
    omega
  refine ⟨_, st, ?_, ?_, fun r hr => ?_, fun a => rfl⟩
  · change s.pc + signExtend21 off = target; rw [hp]; exact htgt
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hp]
    exact bv_and_not_one_of_even hpc4_ev
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro he; exact hr (by simp [he]))]

theorem zeroLoop_cold {base : Word} (hcode : CodeAt signImage base CODE_zeroLoop)
    (hcold : ∀ j < 3, ColdPC (base + BitVec.ofNat 64 (4 * j)))
    (lo hi : Nat) (hlo8 : lo % 8 = 0) (hhi8 : hi % 8 = 0) (hle : lo < hi) (hhiM : hi ≤ VM_LO) :
    ∀ (cnt : Nat) (cur : Nat) (_hcur8 : cur % 8 = 0) (_hlo_cur : lo ≤ cur)
      (_hcnt : cur + 8 * (cnt + 1) = hi) (s : MachineState),
      s.pc = base → s.getReg .x5 = BitVec.ofNat 64 cur → s.getReg .x6 = BitVec.ofNat 64 hi →
      ∃ t : MachineState, ColdSteps s (3 * (cnt + 1)) (3 * (cnt + 1)) t ∧
        t.pc = base + 12#64 ∧ RegsPreserved [.x5] s t ∧
        (∀ j, cur ≤ j → j < hi → j % 8 = 0 → t.getMem (BitVec.ofNat 64 j) = 0#64) ∧
        MemEqOutside [(cur, hi)] s t := by
  have hVM : VM_LO = 0xfd0000 := rfl
  intro cnt
  induction cnt with
  | zero =>
    intro cur hcur8 hlo_cur hcnt s hpc hx5 hx6
    have hobl : zeroLoopSym.res.obligsSafe s := by
      simp only [Result.obligsSafe, zeroLoopSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx5, BitVec.add_zero, and_true]
      exact av8_lo (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hcur8) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have hst := symRun_psteps_reloc zeroLoopSym (by decide) hcode hcold s hpc hobl (by decide)
    set u := zeroLoopSym.res.st.toState s (zeroLoopSym.res.pc.eval s + (base - 0x1000#64)) with hu
    have hadd8 : BitVec.ofNat 64 cur + 8#64 = BitVec.ofNat 64 hi := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add, show cur + 8 = hi by omega]
    have hultF : (BitVec.ofNat 64 hi).ult (BitVec.ofNat 64 hi) = false := by
      rw [bv_ult_eq]; simp
    refine ⟨u, PSteps.of_eq hst (by simp [zeroLoopSym.res]) (by simp [zeroLoopSym.res]), ?_, SymState.regsPreserved (by decide) s _, ?_, ?_⟩
    · simp only [hu, SymState.toState_pc, zeroLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, hadd8, hultF, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base 0x100c#64 12#64 (by decide)
    · intro j hj1 hj2 hj8
      have hjeq : j = cur := by omega
      subst hjeq
      simp [hu, SymState.toState_getMem, zeroLoopSym.res, memEval, Addr.eval, E.eval, hx5, BitVec.add_zero]
    · apply SymState.memEqOutside s _; intro kv hkv a ha
      simp only [zeroLoopSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; rcases hkv with rfl
      simp only [Addr.eval, E.eval, hx5, BitVec.add_zero]; rintro rfl
      have := ha (cur, hi) List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega
  | succ cnt ih =>
    intro cur hcur8 hlo_cur hcnt s hpc hx5 hx6
    have hobl : zeroLoopSym.res.obligsSafe s := by
      simp only [Result.obligsSafe, zeroLoopSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx5, BitVec.add_zero, and_true]
      exact av8_lo (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hcur8) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have hst := symRun_psteps_reloc zeroLoopSym (by decide) hcode hcold s hpc hobl (by decide)
    set u := zeroLoopSym.res.st.toState s (zeroLoopSym.res.pc.eval s + (base - 0x1000#64)) with hu
    have hadd8 : BitVec.ofNat 64 cur + 8#64 = BitVec.ofNat 64 (cur + 8) := bv_ofNat_add cur 8
    have hultT : (BitVec.ofNat 64 (cur + 8)).ult (BitVec.ofNat 64 hi) = true := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; simp; omega
    have hpc1 : u.pc = base := by
      simp only [hu, SymState.toState_pc, zeroLoopSym.res, E.eval, BinOp.eval, CmpOp.eval, hx5, hx6, hadd8, hultT, ↓reduceIte]
      exact (bv_reloc_eq base 0x1000#64 0#64 (by decide)).trans (BitVec.add_zero _)
    have hreg1 : RegsPreserved [.x5] s u := SymState.regsPreserved (by decide) s _
    have hmem1 : MemEqOutside [(cur, cur + 8)] s u := by
      apply SymState.memEqOutside s _; intro kv hkv a ha
      simp only [zeroLoopSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; rcases hkv with rfl
      simp only [Addr.eval, E.eval, hx5, BitVec.add_zero]; rintro rfl
      have := ha (cur, cur + 8) List.mem_cons_self; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp only at this; omega
    obtain ⟨t, hstT, hpcT, hregT, hzT, hmemT⟩ := ih (cur + 8) (by omega) (by omega) (by omega) u hpc1
      (by simp [hu, zeroLoopSym.res, RegFile.get, E.eval, BinOp.eval, hx5, hadd8]) (by rw [hreg1 .x6 (by decide), hx6])
    refine ⟨t, PSteps.of_eq (hst.trans hstT) (by simp [zeroLoopSym.res]; omega) (by simp [zeroLoopSym.res]; omega),
      hpcT, hreg1.trans hregT (fun _ h => h) (fun _ h => h), ?_, ?_⟩
    · intro j hj1 hj2 hj8
      by_cases hjc : j = cur
      · subst hjc
        rw [hmemT _ (fun r hr => by
          rw [List.mem_singleton.mp hr, bv_ofNat_toNat_of_lt (by omega)]; left; omega)]
        simp [hu, SymState.toState_getMem, zeroLoopSym.res, memEval, Addr.eval, E.eval, hx5, BitVec.add_zero]
      · exact hzT j (by omega) hj2 hj8
    · intro a ha
      have ha' := ha (cur, hi) List.mem_cons_self; simp only at ha'
      rw [hmemT a (fun r hr => by rw [List.mem_singleton.mp hr]; omega),
          hmem1 a (fun r hr => by rw [List.mem_singleton.mp hr]; omega)]

theorem hybRun_ghost {s : MachineState} {α γ : Type} (g0 : γ) {y : OracleComp HashSpec (α × γ)} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} (h : HybRun s (Prod.fst <$> y) m P) : HybRun s y m (fun t x c => P t x.1 c) :=
  fun hs hm => (simRun_ghost g0 (h hs hm)).conseq le_rfl fun _ _ _ ⟨g', hm', hp⟩ _ => ⟨g', hm', hp⟩

theorem hyb_seqM_run {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop}
    {n m K B : Nat} (step : ∀ i xs s, i < n → I i xs s → HybRun s (f i) m (fun t x c => I (i + 1) (xs ++ [x]) t ∧ Cost c K B)) :
    ∀ k i xs s, i + k ≤ n → I i xs s → HybRun s (seqM f k i) (k * m) (fun t ys c => I (i + k) (xs ++ ys) t ∧ Cost c (k * K) (k * B)) := by
  intro k
  induction k with
  | zero =>
    intro i xs s _ hi
    exact (HybRun.ret []).conseq (by omega) (by rintro t ys c ⟨rfl, rfl, hc⟩ _; simpa [hc, Cost] using hi)
  | succ k ih =>
    intro i xs s hik hi
    rw [seqM]
    have hb := (step i xs s (by omega) hi).bind (ideal₂ := fun x => (x :: ·) <$> seqM f k (i + 1)) (m₂ := k * m)
      (P₂ := fun _ x c1 u zs c2 => I (i + (k + 1)) (xs ++ zs) u ∧ Cost (c1.add c2) ((k + 1) * K) ((k + 1) * B)) (by
      rintro t x c1 ⟨hI, hc1⟩ _
      have h2 := (ih (i + 1) (xs ++ [x]) t (by omega) hI).map (x :: ·)
      refine h2.conseq le_rfl ?_
      rintro u zs c2 ⟨ys, ⟨hI2, hc2⟩, rfl⟩ _
      rw [List.append_assoc, List.singleton_append, show i + 1 + k = i + (k + 1) by omega] at hI2
      exact ⟨hI2, cost_mono (cost_add hc1 hc2) (by rw [Nat.add_mul, Nat.one_mul]; omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)⟩)
    rw [show (f i >>= fun x => seqM f k (i + 1) >>= fun xs => pure (x :: xs)) = (f i >>= fun x => (x :: ·) <$> seqM f k (i + 1)) by
      refine bind_congr fun x => ?_; rw [map_eq_bind_pure_comp]; rfl]
    exact hb.conseq (by rw [Nat.add_mul, Nat.one_mul]; omega) (by rintro u zs c ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

theorem hyb_seqM_run_first {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop}
    {n m K B m0 K0 : Nat} (step : ∀ i xs s, i < n → I i xs s → HybRun s (f i) m (fun t x c => I (i + 1) (xs ++ [x]) t ∧ Cost c K B))
    (k i : Nat) (xs : List α) (s : MachineState) (hik : i + k + 1 ≤ n)
    (first : HybRun s (f i) m0 (fun t x c => I (i + 1) (xs ++ [x]) t ∧ Cost c K0 B)) :
    HybRun s (seqM f (k + 1) i) (m0 + k * m) (fun t ys c => I (i + k + 1) (xs ++ ys) t ∧ Cost c (K0 + k * K) ((k + 1) * B)) := by
  rw [seqM]
  have hb := first.bind (ideal₂ := fun x => (x :: ·) <$> seqM f k (i + 1)) (m₂ := k * m)
    (P₂ := fun _ x c1 u zs c2 => I (i + k + 1) (xs ++ zs) u ∧ Cost (c1.add c2) (K0 + k * K) ((k + 1) * B)) (by
    rintro t x c1 ⟨hI, hc1⟩ _
    have h2 := (hyb_seqM_run step k (i + 1) (xs ++ [x]) t (by omega) hI).map (x :: ·)
    refine h2.conseq le_rfl ?_
    rintro u zs c2 ⟨ys, ⟨hI2, hc2⟩, rfl⟩ _
    rw [List.append_assoc, List.singleton_append, show i + 1 + k = i + k + 1 by omega] at hI2
    exact ⟨hI2, cost_mono (cost_add hc1 hc2) (by omega) (by rw [Nat.add_mul, Nat.one_mul]; omega)⟩)
  rw [show (f i >>= fun x => seqM f k (i + 1) >>= fun xs => pure (x :: xs)) = (f i >>= fun x => (x :: ·) <$> seqM f k (i + 1)) by
    refine bind_congr fun x => ?_; rw [map_eq_bind_pure_comp]; rfl]
  exact hb.conseq (by omega) (by rintro u zs c ⟨_, _, _, _, _, _, h, _, rfl⟩ _; exact h)

/-! ### Cold blocks of `ht_leaf` -/

theorem lfA_cold {F l tree lf sv : Nat} {cb : Word} {c : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x68#64) (h : LeafRegs s F l tree lf sv cb c) (hlf : lf < 4096) (hc : c < 22) :
    ∃ t, ColdSteps s 7 13 t ∧ t.pc = entSG.ht_leaf + 0x84#64 ∧ RegsPreserved callerClob s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 (L_MAX * (lf % 12) + c + 1) ∧ t.getReg .x11 = cb := by
  refine ⟨_, symRun_cold_reloc lfArgSym rfl (piece (off' := 0x68#64) treeAt_SG.ht_leaf_s0 26 7 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, lfArgSym.res, Oblig.allSafe]),
    bv_reloc_off _ _ _ _ (by simp [lfArgSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, h.r22⟩
  simp only [SymState.toState_getReg, lfArgSym.res, RegFile.get, E.eval, BinOp.eval, h.r18, h.r27]
  have e : rv64_remu (BitVec.ofNat 64 lf) 12#64 = BitVec.ofNat 64 (lf % 12) :=
    rv64_remu_ofNat lf 12 (by omega) (by decide) (by decide)
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, L_MAX]
  omega

theorem lfB_cold {F l tree lf sv : Nat} {cb : Word} {c : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x88#64) (h : LeafRegs s F l tree lf sv cb c) (hl : l < 4) (hlf : lf < 4096) (hc : c < 22)
    (hsv : sv < 2 ^ 64) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = entSG.ht_leaf + (if sv = 0 then 0x104#64 else 0xa0#64) ∧ RegsPreserved [.x5, .x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
  refine ⟨_, symRun_cold_reloc lfBSym rfl (piece (off' := 0x88#64) treeAt_SG.ht_leaf_s1 0 6 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, lfBSym.res, Oblig.allSafe]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [SymState.toState_pc, lfBSym.res, E.eval, CmpOp.eval, h.r19]
    by_cases h0 : sv = 0
    · subst h0; exact bv_reloc_off _ _ _ _ rfl
    · have : (BitVec.ofNat 64 sv == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro e; have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat] at this; simp at this; omega
      simp only [this, h0, if_false, Bool.false_eq_true]
      exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, lfBSym.res, RegFile.get, E.eval, BinOp.eval, h.r8, h.r18, h.r27]
    exact packHdr0_fHt l lf c (by omega) hlf (by omega)

theorem lfC_cold {F l tree lf sv : Nat} {cb : Word} {c : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0xa0#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < 22)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (d : Nat) (hd : d ≤ htW l - 1) (hw : htW l ≤ 55)
    (hdig : s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 d) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = entSG.ht_leaf + 0xd0#64 ∧ RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside [(F + 104, F + 128)] s t ∧ t.getReg .x14 = BitVec.ofNat 64 tree ∧ t.getReg .x15 = BitVec.ofNat 64 0 ∧
      t.getReg .x16 = BitVec.ofNat 64 (htW l - 1 - d) ∧ t.getReg .x17 = 0#64 ∧ t.getMem (BitVec.ofNat 64 (F + 104)) = s.getReg .x13 ∧
      t.getMem (BitVec.ofNat 64 (F + 112)) = BitVec.ofNat 64 d ∧ t.getMem (BitVec.ofNat 64 (F + 120)) = BitVec.ofNat 64 (htW l - 1 - d) := by
  have e1 : (BitVec.ofNat 64 c <<< 3 + 4704#64 : Word) = ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c]; rfl
  have e2 : (BitVec.ofNat 64 (htW l - 1) - BitVec.ofNat 64 d : Word) = BitVec.ofNat 64 (htW l - 1 - d) := (bv_ofNat_sub hd (by omega))
  have hs : (3#64 : Word).toNat % 64 = 3 := rfl
  have hvm : VM_HI = 0xfe0000 := rfl
  refine ⟨_, symRun_cold_reloc lfCSym rfl (piece (off' := 0xa0#64) treeAt_SG.ht_leaf_s1 6 12 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [lfCSym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, h.r9, rfl, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [Result.obligsSafe, lfCSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h.r2, h.r27, hs, e1, ADDR_WOTS_DIGS]
    unfold MEMORY_BYTES at hFhi
    oblw_safe
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfCSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    unfold MEMORY_BYTES at hFhi
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, h.r2] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, lfCSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, h.r27, hs, e1, hdig, e2]
  all_goals
    simp only [SymState.toState_getMem, lfCSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r2, h.r21, h.r27, hs, e1, hdig, e2]
    memw

theorem lfD_cold {F l tree lf sv : Nat} {cb : Word} {c : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0xd4#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < 22)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x4000) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = entSG.ht_leaf + 0xfc#64 ∧ RegsPreserved [.x5, .x6, .x13, .x14, .x15, .x16, .x17] s t ∧
      MemEqOutside [(sv + 32 * c, sv + 32 * c + 32)] s t ∧ t.getReg .x13 = s.getMem (BitVec.ofNat 64 (F + 104)) ∧ t.getReg .x14 = BitVec.ofNat 64 tree ∧
      t.getReg .x15 = s.getMem (BitVec.ofNat 64 (F + 120)) ∧ t.getReg .x16 = s.getMem (BitVec.ofNat 64 (F + 112)) ∧ t.getReg .x17 = 0#64 ∧
      t.getMem (BitVec.ofNat 64 (sv + 32 * c)) = s.getReg .x10 ∧ t.getMem (BitVec.ofNat 64 (sv + 32 * c) + 8#64) = s.getReg .x11 ∧
      t.getMem (BitVec.ofNat 64 (sv + 32 * c) + 16#64) = s.getReg .x12 := by
  have e1 : (BitVec.ofNat 64 sv + BitVec.ofNat 64 c <<< 5 : Word) = BitVec.ofNat 64 (sv + 32 * c) := by
    rw [shl_ofNat, ← BitVec.ofNat_add, Nat.mul_comm c]; rfl
  have hs : (5#64 : Word).toNat % 64 = 5 := rfl
  have hvm : VM_HI = 0xfe0000 := rfl
  refine ⟨_, symRun_cold_reloc lfDSym rfl treeAt_SG.ht_leaf_s2 s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [lfDSym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, ?_, h.r9, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp only [Result.obligsSafe, lfDSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h.r2, h.r27, h.r19, hs, e1]
    unfold MEMORY_BYTES at hFhi
    oblw_safe
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfDSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r19, h.r27, hs, e1] <;> rintro rfl <;> natw at ha' <;> omega
  all_goals simp only [SymState.toState_getReg, SymState.toState_getMem, lfDSym.res, RegFile.get, memEval, Addr.eval, E.eval, BinOp.eval, h.r2,
    h.r19, h.r27, hs, e1, BitVec.ofNat_add, BitVec.add_zero]
  all_goals memw

theorem lfE_cold (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x100#64) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = entSG.ht_leaf + 0x118#64 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, symRun_cold_reloc lfESym rfl (piece (off' := 0x100#64) treeAt_SG.ht_leaf_s3 0 1 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, lfESym.res, Oblig.allSafe]),
    bv_reloc_off _ _ _ _ (by simp [lfESym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem lfG_cold {F l tree lf sv : Nat} {cb : Word} {c : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x104#64) (h : LeafRegs s F l tree lf sv cb c) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = entSG.ht_leaf + 0x114#64 ∧ RegsPreserved [.x14, .x15, .x16, .x17] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x14 = BitVec.ofNat 64 tree ∧ t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x17 = 0#64 :=
  ⟨_, symRun_cold_reloc lfGSym rfl (piece (off' := 0x104#64) treeAt_SG.ht_leaf_s3 1 4 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, lfGSym.res, Oblig.allSafe]),
    bv_reloc_off _ _ _ _ (by simp [lfGSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r9, rfl, h.r21, rfl⟩

theorem lfH_cold {F l tree lf sv : Nat} {cb : Word} {c : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x118#64) (h : LeafRegs s F l tree lf sv cb c) (hc : c < htL l) (hL : htL l ≤ 22) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = entSG.ht_leaf + (if c + 1 < htL l then 0x68#64 else 0x140#64) ∧ RegsPreserved [.x5, .x6, .x24, .x27] s t ∧
      MemEqOutside [(0x1610 + 16 * c, 0x1620 + 16 * c)] s t ∧ t.getReg .x27 = BitVec.ofNat 64 (c + 1) ∧
      t.getReg .x24 = s.getReg .x24 ||| (s.getReg .x12 <<< c) ∧
      t.getMem (BitVec.ofNat 64 (0x1610 + 16 * c)) = s.getReg .x10 ∧ t.getMem (BitVec.ofNat 64 (0x1618 + 16 * c)) = s.getReg .x11 := by
  have e1 : (BitVec.ofNat 64 c <<< 4 + 5648#64 : Word) = BitVec.ofNat 64 (0x1610 + 16 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c, BitVec.ofNat_add]; rfl
  have e2 : (BitVec.ofNat 64 c <<< 4 + 5656#64 : Word) = BitVec.ofNat 64 (0x1618 + 16 * c) := by
    rw [shl_ofNat, BitVec.add_comm, Nat.mul_comm c, BitVec.ofNat_add]; rfl
  have e3 : (BitVec.ofNat 64 c).toNat % 64 = c := by rw [BitVec.toNat_ofNat]; omega
  have e4 : (BitVec.ofNat 64 c + 1#64 : Word) = BitVec.ofNat 64 (c + 1) := (BitVec.ofNat_add _ _).symm
  have hs : (4#64 : Word).toNat % 64 = 4 := rfl
  refine ⟨_, symRun_cold_reloc lfNextSym rfl (piece (off' := 0x118#64) treeAt_SG.ht_leaf_s4 0 10 (by decide) rfl) s hpc ?_,
    ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligsSafe, lfNextSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2]
    exact ⟨av8_nat_lo (by omega) (by unfold VM_LO; omega), av8_nat_lo (by omega) (by unfold VM_LO; omega)⟩
  · simp only [SymState.toState_pc, lfNextSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r27, h.r20, e4]
    have : (BitVec.ofNat 64 (c + 1)).ult (BitVec.ofNat 64 (htL l)) = decide (c + 1 < htL l) := by
      rw [bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [this]
    by_cases h0 : c + 1 < htL l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfNextSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2] <;> rintro rfl <;> natw at ha' <;> omega
  · exact (congrArg (· + 1#64) h.r27).trans e4
  · simp only [SymState.toState_getReg, lfNextSym.res, RegFile.get, E.eval, BinOp.eval, h.r27, e3]
  all_goals
    simp only [SymState.toState_getMem, lfNextSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r27, hs, e1, e2]
    memw

theorem lfP_cold {F l tree lf sv : Nat} {cb : Word}
    (s : MachineState) (hpc : s.pc = entSG.ht_leaf) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128))
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    ∃ t, ColdSteps s 167 167 t ∧ t.pc = entSG.ht_leaf + 0x68#64 ∧ RegsPreserved leafAll s t ∧ MemEqOutside [(0x1600, 0x1780), (F, F + 104)] s t ∧
      LeafRegs t F l tree lf sv cb 0 ∧ t.getReg .x24 = 0#64 ∧ Saved leafSave F s t ∧
      ∀ n, 0x1600 ≤ n → n < 0x1780 → n % 8 = 0 → t.getMem (BitVec.ofNat 64 n) = 0#64 := by
  have hFhi' := hFhi; unfold MEMORY_BYTES at hFhi'
  have hvm : VM_HI = 0xfe0000 := rfl
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := leafFrame F
  have st1 := symRun_cold_reloc lfInitSym rfl (piece (off' := 0#64) treeAt_SG.ht_leaf_s0 0 22 (by decide) rfl) s (by rw [hpc, BitVec.add_zero]) (by
    simp only [Result.obligsSafe, lfInitSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]
    oblw_safe)
  generalize hq : lfInitSym.res.pc.eval s + (entSG.ht_leaf + 0#64 - 0x1000#64) = q at st1
  have p1 : q = entSG.ht_leaf + 0x58#64 := hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfInitSym.res, E.eval]))
  have r1 : RegsPreserved leafAll s (lfInitSym.res.st.toState s q) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(F, F + 104)] s (lfInitSym.res.st.toState s q) := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfInitSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> rintro rfl <;>
      natw at ha' <;> omega
  have v1 : (lfInitSym.res.st.toState s q).getReg .x2 = BitVec.ofNat 64 F := by
    simp only [SymState.toState_getReg, lfInitSym.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  have sv1 : Saved leafSave F s (lfInitSym.res.st.toState s q) := by
    simp only [Saved, leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, lfInitSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> memw
  have w1 : (lfInitSym.res.st.toState s q).getReg .x8 = s.getReg .x10 ∧ (lfInitSym.res.st.toState s q).getReg .x9 = s.getReg .x11 ∧
      (lfInitSym.res.st.toState s q).getReg .x18 = s.getReg .x12 ∧ (lfInitSym.res.st.toState s q).getReg .x19 = s.getReg .x13 ∧
      (lfInitSym.res.st.toState s q).getReg .x20 = s.getReg .x14 ∧ (lfInitSym.res.st.toState s q).getReg .x21 = s.getReg .x15 ∧
      (lfInitSym.res.st.toState s q).getReg .x22 = s.getReg .x16 ∧ (lfInitSym.res.st.toState s q).getReg .x24 = 0#64 ∧
      (lfInitSym.res.st.toState s q).getReg .x5 = BitVec.ofNat 64 0x1600 ∧ (lfInitSym.res.st.toState s q).getReg .x6 = BitVec.ofNat 64 0x1780 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have pc1 : (lfInitSym.res.st.toState s q).pc = entSG.ht_leaf + 0x58#64 := p1
  have st1' : ColdSteps s 22 22 (lfInitSym.res.st.toState s q) := st1
  clear st1 hq
  generalize lfInitSym.res.st.toState s q = t1 at *
  obtain ⟨w8, w9, w18, w19, w20, w21, w22, w24, w5, w6⟩ := w1
  have hz : CodeAt signImage (entSG.ht_leaf + 0x58#64) CODE_zeroLoop := piece (off' := 0x58#64) treeAt_SG.ht_leaf_s0 22 3 (by decide) rfl
  have hzc : ∀ j < 3, ColdPC (entSG.ht_leaf + 0x58#64 + BitVec.ofNat 64 (4 * j)) := coldRangeBool_spec (by decide +kernel)
  obtain ⟨t2, st2, pc2, r2, z2, m2⟩ := zeroLoop_cold hz hzc 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide)
    47 0x1600 (by decide) le_rfl (by decide) t1 pc1 w5 w6
  have st3 := symRun_cold_reloc lfZSym rfl (piece (off' := 0x64#64) treeAt_SG.ht_leaf_s0 25 1 (by decide) rfl) t2 (by rw [pc2, BitVec.add_assoc]; rfl)
    (by simp [Result.obligsSafe, lfZSym.res, Oblig.allSafe])
  generalize hq : lfZSym.res.pc.eval t2 + (entSG.ht_leaf + 0x64#64 - 0x1000#64) = q3 at st3
  have r3 : RegsPreserved [.x27] t2 (lfZSym.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 := SymState.memEq_of_nil (st := lfZSym.res.st) rfl t2 q3
  have k : ∀ r, r ∉ [Reg.x27, .x5] → (lfZSym.res.st.toState t2 q3).getReg r = t1.getReg r := fun r hr =>
    (r3 r (fun h => hr (by simp_all))).trans (r2 r (fun h => hr (by simp_all)))
  refine ⟨_, PSteps.of_eq ((st1'.trans st2).trans st3) (by simp [lfZSym.res]) (by simp [lfZSym.res]), hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfZSym.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide), fun a ha => ?_,
    ⟨(k _ (by decide)).trans v1, (k _ (by decide)).trans (w8.trans ha0), (k _ (by decide)).trans (w9.trans ha1), (k _ (by decide)).trans (w18.trans ha2),
      (k _ (by decide)).trans (w19.trans ha3), (k _ (by decide)).trans (w20.trans ha4), (k _ (by decide)).trans (w21.trans ha5),
      (k _ (by decide)).trans (w22.trans ha6), rfl⟩, (k _ (by decide)).trans w24,
    (sv1.keep m2 (by decide) (by omega) (by simp only [List.forall_mem_singleton]; omega) (by decide)).keep (rs := []) (fun a _ => m3 a) (by decide) (by omega)
      (by simp) (by decide), fun n h1 h2 h3 => (m3 _).trans (z2 n h1 h2 h3)⟩
  rw [m3, m2 a (by intro r hr; exact ha r (by simp_all)), m1 a (by intro r hr; exact ha r (by simp_all))]

theorem lfX_cold {F : Nat} (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x184#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: leafSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 128) ∧ ∀ p ∈ leafSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi
  have hvm : VM_HI = 0xfe0000 := rfl
  have st1 := symRun_cold_reloc lfXSym rfl (piece (off' := 0x184#64) treeAt_SG.ht_leaf_s5 0 11 (by decide) rfl) s hpc (by
    simp only [Result.obligsSafe, lfXSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, hsp]
    oblw_safe)
  have pc1 := bv_reloc_off entSG.ht_leaf 0x184#64 (lfXSym.res.pc.eval s) 0x1b0#64 (by simp [lfXSym.res, E.eval])
  have st2 := PSteps.of_ret (P := ColdPC) treeAt_SG.ht_leaf_s5 11 rfl (lfXSym.res.st.toState s (lfXSym.res.pc.eval s + (entSG.ht_leaf + 0x184#64 - 0x1000#64)))
    (by rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl) (by rw [SymState.toState_pc, pc1]; exact sgLeaf_cold 108 (by decide))
  refine ⟨_, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x2 :: leafSave.map Prod.fst) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, lfXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]
  · simp only [leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, lfXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

theorem lfQ_cold {F l tree lf sv : Nat} {cb : Word}
    (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x140#64) (h : LeafRegs s F l tree lf sv cb (htL l)) (hl : l < 4) (hlf : lf < 4096)
    (hm : Nat) (hhm : hm < 2 ^ 24) (h24 : s.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 hm) :
    ∃ t, ColdSteps s 22 22 t ∧ t.pc = entSG.ht_leaf + 0x17c#64 ∧ RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)] s t ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) ∧ t.getReg .x11 = BitVec.ofNat 64 (64 * 1) ∧ t.getReg .x12 = ADDR_HOUT ∧
      t.getMem (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 hm ∧ t.getMem (BitVec.ofNat 64 (0x15d8 + 16 * htL l)) = BitVec.ofNat 64 tree := by
  obtain ⟨hL1, hL2, -⟩ := htL_bd hl
  have a1 := symRun_cold_reloc lfNSym rfl (piece (off' := 0x140#64) treeAt_SG.ht_leaf_s4 10 1 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, lfNSym.res, Oblig.allSafe])
  have p1 : lfNSym.res.pc.eval s + (entSG.ht_leaf + 0x140#64 - 0x1000#64) = entSG.ht_leaf + 0x144#64 := bv_reloc_off _ _ _ _ (by simp [lfNSym.res, E.eval])
  rw [p1] at a1
  have r1 : RegsPreserved [.x10] s (lfNSym.res.st.toState s (entSG.ht_leaf + 0x144#64)) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (lfNSym.res.st.toState s (entSG.ht_leaf + 0x144#64)).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x1 : (lfNSym.res.st.toState s (entSG.ht_leaf + 0x144#64)).getReg .x10 = BitVec.ofNat 64 (htL l) := by
    simp only [SymState.toState_getReg, lfNSym.res, RegFile.get, E.eval, BinOp.eval, h.r20, BitVec.add_zero]
  have q1 : (lfNSym.res.st.toState s (entSG.ht_leaf + 0x144#64)).pc = entSG.ht_leaf + 0x144#64 := rfl
  generalize lfNSym.res.st.toState s (entSG.ht_leaf + 0x144#64) = s1 at *
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step_cold treeAt_SG.ht_leaf_c5 (sgLeaf_cold 81 (by decide)) s1 q1
  obtain ⟨s3, a3, x10, x24, p3, r3, m3⟩ := foldBuf_spec_cold s2 (htL l) p2 (by omega) hL2 ((r2 _ (by decide)).trans x1)
  rw [ra2, BitVec.add_assoc] at p3
  have R3 : RegsPreserved (.x24 :: callerClob) s s3 := ((r1.trans r2 (by decide) (by decide) : RegsPreserved (.x24 :: callerClob) s s2)).trans r3 (fun _ h => h) (by decide)
  have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have y24 : s3.getReg .x24 = BitVec.ofNat 64 hm := by rw [x24, r2 _ (by decide), r1 _ (by decide), h24]
  have y8 : s3.getReg .x8 = BitVec.ofNat 64 l := (R3 _ (by decide)).trans h.r8
  have y9 : s3.getReg .x9 = BitVec.ofNat 64 tree := (R3 _ (by decide)).trans h.r9
  have y18 : s3.getReg .x18 = BitVec.ofNat 64 lf := (R3 _ (by decide)).trans h.r18
  have e8 : (BitVec.ofNat 64 (0x15d0 + 16 * htL l) + 8#64 : Word) = BitVec.ofNat 64 (0x15d8 + 16 * htL l) := by rw [← BitVec.ofNat_add]; congr 1; omega
  have a4 := symRun_cold_reloc lfRSym rfl (piece (off' := 0x148#64) treeAt_SG.ht_leaf_s6 0 13 (by decide) rfl) s3 p3 (by
    simp only [Result.obligsSafe, lfRSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]
    exact ⟨av8_nat_lo (by omega) (by unfold VM_LO; omega), av8_nat_lo (by omega) (by unfold VM_LO; omega)⟩)
  refine ⟨_, ((a1.trans a2).trans a3).trans a4, bv_reloc_off _ _ _ _ (by simp [lfRSym.res, E.eval]), R3.trans (SymState.regsPreserved (clob := callerClob) rfl s3 _) (fun _ h => h) (by decide), fun a ha => ?_,
    rfl, ?_, rfl, rfl, ?_, ?_⟩
  · rw [← M3]
    refine SymState.memEqOutside (ranges := [(0x15d0 + 16 * htL l, 0x15e0 + 16 * htL l)]) s3 _ ?_ a ha
    intro kv hkv a ha
    simp only [lfRSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, x10, e8, BitVec.add_zero] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, lfRSym.res, RegFile.get, E.eval, x10]
  · rw [← packHdr0_wotsLeaf l lf hm (by omega) hlf hhm, ← y8, ← y18, ← y24]
    simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, x10, e8, BitVec.add_zero]
    memw
  · simp only [SymState.toState_getMem, lfRSym.res, memEval, Addr.eval, E.eval, BinOp.eval, y9, x10, e8, BitVec.add_zero]
    memw

/-! ### Hybrid `ht_leaf` -/

def FoldEntryCold (pc target : Word) (s : MachineState) (extra : Nat) : Prop :=
  ∃ t n, n ≤ 1 + extra ∧ ColdSteps s n n t ∧ t.pc = target ∧
    t.getReg .x1 &&& ~~~1#64 = pc + 4#64 ∧ RegsPreserved [.x1, .x5] s t ∧ ∀ a, t.getMem a = s.getMem a

theorem directEntryCold {pc target : Word} (h : CallAt signImage pc target) (hc : ColdPC pc)
    (s : MachineState) (hp : s.pc = pc) (extra : Nat) : FoldEntryCold pc target s extra := by
  obtain ⟨t, st, p, a, r, m⟩ := call_step_cold h hc s hp
  exact ⟨t, 1, by omega, st, p, a, r.mono (by decide), m⟩

def FullRouteCold (l : Nat) : Prop :=
  ∀ s : MachineState, s.pc = entSG.ht_leaf + 0x114#64 → s.getReg .x8 = BitVec.ofNat 64 l →
    FoldEntryCold (entSG.ht_leaf + 0x114#64) entSG.run_fold s 3

/-- Native `run_fold` call costs inside `HybRun` (including 1..4 cold entry steps). -/
def RtHyb (l c r a b : Nat) : Prop :=
  (c < foldA l ∧ r = 254 ∧ a = 19 ∧ b = 21) ∨
  (c = foldA l ∧ r = 5024 ∧ a = 23 ∧ b = 25) ∨
  (foldA l < c ∧ r = 816 ∧ a = 23 ∧ b = 25)

theorem chainCall_hyb {off : Word} {extra : Nat}
    (s : MachineState) (entry : FoldEntryCold (entSG.ht_leaf + off) entSG.run_fold s extra)
    (l tree lf c start steps : Nat) (nd : Node) (es : List Node) {r a b : Nat} (hR : RtHyb l c r a b)
    (hl : l < 4) (hc : c < htL l) (hb : start + steps ≤ htW l - 1) (hP : FoldPre s l tree c es)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) (h14 : s.getReg .x14 = BitVec.ofNat 64 tree)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 start) (h16 : s.getReg .x16 = BitVec.ofNat 64 steps) (h17 : s.getReg .x17 = 0#64) :
    HybRun s (runM l tree lf c es start steps nd) (r + 24 * extra + a * steps) (fun t res k =>
      t.pc = entSG.ht_leaf + off + 4#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] s t ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost k (r + 24 * extra + b * steps) steps) := by
  obtain ⟨-, -, hW1, hW2, -⟩ := htL_bd hl
  obtain ⟨u, n, hnStep, hu, upc, ura, ur, um⟩ := entry
  have k : ∀ r, r ∉ [Reg.x1, Reg.x5] → u.getReg r = s.getReg r := ur
  have A : ChainArgs u l tree lf c start steps nd := ⟨⟨(k _ (by decide)).trans hn.1, (k _ (by decide)).trans hn.2.1, (k _ (by decide)).trans hn.2.2⟩,
    (k _ (by decide)).trans h13, (k _ (by decide)).trans h14, (k _ (by decide)).trans h15, (k _ (by decide)).trans h16, (k _ (by decide)).trans h17⟩
  by_cases h0 : c < foldA l
  · have h := hyb_run_fold_low u upc l tree lf c start steps nd hl h0 (by omega) A
    rw [runM, if_pos h0]
    obtain ⟨-, rfl, rfl, rfl⟩ | ⟨z, -⟩ | ⟨z, -⟩ := hR
    · refine (HybRun.steps_then hu h).conseq (by omega) ?_
      rintro t res k' ⟨c0, c1, _, hc0c, hc0b, _, ⟨h2, ⟨h1, h5, h6⟩, h8⟩, _, rfl⟩ _
      exact ⟨h1.trans ura, h2, ur.trans h5 (c := callerClob) (by decide) (by decide),
        fun a ha => (h6 a fun r hx => ha r (by simp_all)).trans (um a),
        fun h => absurd h (by omega),
        ⟨by simp only [ExecCost.add, hc0b, Nat.zero_add]; have := h8.1; omega,
         by simp only [ExecCost.add, hc0b, Nat.zero_add]; exact h8.2⟩⟩
    all_goals omega
  · have P : FoldPre u l tree c es := hP.keep (rs := []) hl (k _ (by decide)) (fun a _ => um a) (by simp)
    obtain ⟨p1, p2⟩ := P (by omega)
    have h := hyb_run_fold_high u upc l tree lf c start steps nd es hl (by omega) hc hb p1 A p2
    rw [runM, if_neg h0]
    have hC : foldCHyb l c + 24 ≤ r ∧ foldCHyb l c + 24 ≤ r ∧ a = 23 ∧ b = 25 := by
      unfold foldCHyb
      rcases hR with ⟨z, -⟩ | ⟨z, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩
      · omega
      · rw [if_pos z]; exact ⟨by decide, by decide, rfl, rfl⟩
      · rw [if_neg (by omega)]; exact ⟨by decide, by decide, rfl, rfl⟩
    obtain ⟨hC1, hC2, rfl, rfl⟩ := hC
    refine (HybRun.steps_then hu h).conseq (by omega) ?_
    rintro t res k' ⟨c0, c1, _, hc0c, hc0b, _, ⟨h2, h3, ⟨h1, h5, h6⟩, h8⟩, _, rfl⟩ _
    exact ⟨h1.trans ura, h2, ur.trans h5 (c := callerClob) (by decide) (by decide), fun a ha => (h6 a ha).trans (um a), fun _ => h3,
      ⟨by simp only [ExecCost.add, hc0b, Nat.zero_add]; have := h8.1; omega,
       by simp only [ExecCost.add, hc0b, Nat.zero_add]; exact h8.2⟩⟩

def ocS (sv r : Nat) : Nat := if sv = 0 then 2000 + r else 2380 + 2 * r
def ocK (sv r : Nat) : Nat := if sv = 0 then 2590 + r else 2974 + 2 * r

theorem oneChain_hyb {F l tree lf sv : Nat} {cb : Word} {c : Nat} (route : FullRouteCold l) (cs ds : List Nat) (es : List Node)
    {r a b : Nat} (hR : RtHyb l c r a b)
    (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x68#64) (h : LeafRegs s F l tree lf sv cb c) (hl : l < 4) (hlf : lf < 4096) (hc : c < htL l)
    (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x3600)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ds.getD c 0 < htW l) (hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l)) (hP : FoldPre s l tree c es) :
    HybRun s (oneChainM l tree lf cs ds es c) (ocS sv r + a * (htW l - 1)) (fun t y k =>
      t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), slotR sv c, (F - 32, F), (F + 104, F + 128)] s t ∧
      (sv ≠ 0 → NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) y.2) ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost k (ocK sv r + b * (htW l - 1)) (htW l - 1)) := by
  have split : ∀ z d, d ≤ htW l - 1 → z * (htW l - 1 - d) + z * d = z * (htW l - 1) := fun z d hd => by rw [← Nat.mul_add, Nat.sub_add_cancel hd]
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have hc' : c < 22 := by omega
  have hFhi' := hFhi; unfold MEMORY_BYTES at hFhi'
  have hvm : VM_HI = 0xfe0000 := rfl
  obtain ⟨s1, a1, p1, r1, m1, v1, w1⟩ := lfA_cold s hpc h hlf hc'
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step_cold treeAt_SG.ht_leaf_c0 (sgLeaf_cold 33 (by decide)) s1 p1
  have R2 : RegsPreserved callerClob s s2 := r1.trans r2 (fun _ h => h) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have sp2 : (s2.getReg .x2).toNat = F := by rw [(h.keep R2).r2, BitVec.toNat_ofNat]; omega
  have hpoly := hyb_poly_at s2 p2 (L_MAX * (lf % 12) + c + 1) cb cs (by simp only [L_MAX]; omega) hcb
    (coef_keep (rs := []) (fun a _ => M2 a) hcs hcb (by simp))
    ⟨by rw [sp2]; exact hF8, by rw [sp2]; omega, by rw [sp2]; unfold MEMORY_BYTES; omega⟩
    (Or.inr (by rw [sp2]; omega))
    ((r2 _ (by decide)).trans v1) ((r2 _ (by decide)).trans w1)
  have h123 : HybRun s (pure ()) (24 * 8 + 1480 + 24 * 6) (fun s4 _ k0 =>
      k0.cycles ≤ 198 + 2080 + 24 * 6 ∧ k0.blocks = 0 ∧
      s4.pc = entSG.ht_leaf + (if sv = 0 then 0x104#64 else 0xa0#64) ∧
      RegsPreserved callerClob s s4 ∧ MemEqOutside [(F - 32, F)] s s4 ∧
      NodeRegs s4 .x10 .x11 .x12 (startOf cs lf c) ∧ s4.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0) := by
    refine ((HybRun.steps_then (a1.trans a2) hpoly).then_steps_var (M := 6) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro s3 _ _ ⟨c0, c', _, hc0c, hc0b, _, ⟨hc'c, hc'b, _, v3, ⟨p3, r3, m3⟩⟩, _, rfl⟩ _
    have p3' : s3.pc = entSG.ht_leaf + 0x88#64 := by rw [p3, ra2, BitVec.add_assoc]; rfl
    have R3 : RegsPreserved callerClob s s3 := R2.trans r3 (fun _ h => h) (fun _ h => h)
    have M3 : MemEqOutside [(F - 32, F)] s s3 := fun a ha => (m3 a (by rw [stk, sp2]; exact ha)).trans (M2 a)
    obtain ⟨s4, a4, p4, r4, m4, v4⟩ := lfB_cold s3 p3' (h.keep R3) hl hlf hc' (by omega)
    refine ⟨6, 6, s4, le_rfl, a4, fun _ hc4 _ _ => ⟨by simp only [ExecCost.add] at *; omega, by simp only [ExecCost.add] at *; omega,
      p4, R3.trans r4 (fun _ h => h) (by decide), fun a ha => (m4 a).trans (M3 a ha),
      ⟨(r4 _ (by decide)).trans v3.1, (r4 _ (by decide)).trans v3.2.1, (r4 _ (by decide)).trans v3.2.2⟩, v4⟩⟩
  rw [show oneChainM l tree lf cs ds es c = (pure () >>= fun _ => oneChainM l tree lf cs ds es c) from by simp]
  have hbind := h123.bind (ideal₂ := fun _ => oneChainM l tree lf cs ds es c)
    (m₂ := (if sv = 0 then 184 + r else 564 + 2 * r) + a * (htW l - 1))
    (P₂ := fun _ _ k0 t y k2 =>
      t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), slotR sv c, (F - 32, F), (F + 104, F + 128)] s t ∧
      (sv ≠ 0 → NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) y.2) ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost (k0.add k2) (ocK sv r + b * (htW l - 1)) (htW l - 1)) (by
    rintro s4 _ k0 ⟨hk0c, hk0b, p4, R4, M4, V4, v4⟩ _
    have P4 : FoldPre s4 l tree c es := hP.keep hl (R4 _ (by decide)) M4 (by simp only [List.forall_mem_singleton]; omega)
    by_cases h0 : sv = 0
    · rw [if_pos h0] at p4
      obtain ⟨s5, a5, p5, r5, m5, x14, x15, x16, x17⟩ := lfG_cold s4 p4 (h.keep R4)
      have run := chainCall_hyb (off := 0x114#64) s5 (route s5 p5 ((r5 _ (by decide)).trans (h.keep R4).r8))
        l tree lf c 0 (htW l - 1) (startOf cs lf c) es hR hl hc (by omega)
        (P4.keep (rs := []) hl (r5 _ (by decide)) (fun a _ => m5 a) (by simp))
        ⟨(r5 _ (by decide)).trans V4.1, (r5 _ (by decide)).trans V4.2.1, (r5 _ (by decide)).trans V4.2.2⟩
        ((r5 _ (by decide)).trans v4) x14 x15 x16 x17
      rw [← oneChainM_fst l tree lf cs ds es c (by omega)] at run
      refine (HybRun.steps_then a5 (hybRun_ghost 0 run)).conseq (by rw [if_pos h0]; omega) ?_
      rintro t y k ⟨c5, c6, _, hc5c, hc5b, _, ⟨q1, q2, q3, q4, qP, q5⟩, _, rfl⟩ _
      refine ⟨by rw [q1, BitVec.add_assoc]; rfl, q2, (R4.trans r5 (fun _ h => h) (by decide)).trans q3 (fun _ h => h) (fun _ h => h),
        fun a ha => ?_, fun h => absurd h0 h, qP, ?_⟩
      · rw [q4 a (out2 (ha _ (by simp)) (ha _ (by simp))), m5, M4 a (out1 (ha _ (by simp)))]
      · obtain ⟨q5a, q5b⟩ := q5
        refine ⟨by unfold ocK; rw [if_pos h0]; simp only [ExecCost.add, hk0b, hc5b, Nat.zero_add] at *; omega,
                by simp only [ExecCost.add, hk0b, hc5b, Nat.zero_add] at *; omega⟩
    · obtain ⟨hlo, hwd⟩ := hw h0
      rw [if_neg h0] at p4
      obtain ⟨s5, a5, p5, r5, m5, x14, x15, x16, x17, y13, yd, yr⟩ := lfC_cold s4 p4 (h.keep R4) hc' hF8 (by omega) hFhi (ds.getD c 0) (by omega) hW2
        ((M4 _ (by simp only [List.forall_mem_singleton]; natw; omega)).trans (hwd c hc))
      have R5 : RegsPreserved callerClob s s5 := R4.trans r5 (fun _ h => h) (by decide)
      have run := chainCall_hyb (off := 0xd0#64) s5 (directEntryCold treeAt_SG.ht_leaf_c1 (sgLeaf_cold 52 (by decide)) s5 p5 0)
        l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c) es hR hl hc (by omega)
        (P4.keep hl (r5 _ (by decide)) m5 (by simp only [List.forall_mem_singleton]; omega))
        ⟨(r5 _ (by decide)).trans V4.1, (r5 _ (by decide)).trans V4.2.1, (r5 _ (by decide)).trans V4.2.2⟩
        ((r5 _ (by decide)).trans v4) x14 x15 x16 x17
      have hmid := (HybRun.steps_then a5 run).bind
        (ideal₂ := fun mid => runM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid >>= fun fin => pure (fin, mid))
        (m₂ := 24 * 10 + (r + 24 * 0 + a * ds.getD c 0) + 24 * 1)
        (P₂ := fun s6 mid c1 t y c2 =>
          t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), slotR sv c, (F - 32, F), (F + 104, F + 128)] s t ∧
          (sv ≠ 0 → NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) y.2) ∧
          (foldA l ≤ c → PairBlk t l tree es) ∧ Cost (k0.add (c1.add c2)) (ocK sv r + b * (htW l - 1)) (htW l - 1)) (by
        rintro s6 mid c1 ⟨c5, c6, _, hc5c, hc5b, _, ⟨q1, q2, q3, q4, qP, q5⟩, _, rfl⟩ _
        have R6 : RegsPreserved callerClob s s6 := R5.trans q3 (fun _ h => h) (fun _ h => h)
        obtain ⟨s7, a7, p7, r7, m7, z13, z14, z15, z16, z17, g0, g1, g2⟩ := lfD_cold s6 (by rw [q1, BitVec.add_assoc]; rfl) (h.keep R6) hc' hF8 (by omega)
          hFhi hsv8 (by omega)
        have M6 : ∀ n, F ≤ n → n < 2 ^ 64 → s6.getMem (BitVec.ofNat 64 n) = s5.getMem (BitVec.ofNat 64 n) := fun n h1 h2 =>
          q4 _ (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
        rw [M6 _ (by omega) (by omega)] at z13 z15 z16
        have P6 : FoldPre s6 l tree c es := fun hc' => by
          obtain ⟨o1, o2⟩ := P4 hc'; refine ⟨o1, ?_⟩
          split_ifs at o2 ⊢
          · exact endsKeep hl (endsKeep hl o2 (r5 _ (by decide)) m5 (by simp only [List.forall_mem_singleton]; omega)) (q3 _ (by decide)) q4 (by simp)
          · exact qP hc'
        have P7 : FoldPre s7 l tree c es := P6.keep hl (r7 _ (by decide)) m7 (by simp only [List.forall_mem_singleton]; omega)
        have run2 := (chainCall_hyb (off := 0xfc#64) s7 (directEntryCold treeAt_SG.ht_leaf_c2 (sgLeaf_cold 63 (by decide)) s7 p7 0)
          l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid es hR hl hc (by omega) P7
          ⟨(r7 _ (by decide)).trans q2.1, (r7 _ (by decide)).trans q2.2.1, (r7 _ (by decide)).trans q2.2.2⟩
          (z13.trans (y13.trans v4)) z14 (z15.trans yr) (z16.trans yd) z17).map (fun fin => (fin, mid))
        rw [map_eq_bind_pure_comp] at run2
        refine ((HybRun.steps_then a7 run2).then_steps_var (M := 1) ?_).conseq (by omega) (fun _ _ _ h _ => h)
        rintro s8 y c78 ⟨c7, c8, _, hc7c, hc7b, _, ⟨fin, ⟨e1, e2, e3, e4, eP, e5⟩, rfl⟩, _, rfl⟩ _
        obtain ⟨s9, a9, p9, r9, m9⟩ := lfE_cold s8 (by rw [e1, BitVec.add_assoc]; rfl)
        have hN : NodeAt s7 (BitVec.ofNat 64 (sv + 32 * c)) mid := ⟨g0.trans q2.1, g1.trans q2.2.1, g2.trans q2.2.2⟩
        have hN8 := hN.of_memEqOutside (t := s9) (fun a ha => (m9 a).trans (e4 a ha))
          (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
          (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
          (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; natw; omega)
        refine ⟨1, 1, s9, le_rfl, a9, fun _ hc9 _ _ => ⟨p9, ⟨(r9 _ (by decide)).trans e2.1, (r9 _ (by decide)).trans e2.2.1, (r9 _ (by decide)).trans e2.2.2⟩,
          ((R6.trans r7 (fun _ h => h) (by decide)).trans e3 (fun _ h => h) (fun _ h => h)).trans r9 (fun _ h => h) (by decide),
          fun a ha => ?_, fun _ => hN8, fun h => pairKeep (rs := []) hl (eP h) (fun a _ => m9 a) (by simp), ?_⟩⟩
        · simp only [slotR, h0, if_false] at ha
          have g1 := ha (0x1000, 0x1060) (by simp); have g2 := ha (0x3600, 0x38d0) (by simp)
          have g3 := ha (sv + 32 * c, sv + 32 * c + 32) (by simp); have g4 := ha (F - 32, F) (by simp)
          have g5 := ha (F + 104, F + 128) (by simp)
          rw [m9, e4 a (out2 g1 g2), m7 a (out1 g3), q4 a (out2 g1 g2), m5 a (out1 g5), M4 a (out1 g4)]
        · obtain ⟨q5a, q5b⟩ := q5; obtain ⟨e5a, e5b⟩ := e5
          have hsp := split b (ds.getD c 0) (by omega)
          refine ⟨by unfold ocK; rw [if_neg h0]; simp only [ExecCost.add, hk0b, hc5b, hc7b, Nat.zero_add, Nat.add_zero, Nat.mul_add] at *; omega,
                  by simp only [ExecCost.add, hk0b, hc5b, hc7b, Nat.zero_add, Nat.add_zero] at *; omega⟩)
      exact hmid.conseq (by rw [if_neg h0]; have := split a (ds.getD c 0) (by omega); omega) (by rintro _ _ c ⟨_, _, _, _, _, _, h, _, hc⟩ _; exact hc ▸ h))
  exact hbind.conseq (by unfold ocS; split_ifs <;> omega) (by rintro _ _ c ⟨_, _, _, _, _, _, h, _, hc⟩ _; exact hc ▸ h)

theorem leafLoop_step_hyb {F l tree lf sv : Nat} {cb : Word} (route : FullRouteCold l) (cs ds : List Nat) (s : MachineState)
    (hl : l < 4) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv8 : sv % 8 = 0) (hsv : sv + 704 ≤ 0x3600)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l))
    (i : Nat) (xs : List (Node × Node)) (t : MachineState) (hi : i < htL l) (I : LeafInv entSG F l tree lf sv cb s i xs t) (es : List Node)
    (hes : foldA l ≤ i → es = (xs.map Prod.fst).take (foldA l)) {r a b : Nat} (hR : RtHyb l i r a b) :
    HybRun t (oneChainM l tree lf cs ds es i) (ocS sv r + 240 + a * (htW l - 1)) (fun u y c =>
      LeafInv entSG F l tree lf sv cb s (i + 1) (xs ++ [y]) u ∧ Cost c (ocK sv r + 240 + b * (htW l - 1)) (htW l - 1)) := by
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have pre : FoldPre t l tree i es := fun h => by rw [hes h]; exact I.pre hl h
  have hFhi' := hFhi; unfold MEMORY_BYTES at hFhi'
  have hvm : VM_HI = 0xfe0000 := rfl
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have sR : sv = 0 ∧ saveR sv (htL l) = (0, 0) ∧ slotR sv i = (0, 0) ∨
      0x2000 ≤ sv ∧ saveR sv (htL l) = (sv, sv + 32 * htL l) ∧ slotR sv i = (sv + 32 * i, sv + 32 * i + 32) := by
    by_cases h0 : sv = 0
    · left; simp [saveR, slotR, h0]
    · right; simp [saveR, slotR, h0, (hw h0).1]
  have run := oneChain_hyb route cs ds es hR t (by rw [I.pc, if_pos hi]) I.regs hl hlf hi hF8 hFlo hFhi hsv8 hsv hcb
    (coef_keep I.mem hcs hcb (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
                                 rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> omega)) (hds i)
    (fun h0 => ⟨(hw h0).1, S2795.Machine.TreeT.wdigs_keep I.mem (hw h0).2 hL2 (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> omega)⟩) pre
  refine (run.then_steps_var (M := 10) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u y c ⟨p1, n1, r1, m1, o1, oP, c1⟩ _
  obtain ⟨v, st, p2, r2, m2, x27, x24, g0, g1⟩ := lfH_cold u p1 (I.regs.keep r1) hi hL2
  refine ⟨10, 10, v, le_rfl, st, fun _ hc2 _ _ => ⟨?_, ?_⟩⟩
  · have R := I.regs.keep r1
    have k : ∀ r, r ∉ [Reg.x5, .x6, .x24, .x27] → v.getReg r = u.getReg r := r2
    have M : ∀ a : Word, (a.toNat < 0x1000 ∨ 0x1060 ≤ a.toNat) → (a.toNat < 0x3600 ∨ 0x38d0 ≤ a.toNat) → (a.toNat < 0x1610 + 16 * i ∨ 0x1620 + 16 * i ≤ a.toNat) → (a.toNat < F - 32 ∨ F ≤ a.toNat) →
        (a.toNat < F + 104 ∨ F + 128 ≤ a.toNat) → (sv = 0 ∨ a.toNat < sv + 32 * i ∨ sv + 32 * i + 32 ≤ a.toNat) → v.getMem a = t.getMem a := by
      intro a h1 h6 h2 h3 h4 h5
      rw [m2 a (by simp only [List.forall_mem_singleton]; exact h2), m1 a]
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      rcases sR with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> rw [e] <;> omega
    have hlen := I.len
    refine ⟨p2, ⟨(k _ (by decide)).trans R.r2, (k _ (by decide)).trans R.r8, (k _ (by decide)).trans R.r9, (k _ (by decide)).trans R.r18,
      (k _ (by decide)).trans R.r19, (k _ (by decide)).trans R.r20, (k _ (by decide)).trans R.r21, (k _ (by decide)).trans R.r22, x27⟩,
      by simp [hlen], ?_, (I.keep.trans r1 (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (by decide), fun a ha => ?_, fun p hp => ?_, fun j hj => ?_,
      fun n h1 h2 h3 => ?_, fun h0 j hj => ?_, fun h => ?_⟩
    · rw [x24, r1 .x24 (by decide), I.hi, n1.2.2, List.map_append, List.map_singleton, ← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega),
        List.length_map, hlen]
    · have ha' := ha
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
      rw [M a (by omega) (by omega) (by omega) (by omega) (by omega) (by rcases sR with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] at ha' <;> omega), I.mem a ha]
    · have h104 : p.2 ≤ 96 := by revert p; decide
      rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega), I.saved p hp]
    · rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega),
          M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)]
        exact I.ends j h
      · obtain rfl : j = i := by omega
        exact ⟨g0.trans n1.1, g1.trans n1.2.1⟩
    · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)]
      exact I.zero n (by omega) h2 h3
    · have hlo := (hw h0).1
      rw [getD_snoc _ _ _ _ (by omega), hlen]
      split_ifs with h
      · obtain ⟨o0, o8, o16⟩ := I.opened h0 j h
        refine ⟨?_, ?_, ?_⟩ <;> rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)] <;> assumption
      · obtain rfl : j = i := by omega
        exact (o1 h0).of_memEqOutside m2 (by simp only [List.forall_mem_singleton]; natw; omega) (by simp only [List.forall_mem_singleton]; natw; omega)
          (by simp only [List.forall_mem_singleton]; natw; omega)
    · have e : (((xs ++ [y]).map Prod.fst).take (foldA l)) = es := by
        rw [hes (by omega), List.map_append, List.take_append_of_le_length (by rw [List.length_map]; omega)]
      rw [e]
      exact pairKeep hl (oP (by omega)) m2 (by simp only [List.forall_mem_singleton]; omega)
  · obtain ⟨c1a, c1b⟩ := c1
    refine ⟨by simp only [ExecCost.add, Nat.add_zero] at *; omega,
            by simp only [ExecCost.add, Nat.add_zero] at *; omega⟩

theorem leafTail_hyb {F l tree lf sv : Nat} {cb : Word} (s : MachineState)
    (hl : l < 4) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv : sv + 704 ≤ 0x3600)
    (hw : sv ≠ 0 → 0x2000 ≤ sv) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128)) (xs : List (Node × Node)) (t : MachineState)
    (I : LeafInv entSG F l tree lf sv cb s (htL l) xs t) :
    HybRun t (hQuery (wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst)) >>= ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM l tree lf) 2000 (fun u nd c =>
      u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), saveR sv (htL l), (F - 32, F + 128)] s u ∧ NodeRegs u .x10 .x11 .x12 nd ∧
      InLeaf l nd ∧ (sv ≠ 0 → ∀ j < htL l, NodeAt u (BitVec.ofNat 64 (sv + 32 * j)) (xs.getD j 0).2) ∧ Cost c 2200 (1 + dblN l)) := by
  obtain ⟨hL1, hL2, hW1, hW2, hA, _⟩ := htL_bd hl
  have hFhi' := hFhi; unfold MEMORY_BYTES at hFhi'
  have hvm : VM_HI = 0xfe0000 := rfl
  have hlen := I.len
  have hld : ((xs.drop (foldA l)).map Prod.fst).length = 3 := by rw [List.length_map, List.length_drop]; omega
  have hhm : hiMaskOf ((xs.drop (foldA l)).map Prod.fst) < 2 ^ 24 := lt_of_lt_of_le (hiMaskOf_lt_pow _) (Nat.pow_le_pow_right (by decide) (by omega))
  have h24 : t.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 (hiMaskOf ((xs.drop (foldA l)).map Prod.fst)) := by
    have e := hiMaskOf_append ((xs.take (foldA l)).map Prod.fst) ((xs.drop (foldA l)).map Prod.fst)
    have hlt := hiMaskOf_lt_pow ((xs.take (foldA l)).map Prod.fst)
    have hall := hiMaskOf_lt_pow (xs.map Prod.fst)
    rw [← List.map_append, List.take_append_drop] at e
    rw [List.length_map, List.length_take, Nat.min_eq_left (by omega)] at e hlt
    rw [List.length_map] at hall
    have h64 : hiMaskOf (xs.map Prod.fst) < 2 ^ 64 := hall.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [I.hi, show htL l - 3 = foldA l by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (hhm.trans (by decide)), Nat.shiftRight_eq_div_pow, e,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]
  obtain ⟨t1, a1, p1, r1, m1, x5, x10, x11, x12, g0, g8⟩ := lfQ_cold t (by rw [I.pc, if_neg (by omega)]) I.regs hl hlf _ hhm h24
  have hf : fetch signImage t1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at treeAt_SG.ht_leaf_s6 13 0x00000073#32 rfl t1 (by rw [p1, BitVec.add_assoc]; rfl), decode_ecall]
  have hv : hashArgumentsValid t1 = true := by
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> exact hashArgumentsValid_of t1 _ ADDR_HOUT 1 x10 x11 x12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput t1 = wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst) := by
    unfold wireFoldLeaf wireCircuit
    apply hashInput_eq_mkQuery t1 (BitVec.ofNat 64 (0x15d0 + 16 * htL l)) 1 (by decide) _ x10 x11 (by natw; omega) (by natw; omega)
    intro j hj
    rw [← BitVec.ofNat_add]
    by_cases hj0 : j = 0
    · subst hj0; exact g0
    by_cases hj1 : j = 1
    · subst hj1; rw [show 0x15d0 + 16 * htL l + 8 * 1 = 0x15d8 + 16 * htL l by omega]; exact g8
    simp only [hj0, hj1, if_false]
    rw [m1 _ (by simp only [List.forall_mem_singleton]; natw; omega)]
    unfold nodesPayloadWord
    have hge : ((xs.drop (foldA l)).map Prod.fst)[(j - 2) / 2]? = some (xs.getD (foldA l + (j - 2) / 2) 0).1 := by
      rw [List.getElem?_map, List.getElem?_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hge]; dsimp only
    have e := I.ends (foldA l + (j - 2) / 2) (by omega)
    split_ifs with hp
    · rw [show 0x15d0 + 16 * htL l + 8 * j = 0x1610 + 16 * (foldA l + (j - 2) / 2) by omega]; exact e.1
    · rw [show 0x15d0 + 16 * htL l + 8 * j = 0x1618 + 16 * (foldA l + (j - 2) / 2) by omega]; exact e.2
  have hhash := HybRun.of_hash hf x5 hv ⟨Or.inl (by rw [x10, x11]; natw; unfold VM_LO; omega), Or.inl (by rw [x12]; decide)⟩
    (by rw [p1]; exact sgLeaf_cold 95 (by decide)) hq
  have hb := (HybRun.steps_then a1 hhash).bind (ideal₂ := ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM l tree lf) (m₂ := 1400)
    (P₂ := fun _ ans c1 u nd c2 =>
      u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), saveR sv (htL l), (F - 32, F + 128)] s u ∧ NodeRegs u .x10 .x11 .x12 nd ∧
      InLeaf l nd ∧ (sv ≠ 0 → ∀ j < htL l, NodeAt u (BitVec.ofNat 64 (sv + 32 * j)) (xs.getD j 0).2) ∧ Cost (c1.add c2) 2200 (1 + dblN l)) (by
    rintro _ ans c1 ⟨c0, c', _, hc0c, hc0b, _, ⟨rfl, _, hc'c, hc'b, _⟩, _, rfl⟩ _
    have hwo := writeHash_getMem_words t1 ans; rw [x12] at hwo
    have m2 : MemEqOutside [(0x1040, 0x1060)] t1 (writeHash t1 ans) := fun a ha => by
      simp only [List.forall_mem_singleton] at ha
      apply writeHash_getMem_ne <;> rw [x12] <;> rintro rfl <;> revert ha <;> decide
    obtain ⟨t3, a3, p3, ra3, r3, m3⟩ := call_step_cold treeAt_SG.ht_leaf_c4 (sgLeaf_cold 96 (by decide)) (writeHash t1 ans) (by rw [writeHash_pc, p1, BitVec.add_assoc]; rfl)
    have R3 : RegsPreserved (.x24 :: callerClob) t t3 :=
      (r1.trans (writeHash_regsPreserved [] t1 ans) (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
    have hAt : HoutAt t3 ans := fun i hi => by
      rw [m3]; interval_cases i
      · simpa using hwo.1
      · exact hwo.2.1
      · exact hwo.2.2.1
      · exact hwo.2.2.2
    have q10 : t3.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) := (r3 .x10 (by decide)).trans ((writeHash_getReg _ _ _).trans x10)
    have D := dbl_hyb t3 p3 hl hlf ((R3 _ (by decide)).trans I.regs.r8) ((R3 _ (by decide)).trans I.regs.r9) ((R3 _ (by decide)).trans I.regs.r18) q10
      (by omega) (by omega) (by omega) hAt
    refine ((HybRun.steps_then a3 D).then_steps_var (M := 12) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t4 nd c4 ⟨c3, c4', _, hc3c, hc3b, _, ⟨p4, v4, i4, r4, m4, k4⟩, _, rfl⟩ _
    have R4 : RegsPreserved (.x24 :: callerClob) t t4 := R3.trans r4 (fun _ h => h) (by decide)
    have M4 : MemEqOutside [(0x1000, 0x1060), (0x15d0 + 16 * htL l, 0x15d0 + 16 * htL l + 64)] t t4 := fun a ha => by
      have h1 := ha _ List.mem_cons_self
      have h2 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only at h1 h2
      rw [m4 a ha, m3, m2 a (by simp only [List.forall_mem_singleton]; omega), m1 a (by simp only [List.forall_mem_singleton]; omega)]
    have sv4 : Saved leafSave F s t4 := I.saved.keep M4 (by decide) (by omega)
      (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega) (by decide)
    obtain ⟨t5, a5, p5, r5, m5, v5, s5⟩ := lfX_cold t4 (by rw [p4, ra3, BitVec.add_assoc]; rfl) ((R4 _ (by decide)).trans I.regs.r2) hF8 (by omega) hFhi
    have S5 : ∀ p ∈ leafSave, t5.getReg p.1 = s.getReg p.1 := fun p hp => (s5 p hp).trans (sv4 p hp)
    refine ⟨12, 12, t5, le_rfl, a5, fun _ hc5 _ _ => ⟨?_, ?_, fun a ha => ?_, ⟨?_, ?_, ?_⟩, i4, fun h0 j hj => ?_, ?_⟩⟩
    · rw [p5, S5 (.x1, 0) (by decide)]
    · have sub1 : ∀ r ∈ Reg.x2 :: leafSave.map Prod.fst, r ∈ leafAll := by decide
      have sub2 : ∀ r ∈ leafAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ leafSave.map Prod.fst := by decide
      have R5 : ∀ r, r ∉ leafAll → t5.getReg r = s.getReg r := fun r hr =>
        ((r5 r (fun h => hr (sub1 r h))).trans (R4 r (fun h => hr ((by decide : ∀ r ∈ Reg.x24 :: callerClob, r ∈ leafAll) r h)))).trans (I.keep r hr)
      intro r hr
      by_cases h2 : r = .x2
      · subst h2; exact v5.trans hsp.symm
      by_cases h3 : r ∈ leafSave.map Prod.fst
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h3; exact S5 p hp
      · refine R5 r fun h => ?_
        rcases sub2 r h with h | h | h
        exacts [hr h, h2 h, h3 h]
    · have ha' := ha
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha'
      rw [m5, M4 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega), I.mem a ha]
    · exact (r5 _ (by decide)).trans v4.1
    · exact (r5 _ (by decide)).trans v4.2.1
    · exact (r5 _ (by decide)).trans v4.2.2
    · have := hw h0
      refine (I.opened h0 j hj).of_memEqOutside (fun a ha => (m5 a).trans (M4 a ha)) ?_ ?_ ?_ <;>
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] <;> natw <;> omega
    · have hd := dblN_le l
      have hwb : (wireFoldLeaf l tree lf ((xs.drop (foldA l)).map Prod.fst)).blocks = 1 := by
        simp [wireFoldLeaf, wireCircuit, mkQuery_blocks]
      obtain ⟨k4a, k4b⟩ := k4
      refine ⟨by simp only [ExecCost.add, hc0b, hc3b, hc'b, hwb, Nat.zero_add, Nat.add_zero, Nat.mul_add] at *; omega,
              by simp only [ExecCost.add, hc0b, hc3b, hc'b, hwb, Nat.zero_add, Nat.add_zero] at *; omega⟩)
  exact hb.conseq (by omega) (by rintro _ _ c ⟨_, _, _, _, _, _, h, _, hc⟩ _; exact hc ▸ h)

def HTLEAF_STEPS_HYB (sv : Nat) : Nat := if sv = 0 then 86100 else 105300
def HTLEAF_CYC_HYB (sv : Nat) : Nat := if sv = 0 then 100900 else 120200

theorem htLeaf_layout_hyb (s : MachineState) (hpc : s.pc = entSG.ht_leaf)
    (l tree lf : Nat) (cs ds : List Nat) (cb : Word) (sv : Nat) (hl : l < 4) (route : FullRouteCold l) (hlf : lf < htN l) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (hsv : sv = 0 ∨ sv = slotA (1 + htChainOff l) ∧ WDigs s ds (htL l))
    (hsp : StackMS s 160) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1)) (ha6 : s.getReg .x16 = cb) :
    HybRun s (htLeafM l tree lf cs ds) (HTLEAF_STEPS_HYB sv) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), if sv = 0 then (0, 0) else (sv, sv + 32 * htL l), stk s 160] ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ InLeaf l r.1 ∧ (sv ≠ 0 → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) (r.2.getD c 0)) ∧
      Cost c (HTLEAF_CYC_HYB sv) (htL l * (htW l - 1) + 1 + dblN l)) := by
  obtain ⟨hL1, hL2, hW1, hW2, hA, -⟩ := htL_bd hl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hN := htN_bd hl
  have hvm : VM_HI = 0xfe0000 := rfl
  have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 128) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hF] at sp8 splo sphi
  have hsv8 : sv % 8 = 0 := by rcases hsv with rfl | ⟨rfl, _⟩ <;> (try simp only [slotA]) <;> omega
  have hsvh : sv + 704 ≤ 0x3600 := by rcases hsv with rfl | ⟨rfl, _⟩ <;> (try simp only [slotA]) <;> omega
  have hw : sv ≠ 0 → 0x2000 ≤ sv ∧ WDigs s ds (htL l) := by
    rcases hsv with rfl | ⟨rfl, h⟩
    · exact fun h => absurd rfl h
    · exact fun _ => ⟨by simp only [slotA]; omega, h⟩
  obtain ⟨t, a1, p1, r1, m1, R1, x24, S1, z1⟩ := lfP_cold s hpc hx2 (by omega) (by omega) sphi ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have I0 : LeafInv entSG F l tree lf sv cb s 0 [] t := by
    refine ⟨by rw [p1, if_pos (by omega)], R1, rfl, x24, r1, m1.mono fun a ha => ?_, S1, fun _ h => absurd h (by omega), fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun _ _ h => absurd h (by omega), fun h => absurd h (by omega)⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    omega
  have step := leafLoop_step_hyb (F := F) (l := l) (tree := tree) (lf := lf) (sv := sv) (cb := cb) route cs ds s hl (by omega) (by omega) (by omega) sphi hsv8 hsvh hcb hcs hds hw
  let f1 : Nat → OracleComp HashSpec (Node × Node) := fun c => do
    let mid ← htChainM l tree lf c 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
    let fin ← htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × Node) := fun es c => do
    let mid ← foldChainM l tree lf c es 0 (htW l - 1 - ds.getD c 0) (startOf cs lf c)
    let fin ← foldChainM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) mid
    pure (fin, mid)
  have e1 : ∀ c < foldA l, f1 c = oneChainM l tree lf cs ds [] c := fun c hc => by simp only [f1, oneChainM, runM, if_pos hc]
  have e2 : ∀ es c, foldA l ≤ c → f2 es c = oneChainM l tree lf cs ds es c := fun es c hc => by simp only [f2, oneChainM, runM, if_neg (Nat.not_lt.2 hc)]
  have loop1 := hyb_seqM_run (f := f1) (I := LeafInv entSG F l tree lf sv cb s) (n := foldA l) (m := ocS sv 254 + 240 + 19 * (htW l - 1))
    (K := ocK sv 254 + 240 + 21 * (htW l - 1)) (B := htW l - 1)
    (fun i xs t hi I => by rw [e1 i hi]; exact step i xs t (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)) (foldA l) 0 [] t (by omega) I0
  have e : htLeafM l tree lf cs ds = seqM f1 (foldA l) 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 3 (foldA l) >>= fun ys =>
      hQuery (wireFoldLeaf l tree lf (ys.map Prod.fst)) >>= fun ans => ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM l tree lf ans >>= fun nd => pure (nd, (xs ++ ys).map Prod.snd) := rfl
  have num : 24 * 167 + foldA l * (ocS sv 254 + 240 + 19 * (htW l - 1)) + (ocS sv 5024 + 240 + 23 * (htW l - 1) + 2 * (ocS sv 816 + 240 + 23 * (htW l - 1))) + 2000 ≤ (HTLEAF_STEPS_HYB sv) ∧
      24 * 167 + foldA l * (ocK sv 254 + 240 + 21 * (htW l - 1)) + (ocK sv 5024 + 240 + 25 * (htW l - 1) + 2 * (ocK sv 816 + 240 + 25 * (htW l - 1))) + 2200 ≤ (HTLEAF_CYC_HYB sv) ∧
      foldA l * (htW l - 1) + (2 + 1) * (htW l - 1) = htL l * (htW l - 1) := by
    unfold HTLEAF_STEPS_HYB HTLEAF_CYC_HYB ocS ocK; by_cases h0 : sv = 0 <;> simp only [h0, ↓reduceIte] <;> (rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide)
  obtain ⟨num1, num2, num3⟩ := num
  rw [e]
  have h1 := loop1.bind
    (ideal₂ := fun ws => seqM (f2 (ws.map Prod.fst)) 3 (foldA l) >>= fun ys =>
      hQuery (wireFoldLeaf l tree lf (ys.map Prod.fst)) >>= fun ans => ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM l tree lf ans >>= fun nd => pure (nd, (ws ++ ys).map Prod.snd))
    (m₂ := (ocS sv 5024 + 240 + 23 * (htW l - 1) + 2 * (ocS sv 816 + 240 + 23 * (htW l - 1))) + 2000)
    (P₂ := fun _ _ c1 v r c2 =>
      Ret s v callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), if sv = 0 then (0, 0) else (sv, sv + 32 * htL l), stk s 160] ∧
      NodeRegs v .x10 .x11 .x12 r.1 ∧ InLeaf l r.1 ∧ (sv ≠ 0 → ∀ c < htL l, NodeAt v (BitVec.ofNat 64 (sv + 32 * c)) (r.2.getD c 0)) ∧
      Cost (c1.add c2) ((HTLEAF_CYC_HYB sv) - 24 * 167) (htL l * (htW l - 1) + 1 + dblN l)) (by
    rintro t1 ws c1 ⟨I1, hc1⟩ _
    rw [List.nil_append, Nat.zero_add] at I1
    have hes : (ws.map Prod.fst).take (foldA l) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
    have step2 : ∀ {r a b : Nat} i xs t, i < htL l → LeafInv entSG F l tree lf sv cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst → RtHyb l i r a b →
        HybRun t (f2 (ws.map Prod.fst) i) (ocS sv r + 240 + a * (htW l - 1)) (fun u y c =>
          (LeafInv entSG F l tree lf sv cb s (i + 1) (xs ++ [y]) u ∧ foldA l ≤ i + 1 ∧ ((xs ++ [y]).map Prod.fst).take (foldA l) = ws.map Prod.fst) ∧
          Cost c (ocK sv r + 240 + b * (htW l - 1)) (htW l - 1)) := fun i xs t hi ⟨I, h1, h2⟩ hR => by
      rw [e2 _ i h1]
      refine (step i xs t hi I _ (fun _ => h2.symm) hR).conseq le_rfl ?_
      rintro u y c ⟨J, hc⟩ _
      exact ⟨⟨J, by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩, hc⟩
    have loop2 := hyb_seqM_run_first (f := f2 (ws.map Prod.fst)) (n := htL l)
      (I := fun i xs t => foldA l < i ∧ LeafInv entSG F l tree lf sv cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst)
      (m := ocS sv 816 + 240 + 23 * (htW l - 1)) (K := ocK sv 816 + 240 + 25 * (htW l - 1)) (B := htW l - 1)
      (m0 := ocS sv 5024 + 240 + 23 * (htW l - 1)) (K0 := ocK sv 5024 + 240 + 25 * (htW l - 1))
      (fun i xs t hi ⟨h0, I⟩ => (step2 i xs t hi I (Or.inr (Or.inr ⟨h0, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩)) 2 (foldA l) ws t1 (by omega)
      ((step2 (foldA l) ws t1 (by omega) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
    have h2 := loop2.bind
      (ideal₂ := fun ys => hQuery (wireFoldLeaf l tree lf (ys.map Prod.fst)) >>= fun ans => ShrincsGolfCandidate.S2769.Scheme.Fold.leafFinM l tree lf ans >>= fun nd => pure (nd, (ws ++ ys).map Prod.snd))
      (m₂ := 2000)
      (P₂ := fun _ _ c_2 v r c3 =>
        Ret s v callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), if sv = 0 then (0, 0) else (sv, sv + 32 * htL l), stk s 160] ∧
        NodeRegs v .x10 .x11 .x12 r.1 ∧ InLeaf l r.1 ∧ (sv ≠ 0 → ∀ c < htL l, NodeAt v (BitVec.ofNat 64 (sv + 32 * c)) (r.2.getD c 0)) ∧
        Cost (c1.add (c_2.add c3)) ((HTLEAF_CYC_HYB sv) - 24 * 167) (htL l * (htW l - 1) + 1 + dblN l)) (by
      rintro u ys c_2 ⟨⟨-, I, -, -⟩, hc⟩ _
      have hys : (ws ++ ys).drop (foldA l) = ys := by rw [← I1.len, List.drop_left]
      have hlf_eq : foldA l + (2 + 1) = htL l := by rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
      rw [hlf_eq] at I
      have tail := (leafTail_hyb s hl (by omega) (by omega) (by omega) sphi hsvh (fun h => (hw h).1) hx2 (ws ++ ys) u I).map
        (fun nd => (nd, (ws ++ ys).map Prod.snd))
      rw [map_eq_bind_pure_comp, bind_assoc, hys] at tail
      refine tail.conseq le_rfl ?_
      rintro v r c3 ⟨nd, ⟨q1, q2, q3, q4, qi, q5, q6⟩, rfl⟩ _
      refine ⟨⟨q1, q2, q3.mono fun a ha => ?_⟩, q4, qi, fun h0 c hc' => ?_, ?_⟩
      · simp only [stk, hF, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
        refine ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, by have := ha.2.2.2.2; omega⟩
      · have e' : ((ws ++ ys).map Prod.snd).getD c 0 = ((ws ++ ys).getD c 0).2 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases (ws ++ ys)[c]? <;> rfl
        rw [e']; exact q5 h0 c hc'
      · exact cost_mono (cost_add hc1 (cost_add hc q6)) (by omega) (by omega))
    exact h2.conseq le_rfl (by rintro _ _ c ⟨_, _, _, _, _, _, h, _, hc⟩ _; exact hc ▸ h))
  refine (HybRun.steps_then a1 h1).conseq (by omega) ?_
  rintro v r cst ⟨c0, c12, _, hc0c, hc0b, _, ⟨_, _, _, _, _, _, ⟨hret, hnd, hin, hop, hcst⟩, _, hc12⟩, _, rfl⟩ _
  have hcs1 := hcst.1; have hcs2 := hcst.2; rw [← hc12] at hcs1 hcs2
  exact ⟨hret, hnd, hin, hop, ⟨by unfold HTLEAF_CYC_HYB at hcs1 ⊢; simp only [ExecCost.add, hc0b, Nat.zero_add] at *; split_ifs at hcs1 ⊢ <;> omega,
    by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; exact hcs2⟩⟩

shrincs_block lowCheckSym := symRun {} (CODE_open_pad.take 2) SG_PC_open_pad 60
shrincs_block lowJumpSym := symRun {} ((CODE_open_pad.drop 2).take 1) (SG_PC_open_pad + 8#64) 60

theorem lowRouteCold {l : Nat} (hl : l < 3) : FullRouteCold l := by
  intro s hp h8
  obtain ⟨t, st, pt, rt, r, m⟩ := call_step_cold treeAt_SG.ht_leaf_c3 (sgLeaf_cold 69 (by decide)) s hp
  have t8 := (r .x8 (by decide)).trans h8
  have a : ColdSteps t 2 2 (lowCheckSym.res.toState t) :=
    symRun_cold_sound lowCheckSym (CodeAt.sub codeAt_SG_open_pad 0 2 (by decide)) t pt trivial (by decide) (by decide)
  have p : (lowCheckSym.res.toState t).pc = SG_PC_open_pad + 8#64 := by
    interval_cases l <;> simp only [Result.toState_pc, lowCheckSym.res, E.eval, CmpOp.eval, t8] <;> decide
  have b : ColdSteps (lowCheckSym.res.toState t) 1 1 (lowJumpSym.res.toState (lowCheckSym.res.toState t)) :=
    symRun_cold_sound lowJumpSym (CodeAt.sub codeAt_SG_open_pad 2 1 (by decide)) _ p trivial (by decide) (by decide)
  have r1 : RegsPreserved [.x5] t (lowCheckSym.res.toState t) := SymState.regsPreserved rfl t _
  have r2 : RegsPreserved [] (lowCheckSym.res.toState t) (lowJumpSym.res.toState (lowCheckSym.res.toState t)) := SymState.regsPreserved rfl _ _
  refine ⟨_, 4, le_rfl, (st.trans a).trans b, rfl, ?_,
    (r.trans r1 (c := [.x1, .x5]) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide), m⟩
  rw [r2 .x1 (by decide), r1 .x1 (by decide), rt]

theorem htLeaf_low_hyb (s : MachineState) (hpc : s.pc = entSG.ht_leaf)
    (l tree lf : Nat) (cs ds : List Nat) (cb : Word) (sv : Nat) (hl : l < 3) (hlf : lf < htN l) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l) (hsv : sv = 0 ∨ sv = slotA (1 + htChainOff l) ∧ WDigs s ds (htL l))
    (hsp : StackMS s 160) (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = BitVec.ofNat 64 sv) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1)) (ha6 : s.getReg .x16 = cb) :
    HybRun s (htLeafM l tree lf cs ds) (HTLEAF_STEPS_HYB sv) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), if sv = 0 then (0, 0) else (sv, sv + 32 * htL l), stk s 160] ∧
      NodeRegs t .x10 .x11 .x12 r.1 ∧ InLeaf l r.1 ∧ (sv ≠ 0 → ∀ c < htL l, NodeAt t (BitVec.ofNat 64 (sv + 32 * c)) (r.2.getD c 0)) ∧
      Cost c (HTLEAF_CYC_HYB sv) (htL l * (htW l - 1) + 1 + dblN l)) :=
  htLeaf_layout_hyb s hpc l tree lf cs ds cb sv (by omega) (lowRouteCold hl)
    hlf hcb hcs hds hsv hsp ha0 ha1 ha2 ha3 ha4 ha5 ha6

/-! ### Cold blocks of `ht_tree` -/

theorem trA_cold {F l tree H M : Nat} {pr op : Word} {i : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0x50#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) :
    ∃ t, ColdSteps s 3 6 t ∧ t.pc = entSG.ht_tree + (if i % 12 = 0 then 0x5c#64 else 0x84#64) ∧ RegsPreserved [.x5, .x6] s t ∧ t.getReg .x6 = 12#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_cold_reloc trASym rfl (piece (off' := 0x50#64) treeAt_SG.ht_tree_s0 20 3 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, trASym.res, Oblig.allSafe]),
    ?_, SymState.regsPreserved rfl s _, rfl, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, trASym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, rv64_remu_ofNat i 12 hi (by decide) (by decide)]
  by_cases h0 : i % 12 = 0
  · rw [h0]; exact bv_reloc_off _ _ _ _ rfl
  · have : (BitVec.ofNat 64 (i % 12) != 0#64) = true := bne_iff_ne.mpr (ofNat_ne (by omega) (by omega) h0)
    rw [this, if_neg h0]; exact bv_reloc_off _ _ _ _ rfl

theorem trB_cold {F l tree H M : Nat} {pr op : Word} {i : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0x5c#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) (h6 : s.getReg .x6 = 12#64) :
    ∃ t, ColdSteps s 4 10 t ∧ t.pc = entSG.ht_tree + (if BitVec.ofNat 64 (i / 12) = rv64_divu pr 12#64 then 0x84#64 else 0x6c#64) ∧ RegsPreserved [.x5, .x12, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x12 = BitVec.ofNat 64 (i / 12) ∧ t.getReg .x23 = coefBufB := by
  have e : rv64_divu (BitVec.ofNat 64 i) 12#64 = BitVec.ofNat 64 (i / 12) := rv64_divu_ofNat i 12 hi (by decide) (by decide)
  refine ⟨_, symRun_cold_reloc trBSym rfl (piece (off' := 0x5c#64) treeAt_SG.ht_tree_s0 23 4 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, trBSym.res, Oblig.allSafe]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, rfl⟩
  · simp only [SymState.toState_pc, trBSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r19, h6, e]
    by_cases h0 : BitVec.ofNat 64 (i / 12) = rv64_divu pr 12#64
    · rw [if_pos h0, if_pos (beq_iff_eq.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl
    · rw [if_neg h0, if_neg (fun h => h0 (beq_iff_eq.mp h))]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, trBSym.res, RegFile.get, E.eval, BinOp.eval, h.r22, h6, e]

theorem trC_cold {F l tree H M : Nat} {pr op : Word} {i : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0x6c#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) (h23 : s.getReg .x23 = coefBufB) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = entSG.ht_tree + 0x80#64 ∧ RegsPreserved [.x10, .x11, .x13, .x14, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧
      t.getReg .x14 = coefBufA ∧ t.getReg .x23 = coefBufA := by
  unfold MEMORY_BYTES at hMhi; have hvm : VM_HI = 0xfe0000 := rfl
  refine ⟨_, symRun_cold_reloc trCSym rfl (piece (off' := 0x6c#64) treeAt_SG.ht_tree_s0 27 5 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trCSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, ?_, ?_, ?_⟩
  · simp only [Result.obligsSafe, trCSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r21]; oblw_safe
  · simp only [SymState.toState_getReg, trCSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m8]
  all_goals simp only [SymState.toState_getReg, trCSym.res, RegFile.get, E.eval, BinOp.eval, h23]; decide

theorem trD_cold {F l tree H M : Nat} {pr op : Word} {i : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0x84#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = entSG.ht_tree + (if BitVec.ofNat 64 i = pr then 0x88#64 else 0xa0#64) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_cold_reloc trDSym rfl (piece (off' := 0x84#64) treeAt_SG.ht_tree_s1 0 1 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, trDSym.res, Oblig.allSafe]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, trDSym.res, E.eval, CmpOp.eval, h.r22, h.r19]
  by_cases h0 : BitVec.ofNat 64 i = pr
  · rw [if_pos h0, if_neg (fun h => bne_iff_ne.mp h h0)]; exact bv_reloc_off _ _ _ _ rfl
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl

theorem trE_cold (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0x88#64) :
    ∃ t, ColdSteps s 6 6 t ∧ t.pc = entSG.ht_tree + 0xcc#64 ∧ RegsPreserved [.x5, .x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem ADDR_AUTH0 ∧ t.getReg .x11 = s.getMem (ADDR_AUTH0 + 8#64) ∧ t.getReg .x12 = s.getMem (ADDR_AUTH0 + 16#64) := by
  refine ⟨_, symRun_cold_reloc trESym rfl (piece (off' := 0x88#64) treeAt_SG.ht_tree_s1 1 6 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, trESym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval]; oblw_safe),
    bv_reloc_off _ _ _ _ (by simp [trESym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, ?_, ?_⟩ <;>
  simp only [SymState.toState_getReg, trESym.res, RegFile.get, E.eval] <;> rfl

theorem trF_cold {F l tree H M : Nat} {pr op : Word} {i : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0xa0#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = entSG.ht_tree + (if BitVec.ofNat 64 i = op then 0xa8#64 else 0xac#64) ∧ RegsPreserved [.x13] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = BitVec.ofNat 64 0 := by
  refine ⟨_, symRun_cold_reloc trFSym rfl (piece (off' := 0xa0#64) treeAt_SG.ht_tree_s1 7 2 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, trFSym.res, Oblig.allSafe]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl⟩
  simp only [SymState.toState_pc, trFSym.res, E.eval, CmpOp.eval, h.r22, h.r20]
  by_cases h0 : BitVec.ofNat 64 i = op
  · rw [if_pos h0, if_neg (fun h => bne_iff_ne.mp h h0)]; exact bv_reloc_off _ _ _ _ rfl
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl

theorem trG_cold {F l tree H M : Nat} {pr op : Word} {i : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0xa8#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = entSG.ht_tree + 0xac#64 ∧ RegsPreserved [.x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := by
  unfold MEMORY_BYTES at hMhi; have hvm : VM_HI = 0xfe0000 := rfl
  refine ⟨_, symRun_cold_reloc trGSym rfl (piece (off' := 0xa8#64) treeAt_SG.ht_tree_s1 9 1 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trGSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [Result.obligsSafe, trGSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r21]; oblw_safe
  · simp only [SymState.toState_getReg, trGSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m112]

theorem trH_cold {F l tree H M : Nat} {pr op : Word} {i : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0xac#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l) (hl : l < 4)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = entSG.ht_tree + 0xc8#64 ∧ RegsPreserved [.x10, .x11, .x12, .x14, .x15, .x16] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧ t.getReg .x12 = BitVec.ofNat 64 i ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧
      t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x16 = s.getReg .x23 := by
  unfold MEMORY_BYTES at hMhi; have hvm : VM_HI = 0xfe0000 := rfl
  refine ⟨_, symRun_cold_reloc trHSym rfl (piece (off' := 0xac#64) treeAt_SG.ht_tree_s1 10 7 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trHSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, h.r22, ?_, ?_, rfl⟩
  · simp only [Result.obligsSafe, trHSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r21]; oblw_safe
  · simp only [SymState.toState_getReg, trHSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m24]
  · simp only [SymState.toState_getReg, trHSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m32]
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem trR_cold {F l tree H M : Nat} {pr op : Word} {i : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0xcc#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = entSG.ht_tree + 0xe0#64 ∧ RegsPreserved [.x10, .x11, .x13, .x14, .x15] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = BitVec.ofNat 64 i ∧ t.getReg .x11 = BitVec.ofNat 64 (htDeep l) ∧ t.getReg .x13 = s.getReg .x10 ∧ t.getReg .x14 = s.getReg .x11 ∧
      t.getReg .x15 = s.getReg .x12 := by
  unfold MEMORY_BYTES at hMhi; have hvm : VM_HI = 0xfe0000 := rfl
  refine ⟨_, symRun_cold_reloc trRSym rfl (piece (off' := 0xcc#64) treeAt_SG.ht_tree_s2 0 5 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trRSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r22, ?_, rfl, rfl, rfl⟩
  · simp only [Result.obligsSafe, trRSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r21]; oblw_safe
  · simp only [SymState.toState_getReg, trRSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m104]

theorem trS_cold {F l tree H M : Nat} {pr op : Word} {i : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0xe4#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) (hH8 : H % 8 = 0) (hH : H + 0x10000 ≤ 0x200000) (hq : leafSlot l i < 2048)
    (hhb : htHeight l ≤ 10) (hh : shallow l i ≤ htHeight l) (hi : i < 1000) (hN : htN l ≤ 992)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (leafIdx l i)) (h11 : s.getReg .x11 = BitVec.ofNat 64 (shallow l i)) :
    ∃ t, ColdSteps s 13 13 t ∧ t.pc = entSG.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x118#64) ∧ RegsPreserved [.x5, .x6, .x22] s t ∧
      MemEqOutside [(H + 32 * leafSlot l i, H + 32 * leafSlot l i + 32)] s t ∧ t.getReg .x22 = BitVec.ofNat 64 (i + 1) ∧
      t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i)) = s.getReg .x13 ∧ t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i) + 8#64) = s.getReg .x14 ∧
      t.getMem (BitVec.ofNat 64 (H + 32 * leafSlot l i) + 16#64) = s.getReg .x15 := by
  unfold MEMORY_BYTES at hMhi; have hvm : VM_HI = 0xfe0000 := rfl
  have e1 : (1#64 <<< ((BitVec.ofNat 64 (htHeight l) - BitVec.ofNat 64 (shallow l i) : Word).toNat % 64) : Word) = BitVec.ofNat 64 (2 ^ (htHeight l - shallow l i)) := by
    rw [bv_ofNat_sub hh (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : htHeight l - shallow l i < 2 ^ 64), Nat.mod_eq_of_lt (by omega),
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, shl_ofNat, Nat.one_mul]
  have e2 : (BitVec.ofNat 64 H + (BitVec.ofNat 64 (2 ^ (htHeight l - shallow l i)) + BitVec.ofNat 64 (leafIdx l i)) <<< ((5#64 : Word).toNat % 64) : Word) =
      BitVec.ofNat 64 (H + 32 * leafSlot l i) := by
    rw [← BitVec.ofNat_add, show (5#64 : Word).toNat % 64 = 5 from rfl, shl_ofNat, ← BitVec.ofNat_add, Nat.mul_comm _ (2 ^ 5)]; rfl
  have e4 : (BitVec.ofNat 64 i + 1#64 : Word) = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
  generalize leafSlot l i = q at *
  refine ⟨_, symRun_cold_reloc trSSym rfl (piece (off' := 0xe4#64) treeAt_SG.ht_tree_s3 0 13 (by decide) rfl) s hpc ?_, ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligsSafe, trSSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, e1, e2]
    oblw_safe
  · simp only [SymState.toState_pc, trSSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r21, hm.m8, e4, ult_ofNat (show i + 1 < 2 ^ 64 by omega) (show htN l < 2 ^ 64 by omega)]
    by_cases h0 : i + 1 < htN l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [trSSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, e1, e2] <;> rintro rfl <;> natw at ha' <;> omega
  · exact (congrArg (· + 1#64) h.r22).trans e4
  all_goals
    simp only [SymState.toState_getMem, trSSym.res, memEval, Addr.eval, E.eval, BinOp.eval, h.r21, h.r18, h10, h11, hm.m0, e1, e2, BitVec.add_zero]
    memw

theorem trP_cold {F l tree H M : Nat} {pr op : Word}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112))
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 H)
    (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) :
    ∃ t, ColdSteps s 20 20 t ∧ t.pc = entSG.ht_tree + 0x50#64 ∧ RegsPreserved treeAll s t ∧ MemEqOutside [(F, F + 112)] s t ∧
      TreeRegs t F l tree H M pr op 0 ∧ Saved treeSave F s t ∧ t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16 := by
  unfold MEMORY_BYTES at hFhi; have hvm : VM_HI = 0xfe0000 := rfl
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := treeFrame F
  refine ⟨_, symRun_cold_reloc trPSym rfl (piece (off' := 0#64) treeAt_SG.ht_tree_s0 0 20 (by decide) rfl) s (by rw [hpc, BitVec.add_zero]) ?_ (by decide),
    bv_reloc_off _ _ _ _ (by simp [trPSym.res, E.eval]), SymState.regsPreserved rfl s _, ?_, ⟨?_, ha0, ha1, ha2, ha3, ha4, ha5, rfl⟩, ?_, ?_⟩
  · simp only [Result.obligsSafe, trPSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]
    oblw_safe
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [trPSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have ha' := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] <;> rintro rfl <;> natw at ha' <;> omega
  · simp only [SymState.toState_getReg, trPSym.res, RegFile.get, E.eval, BinOp.eval, hsp, f0, Nat.add_zero]
  · simp only [Saved, treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SymState.toState_getMem, trPSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11] <;> memw
  · simp only [SymState.toState_getMem, trPSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]
    memw

theorem trX_cold {F : Nat} (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0x128#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 13 13 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: treeSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 112) ∧ ∀ p ∈ treeSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi; have hvm : VM_HI = 0xfe0000 := rfl
  have st1 := symRun_cold_reloc trXSym rfl (piece (off' := 0x128#64) treeAt_SG.ht_tree_s4 0 12 (by decide) rfl) s hpc (by
    simp only [Result.obligsSafe, trXSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hsp]; oblw_safe)
  have pc1 := bv_reloc_off entSG.ht_tree 0x128#64 (trXSym.res.pc.eval s) 0x158#64 (by simp [trXSym.res, E.eval])
  have st2 := PSteps.of_ret (P := ColdPC) treeAt_SG.ht_tree_s4 12 rfl (trXSym.res.st.toState s (trXSym.res.pc.eval s + (entSG.ht_tree + 0x128#64 - 0x1000#64)))
    (by rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl) (by rw [SymState.toState_pc, pc1]; exact sgTree_cold 86 (by decide))
  refine ⟨_, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]; exact SymState.regsPreserved (clob := .x2 :: treeSave.map Prod.fst) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]; simp only [SymState.toState_getReg, trXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add]
  · simp only [treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, trXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

theorem trT_cold {F l tree H M : Nat} {pr op : Word} {i : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0x118#64) (h : TreeRegs s F l tree H M pr op i)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = entSG.ht_tree + 0x124#64 ∧ RegsPreserved [.x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem (BitVec.ofNat 64 (F + 96)) ∧ t.getReg .x11 = BitVec.ofNat 64 H ∧ t.getReg .x12 = BitVec.ofNat 64 tree := by
  unfold MEMORY_BYTES at hFhi; have hvm : VM_HI = 0xfe0000 := rfl
  refine ⟨_, symRun_cold_reloc trTSym rfl (piece (off' := 0x118#64) treeAt_SG.ht_tree_s3 13 3 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trTSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, h.r18, h.r9⟩
  · simp only [Result.obligsSafe, trTSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r2]; oblw_safe
  · simp only [SymState.toState_getReg, trTSym.res, RegFile.get, E.eval, BinOp.eval, h.r2, BitVec.ofNat_add]

/-! ### Hybrid `ht_tree` leaf loop -/


private theorem hyb_seqM_run_ex1 {α : Type} {f : Nat → OracleComp HashSpec α} {n m dm K dK B : Nat}
    {I : Nat → List α → MachineState → Prop} (pb : Nat → Bool)
    (huniq : ∀ j1 j2, pb j1 = true → pb j2 = true → j1 = j2)
    (step : ∀ j xs s, j < n → I j xs s →
      HybRun s (f j) (m + if pb j then dm else 0) (fun t a c =>
        I (j + 1) (xs ++ [a]) t ∧ Cost c (K + if pb j then dK else 0) B)) :
    ∀ r j xs s, j + r ≤ n → I j xs s →
      HybRun s (seqM f r j) (r * m + if (List.range r).any (fun k => pb (j + k)) then dm else 0)
        (fun t ys c => I (j + r) (xs ++ ys) t ∧
          Cost c (r * K + if (List.range r).any (fun k => pb (j + k)) then dK else 0) (r * B)) := by
  intro r
  induction r with
  | zero =>
    intro j xs s _ hI
    exact (HybRun.ret []).conseq (by simp) (by rintro t ys c ⟨rfl, rfl, hc⟩ _; simpa [hc, Cost] using hI)
  | succ r ih =>
    intro j xs s hjr hI
    have hsplit : (List.range (r + 1)).any (fun k => pb (j + k)) = (pb j || (List.range r).any (fun k => pb (j + 1 + k))) := by
      rw [List.range_succ_eq_map, List.any_cons, List.any_map, Nat.add_zero]
      congr 1; congr 1; exact funext fun k => by simp only [Function.comp_def]; congr 1; omega
    have hdisj : pb j = true → (List.range r).any (fun k => pb (j + 1 + k)) = false := by
      intro hpj
      cases h : (List.range r).any (fun k => pb (j + 1 + k))
      · rfl
      · rw [List.any_eq_true] at h
        obtain ⟨k, _, hpk⟩ := h
        have := huniq j (j + 1 + k) hpj hpk; omega
    rw [seqM]
    have hmap : ∀ a, (seqM f r (j + 1) >>= fun ys => pure (a :: ys)) = ((a :: ·) <$> seqM f r (j + 1)) := fun a => by simp [map_eq_bind_pure_comp]
    simp_rw [hmap]
    have h1 := step j xs s (by omega) hI
    refine (h1.bind (ideal₂ := fun a => (a :: ·) <$> seqM f r (j + 1))
      (m₂ := r * m + if (List.range r).any (fun k => pb (j + 1 + k)) then dm else 0)
      (P₂ := fun _ _ c1 u bs c2 => I (j + (r + 1)) (xs ++ bs) u ∧
        Cost (c1.add c2) ((r + 1) * K + if (List.range (r + 1)).any (fun k => pb (j + k)) then dK else 0) ((r + 1) * B)) (by
      rintro t a c1 ⟨hI1, hc1⟩ _
      have h2 := (ih (j + 1) (xs ++ [a]) t (by omega) hI1).map (a :: ·)
      refine h2.conseq le_rfl ?_
      rintro u bs c2 ⟨ys, ⟨hI2, hc2⟩, rfl⟩ _
      refine ⟨by simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hI2, ?_⟩
      refine cost_mono (cost_add hc1 hc2) ?_ (by rw [Nat.succ_mul]; omega)
      rw [hsplit]
      cases hpj : pb j
      · simp [Nat.succ_mul]; omega
      · rw [hdisj hpj]; simp [Nat.succ_mul]; omega)).conseq ?_ (by rintro _ _ c ⟨_, _, _, _, _, _, h, _, hc⟩ _; exact hc ▸ h)
    rw [hsplit]
    cases hpj : pb j
    · simp [Nat.succ_mul]; omega
    · rw [hdisj hpj]; simp [Nat.succ_mul]; omega

section TreeLoop
variable {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128} {pre : Option Pre}
  {opn : Option Nat} {ds : List Nat} (C : TreeCtx s F l tree H M pr op seed pre opn ds)
include C

private def leafS (opn : Option Nat) (i : Nat) : Nat := if opn = some i then HTLEAF_STEPS_HYB 1 else HTLEAF_STEPS_HYB 0
private def leafK (opn : Option Nat) (i : Nat) : Nat := if opn = some i then HTLEAF_CYC_HYB 1 else HTLEAF_CYC_HYB 0

theorem getLeaf_hyb (route : FullRouteCold l) (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB)
    (i : Nat) (xs : List (Node × List Node)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M pr op opn s i xs t) (hpc : t.pc = entSG.ht_tree + 0x84#64)
    (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    HybRun t (leaf1M l tree pre ds co i) (leafS opn i + 290) (fun u a c =>
      u.pc = entSG.ht_tree + 0xcc#64 ∧ NodeRegs u .x10 .x11 .x12 a.1 ∧ RegsPreserved callerClob t u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), if opn = some i then opR l opn else (0, 0), (F - 160, F)] t u ∧
      InLeaf l a.1 ∧ (opn = some i → ∀ c < htL l, NodeAt u (BitVec.ofNat 64 (slotA (1 + htChainOff l + c))) (a.2.getD c 0)) ∧
      Cost c (leafK opn i + 290) (htL l * (htW l - 1) + 2 + dblN l)) := by
  obtain ⟨S1, S2, S3, S4⟩ := C.still I.mem
  have hN := htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hF8 := C.F8
  have hvm : VM_HI = 0xfe0000 := rfl; have hmb : MEMORY_BYTES = 16777216 := rfl
  obtain ⟨t1, a1, p1, r1, m1⟩ := trD_cold t hpc I.regs
  by_cases hp : ∃ p, pre = some p ∧ p.lf = i
  · rw [if_pos ((C.hpr i (by omega)).mpr hp)] at p1
    obtain ⟨p, hp, hpi⟩ := hp
    obtain ⟨t2, a2, p2, r2, m2, v0, v1, v2⟩ := trE_cold t1 p1
    rw [show leaf1M l tree pre ds co i = pure (p.nd, []) by rw [hp]; exact if_pos hpi]
    refine (HybRun.of_cold_steps_val (a1.trans a2) (p.nd, [])).conseq (by unfold leafS HTLEAF_STEPS_HYB; split_ifs <;> decide) ?_
    rintro u a c ⟨rfl, rfl, _, hc, hbl, _⟩ _
    obtain ⟨g1, g2, g3⟩ := (S3 p hp).1
    exact ⟨p2, ⟨v0.trans ((m1 _).trans g1), v1.trans ((m1 _).trans g2), v2.trans ((m1 _).trans g3)⟩, r1.trans r2 (by decide) (by decide),
      fun a _ => (m2 a).trans (m1 a), (C.hpre p hp).2.1, fun h => absurd hpi ((C.hopn i h).2.1 p hp),
      ⟨by unfold leafK HTLEAF_CYC_HYB; split_ifs <;> omega, by omega⟩⟩
  · rw [if_neg (fun h => hp ((C.hpr i (by omega)).mp h))] at p1
    have hM : leaf1M l tree pre ds co i = htLeafM l tree i co ds := by
      unfold leaf1M; cases pre with | none => rfl | some p => exact if_neg fun h => hp ⟨p, rfl, h⟩
    rw [hM]
    have R1 := I.regs.keep r1 (by decide)
    obtain ⟨t2, a2, p2, r2, m2, x13⟩ := trF_cold t1 p1 R1
    have mk : ∀ {v : MachineState}, (∀ a, v.getMem a = t.getMem a) → MetaR v M l := fun hv =>
      ⟨(hv _).trans S1.m0, (hv _).trans S1.m8, (hv _).trans S1.m24, (hv _).trans S1.m32, (hv _).trans S1.m104, (hv _).trans S1.m112⟩
    obtain ⟨t3, kk, sv, hkk, a3, p3, r3, m3, y13, hsv⟩ : ∃ t3 kk sv, kk ≤ 1 ∧ ColdSteps t2 kk kk t3 ∧ t3.pc = entSG.ht_tree + 0xac#64 ∧ RegsPreserved [.x13] t2 t3 ∧
        (∀ a, t3.getMem a = t2.getMem a) ∧ t3.getReg .x13 = BitVec.ofNat 64 sv ∧ sv = if opn = some i then slotA (1 + htChainOff l) else 0 := by
      by_cases ho : opn = some i
      · rw [if_pos ((C.hop i (by omega)).mpr ho)] at p2
        obtain ⟨t3, h1, h2, h3, h4, h5⟩ := trG_cold t2 p2 (R1.keep r2 (by decide)) (mk fun a => (m2 a).trans (m1 a)) C.M8 (by omega) C.Mhi
        exact ⟨t3, 1, _, le_rfl, h1, h2, h3, h4, h5, (if_pos ho).symm⟩
      · rw [if_neg (fun h => ho ((C.hop i (by omega)).mp h))] at p2
        exact ⟨t2, 0, 0, by decide, PSteps.refl _, p2, RegsPreserved.refl _ _, fun _ => rfl, x13, (if_neg ho).symm⟩
    have M3 : ∀ a, t3.getMem a = t.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
    have R3 : RegsPreserved [.x13] t t3 := (r1.trans r2 (by decide) (fun _ h => h)).trans r3 (fun _ h => h) (fun _ h => h)
    obtain ⟨t4, a4, p4, r4, m4, x10, x11, x12, x14, x15, x16⟩ := trH_cold t3 p3 (I.regs.keep R3 (by decide)) (mk M3) C.hl C.M8 (by omega) C.Mhi
    obtain ⟨t5, a5, p5, ra5, r5, m5⟩ := call_step_cold treeAt_SG.ht_tree_c1 (sgTree_cold 50 (by decide)) t4 p4
    have M5 : ∀ a, t5.getMem a = t.getMem a := fun a => (m5 a).trans ((m4 a).trans (M3 a))
    have R5 : RegsPreserved callerClob t t5 := (R3.trans r4 (c := callerClob) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
    have k5 : ∀ r ≠ Reg.x1, t5.getReg r = t4.getReg r := fun r hr => r5 r (by simpa using hr)
    have sp5 : (t5.getReg .x2).toNat = F := by rw [(I.regs.keep R5 (by decide)).r2, BitVec.toNat_ofNat]; omega
    have hs0 : slotA (1 + htChainOff l) ≠ 0 := by simp [slotA]
    have run := htLeaf_layout_hyb t5 p5 l tree i co ds cb sv C.hl route hi (cbuf hcb) (coef_keep (rs := []) (fun a _ => M5 a) hco (cbuf hcb) (by simp)) C.hds
      (by rw [hsv]; by_cases ho : opn = some i
          · right; exact ⟨if_pos ho, fun c hc => (M5 _).trans (S4 (by rw [ho]; simp) c hc)⟩
          · left; exact if_neg ho)
      ⟨by rw [sp5]; exact hF8, by rw [sp5]; omega, by rw [sp5]; omega⟩
      ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
      ((k5 _ (by decide)).trans ((r4 _ (by decide)).trans y13)) ((k5 _ (by decide)).trans x14) ((k5 _ (by decide)).trans x15)
      ((k5 _ (by decide)).trans (x16.trans ((R3 _ (by decide)).trans h23)))
    have hls : HTLEAF_STEPS_HYB sv = leafS opn i := by rw [hsv]; unfold leafS HTLEAF_STEPS_HYB; by_cases ho : opn = some i <;> simp [ho, slotA]
    have hlk : HTLEAF_CYC_HYB sv = leafK opn i := by rw [hsv]; unfold leafK HTLEAF_CYC_HYB; by_cases ho : opn = some i <;> simp [ho, slotA]
    refine (HybRun.steps_then ((((a1.trans a2).trans a3).trans a4).trans a5) run).conseq (by omega) ?_
    rintro u a c ⟨c0, c1, _, hc0c, hc0b, _, ⟨⟨q1, q2, q3⟩, q4, q5, q6, q7⟩, _, rfl⟩ _
    refine ⟨by rw [q1, ra5, BitVec.add_assoc]; rfl, q4, R5.trans q2 (fun _ h => h) (fun _ h => h), fun b hb => ?_, q5, fun ho c hc => ?_, ?_⟩
    · rw [q3 b, M5]
      rngs at hb ⊢
      refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, by rw [stk, sp5]; exact hb.2.2.2.2⟩
      have hb3 := hb.2.2.2.1
      by_cases ho : opn = some i
      · rw [if_pos ho] at hb3 hsv
        rcases opR_bd C.hl opn with ⟨e, _⟩ | ⟨_, _, e, _⟩
        · rw [ho] at e; exact absurd e (by simp)
        · rw [e] at hb3; rw [hsv, if_neg hs0]; exact hb3
      · rw [if_neg ho] at hb3 hsv; rw [if_pos hsv]; exact hb3
    · rw [if_pos ho] at hsv
      have := q6 (by rw [hsv]; exact hs0) c hc
      rwa [hsv, show slotA (1 + htChainOff l) + 32 * c = slotA (1 + htChainOff l + c) by simp only [slotA]; omega] at this
    · obtain ⟨q7a, q7b⟩ := q7
      refine ⟨by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega,
              by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega⟩

theorem leaf_step_hyb (route : FullRouteCold l) (co : List Nat) (cb : Word) (hcb : cb = coefBufA ∨ cb = coefBufB)
    (i : Nat) (xs : List (Node × List Node)) (t : MachineState)
    (hi : i < htN l) (I : LeavesInv F l tree H M pr op opn s i xs t) (hpc : t.pc = entSG.ht_tree + 0x84#64)
    (h23 : t.getReg .x23 = cb) (hco : CoefAt t cb co) :
    HybRun t (leaf1M l tree pre ds co i) (leafS opn i + 920) (fun u a c =>
      u.pc = entSG.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x118#64) ∧
      LeavesInv F l tree H M pr op opn s (i + 1) (xs ++ [a]) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co ∧
      Cost c (leafK opn i + 920) (htL l * (htW l - 1) + 2 + dblN l)) := by
  have hN := htN_bd C.hl
  have hb := leafSlot_bd C.hl hi
  have hoR := opR_bd C.hl opn
  have hF := C.Flo; have hMl := C.Mlo; have hMh := C.Mhi; have hH := C.hH; have hF8 := C.F8
  have hvm : VM_HI = 0xfe0000 := rfl; have hmb : MEMORY_BYTES = 16777216 := rfl
  rw [hmb] at hMh
  have hhb : htHeight l ≤ 10 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  refine ((getLeaf_hyb C route co cb hcb i xs t hi I hpc h23 hco).then_steps_var (M := 26) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t1 a c ⟨p1, v1, r1, m1, lt1, o1, c1⟩ _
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
    rw [m1 b, I.mem b hb]; simp only [treeW] at hb; rngs at hb ⊢
    refine ⟨hb.1, hb.2.1, hb.2.2.1, ?_, by omega⟩
    rcases hiR with e | ⟨_, _, e, _⟩
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · rw [e]; exact hb.2.2.2.2.2.1
  have R1 := I.regs.keep r1 kR
  obtain ⟨t2, a2, p2, r2, m2, x10, x11, x13, x14, x15⟩ := trR_cold t1 p1 R1 (C.still mem1).1 C.M8 (by omega) C.Mhi
  obtain ⟨t3, a3, p3, ra3, r3, m3⟩ := call_step_cold treeAt_SG.ht_tree_c2 (sgTree_cold 56 (by decide)) t2 p2
  obtain ⟨t4, a4, y10, y11, p4, r4, m4⟩ := leafPos_spec_cold t3 p3 l i C.hl hi ((r3 _ (by decide)).trans x10) ((r3 _ (by decide)).trans x11)
  have M4 : ∀ b, t4.getMem b = t1.getMem b := fun b => (m4 b (by simp)).trans ((m3 b).trans (m2 b))
  have R4 : RegsPreserved callerClob t1 t4 := (r2.trans r3 (c := callerClob) (by decide) (by decide)).trans r4 (fun _ h => h) (by decide)
  obtain ⟨t5, a5, p5, r5, m5, z22, g0, g8, g16⟩ := trS_cold t4 (by rw [p4, ra3, BitVec.add_assoc]; rfl) (R1.keep R4 kR)
    (C.still (fun b hb => (M4 b).trans (mem1 b hb))).1 C.M8 (by omega) C.Mhi (by omega) (by omega) hb.2.2.1 hhb hb.2.2.2 (by omega) hN y10 y11
  have k4 : ∀ r ∈ [Reg.x13, .x14, .x15], t4.getReg r = t2.getReg r := by
    intro r hr; have h1 : ∀ r ∈ [Reg.x13, .x14, .x15], r ∉ [Reg.x5, .x10, .x11] ∧ r ∉ [Reg.x1] := by decide
    exact (r4 r (h1 r hr).1).trans (r3 r (h1 r hr).2)
  have R5 : RegsPreserved (.x22 :: callerClob) t t5 :=
    ((r1.trans R4 (fun _ h => h) (fun _ h => h)).trans r5 (c := .x22 :: callerClob) (fun _ h => List.mem_cons_of_mem _ h) (by decide))
  have M5 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), iR, (F - 160, F), (H + 32 * leafSlot l i, H + 32 * leafSlot l i + 32)] t t5 := fun b hb => by
    rngs at hb; rw [m5 b (by rngs; exact hb.2.2.2.2.2), M4, m1 b (by rngs; exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩)]
  have hlen := I.len
  have hiR' : iR = (0, 0) ∨ 0x2000 ≤ iR.1 ∧ iR.2 ≤ 0x30a0 := hiR.imp id fun h => ⟨h.1, h.2.1⟩
  have K : ∀ b : Word, (0x1780 ≤ b.toNat ∧ b.toNat < 0x2000 ∨ 0x30a0 ≤ b.toNat ∧ b.toNat < 0x3600 ∨ 0x38d0 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) →
      (b.toNat < H + 32 * leafSlot l i ∨ H + 32 * leafSlot l i + 32 ≤ b.toNat) → t5.getMem b = t.getMem b := fun b h1 h2 h3 => M5 b (by
    rngs; refine ⟨by omega, by omega, by omega, ?_, h2, h3⟩
    rcases hiR' with e | e
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · omega)
  refine ⟨26, 26, t5, le_rfl, PSteps.of_eq (((a2.trans a3).trans a4).trans a5) rfl rfl, fun _ hc2 _ _ => ⟨p5, ?_, (R5 _ (by decide)).trans h23, ?_, ?_⟩⟩
  · have S := I.regs
    refine ⟨⟨(R5 _ (by decide)).trans S.r2, (R5 _ (by decide)).trans S.r8, (R5 _ (by decide)).trans S.r9, (R5 _ (by decide)).trans S.r18,
      (R5 _ (by decide)).trans S.r19, (R5 _ (by decide)).trans S.r20, (R5 _ (by decide)).trans S.r21, z22⟩,
      I.keep.trans R5 (fun _ h => h) (by decide), fun b hb' => ?_, fun p hp => ?_, ?_, by simp [hlen], ?_, fun j hj => ?_, fun lf hlf hj c hc => ?_⟩
    · have hb'' := hb'; simp only [treeW] at hb''; rngs at hb''; rw [m5 b (by rngs; omega), M4, mem1 b hb']
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)]; exact I.saved p hp
    · rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)]; exact I.tab
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact I.lt x h
      · rw [List.mem_singleton.mp h]; exact lt1
    · rw [getD_snoc _ _ _ _ (by omega), hlen]; split_ifs with h
      · have hne := leafSlot_inj C.hl (by omega : j < htN l) hi (by omega)
        have hbj := leafSlot_bd C.hl (by omega : j < htN l)
        obtain ⟨e0, e8, e16⟩ := I.nodes j h
        refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega) (by natw; omega)] <;> assumption
      · obtain rfl : j = i := by omega
        exact ⟨g0.trans ((k4 _ (by decide)).trans (x13.trans v1.1)), g8.trans ((k4 _ (by decide)).trans (x14.trans v1.2.1)),
          g16.trans ((k4 _ (by decide)).trans (x15.trans v1.2.2))⟩
    · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
      have hsl : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
      rw [getD_snoc _ _ _ _ (by omega), hlen]; split_ifs with h
      · have e : iR = (0, 0) := by
          rcases hiR with e | ⟨_, _, _, e⟩
          · exact e
          · rw [hlf] at e; exact absurd (Option.some.inj e) (by omega)
        refine (I.opened lf hlf h c hc).of_memEqOutside M5 ?_ ?_ ?_ <;> rw [hsl, e] <;> rngs <;> natw <;> omega
      · obtain rfl : lf = i := by omega
        refine (o1 hlf c hc).of_memEqOutside (fun b hb => (m5 b hb).trans (M4 b)) ?_ ?_ ?_ <;> rw [hsl] <;> rngs <;> natw <;> omega
  · have hcl := hco.len
    have hbn : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 := by rcases hcb with rfl | rfl <;> decide
    refine coef_keep M5 hco (cbuf hcb) ?_
    rngs; refine ⟨by omega, by omega, by omega, ?_, by omega, by omega⟩
    rcases hiR' with e | e
    · rw [e]; exact Or.inr (Nat.zero_le _)
    · omega
  · obtain ⟨c1a, c1b⟩ := c1
    refine ⟨by simp only [ExecCost.add, Nat.add_zero] at *; omega,
            by simp only [ExecCost.add, Nat.add_zero] at *; omega⟩

theorem group_head_hyb (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 12 * g < htN l)
    (I : LeavesInv F l tree H M pr op opn s (12 * g) xs t) (hpc : t.pc = entSG.ht_tree + 0x50#64) :
    HybRun t (coM seed l tree pre g) (COEFS_STEPS_HYB + 350) (fun u co c =>
      u.pc = entSG.ht_tree + 0x84#64 ∧ LeavesInv F l tree H M pr op opn s (12 * g) xs u ∧
      (∃ cb, (cb = coefBufA ∨ cb = coefBufB) ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ∧ Cost c (COEFS_CYC_HYB + 400) 13) := by
  have hN := htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hvm : VM_HI = 0xfe0000 := rfl; have hmb : MEMORY_BYTES = 16777216 := rfl
  have keepI : ∀ u : MachineState, RegsPreserved (.x23 :: callerClob) t u →
      MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (0x5c00, 0x5f28), (F - 160, F)] t u → LeavesInv F l tree H M pr op opn s (12 * g) xs u := by
    intro u hr hm
    have K : ∀ b : Word, (0x19c0 ≤ b.toNat ∧ b.toNat < 0x4000 ∨ 0x5f28 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) → u.getMem b = t.getMem b :=
      fun b h1 h2 => hm b (by rngs; omega)
    refine ⟨I.regs.keep hr (by decide), I.keep.trans hr (fun _ h => h) (by decide), fun b hb => ?_, fun p hp => ?_, ?_, I.len, I.lt, fun j hj => ?_, fun lf hlf hj c hc => ?_⟩
    · have hb'' := hb; simp only [treeW] at hb''; rngs at hb''; rw [hm b (by rngs; omega), I.mem b hb]
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; omega) (by natw; omega)]; exact I.saved p hp
    · rw [K _ (by natw; omega) (by natw; omega)]; exact I.tab
    · have hbj := leafSlot_bd C.hl (by omega : j < htN l)
      obtain ⟨e0, e8, e16⟩ := I.nodes j hj
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega)] <;> assumption
    · have hso : htChainOff l + htL l ≤ 132 := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
      have hsl : slotA (1 + htChainOff l + c) = 0x2000 + 32 * (1 + htChainOff l + c) := rfl
      have e := I.opened lf hlf hj c hc; rw [hsl] at e ⊢; obtain ⟨e0, e8, e16⟩ := e
      refine ⟨?_, ?_, ?_⟩ <;> rw [K _ (by natw; omega) (by natw; omega)] <;> assumption
  obtain ⟨t1, a1, p1, r1, x6, m1⟩ := trA_cold t hpc I.regs (by omega)
  rw [if_pos (by omega)] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x12, x23⟩ := trB_cold t1 p1 R1 (by omega) x6
  rw [Nat.mul_div_cancel_left _ (by decide)] at p2 x12
  have R12 : RegsPreserved (.x23 :: callerClob) t t2 := r1.trans r2 (by decide) (by decide)
  have M2 : ∀ b, t2.getMem b = t.getMem b := fun b => (m2 b).trans (m1 b)
  have I2 := keepI t2 R12 (fun b _ => M2 b)
  by_cases hp : ∃ p, pre = some p ∧ p.lf / 12 = g
  · rw [if_pos ((C.hprg g (by omega)).mpr hp)] at p2
    obtain ⟨p, hp, hpg⟩ := hp
    rw [show coM seed l tree pre g = pure p.coefs by rw [hp]; exact if_pos hpg]
    refine (HybRun.of_cold_steps_val (a1.trans a2) p.coefs).conseq (by unfold COEFS_STEPS_HYB; decide) ?_
    rintro u a c ⟨rfl, rfl, _, hc, hbl, _⟩ _
    exact ⟨p2, I2, ⟨_, Or.inr rfl, x23, ((C.still I2.mem).2.2.1 p hp).2⟩, ⟨by unfold COEFS_CYC_HYB; omega, by omega⟩⟩
  · rw [if_neg (fun h => hp ((C.hprg g (by omega)).mp h))] at p2
    have hM : coM seed l tree pre g = coefsM seed l tree g := by
      unfold coM; cases pre with | none => rfl | some p => exact if_neg fun h => hp ⟨p, rfl, h⟩
    rw [hM]
    obtain ⟨t3, a3, p3, r3, m3, x10, x11, x13, x14, y23⟩ := trC_cold t2 p2 I2.regs (C.still I2.mem).1 C.M8 (by omega) C.Mhi x23
    obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step_cold treeAt_SG.ht_tree_c0 (sgTree_cold 32 (by decide)) t3 p3
    have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
    have R4 : RegsPreserved (.x23 :: callerClob) t t4 := (R12.trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
    have M4 : ∀ b, t4.getMem b = t.getMem b := fun b => (m4 b).trans ((m3 b).trans (M2 b))
    have I4 := keepI t4 R4 (fun b _ => M4 b)
    have sp4 : (t4.getReg .x2).toNat = F := by rw [I4.regs.r2, BitVec.toNat_ofNat]; omega
    have run := coefs_hyb t4 p4 seed l tree g coefBufA C.hl (by unfold nGrps; omega) (Or.inl rfl)
      ⟨by rw [sp4]; exact hF8, by rw [sp4]; omega, by rw [sp4]; omega⟩ (C.still I4.mem).2.1
      ((k4 _ (by decide)).trans x10) ((k4 _ (by decide)).trans x11) ((k4 _ (by decide)).trans ((r3 _ (by decide)).trans x12))
      ((k4 _ (by decide)).trans x13) ((k4 _ (by decide)).trans x14)
    refine (HybRun.steps_then (((a1.trans a2).trans a3).trans a4) run).conseq (by unfold COEFS_STEPS_HYB; decide) ?_
    rintro u co c ⟨c0, c1, _, hc0c, hc0b, _, ⟨⟨q1, q2, q3⟩, q4, _, q6⟩, _, rfl⟩ _
    refine ⟨by rw [q1, ra4, BitVec.add_assoc]; rfl, keepI u (R4.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)) (fun b hb => ?_),
      ⟨_, Or.inl rfl, (q2 _ (by decide)).trans ((k4 _ (by decide)).trans y23), q4⟩, ?_⟩
    · rw [q3 b, M4]; rngs at hb ⊢; rw [stk, sp4, show coefBufA.toNat = 0x5c00 from rfl]; omega
    · obtain ⟨q6a, q6b⟩ := q6
      refine ⟨by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega,
              by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega⟩

def GRP_STEPS_HYB : Nat := 1275000
def GRP_CYC_HYB : Nat := 1452700

theorem group_step_hyb (route : FullRouteCold l) (g : Nat) (xs : List (Node × List Node)) (t : MachineState) (hg : 12 * g < htN l)
    (I : LeavesInv F l tree H M pr op opn s (12 * g) xs t) (hpc : t.pc = entSG.ht_tree + 0x50#64) :
    HybRun t (coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0) GRP_STEPS_HYB (fun u ys c =>
      u.pc = entSG.ht_tree + (if 12 * g + grpLeaves l g < htN l then 0x50#64 else 0x118#64) ∧
      LeavesInv F l tree H M pr op opn s (12 * g + grpLeaves l g) (xs ++ ys) u ∧
      Cost c GRP_CYC_HYB (12 * (htL l * (htW l - 1) + 2 + dblN l) + 13)) := by
  have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
  have hb := (group_head_hyb C g xs t hg I hpc).bind
    (ideal₂ := fun co => seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0)
    (m₂ := 12 * (HTLEAF_STEPS_HYB 0 + 1000) + 19200)
    (P₂ := fun _ _ c1 u ys c2 =>
      u.pc = entSG.ht_tree + (if 12 * g + grpLeaves l g < htN l then 0x50#64 else 0x118#64) ∧
      LeavesInv F l tree H M pr op opn s (12 * g + grpLeaves l g) (xs ++ ys) u ∧
      Cost (c1.add c2) GRP_CYC_HYB (12 * (htL l * (htW l - 1) + 2 + dblN l) + 13)) (by
    rintro t1 co c1 ⟨p1, I1, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
    have loop := hyb_seqM_run_ex1 (f := fun j => leaf1M l tree pre ds co (12 * g + j)) (n := grpLeaves l g)
      (m := HTLEAF_STEPS_HYB 0 + 1000) (dm := 19200)
      (K := HTLEAF_CYC_HYB 0 + 1000) (dK := 19300) (B := htL l * (htW l - 1) + 2 + dblN l)
      (fun j => decide (opn = some (12 * g + j)))
      (fun j1 j2 h1 h2 => by
        rw [decide_eq_true_eq] at h1 h2
        rw [h1] at h2; have := Option.some.inj h2; omega)
      (I := fun j ys u => u.pc = entSG.ht_tree + (if j < grpLeaves l g then 0x84#64 else if 12 * g + j < htN l then 0x50#64 else 0x118#64) ∧
        LeavesInv F l tree H M pr op opn s (12 * g + j) (xs ++ ys) u ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ?_
      (grpLeaves l g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
    · have hb1 : grpLeaves l g * (HTLEAF_STEPS_HYB 0 + 1000) ≤ 12 * (HTLEAF_STEPS_HYB 0 + 1000) := Nat.mul_le_mul_right _ (by omega)
      refine loop.conseq (by split_ifs <;> exact Nat.add_le_add hb1 (by decide)) ?_
      rintro u ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _
      rw [if_neg (by omega)] at q1
      have hb2 : grpLeaves l g * (HTLEAF_CYC_HYB 0 + 1000) ≤ 12 * (HTLEAF_CYC_HYB 0 + 1000) := Nat.mul_le_mul_right _ (by omega)
      have hb3 : grpLeaves l g * (htL l * (htW l - 1) + 2 + dblN l) ≤ 12 * (htL l * (htW l - 1) + 2 + dblN l) := Nat.mul_le_mul_right _ (by omega)
      exact ⟨by simpa using q1, by simpa using q2, cost_mono (cost_add hc1 hc) (by generalize (List.range (grpLeaves l g)).any _ = b at *; unfold GRP_CYC_HYB COEFS_CYC_HYB; unfold HTLEAF_CYC_HYB at hb2 ⊢; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega) (by omega)⟩
    · rintro j ys u hj ⟨q1, q2, q3, q4⟩
      rw [if_pos hj] at q1
      refine ((leaf_step_hyb C route co cb hcb (12 * g + j) (xs ++ ys) u (by omega) q2 q1 q3 q4).then_steps_var (M := 3) ?_).conseq
        (by unfold leafS HTLEAF_STEPS_HYB; by_cases ho : opn = some (12 * g + j) <;> simp [ho]) (fun _ _ _ h _ => h)
      rintro v a c ⟨e1, e2, e3, e4, e5⟩ _
      rw [List.append_assoc] at e2
      by_cases hj' : j + 1 < grpLeaves l g
      · rw [if_pos (by omega)] at e1
        obtain ⟨w, b1, b2, b3, _, b4⟩ := trA_cold v e1 e2.regs (by have := htN_bd C.hl; omega)
        rw [if_neg (by omega)] at b2
        refine ⟨3, 6, w, le_rfl, b1, fun _ hc2 _ _ => ⟨⟨by rw [b2, if_pos hj'], ?_, (b3 _ (by decide)).trans e3, coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩, ?_⟩⟩
        · have nk : ∀ {a : Word} {nd : Node}, NodeAt v a nd → NodeAt w a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
          exact ⟨e2.regs.keep b3 (by decide), e2.keep.trans b3 (fun _ h => h) (by decide), fun b hb => (b4 b).trans (e2.mem b hb), fun p hp => (b4 _).trans (e2.saved p hp), (b4 _).trans e2.tab,
            e2.len, e2.lt, fun j hj => nk (e2.nodes j hj), fun lf h1 h2 c hc => nk (e2.opened lf h1 h2 c hc)⟩
        · obtain ⟨e5a, e5b⟩ := e5
          exact ⟨by unfold leafK HTLEAF_CYC_HYB at e5a; unfold HTLEAF_CYC_HYB; simp only [ExecCost.add, Nat.add_zero] at *; by_cases ho : opn = some (12 * g + j) <;> simp only [ho, decide_true, decide_false, Nat.one_ne_zero, ↓reduceIte] at e5a ⊢ <;> omega, by simp only [ExecCost.add, Nat.add_zero] at *; omega⟩
      · exact ⟨0, 0, v, by decide, PSteps.refl _, fun _ hc2 _ _ => ⟨⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩,
          ⟨by have h51 := e5.1; unfold leafK HTLEAF_CYC_HYB at h51; unfold HTLEAF_CYC_HYB; simp only [ExecCost.add, Nat.add_zero] at *; by_cases ho : opn = some (12 * g + j) <;> simp only [ho, decide_true, decide_false, Nat.one_ne_zero, ↓reduceIte] at h51 ⊢ <;> omega, by simp only [ExecCost.add, Nat.add_zero] at *; exact e5.2⟩⟩⟩)
  exact hb.conseq (by unfold GRP_STEPS_HYB COEFS_STEPS_HYB HTLEAF_STEPS_HYB; decide) (by rintro _ _ c ⟨_, _, _, _, _, _, h, _, hc⟩ _; exact hc ▸ h)

theorem leaves_run_hyb (route : FullRouteCold l) (t : MachineState) (I : LeavesInv F l tree H M pr op opn s 0 [] t) (hpc : t.pc = entSG.ht_tree + 0x50#64) :
    HybRun t (htLeavesM seed l tree pre ds) (nGrps l * GRP_STEPS_HYB) (fun u xs c =>
      u.pc = entSG.ht_tree + 0x118#64 ∧ LeavesInv F l tree H M pr op opn s (htN l) xs u ∧
      Cost c (nGrps l * GRP_CYC_HYB) (nGrps l * (12 * (htL l * (htW l - 1) + 2 + dblN l) + 13))) := by
  have e : htLeavesM seed l tree pre ds = List.flatten <$> seqM (fun g => coM seed l tree pre g >>= fun co =>
      seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0) (nGrps l) 0 := by
    rw [map_eq_bind_pure_comp]
    cases pre with
    | none => rfl
    | some p =>
      unfold htLeavesM
      refine congrArg (fun f => seqM f (nGrps l) 0 >>= pure ∘ List.flatten) (funext fun g => ?_)
      simp only [coM, leaf1M]; split_ifs <;> rfl
  have hN0 : 0 < htN l := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  have hgn : nGrps l = (htN l + 11) / 12 := rfl
  have loop := hyb_seqM_run (n := nGrps l) (m := GRP_STEPS_HYB) (K := GRP_CYC_HYB) (B := 12 * (htL l * (htW l - 1) + 2 + dblN l) + 13)
    (f := fun g => coM seed l tree pre g >>= fun co => seqM (fun j => leaf1M l tree pre ds co (12 * g + j)) (grpLeaves l g) 0)
    (I := fun g xss u => u.pc = entSG.ht_tree + (if 12 * g < htN l then 0x50#64 else 0x118#64) ∧ LeavesInv F l tree H M pr op opn s (min (12 * g) (htN l)) xss.flatten u) ?_
    (nGrps l) 0 [] t (by omega) ⟨by rw [hpc, if_pos (by omega)], by rw [Nat.mul_zero, Nat.zero_min]; exact I⟩
  · rw [e]
    refine (loop.map List.flatten).conseq le_rfl ?_
    rintro u ys c ⟨xss, ⟨⟨q1, q2⟩, q3⟩, rfl⟩ _
    rw [if_neg (by omega)] at q1
    rw [Nat.min_eq_right (by omega), List.nil_append] at q2
    exact ⟨q1, q2, q3⟩
  · rintro g xss u hg ⟨q1, q2⟩
    have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
    rw [if_pos (by omega)] at q1
    rw [Nat.min_eq_left (by omega)] at q2
    refine (group_step_hyb C route g _ u (by omega) q2 q1).conseq le_rfl ?_
    rintro v ys c ⟨e1, e2, e3⟩ _
    refine ⟨⟨?_, ?_⟩, e3⟩
    · rw [e1]
      by_cases h : 12 * g + grpLeaves l g < htN l
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    · rw [List.flatten_append, List.flatten_singleton, show min (12 * (g + 1)) (htN l) = 12 * g + grpLeaves l g by omega]; exact e2

end TreeLoop

def trCycHyb (l : Nat) : Nat := nGrps l * GRP_CYC_HYB + 2000

end ShrincsGolfCandidate.S2769.Machine.SgTreeHyb
