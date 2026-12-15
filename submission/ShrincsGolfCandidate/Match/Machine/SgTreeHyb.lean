import ShrincsGolfCandidate.Match.SignFacts
import ShrincsGolfCandidate.Match.Machine.HtTreeU
import ShrincsGolfCandidate.Match.Machine.SparseCycle
import ShrincsGolfCandidate.Match.Machine.SgColdLib
import ShrincsGolfCandidate.Match.Machine.SgNatWrap
import ShrincsGolfCandidate.Match.Machine.SgFieldHyb

/-!
# Hybrid VM Specs for `ht_leaf` and `ht_tree` (`SgTreeHyb.lean`)

In `C6-Gold-v2`:
- `CODE_SG_ht_leaf` (`SG_PC_ht_leaf = 0x2188`, slots `1122..1230`) is 100% cold;
- `CODE_ht_tree` (`SG_PC_ht_tree = 0x233c`, live slots `1231..1282` and `1298..1317`,
  with `trR` jumping directly over dead slots `1283..1297`) is 100% cold;
- `CODE_open_pad` (`SG_PC_open_pad = 0x3194`, live slots `2149..2183`) is 100% cold;
- `CODE_SG_trace` (`SG_PC_trace = 0x4ccc`, slots `3891..3951`) is 100% cold;
- Hot native calls inside `ht_leaf` / `ht_tree`:
  - `SgFieldHyb.polyAt_hyb` (cold outer loop + hot native `mulmod`, `≤ 6365` cyc/call)
  - `SgNatWrap.hyb_run_fold_low` / `SgNatWrap.hyb_run_fold_high` (cold prefix + hot native chain/fold loop)
  - `SgFieldHyb.coefs_top` (cold outer loop + hot native `top_cf_limbs`, `≤ 217444` cyc/call)

Exports (in `ShrincsGolfCandidate.S2769.Machine.SgTreeHyb`):
- `lowRouteCold` (`FullRouteCold l` for `l < 3` via `SG_PC_open_pad`)
- `htLeaf_layout_hyb`, `htLeaf_top` (non-active `ht_leaf`, `≤ 192000` steps, `≤ 198000` cyc)
- `htLeaf_active_hyb`, `htLeaf_active_top` (active `ht_leaf` for `l < 3`, `≤ 960000` steps/cyc)
- `sparseLeaf_hyb`, `sparseLeaf_top` (layer-3 sparse checkpointing `ht_leaf`, `≤ 292000` steps, `≤ 297000` cyc)
- `htTree_top` (non-active `ht_tree`, parameterized by `TopRun` spec for `ms_search`)
- `htTreeSparse_top` (layer-3 sparse `ht_tree`, parameterized by `TopRun` spec for `ms_search`)
- `htTreeU_top` (lower-layer `ht_tree` with active leaf `opn`, parameterized by `TopRun` spec for `ms_search`)
-/

namespace ShrincsGolfCandidate.S2769.Machine.SgTreeHyb

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.S2769.Scheme.Fold (foldChainM pairOf)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs hiding CoefAt
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT
  (lfBSym lfGSym lfZSym lfXSym leafFrame piece Saved leafSave leafAll
   layer_cases shl_ofNat below_sp cost_add cost_mono cost_steps simRun_ghost memOut_trans)
open ShrincsGolfCandidate.S2769.Machine
open ShrincsGolfCandidate.S2769.Machine.TreeT
open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgColdLib
open ShrincsGolfCandidate.S2769.Machine.SgNatWrap
open ShrincsGolfCandidate.S2769.Machine.SgFieldHyb

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### 1. Cold ranges, safe memory helpers, and `HybRun` / `TopRun` combinators -/

theorem sgLeaf_cold : ∀ i < 109, ColdPC (entSG.ht_leaf + BitVec.ofNat 64 (4 * i)) :=
  coldRangeFast_spec (pc := entSG.ht_leaf) (n := 109) (by decide +kernel)

theorem sgTree_cold_lo : ∀ i < 52, ColdPC (entSG.ht_tree + BitVec.ofNat 64 (4 * i)) :=
  coldRangeFast_spec (pc := entSG.ht_tree) (n := 52) (by decide +kernel)

theorem sgTree_cold_hi : ∀ i < 20, ColdPC (entSG.ht_tree + 0x10c#64 + BitVec.ofNat 64 (4 * i)) :=
  coldRangeFast_spec (pc := entSG.ht_tree + 0x10c#64) (n := 20) (by decide +kernel)

theorem sgOpenPad_cold : ∀ i < 35, ColdPC (SG_PC_open_pad + BitVec.ofNat 64 (4 * i)) :=
  coldRangeFast_spec (pc := SG_PC_open_pad) (n := 35) (by decide +kernel)

theorem sgTrace_cold : ∀ i < 61, ColdPC (SG_PC_trace + BitVec.ofNat 64 (4 * i)) :=
  coldRangeFast_spec (pc := SG_PC_trace) (n := 61) (by decide +kernel)

theorem av8_hi {a : Word} (h8 : a.toNat % 8 = 0) (hlo : VM_HI ≤ a.toNat) (hhi : a.toNat + 8 ≤ MEMORY_BYTES) :
    safeAccessValid a 8 = true :=
  safeAccessValid_of_nat a 8 hhi h8 (Or.inr hlo)

theorem av8_lo {a : Word} (h8 : a.toNat % 8 = 0) (hhi : a.toNat + 8 ≤ VM_LO) :
    safeAccessValid a 8 = true := by
  have hmb : VM_LO ≤ MEMORY_BYTES := by decide
  exact safeAccessValid_of_nat a 8 (by omega) h8 (Or.inl (by omega))

private theorem av8_nat_lo {n : Nat} (h8 : n % 8 = 0) (hhi : n + 8 ≤ VM_LO) :
    safeAccessValid (BitVec.ofNat 64 n) 8 = true := by
  have hlt : n < 2 ^ 64 := by unfold VM_LO at hhi; omega
  apply av8_lo <;> (rw [bv_ofNat_toNat_of_lt hlt]; omega)

private theorem av8_nat_hi {n : Nat} (h8 : n % 8 = 0) (hlo : VM_HI ≤ n) (hhi : n + 8 ≤ MEMORY_BYTES) :
    safeAccessValid (BitVec.ofNat 64 n) 8 = true := by
  have hlt : n < 2 ^ 64 := by unfold MEMORY_BYTES at hhi; omega
  apply av8_hi <;> (rw [bv_ofNat_toNat_of_lt hlt]; omega)

macro "oblw_safe" : tactic => `(tactic| (
  repeat' apply And.intro
  all_goals (
    (try simp only [BitVec.add_zero, bv_ofNat_add] at *)
    first
    | trivial
    | (apply av8_nat_lo; all_goals ((try simp only [VM_LO, VM_HI, MEMORY_BYTES] at *); omega))
    | (apply av8_nat_hi; all_goals ((try simp only [VM_LO, VM_HI, MEMORY_BYTES] at *); omega))
    | (apply av8_lo; all_goals ((try simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI, MEMORY_BYTES] at *); (try natw); omega))
    | (apply av8_hi; all_goals ((try simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI, MEMORY_BYTES] at *); (try natw); omega))
    | (intro hne; have hto := congrArg BitVec.toNat hne; (try simp only [BitVec.toNat_add, BitVec.toNat_ofNat, VM_LO, VM_HI, MEMORY_BYTES] at hto); (try natw at hto); omega))))

theorem call_step_cold {pc target : Word} (h : CallAt signImage pc target) (hc : ColdPC pc)
    (s : MachineState) (hp : s.pc = pc) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = target ∧ t.getReg .x1 &&& ~~~1#64 = pc + 4#64 ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w, off, hc_at, hdec, htgt⟩ := h
  have hf : fetch sgGuestImage s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at (codeAt_sgGuest_of_sign hc_at) 0 w rfl s (by rw [hp, BitVec.add_zero]), hdec]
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
  have hcodeG := codeAt_sgGuest_of_sign hcode
  intro cnt
  induction cnt with
  | zero =>
    intro cur hcur8 hlo_cur hcnt s hpc hx5 hx6
    have hobl : zeroLoopSym.res.obligsSafe s := by
      simp only [Result.obligsSafe, zeroLoopSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hx5, BitVec.add_zero, and_true]
      exact av8_lo (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hcur8) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    have hst := symRun_psteps_reloc zeroLoopSym (by decide) hcodeG hcold s hpc hobl (by decide)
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
    have hst := symRun_psteps_reloc zeroLoopSym (by decide) hcodeG hcold s hpc hobl (by decide)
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

theorem hybRun_inv {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : α → Prop}
    (hr : HybRun g ideal m P) (hq : PathInv Q ideal) :
    HybRun g ideal m (fun u a c => P u a c ∧ Q a) :=
  fun h hm => ((hr h hm).inv hq).conseq le_rfl fun _ _ _ ⟨⟨g', hm', hf', hp⟩, ha⟩ _ => ⟨g', hm', hf', hp, ha⟩

theorem topRun_inv {g : MachineState} {α : Type} {ideal : OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} {Q : α → Prop}
    (hr : TopRun g ideal m P) (hq : PathInv Q ideal) :
    TopRun g ideal m (fun u a c => P u a c ∧ Q a) :=
  fun h hm => ((hr h hm).inv hq).conseq le_rfl fun _ _ _ ⟨⟨g', hm', hp⟩, ha⟩ _ => ⟨g', hm', hp, ha⟩

theorem hybRun_ghost {s : MachineState} {α γ : Type} (g0 : γ) {y : OracleComp HashSpec (α × γ)} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} (h : HybRun s (Prod.fst <$> y) m P) :
    HybRun s y m (fun t x c => P t x.1 c) :=
  fun hs hm => (simRun_ghost g0 (h hs hm)).conseq le_rfl fun _ _ _ ⟨g', hm', hf', hp⟩ _ => ⟨g', hm', hf', hp⟩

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

theorem top_seqM_run {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop}
    {n m K B : Nat} (step : ∀ i xs s, i < n → I i xs s → TopRun s (f i) m (fun t x c => I (i + 1) (xs ++ [x]) t ∧ Cost c K B)) :
    ∀ k i xs s, i + k ≤ n → I i xs s → TopRun s (seqM f k i) (k * m) (fun t ys c => I (i + k) (xs ++ ys) t ∧ Cost c (k * K) (k * B)) := by
  intro k
  induction k with
  | zero =>
    intro i xs s _ hi
    exact (TopRun.ret []).conseq (by omega) (by rintro t ys c ⟨rfl, rfl, hc⟩ _; simpa [hc, Cost] using hi)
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

theorem top_seqM_run_ex1 {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop}
    {n m dm K dK B : Nat} (pb : Nat → Bool) (huniq : ∀ i j, pb i = true → pb j = true → i = j)
    (step : ∀ i xs s, i < n → I i xs s →
      TopRun s (f i) (m + if pb i then dm else 0) (fun t x c => I (i + 1) (xs ++ [x]) t ∧ Cost c (K + if pb i then dK else 0) B)) :
    ∀ r j xs s, j + r ≤ n → I j xs s →
      TopRun s (seqM f r j) (r * m + if (List.range r).any (fun k => pb (j + k)) then dm else 0)
        (fun t ys c => I (j + r) (xs ++ ys) t ∧
          Cost c (r * K + if (List.range r).any (fun k => pb (j + k)) then dK else 0) (r * B)) := by
  intro r
  induction r with
  | zero =>
    intro j xs s _ hI
    exact (TopRun.ret []).conseq (by simp) (by rintro t ys c ⟨rfl, rfl, hc⟩ _; simpa [hc, Cost] using hI)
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

/-! ### 2. Cold blocks of `ht_leaf` -/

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
  refine ⟨_, symRun_cold_reloc lfBSym rfl treeAt_SG.ht_leaf_s1 s hpc (by simp [Result.obligsSafe, lfBSym.res, Oblig.allSafe]),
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

theorem lfG_cold {F l tree lf sv : Nat} {cb : Word} {c : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x104#64) (h : LeafRegs s F l tree lf sv cb c) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = entSG.ht_leaf + 0x114#64 ∧ RegsPreserved [.x14, .x15, .x16, .x17] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x14 = BitVec.ofNat 64 tree ∧ t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x17 = 0#64 :=
  ⟨_, symRun_cold_reloc lfGSym rfl treeAt_SG.ht_leaf_s3 s hpc (by simp [Result.obligsSafe, lfGSym.res, Oblig.allSafe]),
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
    oblw_safe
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
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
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
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9] <;> rintro rfl <;> natw at ha' <;> omega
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
  have hzcold : ∀ j < 3, ColdPC (entSG.ht_leaf + 0x58#64 + BitVec.ofNat 64 (4 * j)) :=
    coldRangeFast_spec (pc := entSG.ht_leaf + 0x58#64) (n := 3) (by decide +kernel)
  obtain ⟨t2, st2, pc2, r2, z2, m2⟩ := zeroLoop_cold hz hzcold 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide)
    47 0x1600 (by decide) le_rfl (by decide) t1 pc1 w5 w6
  have st3 := symRun_cold_reloc lfZSym rfl (piece (off' := 0x64#64) treeAt_SG.ht_leaf_s0 25 1 (by decide) rfl) t2 (by rw [pc2, BitVec.add_assoc]; rfl)
    (by simp [Result.obligsSafe, lfZSym.res, Oblig.allSafe])
  generalize hq : lfZSym.res.pc.eval t2 + (entSG.ht_leaf + 0x64#64 - 0x1000#64) = q3 at st3
  have r3 : RegsPreserved [.x27] t2 (lfZSym.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 := SymState.memEq_of_nil (st := lfZSym.res.st) rfl t2 q3
  have k : ∀ r, r ∉ [Reg.x27, .x5] → (lfZSym.res.st.toState t2 q3).getReg r = t1.getReg r := fun r hr =>
    (r3 r (fun h => hr (by simp_all))).trans (r2 r (fun h => hr (by simp_all)))
  refine ⟨_, PSteps.of_eq ((st1'.trans st2).trans st3) (by simp [lfZSym.res]) (by simp [lfZSym.res]),
    hq.symm.trans (bv_reloc_off _ _ _ _ (by simp [lfZSym.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide), fun a ha => ?_,
    ⟨(k _ (by decide)).trans v1, (k _ (by decide)).trans (w8.trans ha0), (k _ (by decide)).trans (w9.trans ha1), (k _ (by decide)).trans (w18.trans ha2),
      (k _ (by decide)).trans (w19.trans ha3), (k _ (by decide)).trans (w20.trans ha4), (k _ (by decide)).trans (w21.trans ha5),
      (k _ (by decide)).trans (w22.trans ha6), rfl⟩, (k _ (by decide)).trans w24,
    (sv1.keep m2 (by decide) (by omega) (by simp only [List.forall_mem_singleton]; omega) (by decide)).keep (rs := []) (fun a _ => m3 a) (by decide) (by omega)
      (by simp) (by decide), fun n h1 h2 h3 => (m3 _).trans (z2 n h1 h2 h3)⟩
  rw [m3, m2 a (by intro r hr; exact ha r (by simp_all)), m1 a (by intro r hr; exact ha r (by simp_all))]

theorem lfX_cold {F : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x184#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 12 12 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: leafSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 128) ∧ ∀ p ∈ leafSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi
  have hvm : VM_HI = 0xfe0000 := rfl
  have st1 := symRun_cold_reloc lfXSym rfl (piece (off' := 0x184#64) treeAt_SG.ht_leaf_s5 0 11 (by decide) rfl) s hpc (by
    simp only [Result.obligsSafe, lfXSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, hsp]
    oblw_safe)
  have pc1 := bv_reloc_off entSG.ht_leaf 0x184#64 (lfXSym.res.pc.eval s) 0x1b0#64 (by simp [lfXSym.res, E.eval])
  have st2 := PSteps.of_ret (P := ColdPC) (codeAt_sgGuest_of_sign treeAt_SG.ht_leaf_s5) 11 rfl
    (lfXSym.res.st.toState s (lfXSym.res.pc.eval s + (entSG.ht_leaf + 0x184#64 - 0x1000#64)))
    (by rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl)
    (by rw [SymState.toState_pc, pc1]; exact sgLeaf_cold 108 (by decide))
  refine ⟨_, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x2 :: leafSave.map Prod.fst) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [SymState.toState_getReg, lfXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]
  · simp only [leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, lfXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

theorem lfQ_cold {F l tree lf sv : Nat} {cb : Word}
    (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x140#64) (h : LeafRegs s F l tree lf sv cb (htL l)) (hl : l < 4)
    (hm : Nat) (h24 : s.getReg .x24 >>> (htL l - 3) = BitVec.ofNat 64 hm) :
    ∃ t, ColdSteps s 14 17 t ∧ t.pc = entSG.ht_leaf + 0x15c#64 ∧ RegsPreserved (.x24 :: callerClob) s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) ∧
      t.getReg .x11 = BitVec.ofNat 64 (0x70000 + 96 * lf) ∧
      t.getReg .x12 = BitVec.ofNat 64 (0x70000 + 96 * lf + 96) ∧ t.getReg .x24 = BitVec.ofNat 64 hm := by
  obtain ⟨hL1, hL2, -⟩ := htL_bd hl
  have a1 := symRun_cold_reloc lfNSym rfl (piece (off' := 0x140#64) treeAt_SG.ht_leaf_s4 10 1 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, lfNSym.res, Oblig.allSafe])
  have p1 : lfNSym.res.pc.eval s + (entSG.ht_leaf + 0x140#64 - 0x1000#64) = entSG.ht_leaf + 0x144#64 :=
    bv_reloc_off _ _ _ _ (by simp [lfNSym.res, E.eval])
  rw [p1] at a1
  have r1 : RegsPreserved [.x10] s (lfNSym.res.st.toState s (entSG.ht_leaf + 0x144#64)) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (lfNSym.res.st.toState s (entSG.ht_leaf + 0x144#64)).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x1 : (lfNSym.res.st.toState s (entSG.ht_leaf + 0x144#64)).getReg .x10 = BitVec.ofNat 64 (htL l) := by
    simp only [SymState.toState_getReg, lfNSym.res, RegFile.get, E.eval, BinOp.eval, h.r20, BitVec.add_zero]
  have q1 : (lfNSym.res.st.toState s (entSG.ht_leaf + 0x144#64)).pc = entSG.ht_leaf + 0x144#64 := rfl
  generalize lfNSym.res.st.toState s (entSG.ht_leaf + 0x144#64) = s1 at *
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step_cold treeAt_SG.ht_leaf_c5 (sgLeaf_cold 81 (by decide)) s1 q1
  obtain ⟨s3, a3, x10, x24, p3, r3, m3⟩ := foldBuf_cold s2 (htL l) p2 (by omega) hL2 ((r2 _ (by decide)).trans x1)
  rw [ra2, BitVec.add_assoc] at p3
  have R3 : RegsPreserved (.x24 :: callerClob) s s3 :=
    ((r1.trans r2 (by decide) (by decide) : RegsPreserved (.x24 :: callerClob) s s2)).trans r3 (fun _ h => h) (by decide)
  have M3 : ∀ a, s3.getMem a = s.getMem a := fun a => (m3 a).trans ((m2 a).trans (m1 a))
  have y24 : s3.getReg .x24 = BitVec.ofNat 64 hm := by rw [x24, r2 _ (by decide), r1 _ (by decide), h24]
  have y18 : s3.getReg .x18 = BitVec.ofNat 64 lf := (R3 _ (by decide)).trans h.r18
  have a4 := symRun_cold_reloc lfRSym rfl (piece (off' := 0x148#64) treeAt_SG.ht_leaf_s6 0 5 (by decide) rfl) s3 p3 (by trivial)
  have e : (0x70000#64 : Word) + BitVec.ofNat 64 lf * 96#64 = BitVec.ofNat 64 (0x70000 + 96 * lf) := by
    rw [Nat.mul_comm, BitVec.ofNat_add, BitVec.ofNat_mul]
  refine ⟨_, ((a1.trans a2).trans a3).trans a4, bv_reloc_off _ _ _ _ (by simp [lfRSym.res, E.eval]),
    R3.trans (SymState.regsPreserved (clob := callerClob) rfl s3 _) (fun _ h => h) (by decide),
    fun a => (SymState.memEq_of_nil rfl s3 _ a).trans (M3 a), ?_, ?_, ?_, ?_⟩
  all_goals simp only [SymState.toState_getReg, lfRSym.res, RegFile.get, E.eval, BinOp.eval, x10, y18, y24]
  · rw [BitVec.add_comm]; exact e
  · rw [BitVec.ofNat_add (0x70000 + 96 * lf) 96, ← e, BitVec.add_comm (0x70000#64 : Word), BitVec.add_assoc]; rfl

theorem lfU_cold (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x15c#64)
    (a b j m : Nat) (ha : a % 8 = 0) (ha' : a < 0x1800) (hb : b % 8 = 0) (hb' : b ≤ 0x87400)
    (hj : j < 3) (hm : m < 8)
    (x10 : s.getReg .x10 = BitVec.ofNat 64 a) (x11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (x12 : s.getReg .x12 = BitVec.ofNat 64 (b + 96 - 32 * j)) (x24 : s.getReg .x24 = BitVec.ofNat 64 m) :
    ∃ t, ColdSteps s 10 10 t ∧ t.pc = entSG.ht_leaf + (if j + 1 < 3 then 0x15c#64 else 0x184#64) ∧
      RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(b, b + 32)] s t ∧
      t.getReg .x10 = BitVec.ofNat 64 (a + 16) ∧ t.getReg .x11 = BitVec.ofNat 64 (b + 32) ∧
      t.getReg .x12 = s.getReg .x12 ∧ t.getReg .x24 = BitVec.ofNat 64 (m / 2) ∧
      t.getMem (BitVec.ofNat 64 b) = s.getMem (BitVec.ofNat 64 (a + 16)) ∧
      t.getMem (BitVec.ofNat 64 b + 8#64) = s.getMem (BitVec.ofNat 64 (a + 24)) ∧
      t.getMem (BitVec.ofNat 64 b + 16#64) = BitVec.ofNat 64 (m % 2) := by
  have e1 : (BitVec.ofNat 64 a + 16#64 : Word) = BitVec.ofNat 64 (a + 16) := (BitVec.ofNat_add _ _).symm
  have e2 : (BitVec.ofNat 64 a + 24#64 : Word) = BitVec.ofNat 64 (a + 24) := (BitVec.ofNat_add _ _).symm
  have e3 : (BitVec.ofNat 64 b + 32#64 : Word) = BitVec.ofNat 64 (b + 32) := (BitVec.ofNat_add _ _).symm
  have e4 : BitVec.ofNat 64 m &&& 1#64 = BitVec.ofNat 64 (m % 2) := by interval_cases m <;> decide
  have e5 : BitVec.ofNat 64 m >>> ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 (m / 2) := by interval_cases m <;> decide
  refine ⟨_, symRun_cold_reloc lfUSym rfl (piece (off' := 0x15c#64) treeAt_SG.ht_leaf_s6 5 10 (by decide) rfl) s hpc ?_,
    ?_, SymState.regsPreserved rfl s _, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [Result.obligsSafe, lfUSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, BinOp.eval, x10, x11, BitVec.add_zero]
    oblw_safe
  · simp only [SymState.toState_pc, lfUSym.res, E.eval, CmpOp.eval, BinOp.eval, x11, x12, e3]
    have h : (BitVec.ofNat 64 (b + 32)).ult (BitVec.ofNat 64 (b + 96 - 32 * j)) = decide (j + 1 < 3) := by
      rw [bv_ult_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact decide_eq_decide.mpr (by omega)
    rw [h]
    by_cases h0 : j + 1 < 3 <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    simp only [lfUSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have hh := ha _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, x11, BitVec.add_zero] <;> rintro rfl <;> natw at hh <;> omega
  · simp only [SymState.toState_getReg, lfUSym.res, RegFile.get, E.eval, BinOp.eval, x10, e1]
  · simp only [SymState.toState_getReg, lfUSym.res, RegFile.get, E.eval, BinOp.eval, x11, e3]
  · simp only [SymState.toState_getReg, lfUSym.res, RegFile.get, E.eval, BinOp.eval, x24, e5]
  all_goals
    simp only [SymState.toState_getMem, lfUSym.res, memEval, Addr.eval, E.eval, BinOp.eval, x10, x11, x24, e1, e2, e4, BitVec.add_zero]
    memw

theorem copy_ends_cold (s : MachineState) (a b : Nat) (ys : List Node) (hlen : ys.length = 3)
    (ha : a % 8 = 0) (ha' : a + 64 ≤ 0x1800) (hb : b % 8 = 0) (hb0 : 0x70000 ≤ b) (hb' : b + 96 ≤ 0x87400)
    (src : ∀ i < 3, s.getMem (BitVec.ofNat 64 (a + 16 * i + 16)) = nodeLo0 (ys.getD i 0) ∧
        s.getMem (BitVec.ofNat 64 (a + 16 * i + 24)) = nodeLo1 (ys.getD i 0))
    (pc : s.pc = entSG.ht_leaf + 0x15c#64) (x10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (x11 : s.getReg .x11 = BitVec.ofNat 64 b) (x12 : s.getReg .x12 = BitVec.ofNat 64 (b + 96))
    (x24 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf ys)) :
    ∀ j ≤ 3, ∃ t, ColdSteps s (10 * j) (10 * j) t ∧
      t.pc = entSG.ht_leaf + (if j < 3 then 0x15c#64 else 0x184#64) ∧
      RegsPreserved (.x24 :: callerClob) s t ∧ MemEqOutside [(b, b + 32 * j)] s t ∧
      t.getReg .x10 = BitVec.ofNat 64 (a + 16 * j) ∧ t.getReg .x11 = BitVec.ofNat 64 (b + 32 * j) ∧
      t.getReg .x12 = BitVec.ofNat 64 (b + 96) ∧ t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf ys / 2 ^ j) ∧
      ∀ i < j, NodeAt t (BitVec.ofNat 64 (b + 32 * i)) (ys.getD i 0) := by
  intro j hj
  induction j with
  | zero =>
    exact ⟨s, PSteps.refl s, pc, fun _ _ => rfl, fun _ _ => rfl, x10, x11, x12, by simpa using x24, fun i h => absurd h (by omega)⟩
  | succ j ih =>
    obtain ⟨u, st, up, ur, um, u10, u11, u12, u24, slots⟩ := ih (by omega)
    rw [if_pos (by omega)] at up
    have hm := hiMaskOf_lt_pow ys
    rw [hlen] at hm
    obtain ⟨t, st', tp, tr, tm, t10, t11, t12, t24, g0, g8, g16⟩ :=
      lfU_cold u up (a + 16 * j) (b + 32 * j) j (hiMaskOf ys / 2 ^ j)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        ((Nat.div_le_self _ _).trans_lt hm) u10 u11 (by rw [u12]; congr 1; omega) u24
    refine ⟨t, PSteps.of_eq (st.trans st') (by omega) (by omega), tp,
      ur.trans tr (fun _ h => h) (fun _ h => h), memOut_trans um tm (by intro a h; mout) (by intro a h; mout),
      t10, t11, t12.trans u12, ?_, ?_⟩
    · rw [t24, Nat.div_div_eq_div_mul, pow_succ]
    · intro i hi
      by_cases he : i = j
      · subst i
        have hsrc := src j (by omega)
        have hhi := hiMaskOf_bit ys (i := j) (by omega)
        rw [← List.getD_eq_getElem ys 0 (show j < ys.length by omega)] at hhi
        refine ⟨g0.trans ((um _ ?_).trans hsrc.1), g8.trans ((um _ ?_).trans hsrc.2), g16.trans (congrArg _ hhi)⟩ <;>
          simp only [List.forall_mem_singleton] <;> natw <;> omega
      · exact (slots i (by omega)).of_memEqOutside tm
          (by simp only [List.forall_mem_singleton]; natw; omega)
          (by simp only [List.forall_mem_singleton]; natw; omega)
          (by simp only [List.forall_mem_singleton]; natw; omega)

theorem leafTail_core_cold {F l tree lf sv : Nat} {cb : Word} (s : MachineState)
    (hl : l < 4) (hlf : lf < 992) (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 128)) (xs : List (Node × Node)) (t : MachineState)
    (I : LeafInv entSG F l tree lf sv cb s (htL l) xs t) :
    ∃ u, ColdSteps t 56 59 u ∧ u.pc = s.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved callerClob s u ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), saveR sv l,
        (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), (F - 32, F + 128)] s u ∧
      staged u lf ((xs.drop (foldA l)).map Prod.fst) ∧
      MemEqOutside [(0x70000 + 96 * lf, 0x70000 + 96 * lf + 96)] t u := by
  obtain ⟨hL1, hL2, hW1, hW2, hA, _⟩ := htL_bd hl
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hvm : VM_HI = 0xfe0000 := rfl
  have hlen := I.len
  have hld : ((xs.drop (foldA l)).map Prod.fst).length = 3 := by rw [List.length_map, List.length_drop]; omega
  have hhm : hiMaskOf ((xs.drop (foldA l)).map Prod.fst) < 2 ^ 24 :=
    lt_of_lt_of_le (hiMaskOf_lt_pow _) (Nat.pow_le_pow_right (by decide) (by omega))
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
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (hhm.trans (by decide)),
      Nat.shiftRight_eq_div_pow, e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add]
  obtain ⟨t1, a1, p1, r1, m1, x10, x11, x12, x24⟩ := lfQ_cold t (by rw [I.pc, if_neg (by omega)]) I.regs hl _ h24
  let ys := (xs.drop (foldA l)).map Prod.fst
  have src : ∀ i < 3, t1.getMem (BitVec.ofNat 64 (0x15d0 + 16 * htL l + 16 * i + 16)) = nodeLo0 (ys.getD i 0) ∧
      t1.getMem (BitVec.ofNat 64 (0x15d0 + 16 * htL l + 16 * i + 24)) = nodeLo1 (ys.getD i 0) := by
    intro i hi
    have e : ys.getD i 0 = (xs.getD (foldA l + i) 0).1 := by
      unfold ys
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_map, List.getElem_drop, List.getD_eq_getElem _ _ (by omega)]
    rw [m1, m1, e, show 0x15d0 + 16 * htL l + 16 * i + 16 = 0x1610 + 16 * (foldA l + i) by omega,
      show 0x15d0 + 16 * htL l + 16 * i + 24 = 0x1618 + 16 * (foldA l + i) by omega]
    exact I.ends _ (by omega)
  obtain ⟨t4, a4, p4, r4, m4, _, _, _, _, slots⟩ :=
    copy_ends_cold t1 _ _ ys hld (by omega) (by omega) (by omega) (by omega) (by omega) src p1 x10 x11 x12 x24 3 le_rfl
  have R4 := r1.trans (c := .x24 :: callerClob) r4 (fun _ h => h) (fun _ h => h)
  have sv4 : Saved leafSave F s t4 := by
    intro p hp
    have h104 : p.2 ≤ 96 := by revert p; decide
    rw [m4 _ (by simp only [List.forall_mem_singleton]; natw; omega), m1, I.saved p hp]
  obtain ⟨t5, a5, p5, r5, m5, v5, s5⟩ := lfX_cold t4 p4 ((R4 _ (by decide)).trans I.regs.r2) hF8 hFlo hFhi
  have S5 : ∀ p ∈ leafSave, t5.getReg p.1 = s.getReg p.1 := fun p hp => (s5 p hp).trans (sv4 p hp)
  refine ⟨t5, (a1.trans a4).trans a5, ?_, ?_, fun a ha => ?_, ⟨hld, fun j hj => ?_⟩, fun a ha => (m5 a).trans ((m4 a ha).trans (m1 a))⟩
  · rw [p5, S5 (.x1, 0) (by decide)]
  · have sub1 : ∀ r ∈ Reg.x2 :: leafSave.map Prod.fst, r ∈ leafAll := by decide
    have sub2 : ∀ r ∈ leafAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ leafSave.map Prod.fst := by decide
    have R5 : ∀ r, r ∉ leafAll → t5.getReg r = s.getReg r := fun r hr =>
      ((r5 r (fun h => hr (sub1 r h))).trans (R4 r (fun h => hr ((by decide : ∀ r ∈ Reg.x24 :: callerClob, r ∈ leafAll) r h)))).trans (I.keep r hr)
    intro r hr
    by_cases h2 : r = .x2
    · subst h2; exact v5.trans hsp.symm
    by_cases h3 : r ∈ leafSave.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h3
      exact S5 p hp
    · refine R5 r fun h => ?_
      rcases sub2 r h with h | h | h
      exacts [hr h, h2 h, h3 h]
  · rw [m5, m4 a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢; omega), m1, I.mem a]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.2⟩
  · have e := slots j hj
    unfold NodeAt at e ⊢
    simp only [m5]
    exact e

/-! ### 3. Hybrid non-active `ht_leaf` (`l < 3` via `lowRouteCold`) -/

def RtHyb (l c r a b : Nat) : Prop :=
  (c < foldA l ∧ r = 214 ∧ a = 22 ∧ b = 24) ∨
  (c = foldA l ∧ r = (if l % 2 = 0 then 4050 else 4400) ∧ a = 26 ∧ b = 28) ∨
  (foldA l < c ∧ r = 712 ∧ a = 26 ∧ b = 28)

def FoldEntryCold (pc target : Word) (s : MachineState) (extra : Nat) : Prop :=
  ∃ t n, n ≤ 1 + extra ∧ ColdSteps s n n t ∧ t.pc = target ∧
    t.getReg .x1 &&& ~~~1#64 = pc + 4#64 ∧ RegsPreserved [.x1, .x5] s t ∧ ∀ a, t.getMem a = s.getMem a

def FullRouteCold (l : Nat) : Prop :=
  ∀ s : MachineState, s.pc = entSG.ht_leaf + 0x114#64 → s.getReg .x8 = BitVec.ofNat 64 l →
    FoldEntryCold (entSG.ht_leaf + 0x114#64) entSG.run_fold s 3

theorem directEntryCold {pc target : Word} (h : CallAt signImage pc target) (hc : ColdPC pc)
    (s : MachineState) (hp : s.pc = pc) (extra : Nat) : FoldEntryCold pc target s extra := by
  obtain ⟨t, st, p, a, r, m⟩ := call_step_cold h hc s hp
  exact ⟨t, 1, by omega, st, p, a, r.mono (by decide), m⟩

theorem lowRouteCold {l : Nat} (hl : l < 3) : FullRouteCold l := by
  intro s hp h8
  obtain ⟨t, st, pt, rt, r, m⟩ := call_step_cold treeAt_SG.ht_leaf_c3 (sgLeaf_cold 69 (by decide)) s hp
  have t8 := (r .x8 (by decide)).trans h8
  have a : ColdSteps t 2 2 (HtS.lowCheck.res.toState t) :=
    symRun_cold_sound HtS.lowCheck (CodeAt.sub codeAt_SG_open_pad 0 2 (by decide)) t pt
      (by simp [Result.obligsSafe, HtS.lowCheck.res, Oblig.allSafe])
  have p : (HtS.lowCheck.res.toState t).pc = SG_PC_open_pad + 8#64 := by
    interval_cases l <;> simp only [Result.toState_pc, HtS.lowCheck.res, E.eval, CmpOp.eval, t8] <;> decide
  have b : ColdSteps (HtS.lowCheck.res.toState t) 1 1 (HtS.lowJump.res.toState (HtS.lowCheck.res.toState t)) :=
    symRun_cold_sound HtS.lowJump (CodeAt.sub codeAt_SG_open_pad 2 1 (by decide)) _ p
      (by simp [Result.obligsSafe, HtS.lowJump.res, Oblig.allSafe])
  have r1 : RegsPreserved [.x5] t (HtS.lowCheck.res.toState t) := SymState.regsPreserved rfl t _
  have r2 : RegsPreserved [] (HtS.lowCheck.res.toState t) (HtS.lowJump.res.toState (HtS.lowCheck.res.toState t)) :=
    SymState.regsPreserved rfl _ _
  refine ⟨_, 4, le_rfl, (st.trans a).trans b, rfl, ?_,
    (r.trans r1 (c := [.x1, .x5]) (by decide) (by decide)).trans r2 (fun _ h => h) (by decide), m⟩
  rw [r2 .x1 (by decide), r1 .x1 (by decide), rt]

theorem chainStart_hyb {F l tree lf sv : Nat} {cb : Word} {c : Nat} (cs : List Nat) (es : List Node)
    (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x68#64) (h : LeafRegs s F l tree lf sv cb c)
    (hl : l < 4) (hlf : lf < 4096) (hc : c < htL l)
    (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (hsv : sv < 2 ^ 64)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hP : FoldPre s l tree c es) :
    HybRun s (pure ()) 1764 (fun t _ k =>
      t.pc = entSG.ht_leaf + (if sv = 0 then 0x104#64 else 0xa0#64) ∧
      RegsPreserved callerClob s t ∧ MemEqOutside [(F - 32, F)] s t ∧
      NodeRegs t .x10 .x11 .x12 (startOf cs lf c) ∧ t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 ∧
      FoldPre t l tree c es ∧ k.cycles ≤ 2350 ∧ k.blocks = 0 ∧ k.calls = 0) := by
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have hc' : c < 22 := by omega
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hvm : VM_HI = 0xfe0000 := rfl
  obtain ⟨s1, a1, p1, r1, m1, v1, w1⟩ := lfA_cold s hpc h hlf hc'
  obtain ⟨s2, a2, p2, ra2, r2, m2⟩ := call_step_cold treeAt_SG.ht_leaf_c0 (sgLeaf_cold 33 (by decide)) s1 p1
  have R2 : RegsPreserved callerClob s s2 := r1.trans r2 (fun _ h => h) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have sp2 : (s2.getReg .x2).toNat = F := by rw [(h.keep R2).r2, BitVec.toNat_ofNat]; omega
  have hpoly := polyAt_hyb s2 p2 (L_MAX * (lf % 12) + c + 1) cb cs (by simp only [L_MAX]; omega) hcb
    (coef_keep (rs := []) (fun a _ => M2 a) hcs hcb (by simp))
    ⟨by rw [sp2]; exact hF8, by rw [sp2]; omega, by rw [sp2]; unfold MEMORY_BYTES; omega⟩
    (Or.inr (by rw [sp2]; omega))
    ((r2 _ (by decide)).trans v1) ((r2 _ (by decide)).trans w1)
  refine ((HybRun.steps_then (a1.trans a2) hpoly).then_steps_var (M := 6) ?_).conseq (by unfold POLY_AT_STEPS_HYB; decide) fun _ _ _ h _ => h
  rintro s3 _ c3 ⟨c0, c1, _, hc0c, hc0b, hc0ca, ⟨hc1c, hc1b, hc1ca, v3, p3, r3, m3⟩, _, rfl⟩ _
  rw [ra2] at p3
  have R3 : RegsPreserved callerClob s s3 := R2.trans r3 (fun _ h => h) (fun _ h => h)
  have M3 : MemEqOutside [(F - 32, F)] s s3 := fun a ha => (m3 a (by rw [stk, sp2]; exact ha)).trans (M2 a)
  obtain ⟨s4, a4, p4, r4, m4, v4⟩ := lfB_cold s3 (by rw [p3, BitVec.add_assoc]; rfl) (h.keep R3) hl hlf hc' hsv
  have R4 : RegsPreserved callerClob s s4 := R3.trans r4 (fun _ h => h) (by decide)
  have M4 : MemEqOutside [(F - 32, F)] s s4 := fun a ha => (m4 a).trans (M3 a ha)
  have V4 : NodeRegs s4 .x10 .x11 .x12 (startOf cs lf c) :=
    ⟨(r4 _ (by decide)).trans v3.1, (r4 _ (by decide)).trans v3.2.1, (r4 _ (by decide)).trans v3.2.2⟩
  have P4 : FoldPre s4 l tree c es := hP.keep hl (R4 _ (by decide)) M4 (by simp only [List.forall_mem_singleton]; omega)
  refine ⟨6, 6, s4, le_rfl, a4, fun hk4 hc4 hkle hcle => ⟨p4, R4, M4, V4, v4, P4, ?_, ?_, ?_⟩⟩
  · simp only [ExecCost.add, POLY_AT_CYC_HYB] at hc0c hc1c hcle ⊢; omega
  · simp only [ExecCost.add, hc0b, hc1b]
  · simp only [ExecCost.add, hc0ca, hc1ca]

theorem chainCall_hyb {off : Word} {extra : Nat}
    (s : MachineState) (entry : FoldEntryCold (entSG.ht_leaf + off) entSG.run_fold s extra)
    (l tree lf c start steps : Nat) (nd : Node) (es : List Node) {r a b : Nat} (hR : RtHyb l c r a b)
    (hl : l < 4) (hc : c < htL l) (hb : start + steps ≤ htW l - 1) (hP : FoldPre s l tree c es)
    (hn : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 tree) (h15 : s.getReg .x15 = BitVec.ofNat 64 start)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 steps) (h17 : s.getReg .x17 = 0#64) :
    HybRun s (runM l tree lf c es start steps nd) (21 * (1 + extra) + r + a * steps) (fun t res k =>
      t.pc = entSG.ht_leaf + off + 4#64 ∧ NodeRegs t .x10 .x11 .x12 res ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] s t ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost k (21 * (1 + extra) + (if c < foldA l then 195 else r) + b * steps) steps) := by
  obtain ⟨-, -, hW1, hW2, -⟩ := htL_bd hl
  obtain ⟨u, n, hnStep, hu, upc, ura, ur, um⟩ := entry
  have k : ∀ r, r ∉ [Reg.x1, Reg.x5] → u.getReg r = s.getReg r := ur
  have A : ChainArgs u l tree lf c start steps nd :=
    ⟨⟨(k _ (by decide)).trans hn.1, (k _ (by decide)).trans hn.2.1, (k _ (by decide)).trans hn.2.2⟩,
     (k _ (by decide)).trans h13, (k _ (by decide)).trans h14, (k _ (by decide)).trans h15,
     (k _ (by decide)).trans h16, (k _ (by decide)).trans h17⟩
  by_cases h0 : c < foldA l
  · have h := hyb_run_fold_low u upc l tree lf c start steps nd hl h0 (by omega) A
    rw [runM, if_pos h0]
    obtain ⟨-, rfl, rfl, rfl⟩ | ⟨z, -⟩ | ⟨z, -⟩ := hR
    · refine (HybRun.steps_then hu h).conseq (by omega) ?_
      rintro t res k' ⟨c0, c1, _, hc0c, hc0b, _, ⟨h2, ⟨h1, h5, h6⟩, h8⟩, _, rfl⟩ _
      refine ⟨h1.trans ura, h2, ur.trans h5 (by decide) (by decide),
        fun a ha => (h6 a fun r hx => ha r (by simp_all)).trans (um a), fun h => absurd h (by omega), ?_⟩
      obtain ⟨h8a, h8b⟩ := h8
      refine ⟨by simp only [ExecCost.add, hc0b, Nat.zero_add, if_pos h0] at *; omega,
              by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega⟩
    all_goals omega
  · have P : FoldPre u l tree c es := hP.keep (rs := []) hl (k _ (by decide)) (fun a _ => um a) (by simp)
    obtain ⟨p1, p2⟩ := P (by omega)
    have h := hyb_run_fold_high u upc l tree lf c start steps nd es hl (by omega) hc hb p1 A p2
    rw [runM, if_neg h0]
    have hC : r = foldCHyb l c ∧ a = 26 ∧ b = 28 := by
      unfold foldCHyb
      rcases hR with ⟨z, -⟩ | ⟨z, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩
      · omega
      · rw [if_pos z]; exact ⟨rfl, rfl, rfl⟩
      · rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := hC
    refine (HybRun.steps_then hu h).conseq (by omega) ?_
    rintro t res k' ⟨c0, c1, _, hc0c, hc0b, _, ⟨h2, h3, ⟨h1, h5, h6⟩, h8⟩, _, rfl⟩ _
    refine ⟨h1.trans ura, h2, ur.trans h5 (by decide) (by decide),
      fun a ha => (h6 a ha).trans (um a), fun _ => h3, ?_⟩
    obtain ⟨h8a, h8b⟩ := h8
    refine ⟨by simp only [ExecCost.add, hc0b, Nat.zero_add, if_neg h0] at *; omega,
            by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega⟩

theorem oneChain_hyb {F l tree lf sv : Nat} {cb : Word} {c : Nat}
    (route : FullRouteCold l) (cs ds : List Nat) (es : List Node) {r a b : Nat} (hR : RtHyb l c r a b)
    (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x68#64) (h : LeafRegs s F l tree lf sv cb c)
    (hl : l < 4) (hlf : lf < 4096) (hc : c < htL l)
    (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (h0 : sv = 0)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ds.getD c 0 < htW l) (hP : FoldPre s l tree c es) :
    HybRun s (oneChainM l tree lf cs ds es c) (1932 + r + a * (htW l - 1)) (fun t y k =>
      t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), (F - 32, F), (F + 104, F + 128)] s t ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost k (2518 + (if c < foldA l then 195 else r) + b * (htW l - 1)) (htW l - 1)) := by
  have hst := chainStart_hyb cs es s hpc h hl hlf hc hF8 hFlo hFhi (by omega) hcb hcs hP
  have hbind := hst.bind (ideal₂ := fun _ => oneChainM l tree lf cs ds es c)
    (m₂ := 168 + r + a * (htW l - 1))
    (P₂ := fun _ _ c1 t y c2 =>
      t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), (F - 32, F), (F + 104, F + 128)] s t ∧
      (foldA l ≤ c → PairBlk t l tree es) ∧ Cost (c1.add c2) (2518 + (if c < foldA l then 195 else r) + b * (htW l - 1)) (htW l - 1)) (by
    rintro s4 _ c1 ⟨p4, R4, M4, V4, v4, P4, hc1c, hc1b, _⟩ _
    rw [if_pos h0] at p4
    obtain ⟨s5, a5, p5, r5, m5, x14, x15, x16, x17⟩ := lfG_cold s4 p4 (h.keep R4)
    have run := chainCall_hyb (off := 0x114#64) s5 (route s5 p5 ((r5 _ (by decide)).trans (h.keep R4).r8))
      l tree lf c 0 (htW l - 1) (startOf cs lf c) es hR hl hc (by omega)
      (P4.keep (rs := []) hl (r5 _ (by decide)) (fun a _ => m5 a) (by simp))
      ⟨(r5 _ (by decide)).trans V4.1, (r5 _ (by decide)).trans V4.2.1, (r5 _ (by decide)).trans V4.2.2⟩
      ((r5 _ (by decide)).trans v4) x14 x15 x16 x17
    rw [← oneChainM_fst l tree lf cs ds es c (by omega)] at run
    refine (HybRun.steps_then a5 (hybRun_ghost 0 run)).conseq (by omega) ?_
    rintro t y k ⟨c0, c2, _, hc0c, hc0b, _, ⟨q1, q2, q3, q4, qP, q5⟩, _, rfl⟩ _
    refine ⟨by rw [q1, BitVec.add_assoc]; rfl, q2,
      (R4.trans r5 (fun _ h => h) (by decide)).trans q3 (fun _ h => h) (fun _ h => h), fun a ha => ?_, qP, ?_⟩
    · rw [q4 a (out2 (ha _ (by simp)) (ha _ (by simp))), m5, M4 a (out1 (ha _ (by simp)))]
    · obtain ⟨q5a, q5b⟩ := q5
      refine ⟨by simp only [ExecCost.add, hc1b, hc0b, Nat.zero_add] at *; omega,
              by simp only [ExecCost.add, hc1b, hc0b, Nat.zero_add] at *; omega⟩)
  rw [pure_bind] at hbind
  exact hbind.conseq (by omega) fun _ _ _ ⟨_, _, _, _, _, _, h, _, hc⟩ _ => hc ▸ h

theorem leafLoop_step_hyb {F l tree lf sv : Nat} {cb : Word}
    (route : FullRouteCold l) (cs ds : List Nat) (s : MachineState)
    (hl : l < 4) (hlf : lf < 4096) (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ MEMORY_BYTES) (h0 : sv = 0)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hds : ∀ c, ds.getD c 0 < htW l)
    (i : Nat) (xs : List (Node × Node)) (t : MachineState) (hi : i < htL l) (I : LeafInv entSG F l tree lf sv cb s i xs t)
    (es : List Node) (hes : foldA l ≤ i → es = (xs.map Prod.fst).take (foldA l)) {r a b : Nat} (hR : RtHyb l i r a b) :
    HybRun t (oneChainM l tree lf cs ds es i) (2142 + r + a * (htW l - 1)) (fun u y c =>
      LeafInv entSG F l tree lf sv cb s (i + 1) (xs ++ [y]) u ∧
      Cost c (2728 + (if i < foldA l then 195 else r) + b * (htW l - 1)) (htW l - 1)) := by
  obtain ⟨hL1, hL2, hW1, hW2, _⟩ := htL_bd hl
  have pre : FoldPre t l tree i es := fun h => by rw [hes h]; exact I.pre hl h
  have hFhi' := hFhi
  unfold MEMORY_BYTES at hFhi'
  have hvm : VM_HI = 0xfe0000 := rfl
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have run := oneChain_hyb route cs ds es hR t (by rw [I.pc, if_pos hi]) I.regs hl hlf hi hF8 hFlo hFhi h0 hcb
    (coef_keep I.mem hcs hcb (by simp [saveR, h0]; omega)) (hds i) pre
  refine (run.then_steps_var (M := 10) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u y c ⟨p1, n1, r1, m1, oP, c1⟩ _
  obtain ⟨v, st, p2, r2, m2, x27, x24, g0, g1⟩ := lfH_cold u p1 (I.regs.keep r1) hi hL2
  refine ⟨10, 10, v, le_rfl, st, fun hk hc hkle hcle => ⟨?_, ?_⟩⟩
  · exact advance hl hi (by omega) hFhi (fun h => absurd h0 h) I hes n1 r1
      (m1.mono (by intro a ha; simp at ha ⊢; omega)) (fun h => absurd h0 h) oP p2 r2 m2 x27 x24 g0 g1
  · obtain ⟨c1a, c1b⟩ := c1
    exact ⟨by simp only [ExecCost.add, Nat.add_zero] at *; omega, by simp only [ExecCost.add, Nat.add_zero] at *; omega⟩

private theorem erase_dup_h {run : Sparse.Run} (hr : Sparse.Chain run) (n : Nat) (x : Node) :
    Sparse.Erases (run 0 n x >>= fun y => pure (y, y)) (fun p => (p.1, ([] : List Node)))
      (traceM run false n 0 x) := by
  intro δ k; rw [Sparse.trace_false hr]; simp only [bind_assoc, pure_bind]

private theorem folded_in_h (l tree lf c : Nat) (es : List Node) (st n : Nat) (x : Node) :
    PathInv InChain (foldChainM l tree lf c es st (n + 1) x) := by
  induction n generalizing st x with
  | zero =>
    rw [foldChainM]; intro a; change InChain (chainNodeOf a)
    have := (a.extractLsb' 0 121).isLt; unfold InChain CHAIN_RADIX chainNodeOf HI_A; rw [BitVec.toNat_ofNat]; omega
  | succ n ih => rw [foldChainM]; exact fun a => ih _ _

private theorem seq_in_h (f : Nat → OracleComp HashSpec (Node × Node))
    (hf : ∀ c, PathInv (fun p => InChain p.1) (f c)) (n i : Nat) :
    PathInv (fun ys => ∀ x ∈ ys.map Prod.fst, InChain x) (seqM f n i) := by
  induction n generalizing i with
  | zero => rw [seqM]; exact fun _ h => nomatch h
  | succ n ih =>
    rw [seqM]; refine PathInv.bind (hf i) fun x hx => PathInv.bind (ih _) fun xs hxs => ?_
    change ∀ y ∈ (x :: xs).map Prod.fst, InChain y; rw [List.map_cons, List.forall_mem_cons]; exact ⟨hx, hxs⟩

def HTLEAF_STEPS_HYB : Nat := 85200
def HTLEAF_CYC_HYB (l : Nat) : Nat :=
  if l = 0 ∨ l = 2 then 99947 else if l = 1 then 96911 else 97285

/-- Hybrid spec of non-active `ht_leaf` at `SG_PC_ht_leaf` (`≤ 82600` host steps, `≤ HTLEAF_CYC_HYB l` host cycles). -/
theorem htLeaf_layout_hyb (s : MachineState) (hpc : s.pc = entSG.ht_leaf)
    (l tree lf : Nat) (cs : List Nat) (cb : Word) (hl : l < 4) (route : FullRouteCold l) (hlf : lf < htN l)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (hsp : StackOK s 160) (hsp_hi : VM_HI + 160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = 0#64)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    HybRun s (htLeafM l tree lf cs false) HTLEAF_STEPS_HYB (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), stk s 160] ∧
      TreeT.staged t lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ r.2 = [] ∧
      Cost c (HTLEAF_CYC_HYB l) (htL l * (htW l - 1))) := by
  obtain ⟨hL1, hL2, hW1, hW2, hA, -⟩ := htL_bd hl
  obtain ⟨sp8, splo, sphi⟩ := hsp
  have hN := htN_bd hl
  let sv : Nat := 0
  let ds : List Nat := []
  have hds : ∀ c, ds.getD c 0 < htW l := fun c => by simp [ds]; omega
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 128) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hvm : VM_HI = 0xfe0000 := rfl
  rw [hF] at sp8 splo sphi hsp_hi
  obtain ⟨t, a1, p1, r1, m1, R1, x24, S1, z1⟩ := lfP_cold s hpc hx2 (by omega) (by omega) sphi ha0 ha1 ha2
    (show s.getReg .x13 = BitVec.ofNat 64 sv from ha3) ha4 ha5 ha6
  have I0 : LeafInv entSG F l tree lf sv cb s 0 [] t := by
    refine ⟨by rw [p1, if_pos (by omega)], R1, rfl, x24, r1, m1.mono fun a ha => ?_, S1, fun _ h => absurd h (by omega),
      fun n h1 h2 h3 => z1 n (by omega) h2 h3, fun _ _ h => absurd h (by omega), fun h => absurd h (by omega)⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
    omega
  have step := leafLoop_step_hyb (F := F) (l := l) (tree := tree) (lf := lf) (sv := sv) (cb := cb) route cs ds s hl (by omega)
    (by omega) (by omega) sphi rfl hcb hcs hds
  let f1 : Nat → OracleComp HashSpec (Node × Node) := fun c => do
    let y ← htChainM l tree lf c 0 (htW l - 1) (startOf cs lf c)
    pure (y, y)
  let f2 : List Node → Nat → OracleComp HashSpec (Node × Node) := fun es c => do
    let y ← foldChainM l tree lf c es 0 (htW l - 1) (startOf cs lf c)
    pure (y, y)
  have e1 : ∀ c < foldA l, f1 c = oneChainM l tree lf cs ds [] c := fun c hc => by
    simp [f1, oneChainM, runM, hc, ds, htChainM]
  have e2 : ∀ es c, foldA l ≤ c → f2 es c = oneChainM l tree lf cs ds es c := fun es c hc => by
    simp [f2, oneChainM, runM, Nat.not_lt.2 hc, ds, foldChainM]
  have loop1 := hyb_seqM_run (f := f1) (I := LeafInv entSG F l tree lf sv cb s) (n := foldA l)
    (m := 2142 + 214 + 22 * (htW l - 1)) (K := 2728 + 195 + 24 * (htW l - 1)) (B := htW l - 1)
    (fun i xs t hi I => by
      rw [e1 i hi]
      simpa only [if_pos hi] using step i xs t (by omega) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩))
    (foldA l) 0 [] t (by omega) I0
  have e : htLeafM l tree lf cs false = seqM f1 (foldA l) 0 >>= fun xs => seqM (f2 (xs.map Prod.fst)) 3 (foldA l) >>= fun ys =>
      pure (ys.map Prod.fst, ([] : Active)) := by
    unfold htLeafM
    rw [Sparse.Erases.seq (fun c => erase_dup_h (Sparse.lowChain l tree lf c) (htW l - 1) (startOf cs lf c))]
    refine bind_congr fun xs => ?_
    simp only [List.map_map, Function.comp_def]
    rw [Sparse.Erases.seq (fun c => erase_dup_h (Sparse.highChain l tree lf c (xs.map Prod.fst)) (htW l - 1) (startOf cs lf c))]
    simp only [List.map_map, Function.comp_def, Bool.false_eq_true, if_false]; rfl
  let f0 := if l % 2 = 0 then 4050 else 4400
  have num : 21 * 167 + (foldA l * (2142 + 214 + 22 * (htW l - 1)) +
      ((2142 + f0 + 26 * (htW l - 1) + 2 * (2142 + 712 + 26 * (htW l - 1))) + 21 * 56)) ≤ HTLEAF_STEPS_HYB ∧
      21 * 167 + (foldA l * (2728 + 195 + 24 * (htW l - 1)) +
      ((2728 + f0 + 28 * (htW l - 1) + 2 * (2728 + 712 + 28 * (htW l - 1))) + (20 * 56 + 59))) ≤ HTLEAF_CYC_HYB l ∧
      foldA l * (htW l - 1) + (2 + 1) * (htW l - 1) = htL l * (htW l - 1) := by
    dsimp only [f0]; unfold HTLEAF_STEPS_HYB HTLEAF_CYC_HYB; rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨num1, num2, num3⟩ := num
  rw [e]
  have hmid : HybRun t (do
      let xs ← seqM f1 (foldA l) 0
      let ys ← seqM (f2 (xs.map Prod.fst)) 3 (foldA l)
      pure (ys.map Prod.fst, ([] : Active)))
      (foldA l * (2142 + 214 + 22 * (htW l - 1)) +
        ((2142 + f0 + 26 * (htW l - 1) + 2 * (2142 + 712 + 26 * (htW l - 1))) + 21 * 56))
      (fun v (r : List Node × Active) c =>
        Ret s v callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), stk s 160] ∧
        TreeT.staged v lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ r.2 = [] ∧
        Cost c (HTLEAF_CYC_HYB l - 21 * 167) (htL l * (htW l - 1))) := by
    refine loop1.bind_flat
      (m₂ := (2142 + f0 + 26 * (htW l - 1) + 2 * (2142 + 712 + 26 * (htW l - 1))) + 21 * 56) ?_
    rintro t1 ws c1 ⟨I1, hc1⟩ _
    rw [List.nil_append, Nat.zero_add] at I1
    have hes : (ws.map Prod.fst).take (foldA l) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, I1.len])
    have step2 : ∀ {r a b : Nat} i xs t, i < htL l →
        LeafInv entSG F l tree lf sv cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst →
        RtHyb l i r a b →
        HybRun t (f2 (ws.map Prod.fst) i) (2142 + r + a * (htW l - 1)) (fun u y c =>
          (LeafInv entSG F l tree lf sv cb s (i + 1) (xs ++ [y]) u ∧ foldA l ≤ i + 1 ∧ ((xs ++ [y]).map Prod.fst).take (foldA l) = ws.map Prod.fst) ∧
          Cost c (2728 + r + b * (htW l - 1)) (htW l - 1)) := fun i xs t hi ⟨I, h1, h2⟩ hR => by
      rw [e2 _ i h1]
      refine (step i xs t hi I _ (fun _ => h2.symm) hR).conseq le_rfl ?_
      rintro u y c ⟨J, hc⟩ _
      rw [if_neg (by omega)] at hc
      exact ⟨⟨J, by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact h1), h2]⟩, hc⟩
    have loop2 := hyb_seqM_run_first (f := f2 (ws.map Prod.fst)) (n := htL l)
      (I := fun i xs t => foldA l < i ∧ LeafInv entSG F l tree lf sv cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst)
      (m := 2142 + 712 + 26 * (htW l - 1)) (K := 2728 + 712 + 28 * (htW l - 1)) (B := htW l - 1)
      (m0 := 2142 + f0 + 26 * (htW l - 1)) (K0 := 2728 + f0 + 28 * (htW l - 1))
      (fun i xs t hi ⟨h0, I⟩ => (step2 i xs t hi I (Or.inr (Or.inr ⟨h0, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
      2 (foldA l) ws t1 (by omega)
      ((step2 (foldA l) ws t1 (by omega) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))).conseq le_rfl (by rintro u y c ⟨J, hc⟩ _; exact ⟨⟨by omega, J⟩, hc⟩))
    have hIn := seq_in_h (f2 (ws.map Prod.fst)) (fun i => by
      unfold f2; rw [show htW l - 1 = htW l - 2 + 1 by omega]
      exact PathInv.bind (folded_in_h l tree lf i _ 0 (htW l - 2) _) fun y hy => hy) 3 (foldA l)
    refine (hybRun_inv loop2 hIn).bind_flat (m₂ := 21 * 56) ?_
    rintro u ys c2 ⟨⟨⟨-, I, -, -⟩, hc2⟩, bound⟩ _
    have hys : (ws ++ ys).drop (foldA l) = ys := by rw [← I1.len, List.drop_left]
    rw [show foldA l + 2 + 1 = htL l by omega] at I
    obtain ⟨v, st, q1, q2, q3, q4, -⟩ := leafTail_core_cold (F := F) (l := l) (lf := lf) s hl (by omega) (by omega) (by omega) sphi hx2 (ws ++ ys) u I
    rw [hys] at q4
    refine (HybRun.of_cold_steps_val st (ys.map Prod.fst, ([] : Active))).conseq le_rfl ?_
    rintro v' r c3 ⟨rfl, rfl, _, hc3c, hc3b, _⟩ _
    refine ⟨⟨q1, q2, q3.mono fun a ha => ?_⟩, q4, bound, rfl, ?_⟩
    · simp only [stk, hF, saveR, sv, if_true, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at ha ⊢
      exact ⟨ha.1, ha.2.1, ha.2.2.1, by omega, ha.2.2.2.1, by have := ha.2.2.2.2; omega⟩
    · obtain ⟨hc1a, hc1b⟩ := hc1
      obtain ⟨hc2a, hc2b⟩ := hc2
      refine ⟨by simp only [ExecCost.add, hc3b, Nat.add_zero, Nat.mul_add] at *; omega,
              by simp only [ExecCost.add, hc3b, Nat.add_zero] at *; omega⟩
  refine (HybRun.steps_then a1 hmid).conseq num1 ?_
  rintro v r c ⟨c0, c', _, hc0c, hc0b, _, ⟨h1, h2, h3, h4, ⟨hc'a, hc'b⟩⟩, _, rfl⟩ _
  exact ⟨h1, h2, h3, h4, by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega, by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega⟩

/-- `TopRun` spec of non-active `ht_leaf` for layers `l < 3`. -/
theorem htLeaf_top (s : MachineState) (hpc : s.pc = entSG.ht_leaf)
    (l tree lf : Nat) (cs : List Nat) (cb : Word) (hl : l < 3) (hlf : lf < htN l)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (hsp : StackOK s 160) (hsp_hi : VM_HI + 160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = 0#64)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    TopRun s (htLeafM l tree lf cs false) HTLEAF_STEPS_HYB (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), stk s 160] ∧
      TreeT.staged t lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ r.2 = [] ∧
      Cost c (HTLEAF_CYC_HYB l) (htL l * (htW l - 1))) :=
  TopRun.of_hybRun (htLeaf_layout_hyb s hpc l tree lf cs cb (by omega) (lowRouteCold hl) hlf hcb hcs hsp hsp_hi ha0 ha1 ha2 ha3 ha4 ha5 ha6)

/-! ### 4. Hybrid active `ht_leaf` (`l < 3`, `sv = slotA (1 + htChainOff l)` via `SG_PC_trace`) -/

section ActiveLeafHyb

macro "tr_ev_h" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_getMem, Result.toState_pc, RegFile.get,
    E.eval, BinOp.eval, CmpOp.eval, memEval, Addr.eval, Result.obligsSafe, Oblig.allSafe, Oblig.holdsSafe, $ts,*])

private theorem trace_finishHash_cold {s : MachineState} {l tree lf c st n : Nat} {x : Node} {es : List Node}
    (a : BitVec 256) (hn : st + n + 1 < 128) (hp : s.pc = Trace.pc 45)
    (h : Trace.Core s l tree lf c st (n + 1) x es)
    (hw0 : s.getMem ADDR_HOUT = a.extractLsb' 0 64)
    (hw1 : s.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64)
    (hw2 : s.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64) :
    ∃ t, ColdSteps s 12 15 t ∧ t.pc = Trace.pc 22 ∧ Trace.Core t l tree lf c (st + 1) n (chainNodeOf a) es ∧
      RegsPreserved leafClob s t ∧ ∀ z, t.getMem z = s.getMem z := by
  have run := symRun_cold_sound Trace.afterHash (Trace.atBlock 45 12 (by decide)) s hp (by
    tr_ev_h [Trace.afterHash.res, h.h12, ADDR_HOUT]; decide)
  have r : RegsPreserved [.x6, .x13, .x16, .x28, .x29, .x30] s (Trace.afterHash.res.toState s) := SymState.regsPreserved rfl _ _
  have m : ∀ z, (Trace.afterHash.res.toState s).getMem z = s.getMem z := SymState.memEq_of_nil rfl _ _
  refine ⟨_, run, rfl, ⟨(r _ (by decide)).trans h.h5, (r _ (by decide)).trans h.h7,
    (r _ (by decide)).trans h.h11, (r _ (by decide)).trans h.h12, ?_, (r _ (by decide)).trans h.h14,
    (r _ (by decide)).trans h.h15, ?_, (r _ (by decide)).trans h.h17, ⟨?_, ?_, ?_⟩,
    fun p hp => (h.blk p hp).frame fun z _ => m _⟩, r.mono (by decide), m⟩
  all_goals tr_ev_h [Trace.afterHash.res, h.h12, h.h13, h.h14, h.h16, h.h7, hw0, hw1, hw2]
  · exact packHdr0_add_step _ _ _ _ _ (by omega)
  · exact bv_add_neg_one (by omega)
  · exact (chainNodeOf_parts a).1.symm
  · exact (chainNodeOf_parts a).2.1.symm
  · exact (chainNodeOf_parts a).2.2.symm

private theorem trace_fold_bits (a b c : Nat) (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    (BitVec.ofNat 64 ((b + 2 * c) * 2 ^ 41) ||| (BitVec.ofNat 64 a <<< 40) : Word) = BitVec.ofNat 64 (a + 2 * b + 4 * c) <<< 40 := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> decide

private theorem trace_fold_hdr (K l lf c st : Nat) (x y z : Node) :
    ((BitVec.ofNat 64 ((nodeHiBit y + 2 * nodeHiBit z) * 2 ^ 41) ||| (BitVec.ofNat 64 (nodeHiBit x) <<< 40)) ||| packHdr0 0 K l lf c st 0 : Word) =
      packHdr0 0 K l lf c st (hiMaskOf [x, y, z]) := by
  have hm : hiMaskOf [x, y, z] = nodeHiBit x + 2 * nodeHiBit y + 4 * nodeHiBit z := by simp [hiMaskOf]; ring
  have hx := nodeHiBit_lt2 x; have hy := nodeHiBit_lt2 y; have hz := nodeHiBit_lt2 z
  rw [hm, trace_fold_bits _ _ _ hx hy hz, BitVec.or_comm]
  exact packHdr0_or_hiMask K l lf c st _ (by omega)

private theorem trace_hashStep_hyb {s : MachineState} {l tree lf c st n : Nat} {x : Node} {es : List Node}
    (hl : l < 3) (hn : st + n + 1 < 128) (hp0 : s.pc = Trace.pc 37)
    (h : Trace.Core s l tree lf c st (n + 1) x es)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 (pairA (Trace.idx l c st) + 8)) :
    HybRun s (hQuery (Trace.query l tree lf c st x es)) 423 (fun t ans k =>
      Trace.Core t l tree lf c (st + 1) n (chainNodeOf ans) es ∧ t.pc = Trace.pc 22 ∧
      RegsPreserved leafClob s t ∧ MemEqOutside Trace.scratch s t ∧ Cost k 425 1) := by
  obtain ⟨hp8, hm, -⟩ := Trace.limits hl c st
  have hB := h.blk _ hp8
  unfold Trace.query
  generalize hP : pairOf (Trace.inputs l c es) (Trace.idx l c st) = P
  have hp : Trace.idx l c st < 10 := by omega
  have hst1 := symRun_cold_sound Trace.pre (Trace.atBlock 37 7 (by decide)) s hp0 (by
    tr_ev_h [Trace.pre.res, h10, pairA]
    generalize Trace.idx l c st = p at hp; clear * - hp; interval_cases p <;> decide)
  set u := Trace.pre.res.toState s with hu
  have hupc : u.pc = Trace.pc 44 := rfl
  have hur : RegsPreserved [.x6, .x31] s u := SymState.regsPreserved rfl s _
  have hne : ∀ a : Nat, a < 2 ^ 64 → a ≠ pairA (Trace.idx l c st) + 8 → a ≠ pairA (Trace.idx l c st) + 24 →
      a ≠ pairA (Trace.idx l c st) + 32 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
    intro a ha e1 e2 e3
    rw [hu, Result.toState_getMem]
    refine memEval_eq_of_ne s _ _ fun kv hkv => ?_
    simp only [Trace.pre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, h10, BitVec.toNat_add, BitVec.toNat_ofNat, pairA] at this e1 e2 e3; omega)
  have hmo : MemEqOutside Trace.scratch s u := fun a ha => by
    have h1 := ha (0x3600, 0x38d0) (by simp)
    have := hne a.toNat a.isLt (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega)
    simpa using this
  have hf : fetch signImage u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_SG_trace 44 0x00000073#32 rfl u hupc, decode_ecall]
  have u10 : u.getReg .x10 = BitVec.ofNat 64 (pairA (Trace.idx l c st) + 8) := by rw [hur .x10 (by decide), h10]
  have u11 : u.getReg .x11 = 64#64 := by rw [hur .x11 (by decide), h.h11]
  have u12 : u.getReg .x12 = ADDR_HOUT := by rw [hur .x12 (by decide), h.h12]
  have eN : (BitVec.ofNat 64 (pairA (Trace.idx l c st) + 8)).toNat = pairA (Trace.idx l c st) + 8 :=
    bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u _ ADDR_HOUT 1 u10 u11 u12 le_rfl (by rw [eN]; simp only [pairA]; omega)
      (by rw [eN]; simp only [pairA, MEMORY_BYTES]; omega) (by decide) (by decide)
  have hsafeH : SafeHash u := by
    refine ⟨Or.inl ?_, Or.inl ?_⟩
    · rw [u10, u11, eN, show (64#64 : Word).toNat = 64 from rfl]; unfold pairA VM_LO; omega
    · rw [u12]; unfold ADDR_HOUT VM_LO; decide
  have hq : hashInput u = Fold.wireFold l tree lf c st x P := by
    unfold Fold.wireFold wireCircuit
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ u10 u11 (by rw [eN]; simp only [pairA]; omega) (by rw [eN]; simp only [pairA]; omega)
    have hk : ∀ a, a < 2 ^ 63 → a ≠ pairA (Trace.idx l c st) + 8 → a ≠ pairA (Trace.idx l c st) + 24 →
        a ≠ pairA (Trace.idx l c st) + 32 → u.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha => hne a (by omega)
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hB
    rw [hP] at b0 b2 b3 b4 b5
    intro j hj
    rw [← BitVec.ofNat_add]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_pos rfl, ← trace_fold_hdr, ← b0, ← h.node.2.2, ← h.h13]
      have e8 : s.getReg .x10 + 18446744073709551608#64 = BitVec.ofNat 64 (pairA (Trace.idx l c st)) := by
        rw [h10]; generalize Trace.idx l c st = p at hp; clear * - hp; interval_cases p <;> decide
      simp only [hu, Result.toState_getMem, Trace.pre.res, memEval, Addr.eval, E.eval, BinOp.eval, e8, h10, pairA]
      generalize Trace.idx l c st = p at hp; clear * - hp; interval_cases p <;> simp
    · exact (hk (pairA (Trace.idx l c st) + 16) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b1
    · simp only [hu, Result.toState_getMem, Trace.pre.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h.node.1, h.node.2.1, pairA]
      generalize Trace.idx l c st = p at hp; clear * - hp; interval_cases p <;> simp [nodesPayloadWord]
    · simp only [hu, Result.toState_getMem, Trace.pre.res, memEval, Addr.eval, E.eval, BinOp.eval, h10, h.node.1, h.node.2.1, pairA]
      generalize Trace.idx l c st = p at hp; clear * - hp; interval_cases p <;> simp [nodesPayloadWord]
    · exact (hk (pairA (Trace.idx l c st) + 40) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b2
    · exact (hk (pairA (Trace.idx l c st) + 48) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b3
    · exact (hk (pairA (Trace.idx l c st) + 56) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b4
    · exact (hk (pairA (Trace.idx l c st) + 64) (by simp only [pairA]; omega) (by omega) (by omega) (by omega)).trans b5
  have hhash := HybRun.of_hash hf (by rw [hur .x5 (by decide), h.h5]) hv hsafeH (by rw [hupc]; exact sgTrace_cold 44 (by decide)) hq
  refine ((HybRun.steps_then hst1 hhash).then_steps_var (M := 12) ?_).conseq (by decide) fun _ _ _ hp _ => hp
  rintro _ ans k ⟨c0, c1, _, hc0c, hc0b, _, ⟨rfl, _, hc1c, hc1b, _⟩, _, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [u12] at hw
  have hwo : ∀ a : Word, a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat → (writeHash u ans).getMem a = u.getMem a := fun a ha => by
    apply writeHash_getMem_ne u ans a <;> (rw [u12]; rintro rfl; revert ha; decide)
  have H : Trace.Core (writeHash u ans) l tree lf c st (n + 1) x es := by
    refine ⟨by rw [writeHash_getReg, hur _ (by decide), h.h5], by rw [writeHash_getReg, hur _ (by decide), h.h7],
      by rw [writeHash_getReg, u11], by rw [writeHash_getReg, u12], by rw [writeHash_getReg, hur _ (by decide), h.h13],
      by rw [writeHash_getReg, hur _ (by decide), h.h14], by rw [writeHash_getReg, hur _ (by decide), h.h15],
      by rw [writeHash_getReg, hur _ (by decide), h.h16], by rw [writeHash_getReg, hur _ (by decide), h.h17],
      ⟨by rw [writeHash_getReg, hur _ (by decide), h.node.1], by rw [writeHash_getReg, hur _ (by decide), h.node.2.1],
       by rw [writeHash_getReg, hur _ (by decide), h.node.2.2]⟩, ?_⟩
    exact (fun q hq => (h.blk q hq).frame fun d hd => by
      have e : (BitVec.ofNat 64 (pairA q + d)).toNat = pairA q + d := bv_ofNat_toNat_of_lt (by simp only [pairA]; omega)
      rw [hwo _ (by rw [e]; simp only [pairA]; omega)]
      exact hne _ (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega) (by simp only [pairA]; omega))
  obtain ⟨t, hst2, hpt, hL, hrt, hmt⟩ := trace_finishHash_cold ans hn (by rw [writeHash_pc, hupc]; rfl) H hw.1 hw.2.1 hw.2.2.1
  refine ⟨12, 15, t, le_rfl, hst2, fun hk2 hc2 hkle hcle => ⟨hL, hpt, ?_, fun a ha => ?_, ?_⟩⟩
  · exact hur.trans ((writeHash_regsPreserved leafClob u ans).trans hrt (fun _ h => h) (fun _ h => h)) (by decide) (fun _ h => h)
  · have h1 := ha (0x1000, 0x1060) (by simp)
    rw [hmt, hwo a (by omega), hmo a ha]
  · have hqb : (Fold.wireFold l tree lf c st x P).blocks = 1 := rfl
    simp only [Cost, ExecCost.add, hc0b, hc1b, hqb, Nat.zero_add, Nat.add_zero, Nat.mul_one, Trace.pre.res] at hc0c hc1c hcle ⊢
    omega

private def rateHyb (l c : Nat) : Nat := if c < foldA l then 614 else 746

private theorem trace_select_cold {s : MachineState} {l tree lf c st n : Nat} {x : Node} {es : List Node}
    (hl : l < 3) (hc : c < htL l) (hn : st + (n + 1) = htW l - 1)
    (hp : s.pc = Trace.pc 27) (h : Trace.Core s l tree lf c st (n + 1) x es) :
    ∃ t k cy, k ≤ cy ∧ 20 * k + cy + 530 ≤ rateHyb l c ∧ 21 * k + 528 ≤ rateHyb l c ∧ ColdSteps s k cy t ∧
      t.pc = Trace.pc 37 ∧ t.getReg .x10 = Trace.W (pairA (Trace.idx l c st) + 8) ∧
      RegsPreserved [.x6, .x10, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨_, _, hm, hu⟩ := Trace.limits hl c st
  obtain ⟨_, _, _, hw, ha, -⟩ := htL_bd (show l < 4 by omega)
  have run := symRun_cold_sound Trace.sel (Trace.atBlock 27 4 (by decide)) s hp
    (by simp [Trace.sel.res, Result.obligsSafe, Oblig.allSafe])
  let u := Trace.sel.res.toState s
  have r : RegsPreserved [.x6, .x10, .x31] s u := SymState.regsPreserved rfl _ _
  have m : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl _ _
  by_cases h0 : c < foldA l
  · refine ⟨u, 4, 4, le_rfl, by simp [rateHyb, h0], by simp [rateHyb, h0], run, ?_, ?_, r, m⟩
    · simp only [u]; tr_ev_h [Trace.sel.res, h.h17, h0, if_true]; rfl
    · rw [Trace.idx, if_pos h0]; rfl
  have ne : Trace.W (foldM l) ≠ 0#64 := by
    intro e; have := congrArg BitVec.toNat e; simp [Trace.W, BitVec.toNat_ofNat] at this; omega
  have pu : u.pc = Trace.pc 31 := by
    simp only [u]; tr_ev_h [Trace.sel.res, h.h17, if_neg h0, beq_iff_eq, ne, if_false]; rfl
  have q := symRun_cold_sound Trace.index (Trace.atBlock 31 6 (by decide)) u pu
    (by simp [Trace.index.res, Result.obligsSafe, Oblig.allSafe])
  have rr : RegsPreserved [.x6, .x10, .x31] u (Trace.index.res.toState u) := SymState.regsPreserved rfl _ _
  have mm : ∀ a, (Trace.index.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl _ _
  refine ⟨_, 10, 16, by decide, by simp [rateHyb, h0], by simp [rateHyb, h0], run.trans q, rfl, ?_,
    r.trans rr (fun _ z => z) (fun _ z => z), fun a => (mm a).trans (m a)⟩
  have u31 : u.getReg .x31 = 13832#64 := rfl
  tr_ev_h [Trace.index.res, u31, r .x15 (by decide), r .x16 (by decide), r .x17 (by decide), h.h15, h.h16, h.h17, if_neg h0, Trace.W]
  rw [← BitVec.ofNat_add, ← Nat.add_assoc, bv_add_neg_one (by omega),
    rv64_remu_ofNat _ _ (by omega) (by omega) (by omega)]
  rw [Trace.idx, if_neg h0, Fold.foldIx, show htW l - 2 - st = n by omega]
  generalize he : (3 * (c - foldA l) + n) % foldM l = z
  have hz : z < 10 := by rw [← he]; exact (Nat.mod_lt _ (by omega)).trans_le hu
  clear * - hz; interval_cases z <;> decide

private theorem trace_store_cold {s : MachineState} {l tree lf c st n d : Nat} {x : Node} {es : List Node}
    (hl : l < 3) (hn : n < 128) (hp : s.pc = Trace.pc 22) (h : Trace.Core s l tree lf c st n x es)
    (ptr : s.getReg .x1 = Trace.W d) (lo : 0x620000 ≤ d) (hi : d + 32 ≤ 0x640000) (al : d % 8 = 0) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = (if n = 0 then Trace.pc 57 else Trace.pc 27) ∧
      Trace.Core t l tree lf c st n x es ∧ t.getReg .x1 = Trace.W (d + 32) ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(d, d + 32)] s t ∧ NodeAt t (Trace.W d) x := by
  have run := symRun_cold_sound Trace.save (Trace.atBlock 22 5 (by decide)) s hp (by tr_ev_h [Trace.save.res, ptr, Trace.W]; oblw_safe)
  let t := Trace.save.res.toState s
  have r : RegsPreserved [.x1] s t := SymState.regsPreserved rfl _ _
  have m : MemEqOutside [(d, d + 32)] s t := by
    apply SymState.memEqOutside s _
    intro kv hk a ha
    simp only [Trace.save.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    have e := ha _ List.mem_cons_self
    rcases hk with rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, ptr, Trace.W] <;> rintro rfl <;> natw at e <;> omega
  refine ⟨t, run, ?_, h.frame (r.mono (by decide)) (fun a h1 h2 => m a (by simp; omega)) hl, ?_, r.mono (by decide), m, ?_, ?_, ?_⟩
  · simp only [t]; tr_ev_h [Trace.save.res, h.h16, beq_iff_eq]
    by_cases h0 : n = 0
    · subst n; rfl
    · have ne : Trace.W n ≠ 0#64 := by intro e; have := congrArg BitVec.toNat e; simp [Trace.W, BitVec.toNat_ofNat] at this; omega
      rw [if_neg h0, if_neg ne]; rfl
  · simp only [t]; tr_ev_h [Trace.save.res, ptr, Trace.W, BitVec.ofNat_add]
  all_goals simp only [t]; tr_ev_h [Trace.save.res, ptr, h.node.1, h.node.2.1, h.node.2.2, Trace.W]; memw

private theorem trace_exitLoop_cold {s : MachineState} {x : Node} (hp : s.pc = Trace.pc 57) (h : NodeRegs s .x28 .x29 .x30 x) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 x ∧
      RegsPreserved callerClob s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, symRun_cold_sound Trace.leave (Trace.atBlock 57 4 (by decide)) s hp
    (by simp [Trace.leave.res, Result.obligsSafe, Oblig.allSafe]),
    rfl, h, SymState.regsPreserved rfl _ _, SymState.memEq_of_nil rfl _ _⟩

private theorem trace_one_hyb {s : MachineState} {l tree lf c st n d : Nat} {x : Node} {es : List Node}
    (hl : l < 3) (hc : c < htL l) (hn : st + (n + 1) = htW l - 1)
    (hp : s.pc = Trace.pc 22) (h : Trace.Core s l tree lf c st (n + 1) x es) (ptr : s.getReg .x1 = Trace.W d)
    (lo : 0x620000 ≤ d) (hi : d + 32 ≤ 0x640000) (al : d % 8 = 0) :
    HybRun s (hQuery (Trace.query l tree lf c st x es)) (rateHyb l c) (fun t a k =>
      t.pc = Trace.pc 22 ∧ Trace.Core t l tree lf c (st + 1) n (chainNodeOf a) es ∧ t.getReg .x1 = Trace.W (d + 32) ∧
      RegsPreserved callerClob s t ∧ MemEqOutside (Trace.area d 0) s t ∧ NodeAt t (Trace.W d) x ∧ Cost k (rateHyb l c) 1) := by
  have hw := (htL_bd (show l < 4 by omega)).2.2.2.1
  obtain ⟨u, a, p, r, ptr', ru, mu, nd⟩ := trace_store_cold hl (by omega) hp h ptr lo hi al
  rw [if_neg (by omega)] at p
  obtain ⟨v, j, cy, hj, hcy, hks, b, q, g, rv, mv⟩ := trace_select_cold hl hc hn p r
  have V := r.frame (rv.mono (by decide)) (fun z _ _ => mv z) hl
  refine (HybRun.steps_then (a.trans b) (trace_hashStep_hyb hl (by omega) q V g)).conseq (by omega) ?_
  rintro t y k ⟨c0, c1, _, hc0c, hc0b, _, ⟨H, pc', rt, mt, kt⟩, _, rfl⟩ _
  refine ⟨pc', H, (rt _ (by decide)).trans ((rv _ (by decide)).trans ptr'),
    (ru.trans rv (fun _ z => z) (by decide)).trans rt (fun _ z => z) (by decide), fun z hz => ?_, ?_, ?_⟩
  · simp [Trace.area] at hz
    rw [mt z (by simp [Trace.scratch]; omega), mv, mu z (by simp; omega)]
  · have m : MemEqOutside Trace.scratch u t := fun z hz => (mt z hz).trans (mv z)
    exact nd.of_memEqOutside m (by simp [Trace.scratch, Trace.W]; omega)
      (by simp [Trace.scratch, Trace.W]; omega) (by simp [Trace.scratch, Trace.W]; omega)
  · obtain ⟨kta, ktb⟩ := kt
    exact ⟨by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega,
           by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega⟩

private theorem trace_loop_hyb {l tree lf c : Nat} {es : List Node} (hl : l < 3) (hc : c < htL l) :
    ∀ n st d x s, st + n = htW l - 1 → s.pc = Trace.pc 22 → Trace.Core s l tree lf c st n x es →
    s.getReg .x1 = Trace.W d → 0x620000 ≤ d → d + 32 * (n + 1) ≤ 0x640000 → d % 8 = 0 →
    HybRun s (traceM (runM l tree lf c es) true n st x) (rateHyb l c * n + 189) (fun t y k =>
      t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧
      RegsPreserved callerClob s t ∧ MemEqOutside (Trace.area d n) s t ∧ Trace.SavedRow t d n y.2 ∧
      Trace.Bank t l tree c es ∧ (0 < n ∨ InChain x → InChain y.1) ∧ Cost k (rateHyb l c * n + 189) n) := by
  intro n
  induction n with
  | zero =>
    intro st d x s _ hp h ptr lo hi al
    obtain ⟨u, a, p, r, _, ru, mu, nd⟩ := trace_store_cold hl (by decide) hp h ptr lo hi al
    obtain ⟨t, b, pt, nt, rt, mt⟩ := trace_exitLoop_cold (show u.pc = Trace.pc 57 from p) r.node
    rw [traceM]
    refine (HybRun.of_cold_steps_val (a.trans b) (x, [x])).conseq (by simp) ?_
    rintro v y k ⟨rfl, rfl, _, hkc, hkb, _⟩ _
    refine ⟨pt, nt, ru.trans rt (fun _ z => z) (fun _ z => z), fun z hz => ?_, ⟨rfl, fun j hj => ?_⟩,
      fun p hp => (r.blk p hp).frame fun _ _ => mt _, fun h => h.resolve_left (by omega), ⟨by omega, by omega⟩⟩
    · simp [Trace.area] at hz; rw [mt, mu z (by simp; omega)]
    · obtain rfl : j = 0 := by omega
      exact nd.of_memEqOutside (ranges := []) (fun z _ => mt z) (by simp) (by simp) (by simp)
  | succ n ih =>
    intro st d x s hn hp h ptr lo hi al
    rw [traceM, Trace.single, bind_assoc]
    simp only [pure_bind, if_true]
    rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm _ (rateHyb l c)]
    refine (trace_one_hyb hl hc hn hp h ptr lo (by omega) al).bind_flat (m₂ := rateHyb l c * n + 189) ?_
    rintro u a k ⟨pu, H, pt, ru, mu, nd, ku⟩ _
    have rest := ih (st + 1) (d + 32) (chainNodeOf a) u (by omega) pu H pt (by omega) (by omega) (by omega)
    have mapped := rest.map fun y => (y.1, x :: y.2)
    rw [map_eq_bind_pure_comp] at mapped
    refine mapped.conseq le_rfl ?_
    rintro t _ k' ⟨y, ⟨p, nd', rt, mt, row, bank, inc, kt⟩, rfl⟩ _
    refine ⟨p, nd', ru.trans rt (fun _ z => z) (fun _ z => z), fun z hz => ?_, ⟨by simp [row.len], fun j hj => ?_⟩,
      bank, fun _ => inc (Or.inr (Trace.node_in a)), cost_mono (cost_add ku kt) (by omega) (by omega)⟩
    · simp [Trace.area] at hz; rw [mt z (by simp [Trace.area]; omega), mu z (by simp [Trace.area]; omega)]
    · cases j with
      | zero =>
        exact nd.of_memEqOutside mt (by simp [Trace.area, Trace.W]; omega)
          (by simp [Trace.area, Trace.W]; omega) (by simp [Trace.area, Trace.W]; omega)
      | succ j =>
        rw [show d + 32 * (j + 1) = d + 32 + 32 * j by omega]
        exact row.mem j (by omega)

private theorem trace_pass_cold {s : MachineState} {F l tree lf c : Nat} {cb : Word}
    (hp : s.pc = entSG.ht_leaf + 0xa0#64) (h : LeafRegs s F l tree lf (Trace.sv l) cb c)
    (h8 : F % 8 = 0) (hlo : VM_HI ≤ F) (hi : F + 128 ≤ 2 ^ 24) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = entSG.ht_leaf + 0xb4#64 ∧
      RegsPreserved [.x14, .x15, .x16, .x17] s t ∧ MemEqOutside [(F + 104, F + 128)] s t ∧
      t.getReg .x14 = Trace.W tree ∧ t.getReg .x15 = 0#64 ∧ t.getReg .x16 = 0#64 ∧ t.getReg .x17 = 0#64 ∧
      t.getMem (Trace.W (F + 104)) = s.getReg .x13 := by
  have cod : CodeAt signImage (Trace.atLeaf 40) (Trace.part 40 5) := CodeAt.sub codeAt_SG_ht_leaf 40 5 (by decide)
  refine ⟨_, symRun_cold_sound Trace.args cod s hp ?_, rfl, SymState.regsPreserved rfl _ _, ?_, h.r9, rfl, rfl, rfl, ?_⟩
  · tr_ev_h [Trace.args.res, h.r2]; oblw_safe
  · apply SymState.memEqOutside s _
    intro kv hk a ha
    simp only [Trace.args.res, List.mem_singleton] at hk
    have e := ha _ List.mem_cons_self
    rcases hk with rfl; simp only [Addr.eval, E.eval, h.r2]; rintro rfl; natw at e; omega
  · tr_ev_h [Trace.args.res, h.r2, Trace.W, BitVec.ofNat_add]; memw

private theorem trace_resumeRun_cold {s : MachineState} {F l tree lf c : Nat} {cb : Word} {x : Node} {es : List Node}
    (hl : l < 3) (hc : c < htL l) (hp : s.pc = entSG.ht_leaf + 0xb4#64 + 4#64)
    (h : LeafRegs s F l tree lf (Trace.sv l) cb c) (h8 : F % 8 = 0) (hlo : VM_HI ≤ F) (hi : F + 128 ≤ 2 ^ 24)
    (hdr : s.getMem (Trace.W (F + 104)) = packHdr0 0 KIND_F_HT l lf c 0 0)
    (node : NodeRegs s .x10 .x11 .x12 x) (pair : foldA l ≤ c → PairBlk s l tree es) :
    ∃ t, ColdSteps s 19 28 t ∧ t.pc = Trace.pc 0 ∧ RegsPreserved callerClob s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ Trace.Entry t l tree lf c x es := by
  have cod : CodeAt signImage (Trace.atLeaf 46) (Trace.part 46 19) := CodeAt.sub codeAt_SG_ht_leaf 46 19 (by decide)
  refine ⟨_, symRun_cold_sound Trace.resume cod s hp ?_, rfl, SymState.regsPreserved rfl _ _, SymState.memEq_of_nil rfl _ _,
    ?_, h.r9, ?_, h.r20, h.r21, h.r27, rfl, node, pair⟩
  · tr_ev_h [Trace.resume.res, h.r2]; oblw_safe
  · tr_ev_h [Trace.resume.res, h.r8, h.r27, h.r21]; exact Trace.address hl hc
  · tr_ev_h [Trace.resume.res, h.r2, ← BitVec.ofNat_add]; exact hdr

private theorem trace_initRun_cold {s : MachineState} {l tree lf c : Nat} {x : Node} {es : List Node}
    (hl : l < 3) (hc : c < htL l) (hp : s.pc = Trace.pc 0) (h : Trace.Entry s l tree lf c x es) :
    ∃ t k, k ≤ 17 ∧ ColdSteps s k k t ∧ t.pc = Trace.pc 22 ∧ RegsPreserved leafClob s t ∧
      MemEqOutside Trace.scratch s t ∧ Trace.Core t l tree lf c 0 (htW l - 1) x es := by
  have hL := htL_bd (show l < 4 by omega)
  have st1 := symRun_cold_sound Trace.init (Trace.atBlock 0 9 (by decide)) s hp
    (by simp [Trace.init.res, Result.obligsSafe, Oblig.allSafe])
  let u := Trace.init.res.toState s
  have r : RegsPreserved leafClob s u := SymState.regsPreserved rfl _ _
  have m : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl _ _
  have a : u.getReg .x6 = Trace.W (foldA l) := by
    simp only [u]; tr_ev_h [Trace.init.res, h.len]; clear * - hl; interval_cases l <;> decide
  have p : u.pc = if c < foldA l then Trace.pc 14 else Trace.pc 9 := by
    have eq : (Trace.W c).ult (Trace.W (foldA l)) = decide (c < foldA l) := by
      rw [bv_ult_eq, Trace.W, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have a' : Trace.W (htL l) + 18446744073709551613#64 = Trace.W (foldA l) := by clear * - hl; interval_cases l <;> decide
    simp only [u]; tr_ev_h [Trace.init.res, h.len, h.chain, a', eq]
    by_cases h0 : c < foldA l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> rfl
  by_cases h0 : c < foldA l
  · rw [if_pos h0] at p
    have st2 := symRun_cold_sound Trace.low (Trace.atBlock 14 8 (by decide)) u p (by
      have e : u.getReg .x31 = 13832#64 := h.ptr0; tr_ev_h [Trace.low.res, e]; decide)
    have rr : RegsPreserved leafClob u (Trace.low.res.toState u) := SymState.regsPreserved rfl _ _
    have e : u.getReg .x31 = 13832#64 := h.ptr0
    refine ⟨_, 17, le_rfl, st1.trans st2, rfl, r.trans rr (fun _ z => z) (fun _ z => z), ?_,
      rfl, rfl, rfl, rfl, h.hdr, rfl, ?_, h.width, by rw [if_pos h0]; rfl, h.node, ?_⟩
    · have M : MemEqOutside Trace.scratch u (Trace.low.res.toState u) := by
        apply SymState.memEqOutside u _
        intro kv hk z hz
        have en := hz (0x3600, 0x38d0) (by simp [Trace.scratch])
        simp only [Trace.low.res, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, e] <;> rintro rfl <;> revert en <;> decide
      exact fun z hz => (M z hz).trans (m z)
    · rw [Nat.sub_eq_zero_of_le h0.le]; rfl
    · intro j hj
      rw [Trace.count, if_pos h0] at hj; obtain rfl : j = 0 := by omega
      rw [Trace.inputs, if_pos h0]; have e9 : u.getReg .x9 = Trace.W tree := h.treeReg
      unfold Trace.PB; tr_ev_h [Trace.low.res, e, e9]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [if_neg h0] at p
    have st2 := symRun_cold_sound Trace.high (Trace.atBlock 9 5 (by decide)) u p
      (by simp [Trace.high.res, Result.obligsSafe, Oblig.allSafe])
    have rr : RegsPreserved leafClob u (Trace.high.res.toState u) := SymState.regsPreserved rfl _ _
    have mm : ∀ a, (Trace.high.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl _ _
    refine ⟨_, 14, by decide, st1.trans st2, rfl, r.trans rr (fun _ z => z) (fun _ z => z),
      fun z _ => (mm z).trans (m z), rfl, rfl, rfl, rfl, h.hdr, rfl, ?_, h.width, ?_, h.node, ?_⟩
    · have e27 : u.getReg .x27 = Trace.W c := h.chain
      tr_ev_h [Trace.high.res, e27, a, Trace.W]
      rw [bv_ofNat_sub (by omega) (by omega)]
      have hz : c - foldA l < 3 := by omega
      generalize c - foldA l = z at hz ⊢; clear * - hz; interval_cases z <;> decide
    · have e20 : u.getReg .x20 = Trace.W (htL l) := h.len
      tr_ev_h [Trace.high.res, e20, if_neg h0]; clear * - hl; interval_cases l <;> decide
    · intro j hj
      rw [Trace.count, if_neg h0] at hj; rw [Trace.inputs, if_neg h0]
      exact (show Trace.PB s tree es j from h.pairs (by omega) j hj).frame fun z _ => (mm _).trans (m _)

private abbrev chargeHyb (l c : Nat) := (if c < foldA l then 3900 else 8100) + rateHyb l c * (htW l - 1)

private theorem trace_chain_hyb {s : MachineState} {F l tree lf c : Nat} {cb : Word}
    (cs : List Nat) (es : List Node) (hl : l < 3) (hc : c < htL l) (hlf : lf < 4096)
    (hp : s.pc = entSG.ht_leaf + 0x68#64) (h : LeafRegs s F l tree lf (Trace.sv l) cb c)
    (h8 : F % 8 = 0) (lo : VM_HI + 32 ≤ F) (hi : F + 128 ≤ 2 ^ 24) (hcb : CBuf cb)
    (co : CoefAt s cb cs) (pre : FoldPre s l tree c es) :
    HybRun s (Trace.perChain l tree lf cs es c) (chargeHyb l c - 210) (fun t y k =>
      t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), Trace.rowRange l c, (F - 32, F), (F + 104, F + 128)] s t ∧
      Trace.SavedRow t (Trace.row l c) (htW l - 1) y.2 ∧ (foldA l ≤ c → PairBlk t l tree es) ∧
      InChain y.1 ∧ Cost k (chargeHyb l c - 210) (htW l - 1)) := by
  obtain ⟨alo, ahi, rlo, rhi, al, ne, lt⟩ := Trace.bounds hl hc
  have hw := (htL_bd (show l < 4 by omega)).2.2.1
  have hst := chainStart_hyb cs es s hp h (by omega) hlf hc h8 lo hi lt hcb co pre
  obtain ⟨r, a, b, rt, hr⟩ : ∃ r a b, RtHyb l c r a b ∧ r ≤ (if c < foldA l then 214 else 4400) := by
    rcases lt_trichotomy c (foldA l) with q | q | q
    · exact ⟨214, 22, 24, Or.inl ⟨q, rfl, rfl, rfl⟩, by simp [q]⟩
    · exact ⟨if l % 2 = 0 then 4050 else 4400, 26, 28, Or.inr (Or.inl ⟨q, rfl, rfl, rfl⟩), by split_ifs <;> omega⟩
    · exact ⟨712, 26, 28, Or.inr (Or.inr ⟨q, rfl, rfl, rfl⟩), by rw [if_neg (by omega)]; decide⟩
  let m := rateHyb l c * (htW l - 1) + 189
  have hbind := hst.bind (ideal₂ := fun _ => Trace.perChain l tree lf cs es c)
    (m₂ := (21 * 5 + (21 + r)) + (21 * 36 + m))
    (P₂ := fun _ _ c1 t y c2 =>
      t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), Trace.rowRange l c, (F - 32, F), (F + 104, F + 128)] s t ∧
      Trace.SavedRow t (Trace.row l c) (htW l - 1) y.2 ∧ (foldA l ≤ c → PairBlk t l tree es) ∧
      InChain y.1 ∧ Cost (c1.add c2) (chargeHyb l c - 210) (htW l - 1)) (by
    rintro u _ c1 ⟨p1, r1, m1, node, hdr, P, hc1c, hc1b, _⟩ _
    have hvm : VM_HI = 0xfe0000 := rfl
    rw [if_neg ne] at p1
    obtain ⟨v, st2, p2, r2, m2, g14, g15, g16, g17, g⟩ := trace_pass_cold p1 (h.keep r1) h8 (by omega) hi
    have V := P.keep (by omega) (r2 _ (by decide)) m2 (by simp; omega)
    have z := chainCall_hyb (off := 0xb4#64) v (directEntryCold Trace.zeroCall (sgLeaf_cold 45 (by decide)) v p2 0)
      l tree lf c 0 0 (startOf cs lf c) es rt (by omega) hc (by omega) V
      ⟨(r2 _ (by decide)).trans node.1, (r2 _ (by decide)).trans node.2.1, (r2 _ (by decide)).trans node.2.2⟩
      ((r2 _ (by decide)).trans hdr) g14 g15 g16 g17
    have ze : runM l tree lf c es 0 0 (startOf cs lf c) = pure (startOf cs lf c) := by unfold runM; split <;> rfl
    rw [ze] at z
    have Z := hybRun_inv z (Q := fun y => y = startOf cs lf c) (by exact rfl)
    have eq : Trace.perChain l tree lf cs es c =
        (pure (startOf cs lf c) : OracleComp HashSpec Node) >>= fun _ => Trace.perChain l tree lf cs es c := by simp
    rw [eq]
    have hpreZ := HybRun.steps_then st2 Z
    refine (hpreZ.bind_flat (m₂ := 21 * 36 + m) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro w _ cZ ⟨c20, c21, _, hc20c, hc20b, _, ⟨⟨p3, n3, r3, m3, pairs, c3⟩, rfl⟩, _, rfl⟩ _
    have R3 : RegsPreserved callerClob s w := (r1.trans r2 (fun _ z => z) (by decide)).trans r3 (fun _ z => z) (fun _ z => z)
    have hdr' : w.getMem (Trace.W (F + 104)) = packHdr0 0 KIND_F_HT l lf c 0 0 := by
      rw [m3 _ (by simp [Trace.W, bv_ofNat_toNat_of_lt (show F + 104 < 2 ^ 64 by omega)]; omega), g, hdr]
    obtain ⟨w1, st4, p4, r4, m4, E⟩ := trace_resumeRun_cold hl hc p3 (h.keep R3) h8 (by omega) hi hdr' n3 pairs
    obtain ⟨w2, j, hj, st5, p5, r5, m5, H⟩ := trace_initRun_cold hl hc p4 E
    have hloop := trace_loop_hyb hl hc _ 0 _ _ w2 (by omega) p5 H ((r5 _ (by decide)).trans E.ptr) (by omega) (by omega) al
    refine (HybRun.steps_then (st4.trans st5) hloop).conseq (by omega) ?_
    rintro t y k' ⟨c30, c31, _, hc30c, hc30b, _, ⟨p6, n6, r6, m6, row6, bank, inc, c6⟩, _, rfl⟩ _
    refine ⟨p6, n6, ((R3.trans r4 (fun _ z => z) (fun _ z => z)).trans r5 (fun _ z => z) (by decide)).trans r6
        (fun _ z => z) (fun _ z => z), fun z hz => ?_, row6, fun hc' => ?_, inc (Or.inl (by omega)), ?_⟩
    · simp [Trace.rowRange] at hz
      rw [m6 z (by simp [Trace.area]; omega), m5 z (by simp [Trace.scratch]; omega), m4,
          m3 z (by simp; omega), m2 z (by simp; omega), m1 z (by simp; omega)]
    · unfold Trace.Bank Trace.count Trace.inputs at bank
      simp only [if_neg (Nat.not_lt.mpr hc')] at bank; exact bank
    · obtain ⟨c3a, c3b⟩ := c3
      obtain ⟨c6a, c6b⟩ := c6
      simp only [Cost, ExecCost.add, hc1b, hc20b, hc30b, Nat.zero_add, Nat.add_zero] at *
      have hc3b0 : c21.blocks = 0 := by omega
      rw [hc3b0, Nat.mul_zero] at c3a
      rw [hc3b0, Nat.zero_add]
      refine ⟨?_, c6b⟩
      unfold chargeHyb; split_ifs at hr c3a ⊢ <;> omega)
  rw [pure_bind] at hbind
  refine hbind.conseq ?_ fun _ _ _ ⟨_, _, _, _, _, _, h, _, hc⟩ _ => hc ▸ h
  unfold chargeHyb m; split_ifs at hr ⊢ <;> omega

private theorem trace_step_hyb {F l tree lf : Nat} {cb : Word} {s : MachineState}
    (cs : List Nat) (hl : l < 3) (hlf : lf < 4096)
    (h8 : F % 8 = 0) (lo : VM_HI + 32 ≤ F) (hi : F + 128 ≤ 2 ^ 24) (hcb : CBuf cb) (co : CoefAt s cb cs)
    (i : Nat) (xs : Trace.Hist) (t : MachineState) (hc : i < htL l) (I : Trace.Inv F l tree lf cb s i xs t)
    (es : List Node) (hes : foldA l ≤ i → es = (xs.map Prod.fst).take (foldA l)) :
    HybRun t (Trace.perChain l tree lf cs es i) (chargeHyb l i) (fun u y k =>
      Trace.Inv F l tree lf cb s (i + 1) (xs ++ [y]) u ∧ Cost k (chargeHyb l i) (htW l - 1)) := by
  obtain ⟨alo, ahi, rlo, rhi, _, ne, _⟩ := Trace.bounds hl hc
  obtain ⟨_, hL2, hw, -⟩ := htL_bd (show l < 4 by omega)
  have hvm : VM_HI = 0xfe0000 := rfl
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have E : foldA l ≤ i → es = ((Trace.ends xs).map Prod.fst).take (foldA l) := by rw [Trace.proj]; exact hes
  have pre : FoldPre t l tree i es := fun h => by rw [E h]; exact I.base.pre (by omega) h
  have run := trace_chain_hyb cs es hl hc hlf (by rw [I.base.pc, if_pos hc]) I.base.regs h8 lo hi hcb
    (coef_keep I.base.mem co hcb (by simp [saveR, ne]; omega)) pre
  refine (run.then_steps_var (M := 10) ?_).conseq (by unfold chargeHyb; split_ifs <;> omega) (fun _ _ _ h _ => h)
  rintro u y k ⟨p1, n1, r1, m1, o1, pair, inc, c1⟩ _
  obtain ⟨v, st, p2, r2, m2, x27, x24, g0, g1⟩ := lfH_cold u p1 (I.base.regs.keep r1) hc hL2
  refine ⟨10, 10, v, le_rfl, st, fun hk hc2 hkle hcle => ⟨⟨?_, fun j hj => ?_⟩, ?_⟩⟩
  · rw [show Trace.ends (xs ++ [y]) = Trace.ends xs ++ [(y.1, y.1)] by simp [Trace.ends]]
    exact advance (by omega) hc (by omega) hi (fun _ => by omega) I.base E n1 r1
      (m1.mono (by intro a ha; simp [saveR, ne, Trace.rowRange] at ha ⊢; omega)) (fun _ => inc) pair p2 r2 m2 x27 x24 g0 g1
  · have len := I.len
    rw [getD_snoc _ _ _ _ (by omega), len]
    split_ifs with h
    · obtain ⟨_, _, jlo, jhi, -⟩ := Trace.bounds hl (show j < htL l by omega)
      have sep : Trace.row l j + 32 * htW l ≤ Trace.row l i := by
        have := Nat.mul_le_mul_right (htW l) h; rw [Nat.succ_mul] at this; unfold Trace.row; omega
      refine (I.rows j h).keep (by omega) fun z h1 h2 => ?_
      rw [m2 z (by simp; omega), m1 z (by simp [Trace.rowRange]; omega)]
    · obtain rfl : j = i := by omega
      exact o1.keep (by omega) fun z h1 h2 => m2 z (by simp; omega)
  · obtain ⟨c1a, c1b⟩ := c1
    refine ⟨by simp only [ExecCost.add, Nat.add_zero] at *; unfold chargeHyb at c1a ⊢; split_ifs at c1a ⊢ <;> omega,
            by simp only [ExecCost.add, Nat.add_zero] at *; omega⟩

def HTLEAF_ACTIVE_STEPS_HYB : Nat := 804000
def HTLEAF_ACTIVE_CYC_HYB : Nat := 804000

/-- Hybrid spec of active `ht_leaf` (`l < 3`, `sv = slotA (1 + htChainOff l)`), saving all chain states
    into `[activeBase l, activeBase (l+1))` (`≤ 804000` host steps/cycles). -/
theorem htLeaf_active_hyb (s : MachineState) (hpc : s.pc = entSG.ht_leaf)
    (l tree lf : Nat) (cs : List Nat) (cb : Word) (hl : l < 3) (hlf : lf < htN l) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs)
    (hsp : StackMS s 160) (hsp_hi : VM_HI + 160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l)))
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    HybRun s (htLeafM l tree lf cs true) HTLEAF_ACTIVE_STEPS_HYB (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0),
        (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), (activeBase l, activeBase (l + 1)), stk s 160] ∧
      TreeT.staged t lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ ActiveAt t l r.2 ∧
      Cost c HTLEAF_ACTIVE_CYC_HYB (htL l * (htW l - 1))) := by
  obtain ⟨hL1, _, hw, _, hA, -⟩ := htL_bd (show l < 4 by omega)
  have hN := htN_bd (show l < 4 by omega)
  have ne := (Trace.bounds hl (show 0 < htL l by omega)).2.2.2.2.2.1
  obtain ⟨sp8, splo, sphi⟩ := hsp
  unfold MS_TAB_END at splo
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hvm : VM_HI = 0xfe0000 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = Trace.W (F + 128) := by rw [← hF, Trace.W, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hF] at sp8 splo sphi hsp_hi
  obtain ⟨t, a1, p1, r1, m1, R1, x24, S1, z1⟩ := lfP_cold (sv := Trace.sv l) s hpc hx2 (by omega) (by omega) sphi
    ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have I0 : Trace.Inv F l tree lf cb s 0 [] t := by
    refine ⟨⟨by rw [p1, if_pos (by omega)], R1, rfl, x24, r1, m1.mono fun a ha => ?_, S1,
      fun _ h => absurd h (by omega), fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun _ _ h => (nomatch h), fun h => absurd h (by omega)⟩, fun _ h => absurd h (by omega)⟩
    simp at ha ⊢; omega
  let regC := 3900 + 614 * (htW l - 1)
  let absC := 8100 + 746 * (htW l - 1)
  have limit : 21 * 167 + (foldA l * regC + (3 * absC + 21 * 56)) ≤ HTLEAF_ACTIVE_STEPS_HYB ∧
      21 * 167 + (foldA l * regC + (3 * absC + (20 * 56 + 59))) ≤ HTLEAF_ACTIVE_CYC_HYB ∧
      foldA l * (htW l - 1) + 3 * (htW l - 1) = htL l * (htW l - 1) := by
    unfold HTLEAF_ACTIVE_STEPS_HYB HTLEAF_ACTIVE_CYC_HYB regC absC; interval_cases l <;> decide
  have run1 := hyb_seqM_run (f := Trace.loRun l tree lf cs) (I := Trace.Inv F l tree lf cb s)
    (n := foldA l) (m := regC) (K := regC) (B := htW l - 1)
    (fun i xs t h I => by
      have R := trace_step_hyb cs hl (by omega) (by omega) (by omega) sphi hcb hcs i xs t (by omega) I [] (fun z => absurd h (by omega))
      have e : runM l tree lf i [] = htChainM l tree lf i := by funext j n x; simp [runM, h]
      unfold Trace.perChain chargeHyb rateHyb at R
      rw [e, if_pos h, if_pos h] at R; exact R)
    (foldA l) 0 [] t (by omega) I0
  unfold htLeafM
  have hmid : HybRun t (do
      let cs_1 ← seqM (Trace.loRun l tree lf cs) (foldA l) 0
      let ts ← seqM (Trace.hiRun l tree lf cs (cs_1.map Prod.fst)) 3 (foldA l)
      pure (ts.map Prod.fst, (cs_1 ++ ts).map Prod.snd))
      (foldA l * regC + (3 * absC + 21 * 56))
      (fun v (r : List Node × Active) c =>
        Ret s v callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0),
          (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), (activeBase l, activeBase (l + 1)), stk s 160] ∧
        TreeT.staged v lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ ActiveAt v l r.2 ∧
        Cost c (HTLEAF_ACTIVE_CYC_HYB - 21 * 167) (htL l * (htW l - 1))) := by
    refine run1.bind_flat (m₂ := 3 * absC + 21 * 56) ?_
    rintro t1 ws k1 ⟨I1, ck1⟩ _
    rw [List.nil_append, Nat.zero_add] at I1
    let J := fun i xs t => Trace.Inv F l tree lf cb s i xs t ∧ foldA l ≤ i ∧ (xs.map Prod.fst).take (foldA l) = ws.map Prod.fst
    have h0 : J (foldA l) ws t1 := ⟨I1, le_rfl, List.take_of_length_le (by rw [List.length_map, I1.len])⟩
    have run2 := hyb_seqM_run (f := Trace.hiRun l tree lf cs (ws.map Prod.fst)) (I := J)
      (n := htL l) (m := absC) (K := absC) (B := htW l - 1)
      (fun i xs t h ⟨I, ha, he⟩ => by
        have R := trace_step_hyb cs hl (by omega) (by omega) (by omega) sphi hcb hcs i xs t h I _ (fun _ => he.symm)
        have e : runM l tree lf i (ws.map Prod.fst) = foldChainM l tree lf i (ws.map Prod.fst) := by
          funext j n x; simp [runM, Nat.not_lt.mpr ha]
        unfold Trace.perChain chargeHyb rateHyb at R
        rw [e, if_neg (Nat.not_lt.mpr ha), if_neg (Nat.not_lt.mpr ha)] at R
        refine R.conseq le_rfl ?_
        rintro u y k ⟨I', ck⟩ _
        exact ⟨⟨I', by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, I.len]; exact ha), he]⟩, ck⟩)
      3 (foldA l) ws t1 (by omega) h0
    refine run2.bind_flat (m₂ := 21 * 56) ?_
    rintro u ys k2 ⟨⟨I2, -, -⟩, ck2⟩ _
    rw [hA] at I2
    obtain ⟨v, st, q1, q2, q3, q4, keep⟩ := leafTail_core_cold (F := F) (l := l) (lf := lf) s (by omega) (by omega) (by omega) (by omega) sphi hx2 _ u I2.base
    rw [List.map_drop, Trace.proj, ← List.map_drop, ← I1.len, List.drop_left] at q4
    have valid := I2.base.activeEnds ne
    rw [Trace.proj, List.map_append, List.forall_mem_append] at valid
    refine (HybRun.of_cold_steps_val st (ys.map Prod.fst, (ws ++ ys).map Prod.snd)).conseq le_rfl ?_
    rintro v' r k3 ⟨rfl, rfl, _, hk3c, hk3b, _⟩ _
    refine ⟨⟨q1, q2, q3.mono fun a ha => ?_⟩, q4, valid.2, Trace.activeRows hl I2 keep (by omega), ?_⟩
    · simp [stk, hF, saveR, ne] at ha ⊢; omega
    · obtain ⟨ck1a, ck1b⟩ := ck1; obtain ⟨ck2a, ck2b⟩ := ck2
      refine ⟨by simp only [ExecCost.add, hk3b, Nat.add_zero, Nat.mul_add] at *; omega,
              by simp only [ExecCost.add, hk3b, Nat.add_zero] at *; omega⟩
  refine (HybRun.steps_then a1 hmid).conseq limit.1 ?_
  rintro v r c ⟨c0, c', _, hc0c, hc0b, _, ⟨h1, h2, h3, h4, ⟨hc'a, hc'b⟩⟩, _, rfl⟩ _
  exact ⟨h1, h2, h3, h4, by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega, by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega⟩

theorem htLeaf_active_top (s : MachineState) (hpc : s.pc = entSG.ht_leaf)
    (l tree lf : Nat) (cs : List Nat) (cb : Word) (hl : l < 3) (hlf : lf < htN l) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs)
    (hsp : StackMS s 160) (hsp_hi : VM_HI + 160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l)))
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL l)) (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW l - 1))
    (ha6 : s.getReg .x16 = cb) :
    TopRun s (htLeafM l tree lf cs true) HTLEAF_ACTIVE_STEPS_HYB (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0),
        (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), (activeBase l, activeBase (l + 1)), stk s 160] ∧
      TreeT.staged t lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ ActiveAt t l r.2 ∧
      Cost c HTLEAF_ACTIVE_CYC_HYB (htL l * (htW l - 1))) :=
  TopRun.of_hybRun (htLeaf_active_hyb s hpc l tree lf cs cb hl hlf hcb hcs hsp hsp_hi ha0 ha1 ha2 ha3 ha4 ha5 ha6)

end ActiveLeafHyb

/-! ### 5. Hybrid sparse checkpointing `ht_leaf` (`l = 3`, `Sparse.leafM lf cs`) -/

section SparseLeafHyb

open ShrincsGolfCandidate.S2769.Machine.SparseAt (addr)
open ShrincsGolfCandidate.S2769.Machine.FtsOwn (Nd Fr frR store3 mem_nat ofNat_inj)

private structure SpDone (F lf i : Nat) (s : MachineState) (es : List Node) (t : MachineState) (y : Node × List Node) : Prop where
  hp : t.pc = SG_PC_ht_leaf + 0x118#64
  nd : NodeRegs t .x10 .x11 .x12 y.1
  fr : Fr callerClob (SparsePad.changes F lf i) s t
  slots : ∀ k < 7, Nd t (addr lf i k) (y.2.getD k 0)
  pair : foldA 3 ≤ i → PairBlk t 3 0 es

private abbrev sp_block {i n : Nat} {r : Result} (b : symRun {} (SparsePad.cut i n) (SparsePad.pc i) 60 = some r)
    (len : i + n ≤ 35) (s : MachineState) (hp : s.pc = SparsePad.pc i) (h : r.obligsSafe s)
    (hcs : symRunConstSafe {} (SparsePad.cut i n) (SparsePad.pc i) 60 SymState.init = true := by decide) :
    ColdSteps s r.steps r.cycles (r.toState s) :=
  symRun_psteps_sound b (codeAt_sgGuest_of_sign (CodeAt.sub codeAt_SG_open_pad i n (by change i + n ≤ 36; omega)))
    (fun j hj => by
      have hlen : (SparsePad.cut i n).length ≤ n := by simp [SparsePad.cut]
      have hpc : SparsePad.pc i + BitVec.ofNat 64 (4 * j) = SG_PC_open_pad + BitVec.ofNat 64 (4 * (i + j)) := by
        unfold SparsePad.pc SparsePad.W; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
      rw [hpc]; exact sgOpenPad_cold (i + j) (by omega))
    s hp h hcs

private theorem sp_saveRun_cold {s : MachineState} {a : Nat} {x : Node}
    (hlo : a + 24 ≤ VM_LO) (al : a % 8 = 0)
    (hp : s.pc = SparsePad.pc 14) (h19 : s.getReg .x19 = SparsePad.W a) (h : NodeRegs s .x10 .x11 .x12 x) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SparsePad.pc 17 ∧ Nd t a x ∧ Fr [] [(a, a + 24)] s t := by
  have hmb : VM_LO ≤ 2 ^ 24 := by decide
  have hm := store3 (s := s) (t := SparsePad.saveB.res.toState s) (a := a) (nd := x) (fun _ => rfl)
    (by omega) (by ev [h19, SparsePad.W, bv_ofNat_add, Nat.add_zero]) (by ev [h19, SparsePad.W, bv_ofNat_add])
    (by ev [h19, SparsePad.W, bv_ofNat_add]) h.1 h.2.1 h.2.2
  refine ⟨_, sp_block SparsePad.saveB (by decide) s hp ?_, rfl, hm.1, SymState.regsPreserved rfl _ _, hm.2⟩
  simp only [Result.obligsSafe, SparsePad.saveB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h19, SparsePad.W, bv_ofNat_add]
  oblw_safe

private theorem sp_checkRun_cold {s : MachineState} {j : Nat} (hj : j ≤ 42) (hp : s.pc = SparsePad.pc 17) (h25 : s.getReg .x25 = SparsePad.W j) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = (if j = 42 then SparsePad.pc 31 else SparsePad.pc 19) ∧
      t.getReg .x5 = 42#64 ∧ Fr [.x5] [] s t := by
  refine ⟨_, sp_block SparsePad.checkB (by decide) s hp trivial, ?_, rfl, frR rfl rfl _⟩
  ev [SparsePad.checkB.res, h25, SparsePad.W]; interval_cases j <;> decide

private theorem sp_loadRun_cold {s : MachineState} {F j : Nat} (hj : j < 42)
    (hlo : VM_HI ≤ F) (hm : F + 128 ≤ 2 ^ 24) (ha : F % 8 = 0)
    (hp : s.pc = SparsePad.pc 19) (sp : s.getReg .x2 = SparsePad.W F) (h5 : s.getReg .x5 = 42#64)
    (h25 : s.getReg .x25 = SparsePad.W j) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = (if 42 - j < 8 then SparsePad.pc 27 else SparsePad.pc 26) ∧
      t.getReg .x13 = s.getMem (SparsePad.W (F + 112)) ∧ t.getReg .x14 = 0#64 ∧
      t.getReg .x15 = SparsePad.W j ∧ t.getReg .x16 = SparsePad.W (42 - j) ∧ t.getReg .x17 = 0#64 ∧
      Fr [.x6, .x13, .x14, .x15, .x16, .x17] [] s t := by
  refine ⟨_, sp_block SparsePad.loadB (by decide) s hp ?_, ?_, ?_, rfl, ?_, ?_, rfl, frR rfl rfl _⟩
  · simp only [Result.obligsSafe, SparsePad.loadB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, SparsePad.W, bv_ofNat_add]
    oblw_safe
  · ev [SparsePad.loadB.res, h5, h25, SparsePad.W]; interval_cases j <;> decide
  · ev [SparsePad.loadB.res, sp, SparsePad.W, bv_ofNat_add]
  · ev [SparsePad.loadB.res, h25, BitVec.add_zero]
  · ev [SparsePad.loadB.res, h5, h25, SparsePad.W]; apply BitVec.eq_of_toNat_eq; simp; omega

private theorem sp_clipRun_cold {s : MachineState} {j : Nat} (hp : s.pc = (if j < 8 then SparsePad.pc 27 else SparsePad.pc 26))
    (h16 : s.getReg .x16 = SparsePad.W j) :
    ∃ t n, n ≤ 1 ∧ ColdSteps s n n t ∧ t.pc = SparsePad.pc 27 ∧ t.getReg .x16 = SparsePad.W (min 8 j) ∧ Fr [.x16] [] s t := by
  split_ifs at hp with h
  · exact ⟨s, 0, by decide, PSteps.refl _, hp, by rwa [Nat.min_eq_right (by omega)], Fr.refl ..⟩
  · exact ⟨_, 1, le_rfl, sp_block SparsePad.clipB (by decide) s hp trivial, rfl, by rw [Nat.min_eq_left (by omega)]; rfl, frR rfl rfl _⟩

private theorem sp_nextRun_cold {s : MachineState} {a j n : Nat} (hp : s.pc = SparsePad.pc 27) (h19 : s.getReg .x19 = SparsePad.W a)
    (h25 : s.getReg .x25 = SparsePad.W j) (h16 : s.getReg .x16 = SparsePad.W n) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = SparsePad.pc 29 ∧ t.getReg .x19 = SparsePad.W (a + 32) ∧
      t.getReg .x25 = SparsePad.W (j + n) ∧ Fr [.x19, .x25] [] s t := by
  refine ⟨_, sp_block SparsePad.nextB (by decide) s hp trivial, rfl, ?_, ?_, frR rfl rfl _⟩ <;>
    ev [SparsePad.nextB.res, h19, h25, h16, SparsePad.W, bv_ofNat_add]

private theorem sp_jumpRun_cold {s : MachineState} (hp : s.pc = SparsePad.pc 30) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = SparsePad.pc 14 ∧ Fr [] [] s t :=
  ⟨_, sp_block SparsePad.jumpB (by decide) s hp trivial, rfl, frR rfl rfl _⟩

private theorem sp_popRun_cold {s : MachineState} {F : Nat} (hp : s.pc = SparsePad.pc 31)
    (hlo : VM_HI ≤ F) (hm : F + 128 ≤ 2 ^ 24) (ha : F % 8 = 0) (sp : s.getReg .x2 = SparsePad.W F) :
    ∃ t, ColdSteps s 4 4 t ∧ t.pc = s.getMem (SparsePad.W (F + 104)) &&& ~~~1#64 ∧
      t.getReg .x19 = 0#64 ∧ t.getReg .x25 = s.getMem (SparsePad.W (F + 120)) ∧ Fr [.x1, .x19, .x25] [] s t := by
  refine ⟨_, sp_block SparsePad.popB (by decide) s hp ?_, ?_, rfl, ?_, frR rfl rfl _⟩
  · simp only [Result.obligsSafe, SparsePad.popB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, SparsePad.W, bv_ofNat_add]
    oblw_safe
  all_goals ev [SparsePad.popB.res, sp, SparsePad.W, bv_ofNat_add, BitVec.add_zero] <;> rfl

private theorem sp_startRun_cold {s : MachineState} {lf i : Nat} (_hl : lf < htN 3) (_hi : i < htL 3) (hp : s.pc = SparsePad.pc 6)
    (h18 : s.getReg .x18 = SparsePad.W lf) (h27 : s.getReg .x27 = SparsePad.W i) :
    ∃ t, ColdSteps s 8 14 t ∧ t.pc = SparsePad.pc 14 ∧ t.getReg .x19 = SparsePad.W (addr lf i 0) ∧
      t.getReg .x25 = 0#64 ∧ Fr [.x5, .x6, .x19, .x25] [] s t := by
  refine ⟨_, sp_block SparsePad.startB (by decide) s hp trivial, rfl, ?_, rfl, frR rfl rfl _⟩
  ev [SparsePad.startB.res, h18, h27, SparsePad.W, addr, bv_ofNat_mul, bv_ofNat_add]; congr 1; omega

private theorem sp_pushRun_cold {s : MachineState} {F : Nat} (hp : s.pc = SparsePad.pc 3)
    (hlo : VM_HI ≤ F) (hm : F + 128 ≤ 2 ^ 24) (ha : F % 8 = 0) (sp : s.getReg .x2 = SparsePad.W F) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SparsePad.pc 6 ∧
      t.getMem (SparsePad.W (F + 104)) = s.getReg .x1 ∧ t.getMem (SparsePad.W (F + 112)) = s.getReg .x13 ∧
      t.getMem (SparsePad.W (F + 120)) = s.getReg .x25 ∧ Fr [] [(F + 104, F + 128)] s t := by
  have q : ∀ i j : Nat, i < 128 → j < 128 → i ≠ j → SparsePad.W (F + i) ≠ SparsePad.W (F + j) :=
    fun i j hi hj h => by rw [ne_eq, SparsePad.W, SparsePad.W, ofNat_inj (by omega) (by omega)]; omega
  refine ⟨_, sp_block SparsePad.pushB (by decide) s hp ?_, rfl, ?_, ?_, ?_, SymState.regsPreserved rfl _ _, ?_⟩
  · simp only [Result.obligsSafe, SparsePad.pushB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, sp, SparsePad.W, bv_ofNat_add]
    oblw_safe
  · unfold SparsePad.W at q sp; simp only [SparsePad.W, Result.toState_getMem, SparsePad.pushB.res, memEval, Addr.eval, E.eval, sp, bv_ofNat_add]; simp [q]
  · unfold SparsePad.W at q sp; simp only [SparsePad.W, Result.toState_getMem, SparsePad.pushB.res, memEval, Addr.eval, E.eval, sp, bv_ofNat_add]; simp [q]
  · simp only [SparsePad.W, Result.toState_getMem, SparsePad.pushB.res, memEval, Addr.eval, E.eval, sp, bv_ofNat_add, if_true]
  · apply SymState.memEqOutside s _
    intro kv hkv y hy
    simp only [SparsePad.pushB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    have := hy _ List.mem_cons_self
    rcases hkv with rfl | rfl | rfl <;> rintro rfl <;>
      simp only [Addr.eval, E.eval, sp, SparsePad.W, bv_ofNat_add, BitVec.toNat_ofNat] at this <;> omega

private theorem sp_entryRun_cold {s : MachineState} (hp : s.pc = SG_PC_ht_leaf + 0x114#64) (h8 : s.getReg .x8 = 3#64) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = SparsePad.pc 3 ∧ t.getReg .x1 &&& ~~~1#64 = SG_PC_ht_leaf + 0x118#64 ∧
      Fr [.x1, .x5] [] s t := by
  obtain ⟨u, a, p, r, g, m⟩ := call_step_cold SparseAt.calls.1 (sgLeaf_cold 69 (by decide)) s hp
  have u8 := (g .x8 (by decide)).trans h8
  have b := sp_block SparsePad.entryB (by decide) u (show u.pc = SparsePad.pc 0 from p) trivial
  have f : Fr [.x5] [] u (SparsePad.entryB.res.toState u) := frR rfl rfl _
  refine ⟨_, a.trans b, ?_, ?_, g.trans f.1 (by decide) (by decide), fun z _ => m z⟩
  · ev [SparsePad.entryB.res, u8]; decide
  · rw [f.1 .x1 (by decide), r]; rfl

private theorem sp_enter_cold {s : MachineState} {F lf i : Nat} {es : List Node} {x : Node}
    (h : SparsePad.Context F lf i) (hFhi : VM_HI ≤ F) (hp : s.pc = SG_PC_ht_leaf + 0x114#64)
    (sp : s.getReg .x2 = SparsePad.W F) (h8 : s.getReg .x8 = 3#64) (h18 : s.getReg .x18 = SparsePad.W lf)
    (h27 : s.getReg .x27 = SparsePad.W i) (h13 : s.getReg .x13 = SparsePad.headWord lf i)
    (nd : NodeRegs s .x10 .x11 .x12 x) (pre : FoldPre s 3 0 i es) :
    ∃ t, ColdSteps s 14 20 t ∧ SparsePad.Ready F lf i s es 0 0 [] t x := by
  obtain ⟨v, a, p, ra, f⟩ := sp_entryRun_cold hp h8
  obtain ⟨w, b, q, b1, b2, b3, g⟩ := sp_pushRun_cold p hFhi h.hi h.align ((f.1 _ (by decide)).trans sp)
  have sw : Fr [.x1, .x5] [(F + 104, F + 128)] s w :=
    (f.weaken (fun _ x => x) (by simp [FtsOwn.Sub])).trans (g.weaken (by simp) (FtsOwn.Sub.refl _))
  obtain ⟨t, c, r, pos, j, l⟩ := sp_startRun_cold h.leaf h.ch q ((sw.1 _ (by decide)).trans h18) ((sw.1 _ (by decide)).trans h27)
  have st : Fr [.x1, .x5, .x6, .x19, .x25] [(F + 104, F + 128)] s t :=
    (sw.weaken (by decide) (FtsOwn.Sub.refl _)).trans (l.weaken (by decide) (by simp [FtsOwn.Sub]))
  refine ⟨t, (a.trans b).trans c, r, (st.1 _ (by decide)).trans sp, ?_, ?_, ?_, pos, j,
    ⟨(st.1 _ (by decide)).trans nd.1, (st.1 _ (by decide)).trans nd.2.1, (st.1 _ (by decide)).trans nd.2.2⟩,
    pre.keep (by decide) (st.1 _ (by decide)) st.2 (by have := h.lo; unfold VM_HI at hFhi; simp; omega),
    fun k => absurd rfl k, st.weaken (by decide) ?_, rfl, fun _ hn => absurd hn (by omega)⟩
  · rw [l.2 _ (by simp), b1, ra]
  · rw [l.2 _ (by simp), b2, f.1 _ (by decide), h13]
  · rw [l.2 _ (by simp), b3, f.1 _ (by decide)]
  · intro a ha; obtain rfl := List.mem_singleton.mp ha
    exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, le_rfl, le_rfl⟩

private theorem sp_writeSlot_cold {s u : MachineState} {F lf i k j : Nat} {xs es : List Node} {x : Node}
    (h : SparsePad.Context F lf i) (hk : k < 7) (hj : j ≤ 42)
    (I : SparsePad.Ready F lf i s es k j xs u x) :
    ∃ t, ColdSteps u 5 5 t ∧ t.pc = (if j = 42 then SparsePad.pc 31 else SparsePad.pc 19) ∧
      t.getReg .x5 = 42#64 ∧ Fr [.x5] [(addr lf i k, addr lf i k + 24)] u t ∧
      ∀ m < k + 1, Nd t (addr lf i m) ((xs ++ [x]).getD m 0) := by
  obtain ⟨al, _, ahi, _⟩ := SparseAt.bounds h.leaf h.ch hk
  have hlo : addr lf i k + 24 ≤ VM_LO := by unfold VM_LO; omega
  obtain ⟨v, a, p, nd, f⟩ := sp_saveRun_cold hlo (by omega) I.hp I.cursor I.nd
  obtain ⟨t, b, q, z, g⟩ := sp_checkRun_cold hj p ((f.1 _ (by decide)).trans I.height)
  have w : Fr [.x5] [(addr lf i k, addr lf i k + 24)] u t :=
    (f.weaken (by simp) (FtsOwn.Sub.refl _)).trans (g.weaken (fun _ h => h) (by simp [FtsOwn.Sub]))
  refine ⟨t, a.trans b, q, z, w, fun m hm => ?_⟩
  rw [getD_snoc _ _ _ _ (by rw [I.len]; omega), I.len]
  split_ifs with lt
  · have := (h.atSlot (show m < 7 by omega)).1
    exact (I.slots m lt).frame w.2 (by omega) (by simp [addr]; omega)
  · obtain rfl : m = k := by omega
    exact nd.frame g.2 (by omega) (by simp)

private theorem sp_prepare_cold {u : MachineState} {F lf i a j n : Nat} {x : Node}
    (h : SparsePad.Context F lf i) (hFhi : VM_HI ≤ F) (hj : j < 42) (hn : n = min 8 (42 - j))
    (p : u.pc = SparsePad.pc 19) (sp : u.getReg .x2 = SparsePad.W F) (z : u.getReg .x5 = 42#64)
    (pos : u.getReg .x19 = SparsePad.W a) (ht : u.getReg .x25 = SparsePad.W j)
    (hdr : u.getMem (SparsePad.W (F + 112)) = SparsePad.headWord lf i) (nd : NodeRegs u .x10 .x11 .x12 x) :
    ∃ t d, d ≤ 10 ∧ ColdSteps u d d t ∧ t.pc = SparsePad.pc 29 ∧ t.getReg .x19 = SparsePad.W (a + 32) ∧
      t.getReg .x25 = SparsePad.W (j + n) ∧ ChainArgs t 3 0 lf i j n x ∧
      Fr [.x6, .x13, .x14, .x15, .x16, .x17, .x19, .x25] [] u t := by
  obtain ⟨v, st1, p1, r13, r14, r15, r16, r17, f1⟩ := sp_loadRun_cold hj hFhi h.hi h.align p sp z ht
  obtain ⟨w, d1, hd1, st2, p2, w16, f2⟩ := sp_clipRun_cold p1 r16
  obtain ⟨t, st3, p3, pos', ht', f3⟩ := sp_nextRun_cold p2 ((f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans pos))
    ((f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans ht)) w16
  have f12 : Fr [.x6, .x13, .x14, .x15, .x16, .x17] [] u w :=
    f1.trans (f2.weaken (by decide) (FtsOwn.Sub.refl _))
  have f123 : Fr [.x6, .x13, .x14, .x15, .x16, .x17, .x19, .x25] [] u t :=
    (f12.weaken (by decide) (FtsOwn.Sub.refl _)).trans (f3.weaken (by decide) (FtsOwn.Sub.refl _))
  refine ⟨t, 7 + d1 + 2, by omega, (st1.trans st2).trans st3, p3, pos', by rwa [← hn] at ht', ?_, f123⟩
  exact ⟨⟨(f123.1 _ (by decide)).trans nd.1, (f123.1 _ (by decide)).trans nd.2.1, (f123.1 _ (by decide)).trans nd.2.2⟩,
    (f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans (r13.trans hdr)),
    (f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans r14),
    (f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans r15),
    (f3.1 _ (by decide)).trans (by rwa [← hn] at w16),
    (f3.1 _ (by decide)).trans ((f2.1 _ (by decide)).trans r17)⟩

private theorem sp_cycle_hyb {s u : MachineState} {F lf i k j n r a b : Nat} {xs es : List Node} {x : Node}
    (h : SparsePad.Context F lf i) (hFhi : VM_HI ≤ F) (hk : k < 6) (hj : j < 42)
    (hn : n = min 8 (42 - j)) (rt : RtHyb 3 i r a b)
    (I : SparsePad.Ready F lf i s es k j xs u x) :
    HybRun u (runM 3 0 lf i es j n x) (357 + r + a * n) (fun t y c =>
      SparsePad.Ready F lf i s es (k + 1) (j + n) (xs ++ [x]) t y ∧ Cost c (357 + r + b * n) n) := by
  have hc : i < htL 3 := h.ch
  obtain ⟨v, st1, p1, v5, f1, slots⟩ := sp_writeSlot_cold h (by omega) (by omega) I
  rw [if_neg (by omega)] at p1
  obtain ⟨_, _, slo, shi⟩ := h.atSlot (show k < 7 by omega)
  have h112 : v.getMem (SparsePad.W (F + 112)) = SparsePad.headWord lf i := by
    rw [mem_nat f1.2 (by have := h.hi; omega) (by simp; omega), I.hdr]
  obtain ⟨w, d, hd, st2, p2, pos, ht, args, f2⟩ := sp_prepare_cold h hFhi hj hn p1
    ((f1.1 _ (by decide)).trans I.sp) v5 ((f1.1 _ (by decide)).trans I.cursor)
    ((f1.1 _ (by decide)).trans I.height) h112
    ⟨(f1.1 _ (by decide)).trans I.nd.1, (f1.1 _ (by decide)).trans I.nd.2.1, (f1.1 _ (by decide)).trans I.nd.2.2⟩
  obtain ⟨w1, st3, p3, ra, rg3, m3⟩ := call_step_cold SparseAt.calls.2.2.1 (sgOpenPad_cold 29 (by decide)) w p2
  have pre1 : FoldPre w1 3 0 i es := by
    have m : MemEqOutside [(addr lf i k, addr lf i k + 24)] u w1 := fun z hz => by rw [m3, f2.2 z (by simp), f1.2 z hz]
    exact I.pre.keep (by decide) ((rg3 _ (by decide)).trans ((f2.1 _ (by decide)).trans (f1.1 _ (by decide)))) m (by simp; omega)
  have args1 : ChainArgs w1 3 0 lf i j n x :=
    ⟨⟨(rg3 _ (by decide)).trans args.node.1, (rg3 _ (by decide)).trans args.node.2.1, (rg3 _ (by decide)).trans args.node.2.2⟩,
     (rg3 _ (by decide)).trans args.hdr, (rg3 _ (by decide)).trans args.tree, (rg3 _ (by decide)).trans args.st,
     (rg3 _ (by decide)).trans args.n, (rg3 _ (by decide)).trans args.z⟩
  have hfold : HybRun w1 (runM 3 0 lf i es j n x) (r + a * n) (fun t1 y c =>
      t1.pc = SparsePad.pc 30 ∧ NodeRegs t1 .x10 .x11 .x12 y ∧ RegsPreserved callerClob w1 t1 ∧
      MemEqOutside SparsePad.scratch w1 t1 ∧ (foldA 3 ≤ i → PairBlk t1 3 0 es) ∧ Cost c (r + b * n) n) := by
    by_cases h0 : i < foldA 3
    · rw [runM, if_pos h0]
      rcases rt with ⟨_, rfl, rfl, rfl⟩ | ⟨_, -⟩ | ⟨_, -⟩
      · refine (hyb_run_fold_low w1 p3 3 0 lf i j n x (by decide) h0 (by omega) args1).conseq le_rfl ?_
        rintro t1 y c ⟨nd, ⟨pt, rt1, mt1⟩, ct⟩ _
        exact ⟨pt.trans ra, nd, rt1.mono (by decide), mt1.mono (by intro z hz; simp [SparsePad.scratch] at hz ⊢; exact hz.1),
          fun h' => absurd h' (by omega), cost_mono ct (by omega) le_rfl⟩
      all_goals omega
    · rw [runM, if_neg h0]
      obtain ⟨hl, hp⟩ := pre1 (by omega)
      have hC : r = foldCHyb 3 i ∧ a = 26 ∧ b = 28 := by
        unfold foldCHyb; rcases rt with ⟨z, -⟩ | ⟨z, rfl, rfl, rfl⟩ | ⟨z, rfl, rfl, rfl⟩
        · omega
        · rw [if_pos z]; exact ⟨rfl, rfl, rfl⟩
        · rw [if_neg (by omega)]; exact ⟨rfl, rfl, rfl⟩
      obtain ⟨rfl, rfl, rfl⟩ := hC
      refine (hyb_run_fold_high w1 p3 3 0 lf i j n x es (by decide) (by omega) hc (by have : htW 3 = 43 := rfl; omega) hl args1 hp).conseq le_rfl ?_
      rintro t1 y c ⟨nd, pb, ⟨pt, rt1, mt1⟩, ct⟩ _
      exact ⟨pt.trans ra, nd, rt1.mono (by decide), mt1, fun _ => pb, ct⟩
  refine ((HybRun.steps_then ((st1.trans st2).trans st3) hfold).then_steps_var (M := 1) ?_).conseq (by omega) fun _ _ _ h _ => h
  rintro t1 y c ⟨c0, c1, _, hc0c, hc0b, _, ⟨pt1, nd1, rt1, mt1, pb1, ct1⟩, _, rfl⟩ _
  obtain ⟨t, st4, pt, f4⟩ := sp_jumpRun_cold pt1
  have fr_u_w1 : Fr SparsePad.cl [(addr lf i k, addr lf i k + 24)] u w1 := by
    have f12 : Fr SparsePad.cl [(addr lf i k, addr lf i k + 24)] u w :=
      (f1.weaken (by decide) (FtsOwn.Sub.refl _)).trans (f2.weaken (by decide) (by simp [FtsOwn.Sub]))
    exact f12.trans ⟨rg3.mono (by decide), fun z _ => m3 z⟩
  have fr_u_t : Fr SparsePad.cl (SparsePad.changes F lf i) u t := by
    have sub1 : FtsOwn.Sub [(addr lf i k, addr lf i k + 24)] (SparsePad.changes F lf i) := by
      intro r hr; obtain rfl := List.mem_singleton.mp hr
      refine ⟨SparsePad.row lf i, List.mem_cons_self, ?_, ?_⟩ <;> unfold SparsePad.row addr <;> omega
    have sub2 : FtsOwn.Sub SparsePad.scratch (SparsePad.changes F lf i) := fun r hr =>
      ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), le_rfl, le_rfl⟩
    have fw1 : Fr SparsePad.cl (SparsePad.changes F lf i) w1 t :=
      (FtsOwn.Fr.weaken (⟨rt1, mt1⟩ : Fr callerClob SparsePad.scratch w1 t1) (by decide) sub2).trans (f4.weaken (by decide) (by simp [FtsOwn.Sub]))
    exact (fr_u_w1.weaken (fun _ h => h) sub1).trans fw1
  have keepF : ∀ o < 128, t.getMem (SparsePad.W (F + o)) = u.getMem (SparsePad.W (F + o)) := fun o ho => by
    rw [f4.2 _ (by simp), mt1 _ (by simp [SparsePad.scratch, SparsePad.W]; have := h.lo; have := h.hi; omega),
        m3, f2.2 _ (by simp), f1.2 _ (by simp [SparsePad.W]; have := h.hi; omega)]
  refine ⟨1, 1, t, le_rfl, st4, fun hk4 hc4 hkle hcle => ⟨?_, ?_⟩⟩
  · refine ⟨pt, (f4.1 _ (by decide)).trans ((rt1 _ (by decide)).trans ((rg3 _ (by decide)).trans ((f2.1 _ (by decide)).trans ((f1.1 _ (by decide)).trans I.sp)))),
      by rw [keepF _ (by decide)]; exact I.ra, by rw [keepF _ (by decide)]; exact I.hdr, by rw [keepF _ (by decide)]; exact I.old,
      by rw [f4.1 _ (by decide), rt1 _ (by decide), rg3 _ (by decide), pos]; unfold addr; congr 1,
      by rw [f4.1 _ (by decide), rt1 _ (by decide), rg3 _ (by decide), ht],
      ⟨(f4.1 _ (by decide)).trans nd1.1, (f4.1 _ (by decide)).trans nd1.2.1, (f4.1 _ (by decide)).trans nd1.2.2⟩,
      fun hc3 => by
        obtain ⟨len, val⟩ := pre1 hc3
        refine ⟨len, ?_⟩
        split_ifs at val ⊢
        · exact endsKeep (rs := SparsePad.scratch) (by decide) val ((f4.1 _ (by decide)).trans (rt1 _ (by decide)))
            (fun a ha => (f4.2 a (by simp)).trans (mt1 a ha)) (by decide)
        · exact pairKeep (by decide) (pb1 hc3) f4.2 (by simp),
      fun _ hc3 => pairKeep (by decide) (pb1 hc3) f4.2 (by simp),
      I.fr.trans fr_u_t, by simp [I.len], fun m hm => ?_⟩
    have hm7 : m < 7 := by omega
    obtain ⟨mhi, _, mlo, _⟩ := h.atSlot hm7
    have mv : MemEqOutside SparsePad.scratch v t := fun z hz => by
      rw [f4.2 z (by simp), mt1 z hz, m3, f2.2 z (by simp)]
    exact (slots m hm).frame mv (by omega) (by simp [SparsePad.scratch]; omega)
  · obtain ⟨ct1a, ct1b⟩ := ct1
    simp only [Cost, ExecCost.add, hc0b, Nat.zero_add, Nat.add_zero] at *
    exact ⟨by omega, ct1b⟩

private theorem sp_finish_cold {s u : MachineState} {F lf i : Nat} {xs es : List Node} {x : Node}
    (h : SparsePad.Context F lf i) (hFhi : VM_HI ≤ F) (zero : s.getReg .x19 = 0#64)
    (I : SparsePad.Ready F lf i s es 6 42 xs u x) :
    ∃ t, ColdSteps u 9 9 t ∧ SpDone F lf i s es t (x, xs ++ [x]) := by
  obtain ⟨v, a, p, _, f, slots⟩ := sp_writeSlot_cold h (by decide) (by decide) I
  rw [if_pos rfl] at p
  obtain ⟨t, b, q, z, t25, g⟩ := sp_popRun_cold p hFhi h.hi h.align ((f.1 _ (by decide)).trans I.sp)
  have fg : Fr [.x1, .x5, .x19, .x25] [(addr lf i 6, addr lf i 6 + 24)] u t :=
    (f.weaken (by decide) (FtsOwn.Sub.refl _)).trans (g.weaken (by decide) (by simp [FtsOwn.Sub]))
  have st := (I.fr.trans ((f.weaken (by decide) (fun r hr => by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨SparsePad.row lf i, List.mem_cons_self, by unfold SparsePad.row addr; omega, by unfold SparsePad.row addr; omega⟩)))).trans
    (g.weaken (by decide) (by simp [FtsOwn.Sub]))
  obtain ⟨_, _, lo, hi⟩ := h.atSlot (show 6 < 7 by decide)
  have keep : ∀ o < 128, v.getMem (SparsePad.W (F + o)) = u.getMem (SparsePad.W (F + o)) := fun o ho =>
    mem_nat f.2 (by have := h.hi; omega) (by simp; omega)
  refine ⟨t, a.trans b, by rw [q, keep _ (by decide), I.ra],
    ⟨(fg.1 _ (by decide)).trans I.nd.1, (fg.1 _ (by decide)).trans I.nd.2.1, (fg.1 _ (by decide)).trans I.nd.2.2⟩,
    ⟨?_, st.2⟩, fun k hk => ?_, fun hi => ?_⟩
  · intro r hr
    by_cases h19 : r = .x19
    · rw [h19, z, zero]
    by_cases h25 : r = .x25
    · rw [h25, t25, keep _ (by decide), I.old]
    exact st.1 _ (by simp [SparsePad.cl, h19, h25, hr])
  · exact (slots k hk).frame g.2 (by have := (h.atSlot hk).1; omega) (by simp)
  · exact pairKeep (by decide) (I.pair (by decide) hi) fg.2 (by simp; omega)

private theorem sp_saveM_hyb {s : MachineState} {F lf i r a b : Nat} {es : List Node} {x : Node}
    (h : SparsePad.Context F lf i) (hFhi : VM_HI ≤ F) (hp : s.pc = SG_PC_ht_leaf + 0x114#64)
    (sp : s.getReg .x2 = SparsePad.W F) (h8 : s.getReg .x8 = 3#64) (h18 : s.getReg .x18 = SparsePad.W lf)
    (h19 : s.getReg .x19 = 0#64) (h27 : s.getReg .x27 = SparsePad.W i) (h13 : s.getReg .x13 = SparsePad.headWord lf i)
    (nd : NodeRegs s .x10 .x11 .x12 x) (pre : FoldPre s 3 0 i es) (rt : RtHyb 3 i r a b) :
    HybRun s (Sparse.saveM (runM 3 0 lf i es) x) (2625 + 6 * r + a * 42) (fun t y c =>
      SpDone F lf i s es t y ∧ Cost c (2631 + 6 * r + b * 42) 42) := by
  obtain ⟨t0, z0, I0⟩ := sp_enter_cold h hFhi hp sp h8 h18 h27 h13 nd pre
  unfold Sparse.saveM
  have cstep := fun {k j n xs u x} (hk : k < 6) (hj : j < 42) (hn : n = min 8 (42 - j)) (I : SparsePad.Ready F lf i s es k j xs u x) =>
    sp_cycle_hyb h hFhi hk hj hn rt I
  have h1 := cstep (k := 0) (j := 0) (n := 8) (by decide) (by decide) rfl I0
  let s8 := 357 + r + a * 8
  let s2 := 357 + r + a * 2
  have hrun : HybRun t0 (do
      let x1 ← runM 3 0 lf i es 0 8 x
      let x2 ← runM 3 0 lf i es 8 8 x1
      let x3 ← runM 3 0 lf i es 16 8 x2
      let x4 ← runM 3 0 lf i es 24 8 x3
      let x5 ← runM 3 0 lf i es 32 8 x4
      let x6 ← runM 3 0 lf i es 40 2 x5
      pure (x6, [x, x1, x2, x3, x4, x5, x6]))
      (s8 + (s8 + (s8 + (s8 + (s8 + (s2 + 189))))))
      (fun t y c => SpDone F lf i s es t y ∧ Cost c (2331 + 6 * r + b * 42) 42) := by
    refine h1.bind_flat (m₂ := s8 + (s8 + (s8 + (s8 + (s2 + 189))))) fun t1 x1 c1 ⟨I1, hc1⟩ _ => ?_
    refine (cstep (k := 1) (j := 8) (n := 8) (by decide) (by decide) rfl I1).bind_flat
      (m₂ := s8 + (s8 + (s8 + (s2 + 189)))) fun t2 x2 c2 ⟨I2, hc2⟩ _ => ?_
    refine (cstep (k := 2) (j := 16) (n := 8) (by decide) (by decide) rfl I2).bind_flat
      (m₂ := s8 + (s8 + (s2 + 189))) fun t3 x3 c3 ⟨I3, hc3⟩ _ => ?_
    refine (cstep (k := 3) (j := 24) (n := 8) (by decide) (by decide) rfl I3).bind_flat
      (m₂ := s8 + (s2 + 189)) fun t4 x4 c4 ⟨I4, hc4⟩ _ => ?_
    refine (cstep (k := 4) (j := 32) (n := 8) (by decide) (by decide) rfl I4).bind_flat
      (m₂ := s2 + 189) fun t5 x5 c5 ⟨I5, hc5⟩ _ => ?_
    refine (cstep (k := 5) (j := 40) (n := 2) (by decide) (by decide) rfl I5).bind_flat
      (m₂ := 189) fun t6 x6 c6 ⟨I6, hc6⟩ _ => ?_
    obtain ⟨t7, z7, D7⟩ := sp_finish_cold h hFhi h19 I6
    refine (HybRun.of_cold_steps_val z7 (x6, [x, x1, x2, x3, x4, x5, x6])).conseq le_rfl ?_
    rintro v y c7 ⟨rfl, rfl, _, hc7c, hc7b, _⟩ _
    refine ⟨D7, ?_⟩
    obtain ⟨h1a, h1b⟩ := hc1; obtain ⟨h2a, h2b⟩ := hc2; obtain ⟨h3a, h3b⟩ := hc3
    obtain ⟨h4a, h4b⟩ := hc4; obtain ⟨h5a, h5b⟩ := hc5; obtain ⟨h6a, h6b⟩ := hc6
    simp only [Cost, ExecCost.add, hc7b, Nat.add_zero, Nat.mul_add] at *
    exact ⟨by omega, by omega⟩
  refine (HybRun.steps_then z0 hrun).conseq (by omega) ?_
  rintro t y c ⟨c0, c', _, hc0c, hc0b, _, ⟨D, hc'a, hc'b⟩, _, rfl⟩ _
  exact ⟨D, by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega, by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega⟩

private theorem sparseChain_hyb {F lf c r a b : Nat} {cb : Word} (cs : List Nat) (es : List Node)
    (hR : RtHyb 3 c r a b) (s : MachineState) (hpc : s.pc = entSG.ht_leaf + 0x68#64)
    (h : LeafRegs s F 3 0 lf 0 cb c) (C : SparsePad.Context F lf c) (hFhi : VM_HI + 32 ≤ F)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs) (hP : FoldPre s 3 0 c es) :
    HybRun s (Sparse.saveM (runM 3 0 lf c es) (startOf cs lf c)) (4473 + 6 * r + a * 42) (fun t y k =>
      t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), SparsePad.row lf c, (F - 32, F), (F + 104, F + 128)] s t ∧
      (∀ j < 7, Nd t (addr lf c j) (y.2.getD j 0)) ∧ (foldA 3 ≤ c → PairBlk t 3 0 es) ∧
      Cost k (5075 + 6 * r + b * 42) 42) := by
  have hlf : lf < 4096 := lt_trans C.leaf (by decide)
  have hst := chainStart_hyb cs es s hpc h (by decide) hlf C.ch C.align hFhi C.hi (by decide) hcb hcs hP
  have hbind := hst.bind (ideal₂ := fun _ => Sparse.saveM (runM 3 0 lf c es) (startOf cs lf c))
    (m₂ := 84 + (2625 + 6 * r + a * 42))
    (P₂ := fun _ _ c1 t y c2 =>
      t.pc = entSG.ht_leaf + 0x118#64 ∧ NodeRegs t .x10 .x11 .x12 y.1 ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0), SparsePad.row lf c, (F - 32, F), (F + 104, F + 128)] s t ∧
      (∀ j < 7, Nd t (addr lf c j) (y.2.getD j 0)) ∧ (foldA 3 ≤ c → PairBlk t 3 0 es) ∧
      Cost (c1.add c2) (5075 + 6 * r + b * 42) 42) (by
    rintro s4 _ c1 ⟨p4, R4, M4, V4, v4, P4, hc1c, hc1b, _⟩ _
    rw [if_pos rfl] at p4
    obtain ⟨s5, a5, p5, r5, m5, _, _, _, _⟩ := lfG_cold s4 p4 (h.keep R4)
    have R5 : RegsPreserved callerClob s s5 := R4.trans r5 (fun _ h => h) (by decide)
    have H := h.keep R5
    have run := sp_saveM_hyb C (by omega) p5 H.r2 H.r8 H.r18 H.r19 H.r27 ((r5 _ (by decide)).trans v4)
      ⟨(r5 _ (by decide)).trans V4.1, (r5 _ (by decide)).trans V4.2.1, (r5 _ (by decide)).trans V4.2.2⟩
      (P4.keep (rs := []) (by decide) (r5 _ (by decide)) (fun a _ => m5 a) (by simp)) hR
    refine (HybRun.steps_then a5 run).conseq (by omega) ?_
    rintro t y k ⟨c0, c2, _, hc0c, hc0b, _, ⟨D, hc2a, hc2b⟩, _, rfl⟩ _
    refine ⟨D.hp, D.nd, R5.trans D.fr.1 (fun _ h => h) (fun _ h => h), fun z hz => ?_, D.slots, D.pair, ?_⟩
    · rw [D.fr.2 _ (by simp [SparsePad.changes, SparsePad.scratch] at hz ⊢; tauto), m5, M4 z (by simp at hz ⊢; tauto)]
    · simp only [Cost, ExecCost.add, hc1b, hc0b, Nat.zero_add] at *
      exact ⟨by omega, hc2b⟩)
  rw [pure_bind] at hbind
  exact hbind.conseq (by omega) fun _ _ _ ⟨_, _, _, _, _, _, h, _, hc⟩ _ => hc ▸ h

abbrev SpHist := List (Node × List Node)
def spWithoutSlots (xs : SpHist) : List (Node × Node) := xs.map fun y => (y.1, y.1)
def spLeafArea (lf : Nat) : Nat × Nat := (addr lf 0 0, addr (lf + 1) 0 0)
abbrev spLeafMem (F lf : Nat) := [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), spLeafArea lf, (F - 32, F + 128)]
def spRegStart (s t : MachineState) : MachineState := { s with mem := t.mem }

structure SpCached (F lf : Nat) (cb : Word) (s : MachineState) (i : Nat) (xs : SpHist) (t : MachineState) : Prop where
  inv : LeafInv entSG F 3 0 lf 0 cb (spRegStart s t) i (spWithoutSlots xs) t
  mem : MemEqOutside (spLeafMem F lf) s t
  slots : ∀ j < i, ∀ k < 7, Nd t (addr lf j k) (((xs.getD j (0, [])).2).getD k 0)

def spValidHist (x : Node × List Node) : Prop := InChain x.1 ∧ ∀ n ∈ x.2, InChain n
def spSlotsAt (t : MachineState) (lf : Nat) (cache : Sparse.Slots) : Prop :=
  ∀ c < htL 3, ∀ k < 7, InChain (Sparse.read cache c k) ∧ Nd t (addr lf c k) (Sparse.read cache c k)

private theorem sp_without_fst (xs : SpHist) : (spWithoutSlots xs).map Prod.fst = xs.map Prod.fst := by
  rw [spWithoutSlots, List.map_map]; rfl

private theorem sp_lowBound (lf ch : Nat) : ∀ n st nd, InChain nd → PathInv InChain (htChainM 3 0 lf ch st n nd)
  | 0, _, _, h => h
  | n + 1, st, _, _ => by rw [htChainM]; intro a; exact sp_lowBound lf ch n (st + 1) _ (Corr.inChain_chainNodeOf a)

private theorem sp_highBound (lf ch : Nat) (es : List Node) :
    ∀ n st nd, InChain nd → PathInv InChain (foldChainM 3 0 lf ch es st n nd)
  | 0, _, _, h => h
  | n + 1, st, _, _ => by rw [foldChainM]; intro a; exact sp_highBound lf ch es n (st + 1) _ (Corr.inChain_chainNodeOf a)

private theorem sp_save_in (run : Sparse.Run) (h : ∀ j n x, InChain x → PathInv InChain (run j n x))
    (x : Node) (hx : InChain x) : PathInv spValidHist (Sparse.saveM run x) := by
  refine PathInv.bind (h _ _ _ hx) fun a ha => PathInv.bind (h _ _ _ ha) fun b hb =>
    PathInv.bind (h _ _ _ hb) fun c hc => PathInv.bind (h _ _ _ hc) fun d hd =>
    PathInv.bind (h _ _ _ hd) fun e he => PathInv.bind (h _ _ _ he) fun y hy => ?_
  change spValidHist (y, [x, a, b, c, d, e, y]); simp [spValidHist, hx, ha, hb, hc, hd, he, hy]

private theorem sp_validLoop {f : Nat → OracleComp HashSpec (Node × List Node)} {n i m : Nat}
    {P : MachineState → SpHist → ExecCost → Prop} {t : MachineState}
    (h : HybRun t (seqM f n i) m P) (r : ∀ j, PathInv spValidHist (f j)) :
    HybRun t (seqM f n i) m (fun u xs c => P u xs c ∧ ∀ x ∈ xs, spValidHist x) := by
  refine hybRun_inv h ?_
  clear h
  induction n generalizing i with
  | zero => rw [seqM]; exact fun _ h => nomatch h
  | succ n ih =>
    rw [seqM]
    refine PathInv.bind (r i) fun x hx => PathInv.bind (@ih _) fun xs hxs => ?_
    change ∀ y ∈ x :: xs, spValidHist y; exact List.forall_mem_cons.mpr ⟨hx, hxs⟩

private theorem sp_cached_step_hyb {F lf : Nat} {cb : Word} (cs : List Nat) (s : MachineState)
    (hlf : lf < htN 3) (hF8 : F % 8 = 0) (hFlo : VM_HI + 32 ≤ F) (hFhi : F + 128 ≤ 2 ^ 24)
    (hcb : CBuf cb) (hcs : CoefAt s cb cs)
    (i : Nat) (xs : SpHist) (t : MachineState) (hi : i < htL 3) (J : SpCached F lf cb s i xs t)
    (es : List Node) (hes : foldA 3 ≤ i → es = (xs.map Prod.fst).take (foldA 3)) {r a b : Nat} (hR : RtHyb 3 i r a b) :
    HybRun t (Sparse.saveM (runM 3 0 lf i es) (startOf cs lf i)) (4683 + 6 * r + a * 42)
      (fun u y c => SpCached F lf cb s (i + 1) (xs ++ [y]) u ∧ Cost c (5285 + 6 * r + b * 42) 42) := by
  have I := J.inv
  have hvm : VM_HI = 0xfe0000 := rfl
  have C : SparsePad.Context F lf i := ⟨hF8, by omega, hFhi, hlf, hi⟩
  have pre : FoldPre t 3 0 i es := fun h => by rw [hes h, ← sp_without_fst]; exact I.pre (by decide) h
  have hb : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 ∨ cb.toNat = 0x6400 := by rcases hcb with rfl | rfl | rfl <;> decide
  have lf' : lf < 412 := hlf
  have i' : i < 22 := hi
  have run := sparseChain_hyb cs es hR t (by rw [I.pc, if_pos hi]) I.regs C hFlo hcb
    (coef_keep J.mem hcs hcb (by simp [spLeafMem, spLeafArea, addr]; omega)) pre
  refine (run.then_steps_var (M := 10) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro u y c ⟨p1, n1, r1, m1, o1, oP, c1⟩ _
  obtain ⟨v, st, p2, r2, m2, x27, x24, g0, g1⟩ := lfH_cold u p1 (I.regs.keep r1) hi (by decide)
  refine ⟨10, 10, v, le_rfl, st, fun hk hc2 hkle hcle => ⟨?_, ?_⟩⟩
  · have R := I.regs.keep r1
    have k : ∀ r, r ∉ [Reg.x5, .x6, .x24, .x27] → v.getReg r = u.getReg r := r2
    have M : ∀ z : Word, (z.toNat < 0x1000 ∨ 0x1060 ≤ z.toNat) →
        (z.toNat < 0x3600 ∨ 0x38d0 ≤ z.toNat) → (z.toNat < 0x1610 + 16 * i ∨ 0x1620 + 16 * i ≤ z.toNat) →
        (z.toNat < F - 32 ∨ F ≤ z.toNat) → (z.toNat < F + 104 ∨ F + 128 ≤ z.toNat) →
        (z.toNat < addr lf i 0 ∨ addr lf i 0 + 224 ≤ z.toNat) → v.getMem z = t.getMem z := by
      intro z h1 h2 h3 h4 h5 h6
      rw [m2 z (by simp only [List.forall_mem_singleton]; exact h3), m1 z]
      exact List.forall_mem_cons.mpr ⟨h1, List.forall_mem_cons.mpr ⟨h2, List.forall_mem_cons.mpr
        ⟨h6, List.forall_mem_cons.mpr ⟨h4, List.forall_mem_singleton.mpr h5⟩⟩⟩⟩
    have hlen := I.len
    have len : xs.length = i := by simpa [spWithoutSlots] using I.len
    refine ⟨?_, fun z hz => ?_, fun j hj k' hk => ?_⟩
    · rw [show spWithoutSlots (xs ++ [y]) = spWithoutSlots xs ++ [(y.1, y.1)] by simp [spWithoutSlots]]
      refine ⟨p2, ⟨(k _ (by decide)).trans R.r2, (k _ (by decide)).trans R.r8, (k _ (by decide)).trans R.r9,
        (k _ (by decide)).trans R.r18, (k _ (by decide)).trans R.r19, (k _ (by decide)).trans R.r20,
        (k _ (by decide)).trans R.r21, (k _ (by decide)).trans R.r22, x27⟩, by simp [hlen], ?_,
        (I.keep.trans r1 (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (by decide), fun _ _ => rfl,
        fun p hp => ?_, fun j hj => ?_, fun n h1 h2 h3 => ?_, fun h => absurd rfl h, fun h => ?_⟩
      · rw [x24, r1 .x24 (by decide), I.hi, n1.2.2, List.map_append, List.map_singleton,
          ← hiMaskOf_or_append _ _ (by rw [List.length_map]; omega), List.length_map, hlen]
      · have h104 : p.2 ≤ 96 := by revert p; decide
        rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega)
          (by natw; omega) (by natw; unfold addr; omega), I.saved p hp]; rfl
      · rw [getD_snoc _ _ _ _ (by omega), hlen]
        split_ifs with h
        · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold addr; omega),
            M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold addr; omega)]
          exact I.ends j h
        · obtain rfl : j = i := by omega
          exact ⟨g0.trans n1.1, g1.trans n1.2.1⟩
      · rw [M _ (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; omega) (by natw; unfold addr; omega)]
        exact I.zero n (by omega) h2 h3
      · rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map]; omega), sp_without_fst, ← hes (by omega)]
        exact pairKeep (by decide) (oP (by omega)) m2 (by simp only [List.forall_mem_singleton]; omega)
    · have hh := hz; simp [spLeafMem, spLeafArea, addr] at hh
      exact (M z (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold addr; omega)).trans (J.mem z hz)
    · rw [getD_snoc _ _ _ _ (by omega), len]
      split_ifs with h
      · have mv : MemEqOutside [(0x1000, 0x38d0), SparsePad.row lf i, (F - 32, F + 128)] t v := by
          intro z hz; simp [SparsePad.row] at hz; exact M z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        exact (J.slots j h k' hk).frame mv (by unfold addr; omega) (by simp [SparsePad.row, addr]; omega)
      · obtain rfl : j = i := by omega
        exact (o1 k' hk).frame m2 (by unfold addr; omega) (by simp [addr]; omega)
  · obtain ⟨c1a, c1b⟩ := c1
    exact ⟨by simp only [ExecCost.add, Nat.add_zero] at *; omega, by simp only [ExecCost.add, Nat.add_zero] at *; omega⟩

def SPARSE_LEAF_STEPS_HYB : Nat := 188000
def SPARSE_LEAF_CYC_HYB : Nat := 203000

/-- Hybrid spec of layer-3 sparse checkpointing `ht_leaf` (`Sparse.leafM lf cs`,
    `≤ 186200` host steps, `≤ 201300` host cycles, `924` blocks). -/
theorem sparseLeaf_hyb (s : MachineState) (hpc : s.pc = entSG.ht_leaf)
    (lf : Nat) (cs : List Nat) (cb : Word) (hlf : lf < htN 3) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hsp : StackOK s 160) (hsp_hi : VM_HI + 160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = 3#64) (ha1 : s.getReg .x11 = 0#64)
    (ha2 : s.getReg .x12 = SparsePad.W lf) (ha3 : s.getReg .x13 = 0#64) (ha4 : s.getReg .x14 = SparsePad.W (htL 3))
    (ha5 : s.getReg .x15 = SparsePad.W (htW 3 - 1)) (ha6 : s.getReg .x16 = cb) :
    HybRun s (Sparse.leafM lf cs) SPARSE_LEAF_STEPS_HYB (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), spLeafArea lf,
        (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), stk s 160] ∧
      staged t lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ spSlotsAt t lf r.2 ∧ Cost c SPARSE_LEAF_CYC_HYB 924) := by
  obtain ⟨sp8, _, sphi⟩ := hsp
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 128 := ⟨(s.getReg .x2).toNat - 128, by omega⟩
  have hx2 : s.getReg .x2 = SparsePad.W (F + 128) := by rw [← hF, SparsePad.W, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hF] at sp8 sphi hsp_hi
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hvm : VM_HI = 0xfe0000 := rfl
  have hlo : VM_HI + 32 ≤ F := by omega
  have hi : F + 128 ≤ 2 ^ 24 := sphi
  have hl : lf < 412 := hlf
  obtain ⟨t, a1, p1, r1, m1, R1, x24, S1, z1⟩ := lfP_cold (l := 3) (tree := 0) (sv := 0) s hpc hx2 (by omega) (by omega) sphi
    ha0 ha1 ha2 ha3 ha4 ha5 ha6
  have I0 : SpCached F lf cb s 0 [] t := by
    refine ⟨⟨p1, R1, rfl, x24, r1, fun _ _ => rfl, S1, fun _ h => absurd h (by omega), fun n h1 h2 h3 => z1 n (by omega) h2 h3,
      fun h => absurd rfl h, fun h => absurd h (by decide)⟩, m1.mono fun a ha => ?_, fun _ h => absurd h (by omega)⟩
    simp [spLeafMem] at ha ⊢; omega
  let lowF := fun c => Sparse.saveM (htChainM 3 0 lf c) (startOf cs lf c)
  let highF := fun (es : List Node) (c : Nat) => Sparse.saveM (foldChainM 3 0 lf c es) (startOf cs lf c)
  have step := sp_cached_step_hyb (F := F) cs s hlf (by omega) hlo hi hcb hcs
  have loop1 := sp_validLoop (hyb_seqM_run (f := lowF) (I := SpCached F lf cb s) (n := foldA 3)
    (m := 4683 + 6 * 214 + 22 * 42) (K := 5285 + 6 * 214 + 24 * 42) (B := 42)
    (fun i xs t hi I => by
      have r := step i xs t (lt_trans hi (by decide)) I [] (fun h => absurd h (by omega)) (Or.inl ⟨hi, rfl, rfl, rfl⟩)
      have e : runM 3 0 lf i [] = htChainM 3 0 lf i := by funext j n x; simp [runM, hi]
      rw [e] at r; exact r) (foldA 3) 0 [] t (by decide) I0)
    (fun i => sp_save_in (htChainM 3 0 lf i) (fun j n => sp_lowBound lf i n j) (startOf cs lf i) (Corr.start_in cs lf i))
  unfold Sparse.leafM
  have hmid : HybRun t (do
      let cs_1 ← seqM lowF (foldA 3) 0
      let ts ← seqM (highF (cs_1.map Prod.fst)) 3 (foldA 3)
      pure (ts.map Prod.fst, (cs_1 ++ ts).map Prod.snd))
      (foldA 3 * (4683 + 6 * 214 + 22 * 42) + ((4683 + 6 * 4400 + 26 * 42 + 2 * (4683 + 6 * 712 + 26 * 42)) + 21 * 56))
      (fun v (r : List Node × Sparse.Slots) c =>
        Ret s v callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), spLeafArea lf,
          (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), stk s 160] ∧
        staged v lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ spSlotsAt v lf r.2 ∧ Cost c (SPARSE_LEAF_CYC_HYB - 21 * 167) 924) := by
    refine loop1.bind_flat (m₂ := (4683 + 6 * 4400 + 26 * 42 + 2 * (4683 + 6 * 712 + 26 * 42)) + 21 * 56) ?_
    rintro t1 ws c1 ⟨⟨I1, hc1⟩, rw1⟩ _
    rw [List.nil_append, Nat.zero_add] at I1
    have hI1len : ws.length = foldA 3 := by simpa [spWithoutSlots] using I1.inv.len
    have hes : (ws.map Prod.fst).take (foldA 3) = ws.map Prod.fst := List.take_of_length_le (by rw [List.length_map, hI1len])
    let J := fun i xs t => SpCached F lf cb s i xs t ∧ foldA 3 ≤ i ∧ (xs.map Prod.fst).take (foldA 3) = ws.map Prod.fst
    have step2 : ∀ {r a b : Nat} i xs t, i < htL 3 → J i xs t → RtHyb 3 i r a b →
        HybRun t (highF (ws.map Prod.fst) i) (4683 + 6 * r + a * 42) (fun u y c =>
          (foldA 3 < i + 1 ∧ J (i + 1) (xs ++ [y]) u) ∧ Cost c (5285 + 6 * r + b * 42) 42) := by
      rintro r a b i xs t hi ⟨I, h1, h2⟩ hR
      have r' := step i xs t hi I (ws.map Prod.fst) (fun _ => h2.symm) hR
      have e : runM 3 0 lf i (ws.map Prod.fst) = foldChainM 3 0 lf i (ws.map Prod.fst) := by
        funext j n x; simp [runM, Nat.not_lt.mpr h1]
      rw [e] at r'
      refine r'.conseq le_rfl ?_
      rintro u y c ⟨L, hc⟩ _
      have hIlen : xs.length = i := by simpa [spWithoutSlots] using I.inv.len
      exact ⟨⟨by omega, L, by omega, by rw [List.map_append, List.take_append_of_le_length (by rw [List.length_map, hIlen]; exact h1), h2]⟩, hc⟩
    have loop2 := sp_validLoop (hyb_seqM_run_first (f := highF (ws.map Prod.fst)) (n := htL 3)
      (I := fun i xs t => foldA 3 < i ∧ J i xs t)
      (m := 4683 + 6 * 712 + 26 * 42) (K := 5285 + 6 * 712 + 28 * 42) (B := 42)
      (m0 := 4683 + 6 * 4400 + 26 * 42) (K0 := 5285 + 6 * 4400 + 28 * 42)
      (fun i xs t hi ⟨h0, I⟩ => step2 i xs t hi I (Or.inr (Or.inr ⟨h0, rfl, rfl, rfl⟩))) 2 (foldA 3) ws t1 (by decide)
      (step2 (foldA 3) ws t1 (by decide) ⟨I1, le_rfl, hes⟩ (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩))))
      (fun i => sp_save_in (foldChainM 3 0 lf i (ws.map Prod.fst)) (fun j n => sp_highBound lf i (ws.map Prod.fst) n j)
        (startOf cs lf i) (Corr.start_in cs lf i))
    refine loop2.bind_flat (m₂ := 21 * 56) ?_
    rintro u ys c2 ⟨⟨⟨_, I, _, _⟩, hc2⟩, rw2⟩ _
    have hys : ((spWithoutSlots (ws ++ ys)).drop (foldA 3)).map Prod.fst = ys.map Prod.fst := by
      rw [List.map_drop, sp_without_fst, ← List.map_drop, ← hI1len, List.drop_left]
    obtain ⟨v, st, q1, q2, q3, q4, -⟩ := leafTail_core_cold (F := F) (l := 3) (lf := lf) (tree := 0) (sv := 0) (cb := cb)
      (spRegStart s u) (by decide) (by omega) (by omega) (by omega) sphi hx2 (spWithoutSlots (ws ++ ys)) u I.inv
    rw [hys] at q4
    refine (HybRun.of_cold_steps_val st (ys.map Prod.fst, (ws ++ ys).map Prod.snd)).conseq le_rfl ?_
    rintro v' r c3 ⟨rfl, rfl, _, hc3c, hc3b, _⟩ _
    have hIlen : (ws ++ ys).length = htL 3 := by
      have h := I.inv.len; simp only [spWithoutSlots, List.length_map] at h; exact h.trans rfl
    refine ⟨⟨q1, q2, fun a ha => ?_⟩, q4, ?_, fun j hj k hk => ?_, ?_⟩
    · simp [stk, hF] at ha
      exact (q3 a (by simp [saveR]; omega)).trans (I.mem a (by simp [spLeafMem]; omega))
    · intro x h; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h; exact (rw2 y hy).1
    · have e : ((ws ++ ys).map Prod.snd).getD j [] = ((ws ++ ys).getD j (0, [])).2 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]; cases (ws ++ ys)[j]? <;> rfl
      change InChain (Sparse.read ((ws ++ ys).map Prod.snd) j k) ∧ Nd v' _ (Sparse.read ((ws ++ ys).map Prod.snd) j k)
      unfold Sparse.read; rw [e]
      have hmem : (ws ++ ys).getD j (0, []) ∈ ws ++ ys := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hIlen]; exact hj)]; exact List.getElem_mem ..
      have valid : spValidHist ((ws ++ ys).getD j (0, [])) := (List.mem_append.mp hmem).elim (rw1 _) (rw2 _)
      change j < 22 at hj
      exact ⟨Corr.getD_in (L := ((ws ++ ys).getD j (0, [])).2) Corr.zero_chain valid.2 k,
        (I.slots j hj k hk).frame (s := u) q3 (by unfold addr; omega) (by simp [saveR, addr]; omega)⟩
    · obtain ⟨h1a, h1b⟩ := hc1; obtain ⟨h2a, h2b⟩ := hc2
      have hA3 : foldA 3 = 19 := rfl
      rw [hA3] at hI1len
      simp only [Cost, ExecCost.add, hc3b, SPARSE_LEAF_CYC_HYB, Nat.add_zero, Nat.mul_add] at *
      exact ⟨by omega, by omega⟩
  refine (HybRun.steps_then a1 hmid).conseq (by unfold SPARSE_LEAF_STEPS_HYB; decide) ?_
  rintro v r c ⟨c0, c', _, hc0c, hc0b, _, ⟨h1, h2, h3, h4, ⟨hc'a, hc'b⟩⟩, _, rfl⟩ _
  exact ⟨h1, h2, h3, h4, by simp only [ExecCost.add, hc0b, SPARSE_LEAF_CYC_HYB, Nat.zero_add] at *; omega,
         by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega⟩

theorem sparseLeaf_top (s : MachineState) (hpc : s.pc = entSG.ht_leaf)
    (lf : Nat) (cs : List Nat) (cb : Word) (hlf : lf < htN 3) (hcb : CBuf cb)
    (hcs : CoefAt s cb cs) (hsp : StackOK s 160) (hsp_hi : VM_HI + 160 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = 3#64) (ha1 : s.getReg .x11 = 0#64)
    (ha2 : s.getReg .x12 = SparsePad.W lf) (ha3 : s.getReg .x13 = 0#64) (ha4 : s.getReg .x14 = SparsePad.W (htL 3))
    (ha5 : s.getReg .x15 = SparsePad.W (htW 3 - 1)) (ha6 : s.getReg .x16 = cb) :
    TopRun s (Sparse.leafM lf cs) SPARSE_LEAF_STEPS_HYB (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), spLeafArea lf,
        (0x70000 + 96 * lf, 0x70000 + 96 * lf + 96), stk s 160] ∧
      staged t lf r.1 ∧ (∀ x ∈ r.1, InChain x) ∧ spSlotsAt t lf r.2 ∧ Cost c SPARSE_LEAF_CYC_HYB 924) :=
  TopRun.of_hybRun (sparseLeaf_hyb s hpc lf cs cb hlf hcb hcs hsp hsp_hi ha0 ha1 ha2 ha3 ha4 ha5 ha6)

end SparseLeafHyb

/-! ### 6. Cold blocks of `ht_tree` (skipping dead slots `1283..1297`) -/

section TreeColdBlocks

theorem trA_cold {F l tree H M i : Nat} {pr op : Word}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0x50#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) :
    ∃ t, ColdSteps s 3 6 t ∧ t.pc = entSG.ht_tree + (if i % 12 = 0 then 0x5c#64 else 0x84#64) ∧ RegsPreserved [.x5, .x6] s t ∧
      t.getReg .x6 = 12#64 ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_cold_reloc trASym rfl (piece (off' := 0x50#64) treeAt_SG.ht_tree_s0 20 3 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, trASym.res, Oblig.allSafe]),
    ?_, SymState.regsPreserved rfl s _, rfl, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, trASym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, rv64_remu_ofNat i 12 hi (by decide) (by decide)]
  by_cases h0 : i % 12 = 0
  · rw [h0]; exact bv_reloc_off _ _ _ _ rfl
  · have : (BitVec.ofNat 64 (i % 12) != 0#64) = true := bne_iff_ne.mpr (TreeT.ofNat_ne (by omega) (by omega) h0)
    rw [this, if_neg h0]; exact bv_reloc_off _ _ _ _ rfl

theorem trB_cold {F l tree H M i : Nat} {pr op : Word}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0x5c#64) (h : TreeRegs s F l tree H M pr op i) (hi : i < 2 ^ 64) (h6 : s.getReg .x6 = 12#64) :
    ∃ t, ColdSteps s 4 10 t ∧ t.pc = entSG.ht_tree + (if BitVec.ofNat 64 (i / 12) = rv64_divu pr 12#64 then 0x84#64 else 0x6c#64) ∧
      RegsPreserved [.x5, .x12, .x23] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x12 = BitVec.ofNat 64 (i / 12) ∧ t.getReg .x23 = coefBufB := by
  have e : rv64_divu (BitVec.ofNat 64 i) 12#64 = BitVec.ofNat 64 (i / 12) := rv64_divu_ofNat i 12 hi (by decide) (by decide)
  refine ⟨_, symRun_cold_reloc trBSym rfl (piece (off' := 0x5c#64) treeAt_SG.ht_tree_s0 23 4 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, trBSym.res, Oblig.allSafe]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, rfl⟩
  · simp only [SymState.toState_pc, trBSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r19, h6, e]
    by_cases h0 : BitVec.ofNat 64 (i / 12) = rv64_divu pr 12#64
    · rw [if_pos h0, if_pos (beq_iff_eq.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl
    · rw [if_neg h0, if_neg (fun h => h0 (beq_iff_eq.mp h))]; exact bv_reloc_off _ _ _ _ rfl
  · simp only [SymState.toState_getReg, trBSym.res, RegFile.get, E.eval, BinOp.eval, h.r22, h6, e]

theorem trC_cold {F l tree H M i : Nat} {pr op : Word}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0x6c#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) (h23 : s.getReg .x23 = coefBufB) :
    ∃ t, ColdSteps s 5 5 t ∧ t.pc = entSG.ht_tree + 0x80#64 ∧ RegsPreserved [.x10, .x11, .x13, .x14, .x23] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x13 = BitVec.ofNat 64 (htN l) ∧ t.getReg .x14 = coefBufA ∧ t.getReg .x23 = coefBufA := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_cold_reloc trCSym rfl (piece (off' := 0x6c#64) treeAt_SG.ht_tree_s0 27 5 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trCSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, ?_, ?_, ?_⟩
  · simp only [Result.obligsSafe, trCSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r21]; oblw_safe
  · simp only [SymState.toState_getReg, trCSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m8]
  all_goals simp only [SymState.toState_getReg, trCSym.res, RegFile.get, E.eval, BinOp.eval, h23]; decide

theorem trD_cold {F l tree H M i : Nat} {pr op : Word}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0x84#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = entSG.ht_tree + (if BitVec.ofNat 64 i = pr then 0x88#64 else 0xa0#64) ∧
      RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_cold_reloc trDSym rfl (piece (off' := 0x84#64) treeAt_SG.ht_tree_s1 0 1 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, trDSym.res, Oblig.allSafe]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [SymState.toState_pc, trDSym.res, E.eval, CmpOp.eval, h.r22, h.r19]
  by_cases h0 : BitVec.ofNat 64 i = pr
  · rw [if_pos h0, if_neg (fun h => bne_iff_ne.mp h h0)]; exact bv_reloc_off _ _ _ _ rfl
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl

theorem trF_cold {F l tree H M i : Nat} {pr op : Word}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0xa0#64) (h : TreeRegs s F l tree H M pr op i) :
    ∃ t, ColdSteps s 2 2 t ∧ t.pc = entSG.ht_tree + (if BitVec.ofNat 64 i = op then 0xa8#64 else 0xac#64) ∧
      RegsPreserved [.x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x13 = BitVec.ofNat 64 0 := by
  refine ⟨_, symRun_cold_reloc trFSym rfl (piece (off' := 0xa0#64) treeAt_SG.ht_tree_s1 7 2 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, trFSym.res, Oblig.allSafe]),
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, rfl⟩
  simp only [SymState.toState_pc, trFSym.res, E.eval, CmpOp.eval, h.r22, h.r20]
  by_cases h0 : BitVec.ofNat 64 i = op
  · rw [if_pos h0, if_neg (fun h => bne_iff_ne.mp h h0)]; exact bv_reloc_off _ _ _ _ rfl
  · rw [if_neg h0, if_pos (bne_iff_ne.mpr h0)]; exact bv_reloc_off _ _ _ _ rfl

theorem trG_cold {F l tree H M i : Nat} {pr op : Word}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0xa8#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = entSG.ht_tree + 0xac#64 ∧ RegsPreserved [.x13] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x13 = BitVec.ofNat 64 (slotA (1 + htChainOff l)) := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_cold_reloc trGSym rfl (piece (off' := 0xa8#64) treeAt_SG.ht_tree_s1 9 1 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trGSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [Result.obligsSafe, trGSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r21]; oblw_safe
  · simp only [SymState.toState_getReg, trGSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m112]

theorem trH_cold {F l tree H M i : Nat} {pr op : Word}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0xac#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l) (hl : l < 4)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 7 7 t ∧ t.pc = entSG.ht_tree + 0xc8#64 ∧ RegsPreserved [.x10, .x11, .x12, .x14, .x15, .x16] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x10 = BitVec.ofNat 64 l ∧ t.getReg .x11 = BitVec.ofNat 64 tree ∧
      t.getReg .x12 = BitVec.ofNat 64 i ∧ t.getReg .x14 = BitVec.ofNat 64 (htL l) ∧
      t.getReg .x15 = BitVec.ofNat 64 (htW l - 1) ∧ t.getReg .x16 = s.getReg .x23 := by
  unfold MEMORY_BYTES at hMhi
  refine ⟨_, symRun_cold_reloc trHSym rfl (piece (off' := 0xac#64) treeAt_SG.ht_tree_s1 10 7 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trHSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, h.r8, h.r9, h.r22, ?_, ?_, rfl⟩
  · simp only [Result.obligsSafe, trHSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r21]; oblw_safe
  · simp only [SymState.toState_getReg, trHSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m24]
  · simp only [SymState.toState_getReg, trHSym.res, RegFile.get, E.eval, BinOp.eval, h.r21, hm.m32]
    rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem trR_cold (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0xcc#64) :
    ∃ t, ColdSteps s 1 1 t ∧ t.pc = entSG.ht_tree + 0x10c#64 ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_cold_reloc trRSym rfl (piece (off' := 0xcc#64) treeAt_SG.ht_tree_s2 0 1 (by decide) rfl) s hpc
    (by simp [Result.obligsSafe, trRSym.res, Oblig.allSafe]),
    bv_reloc_off _ _ _ _ (by simp [trRSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem trS_cold {F l tree H M i : Nat} {pr op : Word}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0x10c#64) (h : TreeRegs s F l tree H M pr op i) (hm : MetaR s M l)
    (hM8 : M % 8 = 0) (hMlo : VM_HI ≤ M) (hMhi : M + 128 ≤ MEMORY_BYTES) (hi : i < 1000) (hN : htN l ≤ 992) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = entSG.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x118#64) ∧ RegsPreserved [.x5, .x22] s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x22 = BitVec.ofNat 64 (i + 1) := by
  unfold MEMORY_BYTES at hMhi
  have e4 : (BitVec.ofNat 64 i + 1#64 : Word) = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
  refine ⟨_, symRun_cold_reloc trSSym rfl (piece (off' := 0x10c#64) treeAt_SG.ht_tree_s3 10 3 (by decide) rfl) s hpc ?_,
    ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_⟩
  · simp only [Result.obligsSafe, trSSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r21]; oblw_safe
  · simp only [SymState.toState_pc, trSSym.res, E.eval, CmpOp.eval, BinOp.eval, h.r22, h.r21, hm.m8, e4,
      TreeT.ult_ofNat (show i + 1 < 2 ^ 64 by omega) (show htN l < 2 ^ 64 by omega)]
    by_cases h0 : i + 1 < htN l <;> simp only [h0, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> exact bv_reloc_off _ _ _ _ rfl
  · exact (congrArg (· + 1#64) h.r22).trans e4

theorem trP_cold {F l tree H M : Nat} {pr op : Word}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree) (hsp : s.getReg .x2 = BitVec.ofNat 64 (F + 112))
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = BitVec.ofNat 64 H)
    (ha3 : s.getReg .x13 = pr) (ha4 : s.getReg .x14 = op) (ha5 : s.getReg .x15 = BitVec.ofNat 64 M) :
    ∃ t, ColdSteps s 20 20 t ∧ t.pc = entSG.ht_tree + 0x50#64 ∧ RegsPreserved treeAll s t ∧ MemEqOutside [(F, F + 112)] s t ∧
      TreeRegs t F l tree H M pr op 0 ∧ Saved treeSave F s t ∧ t.getMem (BitVec.ofNat 64 (F + 96)) = s.getReg .x16 := by
  unfold MEMORY_BYTES at hFhi
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := treeFrame F
  refine ⟨_, symRun_cold_reloc trPSym rfl (piece (off' := 0#64) treeAt_SG.ht_tree_s0 0 20 (by decide) rfl) s (by rw [hpc, BitVec.add_zero]) ?_,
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
  · simp only [SymState.toState_getMem, trPSym.res, memEval, Addr.eval, E.eval, hsp, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11]; memw

theorem trT_cold {F l tree H M i : Nat} {pr op : Word}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0x118#64) (h : TreeRegs s F l tree H M pr op i)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 3 3 t ∧ t.pc = entSG.ht_tree + 0x124#64 ∧ RegsPreserved [.x10, .x11, .x12] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x10 = s.getMem (BitVec.ofNat 64 (F + 96)) ∧ t.getReg .x11 = BitVec.ofNat 64 H ∧ t.getReg .x12 = BitVec.ofNat 64 tree := by
  unfold MEMORY_BYTES at hFhi
  refine ⟨_, symRun_cold_reloc trTSym rfl (piece (off' := 0x118#64) treeAt_SG.ht_tree_s3 13 3 (by decide) rfl) s hpc ?_,
    bv_reloc_off _ _ _ _ (by simp [trTSym.res, E.eval]), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _, ?_, h.r18, h.r9⟩
  · simp only [Result.obligsSafe, trTSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h.r2]; oblw_safe
  · simp only [SymState.toState_getReg, trTSym.res, RegFile.get, E.eval, BinOp.eval, h.r2, BitVec.ofNat_add]

theorem trX_cold {F : Nat}
    (s : MachineState) (hpc : s.pc = entSG.ht_tree + 0x128#64) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hF8 : F % 8 = 0) (hFlo : VM_HI ≤ F) (hFhi : F + 112 ≤ MEMORY_BYTES) :
    ∃ t, ColdSteps s 13 13 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧ RegsPreserved (.x2 :: treeSave.map Prod.fst) s t ∧
      (∀ a, t.getMem a = s.getMem a) ∧ t.getReg .x2 = BitVec.ofNat 64 (F + 112) ∧
      ∀ p ∈ treeSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi
  have st1 := symRun_cold_reloc trXSym rfl (piece (off' := 0x128#64) treeAt_SG.ht_tree_s4 0 12 (by decide) rfl) s hpc (by
    simp only [Result.obligsSafe, trXSym.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hsp]; oblw_safe)
  have pc1 := bv_reloc_off entSG.ht_tree 0x128#64 (trXSym.res.pc.eval s) 0x158#64 (by simp [trXSym.res, E.eval])
  have st2 := PSteps.of_ret (P := ColdPC) (codeAt_sgGuest_of_sign treeAt_SG.ht_tree_s4) 12 rfl
    (trXSym.res.st.toState s (trXSym.res.pc.eval s + (entSG.ht_tree + 0x128#64 - 0x1000#64)))
    (by rw [SymState.toState_pc, pc1, BitVec.add_assoc]; rfl)
    (by rw [SymState.toState_pc, pc1]
        have h19 := sgTree_cold_hi 19 (by decide)
        simpa [BitVec.add_assoc] using h19)
  refine ⟨_, st1.trans st2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]; exact SymState.regsPreserved (clob := .x2 :: treeSave.map Prod.fst) rfl s _ r hr
  · rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]; simp only [SymState.toState_getReg, trXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add]
  · simp only [treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, MachineState.getReg_setPC,
      SymState.toState_getReg, trXSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add, BitVec.add_zero]

end TreeColdBlocks

/-! ### 7. `TopRun` specs for `ht_tree`: non-active (`htTree_top`), sparse layer-3 (`htTreeSparse_top`), and active lower layers (`htTreeU_top`) -/

def GRP_HEAD_STEPS_TOP : Nat := 155330
def GRP_HEAD_CYC_TOP : Nat := 217730
def GRP_STEPS_TOP : Nat := 1182530
def GRP_CYC_TOP (l : Nat) : Nat := GRP_HEAD_CYC_TOP + 12 * (HTLEAF_CYC_HYB l + 402)
def SP_GRP_STEPS_TOP : Nat := 2416130
def SP_GRP_CYC_TOP : Nat := 2658530

/-- Non-active `ht_tree` group head (`coefs_top` + 13 cold instructions). -/
theorem group_head_top {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128}
    (C : TreeCtx s F l tree H M pr op seed) (hF_hi : VM_HI + 160 ≤ F)
    (g : Nat) (xs : List (List Node × Active)) (t : MachineState) (hg : 12 * g < htN l)
    (I : LeavesInv F l tree H M pr op s (12 * g) xs t) (hpc : t.pc = entSG.ht_tree + 0x50#64) :
    TopRun t (coefsM seed l tree g) GRP_HEAD_STEPS_TOP (fun u co c =>
      u.pc = entSG.ht_tree + 0x84#64 ∧ LeavesInv F l tree H M pr op s (12 * g) xs u ∧
      (∃ cb, (cb = coefBufA ∨ cb = coefBufB) ∧ u.getReg .x23 = cb ∧ CoefAt u cb co) ∧ Cost c GRP_HEAD_CYC_TOP 13) := by
  have hN := htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hH := C.hH; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hvm : VM_HI = 0xfe0000 := rfl
  have keepI : ∀ u : MachineState, RegsPreserved (.x23 :: callerClob) t u →
      MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (0x5c00, 0x5f28), (F - 160, F)] t u → LeavesInv F l tree H M pr op s (12 * g) xs u := by
    intro u hr hm
    have K : ∀ b : Word, (0x19c0 ≤ b.toNat ∧ b.toNat < 0x4000 ∨ 0x5f28 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) → u.getMem b = t.getMem b :=
      fun b h1 h2 => hm b (by rngs; omega)
    refine ⟨I.regs.keep hr (by decide), I.keep.trans hr (fun _ h => h) (by decide), fun b hb => ?_, fun p hp => ?_, ?_, I.len, fun j hj => ?_⟩
    · have hb'' := hb; simp only [treeW] at hb''; rngs at hb''; rw [hm b (by rngs; omega), I.mem b hb]
    · have h104 : p.2 ≤ 80 := by revert p; decide
      rw [K _ (by natw; omega) (by natw; omega)]; exact I.saved p hp
    · rw [K _ (by natw; omega) (by natw; omega)]; exact I.tab
    · obtain ⟨⟨size, mem⟩, lt⟩ := I.nodes j hj
      refine ⟨⟨size, fun k hk => ?_⟩, lt⟩
      obtain ⟨e0, e8, e16⟩ := mem k hk
      have addr : 0x70000 + 96 * j + 32 * k < 2 ^ 64 := by omega
      have addr8 : 458752 + 96 * j + 32 * k + 8 < 18446744073709551616 := by omega
      have addr16 : 458752 + 96 * j + 32 * k + 16 < 18446744073709551616 := by omega
      refine ⟨?_, ?_, ?_⟩ <;>
        rw [K _ (by natw; simp only [Nat.mod_eq_of_lt (show 458752 + 96 * j + 32 * k < 18446744073709551616 from addr), Nat.mod_eq_of_lt addr8, Nat.mod_eq_of_lt addr16]; omega)
                (by natw; simp only [Nat.mod_eq_of_lt (show 458752 + 96 * j + 32 * k < 18446744073709551616 from addr), Nat.mod_eq_of_lt addr8, Nat.mod_eq_of_lt addr16]; omega)] <;> assumption
  obtain ⟨t1, a1, p1, r1, x6, m1⟩ := trA_cold t hpc I.regs (by omega)
  rw [if_pos (by omega)] at p1
  have R1 := I.regs.keep r1 (by decide)
  obtain ⟨t2, a2, p2, r2, m2, x12, x23⟩ := trB_cold t1 p1 R1 (by omega) x6
  rw [Nat.mul_div_cancel_left _ (by decide)] at p2 x12
  have R12 : RegsPreserved (.x23 :: callerClob) t t2 := r1.trans r2 (by decide) (by decide)
  have M2 : ∀ b, t2.getMem b = t.getMem b := fun b => (m2 b).trans (m1 b)
  have I2 := keepI t2 R12 (fun b _ => M2 b)
  rw [if_neg (C.hprg g (by omega))] at p2
  obtain ⟨t3, a3, p3, r3, m3, x10, x11, x13, x14, y23⟩ := trC_cold t2 p2 I2.regs (C.still I2.mem).1 C.M8 (by omega) C.Mhi x23
  obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step_cold treeAt_SG.ht_tree_c0 (sgTree_cold_lo 32 (by decide)) t3 p3
  have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
  have R4 : RegsPreserved (.x23 :: callerClob) t t4 := (R12.trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have M4 : ∀ b, t4.getMem b = t.getMem b := fun b => (m4 b).trans ((m3 b).trans (M2 b))
  have I4 := keepI t4 R4 (fun b _ => M4 b)
  have sp4 : (t4.getReg .x2).toNat = F := by rw [I4.regs.r2, BitVec.toNat_ofNat]; omega
  have run := coefs_top t4 p4 seed l tree g coefBufA C.hl (by unfold nGrps; omega) (Or.inl rfl)
    ⟨by rw [sp4]; exact hF8, by rw [sp4]; omega, by rw [sp4]; omega⟩ (Or.inr (by rw [sp4]; omega))
    (C.still I4.mem).2 ((k4 _ (by decide)).trans x10) ((k4 _ (by decide)).trans x11)
    ((k4 _ (by decide)).trans ((r3 _ (by decide)).trans x12)) ((k4 _ (by decide)).trans x13) ((k4 _ (by decide)).trans x14)
  refine (TopRun.steps_then (((a1.trans a2).trans a3).trans a4) run).conseq (by unfold GRP_HEAD_STEPS_TOP COEFS_STEPS_TOP; decide) ?_
  rintro u co c ⟨c0, c1, _, hc0c, hc0b, _, ⟨⟨q1, q2, q3⟩, q4, _, ⟨q6a, q6b⟩⟩, _, rfl⟩ _
  refine ⟨by rw [q1, ra4, BitVec.add_assoc]; rfl, keepI u (R4.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)) (fun b hb => ?_),
    ⟨_, Or.inl rfl, (q2 _ (by decide)).trans ((k4 _ (by decide)).trans y23), q4⟩, ?_⟩
  · rw [q3 b, M4]; rngs at hb ⊢; rw [stk, sp4, show coefBufA.toNat = 0x5c00 from rfl]; omega
  · simp only [Cost, ExecCost.add, hc0b, GRP_HEAD_CYC_TOP, COEFS_CYC_TOP, Nat.zero_add] at *
    exact ⟨by omega, q6b⟩

/-- Non-active leaf loop (`l < 4`, parameterized over `FullRouteCold l`). -/
theorem leaves_run_top {s : MachineState} {F l tree H M : Nat} {pr op : Word} {seed : BitVec 128}
    (C : TreeCtx s F l tree H M pr op seed) (hF_hi : VM_HI + 160 ≤ F) (route : FullRouteCold l)
    (t : MachineState) (I : LeavesInv F l tree H M pr op s 0 [] t) (hpc : t.pc = entSG.ht_tree + 0x50#64) :
    TopRun t (htLeavesM seed l tree none) (nGrps l * GRP_STEPS_TOP) (fun u xs c =>
      u.pc = entSG.ht_tree + 0x118#64 ∧ (∃ ys, LeavesInv F l tree H M pr op s (htN l) ys u ∧ xs.1 = ys.map Prod.fst) ∧
      Cost c (nGrps l * GRP_CYC_TOP l) (nGrps l * (12 * (htL l * (htW l - 1) + 1) + 13))) := by
  have hN := htN_bd C.hl
  have hF := C.Flo; have hMl := C.Mlo; have hFh := C.Fhi; have hF8 := C.F8
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hvm : VM_HI = 0xfe0000 := rfl
  have leafStep : ∀ (co : List Nat) (cb : Word), (cb = coefBufA ∨ cb = coefBufB) →
      ∀ (i : Nat) (xs : List (List Node × Active)) (u : MachineState), i < htN l →
      LeavesInv F l tree H M pr op s i xs u → u.pc = entSG.ht_tree + 0x84#64 → u.getReg .x23 = cb → CoefAt u cb co →
      TopRun u (htLeafM l tree i co false) (HTLEAF_STEPS_HYB + 320) (fun v a c =>
        v.pc = entSG.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x118#64) ∧
        LeavesInv F l tree H M pr op s (i + 1) (xs ++ [a]) v ∧ v.getReg .x23 = cb ∧ CoefAt v cb co ∧
        Cost c (HTLEAF_CYC_HYB l + 320) (htL l * (htW l - 1) + 1)) := by
    intro co cb hcb i xs u hi Iu hpcu h23 hco
    have S1 := (C.still Iu.mem).1
    obtain ⟨t1, a1, p1, r1, m1⟩ := trD_cold u hpcu Iu.regs
    rw [if_neg (C.hpr i (by omega))] at p1
    obtain ⟨t2, a2, p2, r2, m2, x13⟩ := trF_cold t1 p1 (Iu.regs.keep r1 (by decide))
    rw [if_neg (C.hop i (by omega))] at p2
    have M3 : ∀ a, t2.getMem a = u.getMem a := fun a => (m2 a).trans (m1 a)
    have R3 : RegsPreserved [.x13] u t2 := r1.trans r2 (by decide) (fun _ h => h)
    have mk : MetaR t2 M l := ⟨(M3 _).trans S1.m0, (M3 _).trans S1.m8, (M3 _).trans S1.m24, (M3 _).trans S1.m32, (M3 _).trans S1.m104, (M3 _).trans S1.m112⟩
    obtain ⟨t4, a4, p4, r4, m4, x10, x11, x12, x14, x15, x16⟩ := trH_cold t2 p2 (Iu.regs.keep R3 (by decide)) mk C.hl C.M8 (by omega) C.Mhi
    obtain ⟨t5, a5, p5, ra5, r5, m5⟩ := call_step_cold treeAt_SG.ht_tree_c1 (sgTree_cold_lo 50 (by decide)) t4 p4
    have M5 : ∀ a, t5.getMem a = u.getMem a := fun a => (m5 a).trans ((m4 a).trans (M3 a))
    have R5 : RegsPreserved callerClob u t5 := (R3.trans r4 (c := callerClob) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
    have k5 : ∀ r ≠ Reg.x1, t5.getReg r = t4.getReg r := fun r hr => r5 r (by simpa using hr)
    have sp5 : (t5.getReg .x2).toNat = F := by rw [(Iu.regs.keep R5 (by decide)).r2, BitVec.toNat_ofNat]; omega
    have run := TopRun.of_hybRun (htLeaf_layout_hyb t5 p5 l tree i co cb C.hl route hi (cbuf hcb)
      (coef_keep (rs := []) (fun a _ => M5 a) hco (cbuf hcb) (by simp))
      ⟨by rw [sp5]; exact hF8, by rw [sp5]; omega, by rw [sp5]; omega⟩ (by rw [sp5]; omega)
      ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
      ((k5 _ (by decide)).trans ((r4 _ (by decide)).trans x13)) ((k5 _ (by decide)).trans x14) ((k5 _ (by decide)).trans x15)
      ((k5 _ (by decide)).trans (x16.trans ((R3 _ (by decide)).trans h23))))
    refine ((TopRun.steps_then (((a1.trans a2).trans a4).trans a5) run).then_steps_var (M := 4) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t6 a c ⟨c0, c1, _, hc0c, hc0b, _, ⟨⟨q1, q2, q3⟩, q4, q5, _, ⟨q7a, q7b⟩⟩, _, rfl⟩ _
    have p6 : t6.pc = entSG.ht_tree + 0xcc#64 := by rw [q1, ra5, BitVec.add_assoc]; rfl
    have R6 : RegsPreserved callerClob u t6 := R5.trans q2 (fun _ h => h) (fun _ h => h)
    have m6 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96 * i, 0x70000 + 96 * i + 96), (F - 160, F)] u t6 := by
      intro b hb; rw [q3 b (by rwa [stk, sp5]), M5]
    have mem1 : MemEqOutside (treeW F) s t6 := fun b hb => by rw [m6 b (by simp only [treeW] at hb; rngs at hb ⊢; omega), Iu.mem b hb]
    obtain ⟨t7, a7, p7, r7, m7⟩ := trR_cold t6 p6
    obtain ⟨t8, a8, p8, r8, m8, z22⟩ := trS_cold t7 p7 ((Iu.regs.keep R6 (by decide)).keep r7 (by decide))
      (C.still (fun b hb => (m7 b).trans (mem1 b hb))).1 C.M8 (by omega) C.Mhi (by omega) hN
    have R8 : RegsPreserved (.x22 :: callerClob) u t8 := (R6.trans r7 (c := callerClob) (fun _ h => h) (by decide)).trans r8 (fun _ h => List.mem_cons_of_mem _ h) (by decide)
    have M8 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96 * i, 0x70000 + 96 * i + 96), (F - 160, F)] u t8 :=
      fun b hb => (m8 b).trans ((m7 b).trans (m6 b hb))
    have hlen := Iu.len
    refine ⟨4, 4, t8, le_rfl, a7.trans a8, fun hk hc2 hkle hcle => ⟨p8, ?_, (R8 _ (by decide)).trans h23, ?_, ?_⟩⟩
    · have S := Iu.regs
      refine ⟨⟨(R8 _ (by decide)).trans S.r2, (R8 _ (by decide)).trans S.r8, (R8 _ (by decide)).trans S.r9, (R8 _ (by decide)).trans S.r18,
        (R8 _ (by decide)).trans S.r19, (R8 _ (by decide)).trans S.r20, (R8 _ (by decide)).trans S.r21, z22⟩,
        Iu.keep.trans R8 (fun _ h => h) (by decide), fun b hb => (m8 b).trans ((m7 b).trans (mem1 b hb)), fun p hp => ?_, ?_, by simp [hlen], fun j hj => ?_⟩
      · have h104 : p.2 ≤ 80 := by revert p; decide
        rw [M8 _ (by rngs; natw; omega)]; exact Iu.saved p hp
      · rw [M8 _ (by rngs; natw; omega)]; exact Iu.tab
      · rw [getD_snoc _ _ _ _ (by omega), hlen]
        split_ifs with h
        · obtain ⟨⟨size, mem⟩, lt⟩ := Iu.nodes j h
          refine ⟨⟨size, fun k hk => ?_⟩, lt⟩
          have addr : 0x70000 + 96 * j + 32 * k < 2 ^ 64 := by omega
          have addr8 : 458752 + 96 * j + 32 * k + 8 < 18446744073709551616 := by omega
          have addr16 : 458752 + 96 * j + 32 * k + 16 < 18446744073709551616 := by omega
          refine (mem k hk).of_memEqOutside M8 ?_ ?_ ?_ <;> rngs <;> natw <;>
            simp only [Nat.mod_eq_of_lt (show 458752 + 96 * j + 32 * k < 18446744073709551616 from addr), Nat.mod_eq_of_lt addr8, Nat.mod_eq_of_lt addr16] <;> omega
        · obtain rfl : j = i := by omega
          refine ⟨⟨q4.1, fun k hk => ?_⟩, q5⟩
          obtain ⟨e0, e8, e16⟩ := q4.2 k hk
          exact ⟨(m8 _).trans ((m7 _).trans e0), (m8 _).trans ((m7 _).trans e8), (m8 _).trans ((m7 _).trans e16)⟩
    · have hcl := hco.len
      have hbn : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 := by rcases hcb with rfl | rfl <;> decide
      exact coef_keep M8 hco (cbuf hcb) (by rngs; omega)
    · simp only [Cost, ExecCost.add, hc0b, Nat.zero_add, Nat.add_zero] at *; exact ⟨by omega, by omega⟩
  have groupStep : ∀ (g : Nat) (xs : List (List Node × Active)) (u : MachineState), 12 * g < htN l →
      LeavesInv F l tree H M pr op s (12 * g) xs u → u.pc = entSG.ht_tree + 0x50#64 →
      TopRun u (coefsM seed l tree g >>= fun co => seqM (fun j => htLeafM l tree (12 * g + j) co false) (grpLeaves l g) 0) GRP_STEPS_TOP (fun v ys c =>
        v.pc = entSG.ht_tree + (if 12 * g + grpLeaves l g < htN l then 0x50#64 else 0x118#64) ∧
        LeavesInv F l tree H M pr op s (12 * g + grpLeaves l g) (xs ++ ys) v ∧
        Cost c (GRP_CYC_TOP l) (12 * (htL l * (htW l - 1) + 1) + 13)) := by
    intro g xs u hg Iu hpcu
    have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
    refine ((group_head_top C hF_hi g xs u hg Iu hpcu).bind_flat (m₂ := 12 * (HTLEAF_STEPS_HYB + 400)) ?_).conseq
      (by unfold GRP_STEPS_TOP GRP_HEAD_STEPS_TOP HTLEAF_STEPS_HYB; decide) (fun _ _ _ h _ => h)
    rintro t1 co c1 ⟨p1, I1, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
    have loop := top_seqM_run (f := fun j => htLeafM l tree (12 * g + j) co false) (n := grpLeaves l g)
      (m := HTLEAF_STEPS_HYB + 400) (K := HTLEAF_CYC_HYB l + 400) (B := htL l * (htW l - 1) + 1)
      (I := fun j ys v => v.pc = entSG.ht_tree + (if j < grpLeaves l g then 0x84#64 else if 12 * g + j < htN l then 0x50#64 else 0x118#64) ∧
        LeavesInv F l tree H M pr op s (12 * g + j) (xs ++ ys) v ∧ v.getReg .x23 = cb ∧ CoefAt v cb co) ?_
      (grpLeaves l g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
    · have hb1 : grpLeaves l g * (HTLEAF_STEPS_HYB + 400) ≤ 12 * (HTLEAF_STEPS_HYB + 400) := Nat.mul_le_mul_right _ (by omega)
      refine loop.conseq hb1 ?_
      rintro v ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _
      rw [Nat.zero_add, if_neg (by omega)] at q1
      have hb2 : grpLeaves l g * (HTLEAF_CYC_HYB l + 400) ≤ 12 * (HTLEAF_CYC_HYB l + 400) := Nat.mul_le_mul_right _ (by omega)
      have hb3 : grpLeaves l g * (htL l * (htW l - 1) + 1) ≤ 12 * (htL l * (htW l - 1) + 1) := Nat.mul_le_mul_right _ (by omega)
      exact ⟨q1, by simpa using q2, cost_mono (cost_add hc1 hc) (by unfold GRP_CYC_TOP; omega) (by omega)⟩
    · rintro j ys v hj ⟨q1, q2, q3, q4⟩
      rw [if_pos hj] at q1
      refine ((leafStep co cb hcb (12 * g + j) (xs ++ ys) v (by omega) q2 q1 q3 q4).then_steps_var (M := 3) ?_).conseq
        (by omega) (fun _ _ _ h _ => h)
      rintro w a c ⟨e1, e2, e3, e4, e5⟩ _
      rw [List.append_assoc] at e2
      by_cases hj' : j + 1 < grpLeaves l g
      · rw [if_pos (by omega)] at e1
        obtain ⟨z, b1, b2, b3, _, b4⟩ := trA_cold w e1 e2.regs (by omega)
        rw [if_neg (by omega)] at b2
        refine ⟨3, 6, z, le_rfl, b1, fun hk hc2 hkle hcle => ⟨⟨by rw [b2, if_pos hj'], ?_, (b3 _ (by decide)).trans e3,
          coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩, ?_⟩⟩
        · have nk : ∀ {a : Word} {nd : Node}, NodeAt w a nd → NodeAt z a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
          exact ⟨e2.regs.keep b3 (by decide), e2.keep.trans b3 (fun _ h => h) (by decide), fun b hb => (b4 b).trans (e2.mem b hb),
            fun p hp => (b4 _).trans (e2.saved p hp), (b4 _).trans e2.tab, e2.len,
            fun j hj => ⟨⟨(e2.nodes j hj).1.1, fun k hk => nk ((e2.nodes j hj).1.2 k hk)⟩, (e2.nodes j hj).2⟩⟩
        · obtain ⟨e5a, e5b⟩ := e5; simp only [Cost, ExecCost.add, Nat.add_zero] at *; exact ⟨by omega, e5b⟩
      · refine ⟨0, 0, w, by decide, PSteps.refl _, fun hk hc2 hkle hcle => ⟨⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩, ?_⟩⟩
        obtain ⟨e5a, e5b⟩ := e5; simp only [Cost, ExecCost.add, Nat.add_zero] at *; exact ⟨by omega, e5b⟩
  let collect := fun gs : List (List (List Node × Active)) => (gs.flatten.map Prod.fst, gs.flatten.flatMap Prod.snd)
  have e : htLeavesM seed l tree none = collect <$> seqM (fun g => coefsM seed l tree g >>= fun co =>
      seqM (fun j => htLeafM l tree (12 * g + j) co false) (grpLeaves l g) 0) (nGrps l) 0 := by rw [map_eq_bind_pure_comp]; rfl
  have hN0 : 0 < htN l := by rcases layer_cases C.hl with h | h | h | h <;> rw [h] <;> decide
  have hgn : nGrps l = (htN l + 11) / 12 := rfl
  have loop := top_seqM_run (n := nGrps l) (m := GRP_STEPS_TOP) (K := GRP_CYC_TOP l) (B := 12 * (htL l * (htW l - 1) + 1) + 13)
    (f := fun g => coefsM seed l tree g >>= fun co => seqM (fun j => htLeafM l tree (12 * g + j) co false) (grpLeaves l g) 0)
    (I := fun g xss u => u.pc = entSG.ht_tree + (if 12 * g < htN l then 0x50#64 else 0x118#64) ∧ LeavesInv F l tree H M pr op s (min (12 * g) (htN l)) xss.flatten u) ?_
    (nGrps l) 0 [] t (by omega) ⟨by rw [hpc, if_pos (by omega)], by rw [Nat.mul_zero, Nat.zero_min]; exact I⟩
  · rw [e]
    refine (loop.map collect).conseq le_rfl ?_
    rintro u ys c ⟨xss, ⟨⟨q1, q2⟩, q3⟩, rfl⟩ _
    rw [if_neg (by omega)] at q1; rw [Nat.min_eq_right (by omega), List.nil_append] at q2
    exact ⟨q1, ⟨_, q2, rfl⟩, q3⟩
  · rintro g xss u hg ⟨q1, q2⟩
    have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
    rw [if_pos (by omega)] at q1; rw [Nat.min_eq_left (by omega)] at q2
    refine (groupStep g _ u (by omega) q2 q1).conseq le_rfl ?_
    rintro v ys c ⟨e1, e2, e3⟩ _
    refine ⟨⟨?_, ?_⟩, e3⟩
    · rw [e1]; by_cases h : 12 * g + grpLeaves l g < htN l
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    · rw [List.flatten_append, List.flatten_singleton, show min (12 * (g + 1)) (htN l) = 12 * g + grpLeaves l g by omega]; exact e2

/-- Parameterized `TopRun` spec of `ms_search` for top tree (`l = 3`). -/
def MsSpec3Top (msS msK : Nat) : Prop :=
  ∀ (s : MachineState) (tree : Nat) (ends : List (List Node)) (tab heap : Word),
    s.pc = entSG.ms_search → tree < 2 ^ 64 → MsTabAt s tab 3 →
    tab.toNat % 8 = 0 → (s.getReg .x2).toNat + 112 ≤ tab.toNat → tab.toNat + 8 * msCount 3 ≤ MEMORY_BYTES →
    (heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP) → EndsAt s 3 ends →
    StackMS s 144 → VM_HI + 144 ≤ (s.getReg .x2).toNat →
    s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 tree →
    TopRun s (searchP (htCtx 3 tree ends) (htShape 3) (htHeight 3)) msS (fun t top c =>
      Ret s t callerClob [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3), (MS_STATE, MS_TAB_END), stk s 144] ∧
      Cost c msK (htShape 3).hard ∧
      match top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t heap (htShape 3) p)

/-- Parameterized `TopRun` spec of `ms_search` for lower trees (`l < 3`), aligned with `IfaceSign.MsUSpec`. -/
def MsUTop (msS msK : Nat → Nat) : Prop :=
  ∀ (s : MachineState) (l tree tr lf cr : Nat) (ends : List (List Node)) (mu tab heap : Word),
    s.pc = entSG.ms_search → l < 3 → tree < 2 ^ 64 → tr < 2 ^ 64 → lf < htN (l + 1) → cr < htCarryT (l + 1) →
    UBAt s l tr lf cr mu → UpAt s l mu → MsTabAt s tab l →
    tab.toNat % 8 = 0 → (s.getReg .x2).toNat ≤ tab.toNat → tab.toNat + 8 * msCount l ≤ MEMORY_BYTES →
    heap = ADDR_HT_HEAP → EndsAt s l ends →
    StackMS s 192 → VM_HI + 192 ≤ (s.getReg .x2).toNat →
    s.getReg .x10 = tab → s.getReg .x11 = heap → s.getReg .x12 = BitVec.ofNat 64 tree →
    TopRun s (fullUP (upCtx (htCtx l tree ends) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l))
      (msS l) (fun t top c =>
      Ret s t callerClob (uMem ++ [(heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, RETRY_END), stk s 192]) ∧
      Cost c (msK l) (mTop l + (htShape l).lazyHard (fun _ => 1) (htHeight l)) ∧
      match top with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t heap (htShape l) p ∧
          WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1)))

/-- General non-active `ht_tree` `TopRun` spec (at `SG_PC_ht_tree`, parameterized over `FullRouteCold` and `MsSpec3Top`). -/
theorem htTree_top {msS msK : Nat} (route : FullRouteCold 3) (hMs : MsSpec3Top msS msK)
    (s : MachineState) (seed : BitVec 128) (l tree : Nat) (heap m tab : Word)
    (hpc : s.pc = entSG.ht_tree) (hl3 : l = 3) (htr : tree < 2 ^ 64)
    (hheap : heap = ADDR_L3_HEAP ∨ heap = ADDR_HT_HEAP)
    (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat) (hmhi : m.toNat + 128 ≤ MEMORY_BYTES)
    (htab : MsTabAt s tab l) (ht8 : tab.toNat % 8 = 0) (htlo : (s.getReg .x2).toNat ≤ tab.toNat) (hthi : tab.toNat + 8 * msCount l ≤ MEMORY_BYTES)
    (hseed : SkSeedInMem s seed) (hsp : StackMS s 272) (hsp_hi : VM_HI + 272 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree) (ha2 : s.getReg .x12 = heap)
    (ha3 : s.getReg .x13 = -1#64) (ha4 : s.getReg .x14 = -1#64) (ha5 : s.getReg .x15 = m) (ha6 : s.getReg .x16 = tab) :
    TopRun s (htTreeS searchP seed l tree) (nGrps l * GRP_STEPS_TOP + msS + 780) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x70000, 0x87400), (heap.toNat + 64, heap.toNat + 64 * tip0 l), (MS_STATE, MS_TAB_END), stk s 272] ∧
      Cost c (nGrps l * GRP_CYC_TOP l + msK + 780) (trBl l) ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t heap (htShape l) p) := by
  subst hl3
  have hl : (3 : Nat) < 4 := by decide
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  simp only [MS_TAB_END] at hslo
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hvm : VM_HI = 0xfe0000 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hHe : BitVec.ofNat 64 heap.toNat = heap := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hng : ∀ i < 1000, BitVec.ofNat 64 i ≠ (-1 : Word) := fun i hi e => by
    have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat, show ((-1 : Word)).toNat = 18446744073709551615 from rfl] at this; omega
  have C : TreeCtx s F 3 tree heap.toNat m.toNat (-1) (-1) seed := by
    refine ⟨hl, by omega, by omega, by omega, hm8, by omega, hmhi, ?_, ?_, hseed, hng, fun g hg => ?_, hng⟩
    · rcases hheap with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide),
        hm.get hl (i := 3) (by decide), hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, show (rv64_divu (-1) 12#64).toNat = 1537228672809129301 from rfl] at this; omega
  obtain ⟨t1, a1, p1, r1, m1, R1, S1, z1⟩ := trP_cold s hpc hx2 (by omega) (by omega) C.Fhi ha0 ha1 (ha2.trans hHe.symm) ha3 ha4 (ha5.trans hMe.symm)
  have I1 : LeavesInv F 3 tree heap.toNat m.toNat (-1) (-1) s 0 [] t1 :=
    ⟨R1, r1, fun b hb => m1 b (by simp only [treeW] at hb; rngs at hb ⊢; omega), S1, z1, rfl, fun j hj => absurd hj (by omega)⟩
  unfold htTreeS
  have hleaves := leaves_run_top C (by omega) route t1 I1 p1
  have hmid : TopRun t1 (do
      let lv ← htLeavesM seed 3 tree none
      let top ← searchP (htCtx 3 tree lv.1) (htShape 3) (htHeight 3)
      pure (⟨top⟩ : TreeOut))
      (nGrps 3 * GRP_STEPS_TOP + (84 + msS + 273))
      (fun t r c =>
        Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
          (0x70000, 0x87400), (heap.toNat + 64, heap.toNat + 64 * tip0 3), (MS_STATE, MS_TAB_END), stk s 272] ∧
        Cost c (nGrps 3 * GRP_CYC_TOP 3 + msK + 360) (trBl 3) ∧
        match r.top with
        | none => t.getReg .x10 = 0#64
        | some p => t.getReg .x10 = 1#64 ∧ PairAt t heap (htShape 3) p) := by
    refine hleaves.bind_flat (m₂ := 84 + msS + 273) ?_
    rintro t2 lv c2 ⟨p2, ⟨xs, I2, hnds⟩, hc2⟩ _
    obtain ⟨t3, a3, p3, r3, m3, x10, x11, x12⟩ := trT_cold t2 p2 I2.regs C.F8 (by omega) C.Fhi
    obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step_cold treeAt_SG.ht_tree_c3
      (by have h := sgTree_cold_hi 6 (by decide); simpa [BitVec.add_assoc] using h) t3 p3
    have M4 : ∀ b, t4.getMem b = t2.getMem b := fun b => (m4 b).trans (m3 b)
    have R4 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (by decide)
    have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
    have sp4 : t4.getReg .x2 = BitVec.ofNat 64 F := (R4 _ (by decide)).trans I2.regs.r2
    have sp4n : (t4.getReg .x2).toNat = F := by rw [sp4, BitVec.toNat_ofNat]; omega
    have hlen := I2.len
    have ends : EndsAt t4 3 lv.1 := by
      have HN : ∀ i < htN 3, staged t2 i (lv.1.getD i []) ∧ ∀ x ∈ lv.1.getD i [], InChain x := by
        intro i hi
        rw [hnds, List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact hi), List.getElem_map]
        have h := I2.nodes i hi; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h
      refine ⟨by rw [hnds, List.length_map, hlen], fun i hi => (HN i hi).1.1, fun i hi => (HN i hi).2, fun i hi j hj => ?_⟩
      obtain ⟨a, b, c⟩ := (HN i hi).1.2 j hj
      exact ⟨(M4 _).trans a, (M4 _).trans b, (M4 _).trans c⟩
    have htab4 : MsTabAt t4 tab 3 := fun i hi => by
      have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [M4, I2.mem _ (by simp only [treeW]; rngs; rw [hn]; omega)]; exact htab i hi
    have run := hMs t4 tree lv.1 tab heap p4 htr htab4 ht8 (by rw [sp4n]; omega) hthi hheap ends
      ⟨by rw [sp4n]; exact C.F8, by rw [sp4n]; simp only [MS_TAB_END]; omega, by rw [sp4n]; omega⟩ (by rw [sp4n]; omega)
      ((k4 _ (by decide)).trans (x10.trans (I2.tab.trans ha6))) ((k4 _ (by decide)).trans (x11.trans hHe)) ((k4 _ (by decide)).trans x12)
    have run' := (TopRun.steps_then (a3.trans a4) run).map (fun t => (⟨t⟩ : TreeOut))
    rw [map_eq_bind_pure_comp] at run'
    refine (run'.then_steps_var (M := 13) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t5 r c5 ⟨top, ⟨c30, c31, _, hc30c, hc30b, _, ⟨⟨p5, r5, m5⟩, hc5, q5⟩, _, rfl⟩, rfl⟩ _
    rw [stk, sp4n] at m5
    obtain ⟨t6, a6, p6, r6, m6, z2, zs⟩ := trX_cold t5 (by rw [p5, ra4, BitVec.add_assoc]; rfl) ((r5 _ (by decide)).trans sp4) C.F8 (by omega) C.Fhi
    have M6 : MemEqOutside [(0x1000, 0x1060), (heap.toNat + 64, heap.toNat + 64 * tip0 3), (MS_STATE, MS_TAB_END), (F - 144, F)] t2 t6 :=
      fun b hb => by rw [m6, m5 b hb, M4]
    simp only [MS_STATE, MS_TAB_END] at M6 ⊢
    have htip : tip0 3 ≤ 1024 := by decide
    have sv : ∀ p ∈ treeSave, t6.getReg p.1 = s.getReg p.1 := fun p hp => by
      have h104 : p.2 ≤ 80 := by revert p; decide
      have hH := C.hH
      rw [zs p hp, ← m6, M6 _ (by rngs; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact I2.saved p hp
    refine ⟨13, 13, t6, le_rfl, a6, fun hk6 hc6 hkle hcle => ⟨⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ?_, ?_⟩⟩
    · rw [p6, sv (.x1, 0) (by decide)]
    · by_cases h2 : r = .x2
      · rw [h2, z2, hx2]
      by_cases hs : r ∈ treeSave.map Prod.fst
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact sv p hp
      · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
        have hA : r ∉ treeAll := fun h => (h1 r h).elim hr (fun h => h.elim h2 hs)
        rw [r6 r (by simp only [List.mem_cons, not_or]; exact ⟨h2, hs⟩), r5 r hr, R4 r hr, I2.keep r hA]
    · have hb' := hb; simp only [stk, hF] at hb'; rngs at hb'
      rw [M6 b (by rngs; omega), I2.mem b (by simp only [treeW]; rngs; omega)]
    · obtain ⟨hc2a, hc2b⟩ := hc2; obtain ⟨hc5a, hc5b⟩ := hc5
      simp only [Cost, ExecCost.add, hc30b, Nat.zero_add, Nat.add_zero] at *
      refine ⟨by simp only [Nat.mul_add] at *; omega, by unfold trBl; rw [if_pos rfl]; omega⟩
    · have x6 : t6.getReg .x10 = t5.getReg .x10 := r6 _ (by decide)
      cases top with
      | none => exact x6.trans q5
      | some p => exact ⟨x6.trans q5.1, q5.2.congr m6⟩
  refine (TopRun.steps_then a1 hmid).conseq (by omega) ?_
  rintro t r c ⟨c0, c', _, hc0c, hc0b, _, ⟨h1, ⟨hc'a, hc'b⟩, h3⟩, _, rfl⟩ _
  exact ⟨h1, ⟨by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega, by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; exact hc'b⟩, h3⟩

/-! #### Layer-3 Sparse `ht_tree` (`htTreeSparse_top`) -/

section SparseTreeTop

open ShrincsGolfCandidate.S2769.Machine.SparseAt (addr)

abbrev spTopW (F : Nat) := (0xde0000, 0xfcfb00) :: treeW F
abbrev SpTopCtx (s : MachineState) (F M : Nat) (seed : BitVec 128) := TreeCtx s F 3 0 0x50000 M (-1) (-1) seed
abbrev SpRes := List Node × Sparse.Slots

structure SpRows (F M : Nat) (s : MachineState) (i : Nat) (xs : List SpRes) (t : MachineState) : Prop where
  inv : LeavesInv F 3 0 0x50000 M (-1) (-1) (spRegStart s t) i xs t
  mem : MemEqOutside (spTopW F) s t
  slots : ∀ j < i, spSlotsAt t j ((xs.getD j ([], [])).2)

private theorem metaR_of_spRegStart {s u : MachineState} {M l : Nat} (h : MetaR (spRegStart s u) M l) : MetaR u M l :=
  ⟨h.m0, h.m8, h.m24, h.m32, h.m104, h.m112⟩

private theorem sp_topStill {s t : MachineState} {F M : Nat} {seed : BitVec 128}
    (C : SpTopCtx s F M seed) (low : VM_HI + 160 ≤ F) (mem : MemEqOutside (spTopW F) s t) :
    SpTopCtx (spRegStart s t) F M seed := by
  have K : ∀ a : Word, a.toNat < 0x1000 ∨ F + 112 ≤ a.toNat → t.getMem a = s.getMem a := fun a ha =>
    mem a (by simp [spTopW, treeW]; have hvm : VM_HI = 0xfe0000 := rfl; omega)
  have hM := C.Mlo; have hi := C.Mhi; unfold MEMORY_BYTES at hi
  refine ⟨C.hl, C.F8, C.Flo, C.Fhi, C.M8, C.Mlo, C.Mhi, C.hH, ?_, ?_, C.hpr, C.hprg, C.hop⟩
  · obtain ⟨a, b, c, d, e, f⟩ := C.row
    exact ⟨(K _ (by natw; omega)).trans a, (K _ (by natw; omega)).trans b, (K _ (by natw; omega)).trans c,
      (K _ (by natw; omega)).trans d, (K _ (by natw; omega)).trans e, (K _ (by natw; omega)).trans f⟩
  · exact ⟨(K _ (by left; decide)).trans C.seedm.1, (K _ (by left; decide)).trans C.seedm.2⟩

private theorem sp_slotsKeep {s t : MachineState} {j : Nat} {cs : Sparse.Slots} (hj : j < htN 3) (old : spSlotsAt s j cs)
    (keep : ∀ a : Word, addr j 0 0 ≤ a.toNat → a.toNat < addr (j + 1) 0 0 → t.getMem a = s.getMem a) :
    spSlotsAt t j cs := by
  intro c hc k hk
  obtain ⟨h, nd⟩ := old c hc k hk
  change j < 412 at hj; change c < 22 at hc
  refine ⟨h, (keep _ ?_ ?_).trans nd.1, (keep _ ?_ ?_).trans nd.2.1, (keep _ ?_ ?_).trans nd.2.2⟩ <;>
    simp only [BitVec.toNat_ofNat, addr] <;> rw [Nat.mod_eq_of_lt (by omega)] <;> omega

/-- Layer-3 sparse `ht_tree` (`Sparse.treeM`, populating `spSlotsAt` at `[0xde0000, 0xfcfb00)`). -/
theorem htTreeSparse_top {msS msK : Nat} (hMs : MsSpec3Top msS msK)
    (s : MachineState) (seed : BitVec 128) (m tab : Word)
    (hpc : s.pc = entSG.ht_tree)
    (hm : MetaAt s m 3) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat) (hmhi : m.toNat + 128 ≤ MEMORY_BYTES)
    (htab : MsTabAt s tab 3) (ht8 : tab.toNat % 8 = 0) (htlo : (s.getReg .x2).toNat ≤ tab.toNat) (hthi : tab.toNat + 8 * msCount 3 ≤ MEMORY_BYTES)
    (hseed : SkSeedInMem s seed) (hsp : StackMS s 272) (hsp_hi : VM_HI + 272 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = 3#64) (ha1 : s.getReg .x11 = 0#64) (ha2 : s.getReg .x12 = ADDR_L3_HEAP)
    (ha3 : s.getReg .x13 = -1#64) (ha4 : s.getReg .x14 = -1#64) (ha5 : s.getReg .x15 = m) (ha6 : s.getReg .x16 = tab) :
    TopRun s (Sparse.treeM searchP seed) (nGrps 3 * SP_GRP_STEPS_TOP + msS + 780) (fun t r c =>
      Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x70000, 0x87400), (0xde0000, 0xfcfb00), (0x50040, 0x50000 + 64 * tip0 3), (MS_STATE, MS_TAB_END), stk s 272] ∧
      Cost c (nGrps 3 * SP_GRP_CYC_TOP + msK + 780) (trBl 3) ∧
      (∀ j < htN 3, spSlotsAt t j (r.2.getD j [])) ∧
      match r.1.top with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p) := by
  have hl : (3 : Nat) < 4 := by decide
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  simp only [MS_TAB_END] at hslo
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hvm : VM_HI = 0xfe0000 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hng : ∀ i < 1000, BitVec.ofNat 64 i ≠ (-1 : Word) := fun i hi e => by
    have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat, show ((-1 : Word)).toNat = 18446744073709551615 from rfl] at this; omega
  have C : SpTopCtx s F m.toNat seed := by
    refine ⟨hl, by omega, by omega, by omega, hm8, by omega, hmhi, Or.inl rfl, ?_, hseed, hng, fun g hg => ?_, hng⟩
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide),
        hm.get hl (i := 3) (by decide), hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, show (rv64_divu (-1) 12#64).toNat = 1537228672809129301 from rfl] at this; omega
  have hF_hi : VM_HI + 160 ≤ F := by omega
  have hN := htN_bd hl
  have rowStep : ∀ (co : List Nat) (cb : Word), (cb = coefBufA ∨ cb = coefBufB) →
      ∀ (i : Nat) (xs : List SpRes) (u : MachineState), i < htN 3 →
      SpRows F m.toNat s i xs u → u.pc = entSG.ht_tree + 0x84#64 → u.getReg .x23 = cb → CoefAt u cb co →
      TopRun u (Sparse.leafM i co) (SPARSE_LEAF_STEPS_HYB + 320) (fun v a c =>
        v.pc = entSG.ht_tree + (if i + 1 < htN 3 then 0x50#64 else 0x118#64) ∧
        SpRows F m.toNat s (i + 1) (xs ++ [a]) v ∧ v.getReg .x23 = cb ∧ CoefAt v cb co ∧
        Cost c (SPARSE_LEAF_CYC_HYB + 320) 924) := by
    intro co cb hcb i xs u hi Ju hpcu h23 hco
    have Iu := Ju.inv
    have S1 : MetaR u m.toNat 3 := metaR_of_spRegStart (sp_topStill C hF_hi Ju.mem).row
    obtain ⟨t1, a1, p1, r1, m1⟩ := trD_cold u hpcu Iu.regs
    rw [if_neg (C.hpr i (by omega))] at p1
    obtain ⟨t2, a2, p2, r2, m2, x13⟩ := trF_cold t1 p1 (Iu.regs.keep r1 (by decide))
    rw [if_neg (C.hop i (by omega))] at p2
    have M3 : ∀ a, t2.getMem a = u.getMem a := fun a => (m2 a).trans (m1 a)
    have R3 : RegsPreserved [.x13] u t2 := r1.trans r2 (by decide) (fun _ h => h)
    have mk : MetaR t2 m.toNat 3 := ⟨(M3 _).trans S1.m0, (M3 _).trans S1.m8, (M3 _).trans S1.m24, (M3 _).trans S1.m32, (M3 _).trans S1.m104, (M3 _).trans S1.m112⟩
    obtain ⟨t4, a4, p4, r4, m4, x10, x11, x12, x14, x15, x16⟩ := trH_cold t2 p2 (Iu.regs.keep R3 (by decide)) mk hl C.M8 (by omega) C.Mhi
    obtain ⟨t5, a5, p5, ra5, r5, m5⟩ := call_step_cold treeAt_SG.ht_tree_c1 (sgTree_cold_lo 50 (by decide)) t4 p4
    have M5 : ∀ a, t5.getMem a = u.getMem a := fun a => (m5 a).trans ((m4 a).trans (M3 a))
    have R5 : RegsPreserved callerClob u t5 := (R3.trans r4 (c := callerClob) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
    have k5 : ∀ r ≠ Reg.x1, t5.getReg r = t4.getReg r := fun r hr => r5 r (by simpa using hr)
    have sp5 : (t5.getReg .x2).toNat = F := by rw [(Iu.regs.keep R5 (by decide)).r2, BitVec.toNat_ofNat]; omega
    have run := sparseLeaf_top t5 p5 i co cb hi (cbuf hcb) (coef_keep (rs := []) (fun a _ => M5 a) hco (cbuf hcb) (by simp))
      ⟨by rw [sp5]; exact C.F8, by rw [sp5]; omega, by rw [sp5]; omega⟩ (by rw [sp5]; omega)
      ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
      ((k5 _ (by decide)).trans ((r4 _ (by decide)).trans x13)) ((k5 _ (by decide)).trans x14) ((k5 _ (by decide)).trans x15)
      ((k5 _ (by decide)).trans (x16.trans ((R3 _ (by decide)).trans h23)))
    refine ((TopRun.steps_then (((a1.trans a2).trans a4).trans a5) run).then_steps_var (M := 4) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t6 a c ⟨c0, c1, _, hc0c, hc0b, _, ⟨⟨q1, q2, q3⟩, q4, q5, q6, ⟨q7a, q7b⟩⟩, _, rfl⟩ _
    have p6 : t6.pc = entSG.ht_tree + 0xcc#64 := by rw [q1, ra5, BitVec.add_assoc]; rfl
    have R6 : RegsPreserved callerClob u t6 := R5.trans q2 (fun _ h => h) (fun _ h => h)
    have m6 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), spLeafArea i, (0x70000 + 96 * i, 0x70000 + 96 * i + 96), (F - 160, F)] u t6 := by
      intro b hb; rw [q3 b (by rwa [stk, sp5]), M5]
    have mem1 : MemEqOutside (spTopW F) s t6 := fun b hb => by
      have hi4 : i < 412 := hi
      rw [m6 b (by simp only [spTopW, treeW, spLeafArea, addr] at hb ⊢; rngs at hb ⊢; omega), Ju.mem b hb]
    obtain ⟨t7, a7, p7, r7, m7⟩ := trR_cold t6 p6
    obtain ⟨t8, a8, p8, r8, m8, z22⟩ := trS_cold t7 p7 ((Iu.regs.keep R6 (by decide)).keep r7 (by decide))
      (metaR_of_spRegStart (sp_topStill C hF_hi (fun b hb => (m7 b).trans (mem1 b hb))).row) C.M8 (by omega) C.Mhi (by omega) hN
    have R8 : RegsPreserved (.x22 :: callerClob) u t8 :=
      (R6.trans r7 (c := callerClob) (fun _ h => h) (by decide)).trans r8 (fun _ h => List.mem_cons_of_mem _ h) (by decide)
    have M8 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), spLeafArea i, (0x70000 + 96 * i, 0x70000 + 96 * i + 96), (F - 160, F)] u t8 :=
      fun b hb => (m8 b).trans ((m7 b).trans (m6 b hb))
    have hlen := Iu.len
    have hi4 : i < 412 := hi
    refine ⟨4, 4, t8, le_rfl, a7.trans a8, fun hk hc2 hkle hcle => ⟨p8, ?_, (R8 _ (by decide)).trans h23, ?_, ?_⟩⟩
    · refine ⟨⟨⟨(R8 _ (by decide)).trans Iu.regs.r2, (R8 _ (by decide)).trans Iu.regs.r8, (R8 _ (by decide)).trans Iu.regs.r9,
        (R8 _ (by decide)).trans Iu.regs.r18, (R8 _ (by decide)).trans Iu.regs.r19, (R8 _ (by decide)).trans Iu.regs.r20,
        (R8 _ (by decide)).trans Iu.regs.r21, z22⟩,
        Iu.keep.trans R8 (fun _ h => h) (by decide), fun _ _ => rfl, fun p hp => ?_, ?_, by simp [hlen], fun j hj => ?_⟩,
        fun b hb => (m8 b).trans ((m7 b).trans (mem1 b hb)), fun j hj => ?_⟩
      · have h104 : p.2 ≤ 80 := by revert p; decide
        rw [M8 _ (by unfold spLeafArea addr; rngs; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact Iu.saved p hp
      · rw [M8 _ (by unfold spLeafArea addr; rngs; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact Iu.tab
      · rw [getD_snoc _ _ _ _ (by omega), hlen]
        split_ifs with h
        · obtain ⟨⟨size, mem⟩, lt⟩ := Iu.nodes j h
          refine ⟨⟨size, fun k hk => ?_⟩, lt⟩
          have a0 : 0x70000 + 96 * j + 32 * k < 2 ^ 64 := by omega
          have a8' : 458752 + 96 * j + 32 * k + 8 < 18446744073709551616 := by omega
          have a16' : 458752 + 96 * j + 32 * k + 16 < 18446744073709551616 := by omega
          refine (mem k hk).of_memEqOutside M8 ?_ ?_ ?_ <;> unfold spLeafArea addr <;> rngs <;> natw <;>
            simp only [Nat.mod_eq_of_lt (show 458752 + 96 * j + 32 * k < 18446744073709551616 from a0), Nat.mod_eq_of_lt a8', Nat.mod_eq_of_lt a16'] <;> omega
        · obtain rfl : j = i := by omega
          refine ⟨⟨q4.1, fun k hk => ?_⟩, q5⟩
          obtain ⟨e0, e8, e16⟩ := q4.2 k hk
          exact ⟨(m8 _).trans ((m7 _).trans e0), (m8 _).trans ((m7 _).trans e8), (m8 _).trans ((m7 _).trans e16)⟩
      · rw [getD_snoc _ _ _ _ (by omega), hlen]
        split_ifs with h
        · refine sp_slotsKeep (by omega : j < htN 3) (Ju.slots j h) fun b h1 h2 => M8 b ?_
          simp [spLeafArea, addr] at h1 h2 ⊢; omega
        · obtain rfl : j = i := by omega
          exact sp_slotsKeep hi q6 fun b _ _ => (m8 b).trans (m7 b)
    · have hcl := hco.len
      have hbn : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 := by rcases hcb with rfl | rfl <;> decide
      exact coef_keep M8 hco (cbuf hcb) (by simp [spLeafArea, addr]; omega)
    · simp only [Cost, ExecCost.add, hc0b, Nat.zero_add, Nat.add_zero] at *; exact ⟨by omega, by omega⟩
  have rowsGroup : ∀ (g : Nat) (xs : List SpRes) (u : MachineState), 12 * g < htN 3 →
      SpRows F m.toNat s (12 * g) xs u → u.pc = entSG.ht_tree + 0x50#64 →
      TopRun u (coefsM seed 3 0 g >>= fun co => seqM (fun j => Sparse.leafM (12 * g + j) co) (grpLeaves 3 g) 0) SP_GRP_STEPS_TOP (fun v ys c =>
        v.pc = entSG.ht_tree + (if 12 * g + grpLeaves 3 g < htN 3 then 0x50#64 else 0x118#64) ∧
        SpRows F m.toNat s (12 * g + grpLeaves 3 g) (xs ++ ys) v ∧ Cost c SP_GRP_CYC_TOP (12 * 924 + 13)) := by
    intro g xs u hg Ju hpcu
    have hgl : grpLeaves 3 g = min 12 (htN 3 - 12 * g) := rfl
    refine ((group_head_top (sp_topStill C hF_hi Ju.mem) hF_hi g _ u hg Ju.inv hpcu).bind_flat
      (m₂ := 12 * (SPARSE_LEAF_STEPS_HYB + 400)) ?_).conseq
      (by unfold SP_GRP_STEPS_TOP GRP_HEAD_STEPS_TOP SPARSE_LEAF_STEPS_HYB; decide) (fun _ _ _ h _ => h)
    rintro t1 co c1 ⟨p1, I0, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
    have I1 : SpRows F m.toNat s (12 * g) xs t1 := by
      refine ⟨⟨I0.regs, I0.keep, fun _ _ => rfl, I0.saved, I0.tab, I0.len, I0.nodes⟩,
        fun a ha => (I0.mem a (fun b hb => ha b (List.mem_cons_of_mem _ hb))).trans (Ju.mem a ha), fun j hj => ?_⟩
      refine sp_slotsKeep (lt_trans hj hg) (Ju.slots j hj) fun a ha hb => I0.mem a ?_
      have : 12 * g < 412 := hg; simp [addr, treeW] at ha hb ⊢; omega
    have loop := top_seqM_run (f := fun j => Sparse.leafM (12 * g + j) co) (n := grpLeaves 3 g)
      (m := SPARSE_LEAF_STEPS_HYB + 400) (K := SPARSE_LEAF_CYC_HYB + 400) (B := 924)
      (I := fun j ys v => v.pc = entSG.ht_tree + (if j < grpLeaves 3 g then 0x84#64 else if 12 * g + j < htN 3 then 0x50#64 else 0x118#64) ∧
        SpRows F m.toNat s (12 * g + j) (xs ++ ys) v ∧ v.getReg .x23 = cb ∧ CoefAt v cb co) ?_
      (grpLeaves 3 g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
    · have hb1 : grpLeaves 3 g * (SPARSE_LEAF_STEPS_HYB + 400) ≤ 12 * (SPARSE_LEAF_STEPS_HYB + 400) := Nat.mul_le_mul_right _ (by omega)
      refine loop.conseq hb1 ?_
      rintro v ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _
      rw [Nat.zero_add, if_neg (by omega)] at q1
      have hb2 : grpLeaves 3 g * (SPARSE_LEAF_CYC_HYB + 400) ≤ 12 * (SPARSE_LEAF_CYC_HYB + 400) := Nat.mul_le_mul_right _ (by omega)
      have hb3 : grpLeaves 3 g * 924 ≤ 12 * 924 := Nat.mul_le_mul_right _ (by omega)
      exact ⟨q1, by simpa using q2, cost_mono (cost_add hc1 hc)
        (by unfold SP_GRP_CYC_TOP GRP_HEAD_CYC_TOP; unfold SPARSE_LEAF_CYC_HYB at hb2 ⊢; omega) (by omega)⟩
    · rintro j ys v hj ⟨q1, q2, q3, q4⟩
      rw [if_pos hj] at q1
      refine ((rowStep co cb hcb (12 * g + j) (xs ++ ys) v (by omega) q2 q1 q3 q4).then_steps_var (M := 3) ?_).conseq
        (by omega) (fun _ _ _ h _ => h)
      rintro w a c ⟨e1, e2, e3, e4, e5⟩ _
      rw [List.append_assoc] at e2
      by_cases hj' : j + 1 < grpLeaves 3 g
      · rw [if_pos (by omega)] at e1
        obtain ⟨z, b1, b2, b3, _, b4⟩ := trA_cold w e1 e2.inv.regs (by omega)
        rw [if_neg (by omega)] at b2
        refine ⟨3, 6, z, le_rfl, b1, fun hk hc2 hkle hcle => ⟨⟨by rw [b2, if_pos hj'], ?_, (b3 _ (by decide)).trans e3,
          coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩, ?_⟩⟩
        · have nk : ∀ {a : Word} {nd : Node}, NodeAt w a nd → NodeAt z a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
          exact ⟨⟨e2.inv.regs.keep b3 (by decide), e2.inv.keep.trans b3 (fun _ h => h) (by decide), fun _ _ => rfl,
            fun p hp => (b4 _).trans (e2.inv.saved p hp), (b4 _).trans e2.inv.tab, e2.inv.len,
            fun j hj => ⟨⟨(e2.inv.nodes j hj).1.1, fun k hk => nk ((e2.inv.nodes j hj).1.2 k hk)⟩, (e2.inv.nodes j hj).2⟩⟩,
            fun b hb => (b4 b).trans (e2.mem b hb), fun j hj => sp_slotsKeep (by omega) (e2.slots j hj) fun b _ _ => b4 b⟩
        · obtain ⟨e5a, e5b⟩ := e5; simp only [Cost, ExecCost.add, Nat.add_zero] at *; exact ⟨by omega, e5b⟩
      · refine ⟨0, 0, w, by decide, PSteps.refl _, fun hk hc2 hkle hcle => ⟨⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩, ?_⟩⟩
        obtain ⟨e5a, e5b⟩ := e5; simp only [Cost, ExecCost.add, Nat.add_zero] at *; exact ⟨by omega, e5b⟩
  obtain ⟨t1, a1, p1, r1, m1, R1, S1, z1⟩ := trP_cold s hpc hx2 (by omega) (by omega) C.Fhi ha0 ha1 (by exact ha2) ha3 ha4 (ha5.trans hMe.symm)
  have J1 : SpRows F m.toNat s 0 [] t1 :=
    ⟨⟨R1, r1, fun _ _ => rfl, S1, z1, rfl, fun j hj => absurd hj (by omega)⟩,
     fun b hb => m1 b (by simp only [spTopW, treeW] at hb; rngs at hb ⊢; omega), fun j hj => absurd hj (by omega)⟩
  have hleavesLoop := top_seqM_run (n := nGrps 3) (m := SP_GRP_STEPS_TOP) (K := SP_GRP_CYC_TOP) (B := 12 * 924 + 13)
    (f := fun g => coefsM seed 3 0 g >>= fun co => seqM (fun j => Sparse.leafM (12 * g + j) co) (grpLeaves 3 g) 0)
    (I := fun g xss u => u.pc = entSG.ht_tree + (if 12 * g < htN 3 then 0x50#64 else 0x118#64) ∧ SpRows F m.toNat s (min (12 * g) (htN 3)) xss.flatten u)
    (fun g xss u hg ⟨q1, q2⟩ => by
      have hgl : grpLeaves 3 g = min 12 (htN 3 - 12 * g) := rfl
      have hgn : nGrps 3 = 35 := rfl
      rw [if_pos (by change 12 * g < 412; omega)] at q1
      rw [Nat.min_eq_left (by change 12 * g ≤ 412; omega)] at q2
      refine (rowsGroup g _ u (by change 12 * g < 412; omega) q2 q1).conseq le_rfl ?_
      rintro v ys c ⟨e1, e2, e3⟩ _
      refine ⟨⟨?_, ?_⟩, e3⟩
      · rw [e1]; by_cases h : 12 * g + grpLeaves 3 g < htN 3
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      · rw [List.flatten_append, List.flatten_singleton, show min (12 * (g + 1)) (htN 3) = 12 * g + grpLeaves 3 g by have : htN 3 = 412 := rfl; omega]; exact e2)
    (nGrps 3) 0 [] t1 (by decide) ⟨by rw [p1, if_pos (by decide)], J1⟩
  have hleavesM : Sparse.leavesM seed =
      List.flatten <$> seqM (fun g => coefsM seed 3 0 g >>= fun co => seqM (fun j => Sparse.leafM (12 * g + j) co) (grpLeaves 3 g) 0) (nGrps 3) 0 := by
    rw [map_eq_bind_pure_comp]; rfl
  unfold Sparse.treeM
  rw [hleavesM]
  have hleaves := hleavesLoop.map List.flatten
  have hmid : TopRun t1 (do
      let lv ← List.flatten <$> seqM (fun g => coefsM seed 3 0 g >>= fun co => seqM (fun j => Sparse.leafM (12 * g + j) co) (grpLeaves 3 g) 0) (nGrps 3) 0
      let top ← searchP (htCtx 3 0 (lv.map Prod.fst)) (htShape 3) (htHeight 3)
      pure ((⟨top⟩ : TreeOut), lv.map Prod.snd))
      (nGrps 3 * SP_GRP_STEPS_TOP + (84 + msS + 273))
      (fun t r c =>
        Ret s t callerClob [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
          (0x70000, 0x87400), (0xde0000, 0xfcfb00), (0x50040, 0x50000 + 64 * tip0 3), (MS_STATE, MS_TAB_END), stk s 272] ∧
        Cost c (nGrps 3 * SP_GRP_CYC_TOP + msK + 360) (trBl 3) ∧
        (∀ j < htN 3, spSlotsAt t j (r.2.getD j [])) ∧
        match r.1.top with
        | none => t.getReg .x10 = 0#64
        | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p) := by
    refine hleaves.bind_flat (m₂ := 84 + msS + 273) ?_
    rintro t2 lv c2 ⟨xss, ⟨⟨p2, J2⟩, hc2⟩, hlv⟩ _
    rw [if_neg (by decide)] at p2
    rw [Nat.min_eq_right (by decide), List.nil_append] at J2
    subst hlv
    have I2 := J2.inv
    obtain ⟨t3, a3, p3, r3, m3, x10, x11, x12⟩ := trT_cold t2 p2 I2.regs C.F8 (by omega) C.Fhi
    obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step_cold treeAt_SG.ht_tree_c3
      (by have h := sgTree_cold_hi 6 (by decide); simpa [BitVec.add_assoc] using h) t3 p3
    have M4 : ∀ b, t4.getMem b = t2.getMem b := fun b => (m4 b).trans (m3 b)
    have R4 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (by decide)
    have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
    have sp4 : t4.getReg .x2 = BitVec.ofNat 64 F := (R4 _ (by decide)).trans I2.regs.r2
    have sp4n : (t4.getReg .x2).toNat = F := by rw [sp4, BitVec.toNat_ofNat]; omega
    have hlen := I2.len
    have ends : EndsAt t4 3 (xss.flatten.map Prod.fst) := by
      have HN : ∀ i < htN 3, staged t2 i ((xss.flatten.map Prod.fst).getD i []) ∧ ∀ x ∈ (xss.flatten.map Prod.fst).getD i [], InChain x := by
        intro i hi
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact hi), List.getElem_map]
        have h := I2.nodes i hi; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h
      refine ⟨by rw [List.length_map, hlen], fun i hi => (HN i hi).1.1, fun i hi => (HN i hi).2, fun i hi j hj => ?_⟩
      obtain ⟨a, b, c⟩ := (HN i hi).1.2 j hj
      exact ⟨(M4 _).trans a, (M4 _).trans b, (M4 _).trans c⟩
    have htab4 : MsTabAt t4 tab 3 := fun i hi => by
      have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [M4, J2.mem _ (by simp only [spTopW, treeW]; rngs; rw [hn]; omega)]; exact htab i hi
    have run := hMs t4 0 (xss.flatten.map Prod.fst) tab ADDR_L3_HEAP p4 (by decide) htab4 ht8 (by rw [sp4n]; omega) hthi (Or.inl rfl) ends
      ⟨by rw [sp4n]; exact C.F8, by rw [sp4n]; simp only [MS_TAB_END]; omega, by rw [sp4n]; omega⟩ (by rw [sp4n]; omega)
      ((k4 _ (by decide)).trans (x10.trans (I2.tab.trans ha6))) ((k4 _ (by decide)).trans x11) ((k4 _ (by decide)).trans x12)
    have run' := (TopRun.steps_then (a3.trans a4) run).map (fun t => ((⟨t⟩ : TreeOut), xss.flatten.map Prod.snd))
    rw [map_eq_bind_pure_comp] at run'
    refine (run'.then_steps_var (M := 13) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t5 r c5 ⟨top, ⟨c30, c31, _, hc30c, hc30b, _, ⟨⟨p5, r5, m5⟩, hc5, q5⟩, _, rfl⟩, rfl⟩ _
    rw [stk, sp4n] at m5
    obtain ⟨t6, a6, p6, r6, m6, z2, zs⟩ := trX_cold t5 (by rw [p5, ra4, BitVec.add_assoc]; rfl) ((r5 _ (by decide)).trans sp4) C.F8 (by omega) C.Fhi
    have M6 : MemEqOutside [(0x1000, 0x1060), (0x50040, 0x50000 + 64 * tip0 3), (MS_STATE, MS_TAB_END), (F - 144, F)] t2 t6 :=
      fun b hb => by rw [m6, m5 b hb, M4]
    simp only [MS_STATE, MS_TAB_END] at M6 ⊢
    have htip : tip0 3 ≤ 1024 := by decide
    have sv : ∀ p ∈ treeSave, t6.getReg p.1 = s.getReg p.1 := fun p hp => by
      have h104 : p.2 ≤ 80 := by revert p; decide
      rw [zs p hp, ← m6, M6 _ (by rngs; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact I2.saved p hp
    refine ⟨13, 13, t6, le_rfl, a6, fun hk6 hc6 hkle hcle => ⟨⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ?_, ?_, ?_⟩⟩
    · rw [p6, sv (.x1, 0) (by decide)]
    · by_cases h2 : r = .x2
      · rw [h2, z2, hx2]
      by_cases hs : r ∈ treeSave.map Prod.fst
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact sv p hp
      · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
        have hA : r ∉ treeAll := fun h => (h1 r h).elim hr (fun h => h.elim h2 hs)
        rw [r6 r (by simp only [List.mem_cons, not_or]; exact ⟨h2, hs⟩), r5 r hr, R4 r hr, I2.keep r hA]; rfl
    · have hb' := hb; simp only [stk, hF] at hb'; rngs at hb'
      rw [M6 b (by rngs; omega), J2.mem b (by simp only [spTopW, treeW]; rngs; omega)]
    · obtain ⟨hc2a, hc2b⟩ := hc2; obtain ⟨hc5a, hc5b⟩ := hc5
      simp only [Cost, ExecCost.add, hc30b, Nat.zero_add, Nat.add_zero, Nat.mul_add] at *
      refine ⟨by omega, by unfold trBl; rw [if_pos rfl, show 12 * (htL 3 * (htW 3 - 1) + 1) + 13 = 11113 from rfl]; omega⟩
    · intro j hj
      have e : (xss.flatten.map Prod.snd).getD j [] = (xss.flatten.getD j ([], [])).2 := by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact hj), List.getElem_map,
            List.getD_eq_getElem _ _ (by rw [hlen]; exact hj)]
      rw [e]
      refine sp_slotsKeep hj (J2.slots j hj) fun b h1 h2 => M6 b ?_
      have hj4 : j < 412 := hj; simp [addr] at h1 h2; rngs; omega
    · have x6 : t6.getReg .x10 = t5.getReg .x10 := r6 _ (by decide)
      cases top with
      | none => exact x6.trans q5
      | some p => exact ⟨x6.trans q5.1, q5.2.congr m6⟩
  refine (TopRun.steps_then a1 hmid).conseq (by omega) ?_
  rintro t r c ⟨c0, c', _, hc0c, hc0b, _, ⟨h1, ⟨hc'a, hc'b⟩, h3, h4⟩, _, rfl⟩ _
  exact ⟨h1, ⟨by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega, by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; exact hc'b⟩, h3, h4⟩

end SparseTreeTop

/-! #### Lower-layer `ht_tree` with active leaf (`htTreeU_top`, `l < 3`) -/

section LiveTreeTop

def ACTIVE_DELTA_STEPS_TOP : Nat := 722000
def ACTIVE_DELTA_CYC_TOP : Nat := 709000

def TREE_LEAVES_CYC_TOP (l : Nat) : Nat :=
  (nGrps l - 1) * GRP_CYC_TOP l + (GRP_HEAD_CYC_TOP + 8 * (HTLEAF_CYC_HYB l + 402)) + ACTIVE_DELTA_CYC_TOP

private theorem seqM_snoc {α : Type} (f : Nat → OracleComp HashSpec α) (n i : Nat) :
    seqM f (n + 1) i = (do let xs ← seqM f n i; let y ← f (i + n); pure (xs ++ [y])) := by
  induction n generalizing i with
  | zero => simp [seqM]
  | succ n ih =>
    conv_lhs => rw [seqM]
    conv_rhs => rw [seqM]
    simp only [bind_assoc, pure_bind]
    refine bind_congr fun a => ?_
    rw [ih (i + 1)]
    simp only [bind_assoc, pure_bind, List.cons_append, show i + 1 + n = i + (n + 1) by omega]

/-- Lower-layer `ht_tree` (`l < 3`, `opn < htN l`) combining `htLeaf_layout_hyb`, `htLeaf_active_hyb`,
    `coefs_top`, and parameterized `MsUTop` for `ms_search`, aligned 1:1 with `HtSignAgain.TR.HtTreeUSpecHyb`. -/
theorem htTreeU_top {msS msK : Nat → Nat} (hMs : MsUTop msS msK)
    (s : MachineState) (seed : BitVec 128) (l tree tr lf cr opn : Nat) (m mu tab : Word)
    (hpc : s.pc = entSG.ht_tree) (hl3 : l < 3) (htr : tree < 2 ^ 64) (hrt : tr < 2 ^ 64)
    (hlf : lf < htN (l + 1)) (hcr : cr < htCarryT (l + 1))
    (hub : UBAt s l tr lf cr mu) (hup : UpAt s l mu)
    (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0) (hmlo : (s.getReg .x2).toNat ≤ m.toNat) (hmhi : m.toNat + 128 ≤ MEMORY_BYTES)
    (htab : MsTabAt s tab l) (ht8 : tab.toNat % 8 = 0) (htlo : (s.getReg .x2).toNat ≤ tab.toNat) (hthi : tab.toNat + 8 * msCount l ≤ MEMORY_BYTES)
    (hseed : SkSeedInMem s seed) (hop : opn < htN l)
    (hsp : StackMS s 304) (hsp_hi : VM_HI + 304 ≤ (s.getReg .x2).toNat)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = ADDR_HT_HEAP) (ha3 : s.getReg .x13 = -1#64) (ha4 : s.getReg .x14 = BitVec.ofNat 64 opn)
    (ha5 : s.getReg .x15 = m) (ha6 : s.getReg .x16 = tab) :
    TopRun s (htTreeU fullUP seed l tree opn tr lf cr)
      (nGrps l * GRP_STEPS_TOP + ACTIVE_DELTA_STEPS_TOP + msS l + 780) (fun t r c =>
      Ret s t callerClob (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
        (0x70000, 0x87400), (activeBase l, activeBase (l + 1)),
        (ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * tip0 l), (MS_STATE, RETRY_END), stk s 304]) ∧
      Cost c (TREE_LEAVES_CYC_TOP l + msK l + 780) (trBl l + mTop l) ∧
      ActiveAt t l r.active ∧
      match r.top with
      | none => t.getReg .x10 = 0#64
      | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_HT_HEAP (htShape l) p ∧
          WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) := by
  have hl : l < 4 := by omega
  have hn3 : l ≠ 3 := by omega
  obtain ⟨hs8, hslo, hshi⟩ := hsp
  simp only [MS_TAB_END] at hslo
  have hmb : MEMORY_BYTES = 16777216 := rfl
  have hvm : VM_HI = 0xfe0000 := rfl
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 112 := ⟨(s.getReg .x2).toNat - 112, by omega⟩
  have hx2 : s.getReg .x2 = BitVec.ofNat 64 (F + 112) := by rw [← hF, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hMe : BitVec.ofNat 64 m.toNat = m := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hN := htN_bd hl
  obtain ⟨alo, ahi, _⟩ := TreeT.Live.bounds hl3
  have hng : ∀ i < 1000, BitVec.ofNat 64 i ≠ (-1 : Word) := fun i hi e => by
    have := congrArg BitVec.toNat e; rw [BitVec.toNat_ofNat, show ((-1 : Word)).toNat = 18446744073709551615 from rfl] at this; omega
  have C : TreeT.Live.TreeCtx s F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) seed := by
    refine ⟨hl, by omega, by omega, by omega, hm8, by omega, hmhi, Or.inr rfl, ?_, hseed, hng, fun g hg => ?_, hl3, hop, rfl⟩
    · rw [← hMe] at hm
      exact ⟨(congrArg s.getMem (BitVec.add_zero _).symm).trans (hm.get hl (i := 0) (by decide)), hm.get hl (i := 1) (by decide),
        hm.get hl (i := 3) (by decide), hm.get hl (i := 4) (by decide), hm.get hl (i := 13) (by decide), hm.get hl (i := 14) (by decide)⟩
    · intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, show (rv64_divu (-1) 12#64).toNat = 1537228672809129301 from rfl] at this; omega
  have leafStep : ∀ (co : List Nat) (cb : Word), (cb = coefBufA ∨ cb = coefBufB) →
      ∀ (i : Nat) (xs : List (List Node × Active)) (u : MachineState), i < htN l →
      TreeT.Live.LeavesInv F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) s i xs u →
      u.pc = entSG.ht_tree + 0x84#64 → u.getReg .x23 = cb → CoefAt u cb co →
      TopRun u (htLeafM l tree i co (some opn == some i))
        ((HTLEAF_STEPS_HYB + 336) + if decide (opn = i) then ACTIVE_DELTA_STEPS_TOP else 0) (fun v a c =>
        v.pc = entSG.ht_tree + (if i + 1 < htN l then 0x50#64 else 0x118#64) ∧
        TreeT.Live.LeavesInv F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) s (i + 1) (xs ++ [a]) v ∧
        v.getReg .x23 = cb ∧ CoefAt v cb co ∧
        Cost c ((HTLEAF_CYC_HYB l + 336) + if decide (opn = i) then ACTIVE_DELTA_CYC_TOP else 0) (htL l * (htW l - 1) + 1)) := by
    intro co cb hcb i xs u hi Iu hpcu h23 hco
    have S1 := (C.still Iu.mem).1
    obtain ⟨t1, a1, p1, r1, m1⟩ := trD_cold u hpcu Iu.regs
    rw [if_neg (C.hpr i (by omega))] at p1
    obtain ⟨t2, a2, p2, r2, m2, x13⟩ := trF_cold t1 p1 (Iu.regs.keep r1 (by decide))
    have mk : ∀ {v : MachineState}, (∀ a, v.getMem a = u.getMem a) → MetaR v m.toNat l := fun hv =>
      ⟨(hv _).trans S1.m0, (hv _).trans S1.m8, (hv _).trans S1.m24, (hv _).trans S1.m32, (hv _).trans S1.m104, (hv _).trans S1.m112⟩
    have M3 : ∀ a, t2.getMem a = u.getMem a := fun a => (m2 a).trans (m1 a)
    have R3 : RegsPreserved [.x13] u t2 := r1.trans r2 (by decide) (fun _ h => h)
    have eq : BitVec.ofNat 64 i = BitVec.ofNat 64 opn ↔ opn = i :=
      ⟨fun h => by have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega, fun h => by rw [h]⟩
    rw [if_congr eq rfl rfl] at p2
    obtain ⟨t3, k3, hk3, a3, p3, r3, m3, y13⟩ : ∃ t3 k3, k3 ≤ 1 ∧ ColdSteps t2 k3 k3 t3 ∧
        t3.pc = entSG.ht_tree + 0xac#64 ∧ RegsPreserved [.x13] t2 t3 ∧ (∀ b, t3.getMem b = t2.getMem b) ∧
        t3.getReg .x13 = (if opn = i then BitVec.ofNat 64 (slotA (1 + htChainOff l)) else 0#64) := by
      split_ifs at p2 ⊢ with h
      · obtain ⟨v, a, p, r, m, x⟩ := trG_cold t2 p2 (Iu.regs.keep R3 (by decide)) (mk M3) C.M8 (by omega) C.Mhi
        exact ⟨v, 1, le_rfl, a, p, r, m, x⟩
      · exact ⟨_, 0, by decide, PSteps.refl _, p2, fun _ _ => rfl, fun _ => rfl, x13⟩
    have M3' : ∀ a, t3.getMem a = u.getMem a := fun a => (m3 a).trans (M3 a)
    have R3' := R3.trans r3 (c := [.x13]) (fun _ h => h) (fun _ h => h)
    obtain ⟨t4, a4, p4, r4, m4, x10, x11, x12, x14, x15, x16⟩ := trH_cold t3 p3 (Iu.regs.keep R3' (by decide)) (mk M3') hl C.M8 (by omega) C.Mhi
    obtain ⟨t5, a5, p5, ra5, r5, m5⟩ := call_step_cold treeAt_SG.ht_tree_c1 (sgTree_cold_lo 50 (by decide)) t4 p4
    have M5 : ∀ a, t5.getMem a = u.getMem a := fun a => (m5 a).trans ((m4 a).trans (M3' a))
    have R5 : RegsPreserved callerClob u t5 := (R3'.trans r4 (c := callerClob) (by decide) (by decide)).trans r5 (fun _ h => h) (by decide)
    have k5 : ∀ r ≠ Reg.x1, t5.getReg r = t4.getReg r := fun r hr => r5 r (by simpa using hr)
    have sp5 : (t5.getReg .x2).toNat = F := by rw [(Iu.regs.keep R5 (by decide)).r2, BitVec.toNat_ofNat]; omega
    have co5 := coef_keep (rs := []) (fun a _ => M5 a) hco (cbuf hcb) (by simp)
    have spMS : StackMS t5 160 := by unfold StackMS MS_TAB_END; rw [sp5]; exact ⟨C.F8, by omega, by omega⟩
    have y := (k5 _ (by decide : Reg.x13 ≠ .x1)).trans ((r4 _ (by decide)).trans y13)
    have z := (k5 _ (by decide : Reg.x16 ≠ .x1)).trans (x16.trans ((R3' _ (by decide)).trans h23))
    have pre := (((a1.trans a2).trans a3).trans a4).trans a5
    have hget : TopRun u (htLeafM l tree i co (some opn == some i))
        ((HTLEAF_STEPS_HYB + 252) + if decide (opn = i) then ACTIVE_DELTA_STEPS_TOP else 0) (fun t6 a c =>
        t6.pc = entSG.ht_tree + 0xcc#64 ∧ staged t6 i a.1 ∧ RegsPreserved callerClob u t6 ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96 * i, 0x70000 + 96 * i + 96), (activeBase l, activeBase (l + 1)), (F - 160, F)] u t6 ∧
        (∀ x ∈ a.1, InChain x) ∧ (if opn < i + 1 then ActiveAt t6 l ((xs ++ [a]).flatMap Prod.snd) else (xs ++ [a]).flatMap Prod.snd = []) ∧
        Cost c ((HTLEAF_CYC_HYB l + 252) + if decide (opn = i) then ACTIVE_DELTA_CYC_TOP else 0) (htL l * (htW l - 1))) := by
      simp only [List.flatMap_append, List.flatMap_singleton]
      by_cases h : opn = i
      · rw [if_pos h] at y
        simp only [h, decide_true, ↓reduceIte, beq_self_eq_true, if_pos (show i < i + 1 by omega)]
        have run := htLeaf_active_top t5 p5 l tree i co cb hl3 hi (cbuf hcb) co5 spMS (by rw [sp5]; omega)
          ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
          y ((k5 _ (by decide)).trans x14) ((k5 _ (by decide)).trans x15) z
        refine (TopRun.steps_then pre run).conseq (by unfold HTLEAF_ACTIVE_STEPS_HYB HTLEAF_STEPS_HYB ACTIVE_DELTA_STEPS_TOP; omega) ?_
        rintro t6 a c ⟨c0, c1, _, hc0c, hc0b, _, ⟨⟨q1, q2, q3⟩, q4, q5, q6, ⟨q7a, q7b⟩⟩, _, rfl⟩ _
        refine ⟨by rw [q1, ra5, BitVec.add_assoc]; rfl, q4, R5.trans q2 (fun _ h => h) (fun _ h => h),
          fun b hb => by rw [q3 b (by rwa [stk, sp5]), M5], q5, ?_, ?_⟩
        · have tr := Iu.trace; rw [if_neg (by omega)] at tr; rwa [tr, List.nil_append]
        · simp only [Cost, ExecCost.add, hc0b, HTLEAF_ACTIVE_CYC_HYB, HTLEAF_CYC_HYB, ACTIVE_DELTA_CYC_TOP, Nat.zero_add] at *
          split_ifs <;> exact ⟨by omega, q7b⟩
      · rw [if_neg h] at y
        simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr (show some opn ≠ some i by simpa)]
        have run := htLeaf_top t5 p5 l tree i co cb hl3 hi (cbuf hcb) co5 spMS.ok (by rw [sp5]; omega)
          ((k5 _ (by decide)).trans x10) ((k5 _ (by decide)).trans x11) ((k5 _ (by decide)).trans x12)
          y ((k5 _ (by decide)).trans x14) ((k5 _ (by decide)).trans x15) z
        refine (TopRun.steps_then pre run).conseq (by omega) ?_
        rintro t6 a c ⟨c0, c1, _, hc0c, hc0b, _, ⟨⟨q1, q2, q3⟩, q4, q5, q6, ⟨q7a, q7b⟩⟩, _, rfl⟩ _
        rw [stk, sp5] at q3
        refine ⟨by rw [q1, ra5, BitVec.add_assoc]; rfl, q4, R5.trans q2 (fun _ h => h) (fun _ h => h),
          fun b hb => by rw [q3 b (by rngs at hb ⊢; omega), M5], q5, ?_, ?_⟩
        · rw [q6, List.append_nil]; have tr := Iu.trace
          split_ifs at tr ⊢ <;> first | omega | assumption | exact TreeT.Live.preserve hl3 tr (fun b lo hi => (q3 b (by rngs; omega)).trans (M5 b))
        · simp only [Cost, ExecCost.add, hc0b, Nat.zero_add] at *; exact ⟨by omega, q7b⟩
    refine (hget.then_steps_var (M := 4) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t6 a c ⟨p6, v6, R6, m6, lt6, tr6, c6⟩ _
    have mem1 : MemEqOutside (TreeT.Live.treeW F l) s t6 := fun b hb => by
      rw [m6 b (by simp only [TreeT.Live.treeW] at hb; rngs at hb ⊢; omega), Iu.mem b hb]
    obtain ⟨t7, a7, p7, r7, m7⟩ := trR_cold t6 p6
    obtain ⟨t8, a8, p8, r8, m8, z22⟩ := trS_cold t7 p7 ((Iu.regs.keep R6 (by decide)).keep r7 (by decide))
      (C.still (fun b hb => (m7 b).trans (mem1 b hb))).1 C.M8 (by omega) C.Mhi (by omega) hN
    have R8 : RegsPreserved (.x22 :: callerClob) u t8 :=
      (R6.trans r7 (c := callerClob) (fun _ h => h) (by decide)).trans r8 (fun _ h => List.mem_cons_of_mem _ h) (by decide)
    have M8 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0), (0x70000 + 96 * i, 0x70000 + 96 * i + 96), (activeBase l, activeBase (l + 1)), (F - 160, F)] u t8 :=
      fun b hb => (m8 b).trans ((m7 b).trans (m6 b hb))
    have hlen := Iu.len
    refine ⟨4, 4, t8, le_rfl, a7.trans a8, fun hk hc2 hkle hcle => ⟨p8, ?_, (R8 _ (by decide)).trans h23, ?_, ?_⟩⟩
    · refine ⟨⟨(R8 _ (by decide)).trans Iu.regs.r2, (R8 _ (by decide)).trans Iu.regs.r8, (R8 _ (by decide)).trans Iu.regs.r9,
        (R8 _ (by decide)).trans Iu.regs.r18, (R8 _ (by decide)).trans Iu.regs.r19, (R8 _ (by decide)).trans Iu.regs.r20,
        (R8 _ (by decide)).trans Iu.regs.r21, z22⟩,
        Iu.keep.trans R8 (fun _ h => h) (by decide), fun b hb => (m8 b).trans ((m7 b).trans (mem1 b hb)),
        fun p hp => by have h104 : p.2 ≤ 80 := (by revert p; decide); rw [M8 _ (by rngs; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact Iu.saved p hp,
        by rw [M8 _ (by rngs; natw; omega)]; exact Iu.tab, by simp [hlen], fun j hj => ?_, ?_⟩
      · rw [getD_snoc _ _ _ _ (by omega), hlen]
        split_ifs with h
        · obtain ⟨⟨size, mem⟩, lt⟩ := Iu.nodes j h
          refine ⟨⟨size, fun k hk => ?_⟩, lt⟩
          have a0 : 0x70000 + 96 * j + 32 * k < 2 ^ 64 := by omega
          have a8' : 458752 + 96 * j + 32 * k + 8 < 18446744073709551616 := by omega
          have a16' : 458752 + 96 * j + 32 * k + 16 < 18446744073709551616 := by omega
          refine (mem k hk).of_memEqOutside M8 ?_ ?_ ?_ <;> rngs <;> natw <;>
            simp only [Nat.mod_eq_of_lt (show 458752 + 96 * j + 32 * k < 18446744073709551616 from a0), Nat.mod_eq_of_lt a8', Nat.mod_eq_of_lt a16'] <;> omega
        · obtain rfl : j = i := by omega
          refine ⟨⟨v6.1, fun k hk => ?_⟩, lt6⟩
          obtain ⟨e0, e8, e16⟩ := v6.2 k hk
          exact ⟨(m8 _).trans ((m7 _).trans e0), (m8 _).trans ((m7 _).trans e8), (m8 _).trans ((m7 _).trans e16)⟩
      · split_ifs at tr6 ⊢
        · exact TreeT.Live.preserve hl3 tr6 (fun b _ _ => (m8 b).trans (m7 b))
        · exact tr6
    · have hcl := hco.len
      have hbn : cb.toNat = 0x5c00 ∨ cb.toNat = 0x6000 := by rcases hcb with rfl | rfl <;> decide
      exact coef_keep M8 hco (cbuf hcb) (by rngs; omega)
    · obtain ⟨c6a, c6b⟩ := c6; simp only [Cost, ExecCost.add, Nat.add_zero] at *; exact ⟨by omega, by omega⟩
  have groupHead : ∀ (g : Nat) (xs : List (List Node × Active)) (u : MachineState), 12 * g < htN l →
      TreeT.Live.LeavesInv F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) s (12 * g) xs u →
      u.pc = entSG.ht_tree + 0x50#64 →
      TopRun u (coefsM seed l tree g) GRP_HEAD_STEPS_TOP (fun v co c =>
        v.pc = entSG.ht_tree + 0x84#64 ∧
        TreeT.Live.LeavesInv F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) s (12 * g) xs v ∧
        (∃ cb, (cb = coefBufA ∨ cb = coefBufB) ∧ v.getReg .x23 = cb ∧ CoefAt v cb co) ∧ Cost c GRP_HEAD_CYC_TOP 13) := by
    intro g xs u hg Iu hpcu
    have keepI : ∀ v : MachineState, RegsPreserved (.x23 :: callerClob) u v →
        MemEqOutside [(0x1000, 0x1040), (0x4000, 0x41a0), (0x5c00, 0x5f28), (F - 160, F)] u v →
        TreeT.Live.LeavesInv F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) s (12 * g) xs v := by
      intro v hr hm
      have K : ∀ b : Word, (0x19c0 ≤ b.toNat ∧ b.toNat < 0x4000 ∨ 0x5f28 ≤ b.toNat) → (b.toNat < F - 160 ∨ F ≤ b.toNat) → v.getMem b = u.getMem b :=
        fun b h1 h2 => hm b (by rngs; omega)
      refine ⟨Iu.regs.keep hr (by decide), Iu.keep.trans hr (fun _ h => h) (by decide), fun b hb => ?_,
        fun p hp => by have h104 : p.2 ≤ 80 := (by revert p; decide); rw [K _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact Iu.saved p hp,
        by rw [K _ (by natw; omega) (by natw; omega)]; exact Iu.tab, Iu.len, fun j hj => ?_, ?_⟩
      · have hb'' := hb; simp only [TreeT.Live.treeW] at hb''; rngs at hb''; rw [hm b (by rngs; omega), Iu.mem b hb]
      · obtain ⟨⟨size, mem⟩, lt⟩ := Iu.nodes j hj
        refine ⟨⟨size, fun k hk => ?_⟩, lt⟩
        obtain ⟨e0, e8, e16⟩ := mem k hk
        have a0 : 0x70000 + 96 * j + 32 * k < 2 ^ 64 := by omega
        have a8' : 458752 + 96 * j + 32 * k + 8 < 18446744073709551616 := by omega
        have a16' : 458752 + 96 * j + 32 * k + 16 < 18446744073709551616 := by omega
        refine ⟨?_, ?_, ?_⟩ <;>
          rw [K _ (by natw; simp only [Nat.mod_eq_of_lt (show 458752 + 96 * j + 32 * k < 18446744073709551616 from a0), Nat.mod_eq_of_lt a8', Nat.mod_eq_of_lt a16']; omega)
                  (by natw; simp only [Nat.mod_eq_of_lt (show 458752 + 96 * j + 32 * k < 18446744073709551616 from a0), Nat.mod_eq_of_lt a8', Nat.mod_eq_of_lt a16']; omega)] <;> assumption
      · have tr := Iu.trace
        split_ifs at tr ⊢
        · exact TreeT.Live.preserve hl3 tr (fun b lo hi => K b (by omega) (by omega))
        · exact tr
    obtain ⟨t1, a1, p1, r1, x6, m1⟩ := trA_cold u hpcu Iu.regs (by omega)
    rw [if_pos (by omega)] at p1
    obtain ⟨t2, a2, p2, r2, m2, x12, x23⟩ := trB_cold t1 p1 (Iu.regs.keep r1 (by decide)) (by omega) x6
    rw [Nat.mul_div_cancel_left _ (by decide)] at p2 x12
    have R12 : RegsPreserved (.x23 :: callerClob) u t2 := r1.trans r2 (by decide) (by decide)
    have M2 : ∀ b, t2.getMem b = u.getMem b := fun b => (m2 b).trans (m1 b)
    have I2 := keepI t2 R12 (fun b _ => M2 b)
    rw [if_neg (C.hprg g (by omega))] at p2
    obtain ⟨t3, a3, p3, r3, m3, x10, x11, x13, x14, y23⟩ := trC_cold t2 p2 I2.regs (C.still I2.mem).1 C.M8 (by omega) C.Mhi x23
    obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step_cold treeAt_SG.ht_tree_c0 (sgTree_cold_lo 32 (by decide)) t3 p3
    have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
    have R4 : RegsPreserved (.x23 :: callerClob) u t4 := (R12.trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
    have M4 : ∀ b, t4.getMem b = u.getMem b := fun b => (m4 b).trans ((m3 b).trans (M2 b))
    have I4 := keepI t4 R4 (fun b _ => M4 b)
    have sp4 : (t4.getReg .x2).toNat = F := by rw [I4.regs.r2, BitVec.toNat_ofNat]; omega
    have run := coefs_top t4 p4 seed l tree g coefBufA hl (by unfold nGrps; omega) (Or.inl rfl)
      ⟨by rw [sp4]; exact C.F8, by rw [sp4]; omega, by rw [sp4]; omega⟩ (Or.inr (by rw [sp4]; omega))
      (C.still I4.mem).2 ((k4 _ (by decide)).trans x10) ((k4 _ (by decide)).trans x11)
      ((k4 _ (by decide)).trans ((r3 _ (by decide)).trans x12)) ((k4 _ (by decide)).trans x13) ((k4 _ (by decide)).trans x14)
    refine (TopRun.steps_then (((a1.trans a2).trans a3).trans a4) run).conseq (by unfold GRP_HEAD_STEPS_TOP COEFS_STEPS_TOP; decide) ?_
    rintro v co c ⟨c0, c1, _, hc0c, hc0b, _, ⟨⟨q1, q2, q3⟩, q4, _, ⟨q6a, q6b⟩⟩, _, rfl⟩ _
    refine ⟨by rw [q1, ra4, BitVec.add_assoc]; rfl, keepI v (R4.trans q2 (fun _ h => h) (fun _ h => List.mem_cons_of_mem _ h)) (fun b hb => ?_),
      ⟨_, Or.inl rfl, (q2 _ (by decide)).trans ((k4 _ (by decide)).trans y23), q4⟩, ?_⟩
    · rw [q3 b, M4]; rngs at hb ⊢; rw [stk, sp4, show coefBufA.toNat = 0x5c00 from rfl]; omega
    · simp only [Cost, ExecCost.add, hc0b, GRP_HEAD_CYC_TOP, COEFS_CYC_TOP, Nat.zero_add] at *; exact ⟨by omega, q6b⟩
  have groupStep : ∀ (g : Nat) (xs : List (List Node × Active)) (u : MachineState), 12 * g < htN l →
      TreeT.Live.LeavesInv F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) s (12 * g) xs u →
      u.pc = entSG.ht_tree + 0x50#64 →
      TopRun u (coefsM seed l tree g >>= fun co => seqM (fun j => htLeafM l tree (12 * g + j) co (some opn == some (12 * g + j))) (grpLeaves l g) 0)
        (GRP_STEPS_TOP + if decide (opn / 12 = g) then ACTIVE_DELTA_STEPS_TOP else 0) (fun v ys c =>
        v.pc = entSG.ht_tree + (if 12 * g + grpLeaves l g < htN l then 0x50#64 else 0x118#64) ∧
        TreeT.Live.LeavesInv F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) s (12 * g + grpLeaves l g) (xs ++ ys) v ∧
        Cost c ((GRP_HEAD_CYC_TOP + grpLeaves l g * (HTLEAF_CYC_HYB l + 402)) + if decide (opn / 12 = g) then ACTIVE_DELTA_CYC_TOP else 0) (12 * (htL l * (htW l - 1) + 1) + 13)) := by
    intro g xs u hg Iu hpcu
    have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
    have hpb : (List.range (grpLeaves l g)).any (fun k => decide (opn = 12 * g + (0 + k))) = true → opn / 12 = g := by
      intro h; rw [List.any_eq_true] at h; obtain ⟨k, hk, hok⟩ := h
      rw [List.mem_range] at hk; rw [decide_eq_true_eq] at hok; omega
    refine ((groupHead g xs u hg Iu hpcu).bind_flat
      (m₂ := 12 * (HTLEAF_STEPS_HYB + 400) + if decide (opn / 12 = g) then ACTIVE_DELTA_STEPS_TOP else 0) ?_).conseq
      (by unfold GRP_STEPS_TOP GRP_HEAD_STEPS_TOP HTLEAF_STEPS_HYB; split_ifs <;> omega) (fun _ _ _ h _ => h)
    rintro t1 co c1 ⟨p1, I1, ⟨cb, hcb, h23, hco⟩, hc1⟩ _
    have loop := top_seqM_run_ex1 (f := fun j => htLeafM l tree (12 * g + j) co (some opn == some (12 * g + j))) (n := grpLeaves l g)
      (m := HTLEAF_STEPS_HYB + 400) (dm := ACTIVE_DELTA_STEPS_TOP) (K := HTLEAF_CYC_HYB l + 402) (dK := ACTIVE_DELTA_CYC_TOP)
      (B := htL l * (htW l - 1) + 1) (fun j => decide (opn = 12 * g + j))
      (fun j1 j2 h1 h2 => by rw [decide_eq_true_eq] at h1 h2; omega)
      (I := fun j ys v => v.pc = entSG.ht_tree + (if j < grpLeaves l g then 0x84#64 else if 12 * g + j < htN l then 0x50#64 else 0x118#64) ∧
        TreeT.Live.LeavesInv F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) s (12 * g + j) (xs ++ ys) v ∧
        v.getReg .x23 = cb ∧ CoefAt v cb co) ?_
      (grpLeaves l g) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rwa [List.append_nil], h23, hco⟩
    · have hb1 : grpLeaves l g * (HTLEAF_STEPS_HYB + 400) ≤ 12 * (HTLEAF_STEPS_HYB + 400) := Nat.mul_le_mul_right _ (by omega)
      refine loop.conseq (by cases h : (List.range (grpLeaves l g)).any (fun k => decide (opn = 12 * g + (0 + k))) with
          | false => simp; omega
          | true => have := hpb h; simp [this]; omega) ?_
      rintro v ys c ⟨⟨q1, q2, _, _⟩, hc⟩ _
      rw [Nat.zero_add, if_neg (by omega)] at q1
      have hb3 : grpLeaves l g * (htL l * (htW l - 1) + 1) ≤ 12 * (htL l * (htW l - 1) + 1) := Nat.mul_le_mul_right _ (by omega)
      refine ⟨q1, by simpa using q2, cost_mono (cost_add hc1 hc) ?_ (by omega)⟩
      cases h : (List.range (grpLeaves l g)).any (fun k => decide (opn = 12 * g + (0 + k))) with
      | false => split_ifs <;> simp at * <;> omega
      | true => have := hpb h; simp [this] at *; omega
    · rintro j ys v hj ⟨q1, q2, q3, q4⟩
      rw [if_pos hj] at q1
      refine ((leafStep co cb hcb (12 * g + j) (xs ++ ys) v (by omega) q2 q1 q3 q4).then_steps_var (M := 3) ?_).conseq
        (by split_ifs <;> omega) (fun _ _ _ h _ => h)
      rintro w a c ⟨e1, e2, e3, e4, e5⟩ _
      rw [List.append_assoc] at e2
      by_cases hj' : j + 1 < grpLeaves l g
      · rw [if_pos (by omega)] at e1
        obtain ⟨z, b1, b2, b3, _, b4⟩ := trA_cold w e1 e2.regs (by omega)
        rw [if_neg (by omega)] at b2
        refine ⟨3, 6, z, le_rfl, b1, fun hk hc2 hkle hcle => ⟨⟨by rw [b2, if_pos hj'], ?_, (b3 _ (by decide)).trans e3,
          coef_keep (rs := []) (fun a _ => b4 a) e4 (cbuf hcb) (by simp)⟩, ?_⟩⟩
        · have nk : ∀ {a : Word} {nd : Node}, NodeAt w a nd → NodeAt z a nd := fun h => ⟨(b4 _).trans h.1, (b4 _).trans h.2.1, (b4 _).trans h.2.2⟩
          refine ⟨e2.regs.keep b3 (by decide), e2.keep.trans b3 (fun _ h => h) (by decide), fun b hb => (b4 b).trans (e2.mem b hb),
            fun p hp => (b4 _).trans (e2.saved p hp), (b4 _).trans e2.tab, e2.len,
            fun j hj => ⟨⟨(e2.nodes j hj).1.1, fun k hk => nk ((e2.nodes j hj).1.2 k hk)⟩, (e2.nodes j hj).2⟩, ?_⟩
          have tr := e2.trace; rw [show 12 * g + (j + 1) = 12 * g + j + 1 by omega]; split_ifs at tr ⊢; exact TreeT.Live.preserve hl3 tr (fun b _ _ => b4 b); exact tr
        · obtain ⟨e5a, e5b⟩ := e5; simp only [Cost, ExecCost.add, Nat.add_zero] at *; split_ifs at e5a ⊢ <;> exact ⟨by omega, e5b⟩
      · refine ⟨0, 0, w, by decide, PSteps.refl _, fun hk hc2 hkle hcle => ⟨⟨by rw [e1, if_neg hj']; rfl, e2, e3, e4⟩, ?_⟩⟩
        obtain ⟨e5a, e5b⟩ := e5; simp only [Cost, ExecCost.add, Nat.add_zero] at *; split_ifs at e5a ⊢ <;> exact ⟨by omega, e5b⟩
  obtain ⟨t1, a1, p1, r1, m1, R1, S1, z1⟩ := trP_cold s hpc hx2 (by omega) (by omega) C.Fhi ha0 ha1 (by exact ha2) ha3 ha4 (ha5.trans hMe.symm)
  have I1 : TreeT.Live.LeavesInv F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) s 0 [] t1 :=
    ⟨R1, r1, fun b hb => m1 b (by simp only [TreeT.Live.treeW] at hb; rngs at hb ⊢; omega), S1, z1, rfl, fun j hj => absurd hj (by omega), rfl⟩
  let collect := fun gs : List (List (List Node × Active)) => (gs.flatten.map Prod.fst, gs.flatten.flatMap Prod.snd)
  have eL : htLeavesM seed l tree (some opn) = collect <$> seqM (fun g => coefsM seed l tree g >>= fun co =>
      seqM (fun j => htLeafM l tree (12 * g + j) co (some opn == some (12 * g + j))) (grpLeaves l g) 0) (nGrps l) 0 := by
    rw [map_eq_bind_pure_comp]; rfl
  have hN0 : 0 < htN l := by rcases layer_cases hl with h | h | h | h <;> rw [h] <;> decide
  have hgn : nGrps l = (htN l + 11) / 12 := rfl
  have hlast : 1 ≤ nGrps l ∧ grpLeaves l (nGrps l - 1) = 8 ∧ 12 * (nGrps l - 1) + 8 = htN l := by
    interval_cases l <;> decide
  let grpF := fun g => coefsM seed l tree g >>= fun co =>
      seqM (fun j => htLeafM l tree (12 * g + j) co (some opn == some (12 * g + j))) (grpLeaves l g) 0
  have hleavesPre := top_seqM_run_ex1 (n := nGrps l - 1) (m := GRP_STEPS_TOP) (dm := ACTIVE_DELTA_STEPS_TOP)
    (K := GRP_CYC_TOP l) (dK := ACTIVE_DELTA_CYC_TOP) (B := 12 * (htL l * (htW l - 1) + 1) + 13)
    (fun g => decide (opn / 12 = g)) (fun g1 g2 h1 h2 => by rw [decide_eq_true_eq] at h1 h2; omega)
    (f := grpF)
    (I := fun g xss u => u.pc = entSG.ht_tree + (if 12 * g < htN l then 0x50#64 else 0x118#64) ∧
      TreeT.Live.LeavesInv F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) s (min (12 * g) (htN l)) xss.flatten u)
    (fun g xss u hg ⟨q1, q2⟩ => by
      have hgl : grpLeaves l g = min 12 (htN l - 12 * g) := rfl
      rw [if_pos (by omega)] at q1; rw [Nat.min_eq_left (by omega)] at q2
      refine (groupStep g _ u (by omega) q2 q1).conseq le_rfl ?_
      rintro v ys c ⟨e1, e2, e3⟩ _
      have hgle : grpLeaves l g ≤ 12 := by omega
      refine ⟨⟨?_, ?_⟩, cost_mono e3 (by unfold GRP_CYC_TOP; have := Nat.mul_le_mul_right (HTLEAF_CYC_HYB l + 402) hgle; omega) le_rfl⟩
      · rw [e1]; by_cases h : 12 * g + grpLeaves l g < htN l
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      · rw [List.flatten_append, List.flatten_singleton, show min (12 * (g + 1)) (htN l) = 12 * g + grpLeaves l g by omega]; exact e2)
    (nGrps l - 1) 0 [] t1 (by omega) ⟨by rw [p1, if_pos (by omega)], by rw [Nat.mul_zero, Nat.zero_min]; exact I1⟩
  have hleavesLoop : TopRun t1 (seqM grpF (nGrps l) 0)
      (nGrps l * GRP_STEPS_TOP + ACTIVE_DELTA_STEPS_TOP)
      (fun u xss c => u.pc = entSG.ht_tree + 0x118#64 ∧
        TreeT.Live.LeavesInv F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) s (htN l) xss.flatten u ∧
        Cost c (TREE_LEAVES_CYC_TOP l) (nGrps l * (12 * (htL l * (htW l - 1) + 1) + 13))) := by
    rw [show nGrps l = (nGrps l - 1) + 1 by omega, seqM_snoc, Nat.zero_add]
    have hdisj : (List.range (nGrps l - 1)).any (fun k => decide (opn / 12 = 0 + k)) = true → opn / 12 ≠ nGrps l - 1 := by
      intro h; rw [List.any_eq_true] at h; obtain ⟨k, hk, hok⟩ := h
      rw [List.mem_range] at hk; rw [decide_eq_true_eq] at hok; omega
    refine (hleavesPre.bind (m₂ := GRP_STEPS_TOP + if decide (opn / 12 = nGrps l - 1) then ACTIVE_DELTA_STEPS_TOP else 0)
      (ideal₂ := fun xss => do let y ← grpF (nGrps l - 1); pure (xss ++ [y]))
      (P₂ := fun _ xss _ v xss' c2 => v.pc = entSG.ht_tree + 0x118#64 ∧
        TreeT.Live.LeavesInv F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) s (htN l) xss'.flatten v ∧
        Cost c2 ((GRP_HEAD_CYC_TOP + 8 * (HTLEAF_CYC_HYB l + 402)) + if decide (opn / 12 = nGrps l - 1) then ACTIVE_DELTA_CYC_TOP else 0)
          (12 * (htL l * (htW l - 1) + 1) + 13)) ?_).conseq
      (m₂ := (nGrps l - 1 + 1) * GRP_STEPS_TOP + ACTIVE_DELTA_STEPS_TOP)
      (by
        cases h : (List.range (nGrps l - 1)).any (fun k => decide (opn / 12 = 0 + k)) with
        | false => simp [Nat.succ_mul]; split_ifs <;> omega
        | true => have hne := hdisj h; simp [hne, Nat.succ_mul]; omega) ?_
    · rintro u xss c1 ⟨⟨q1, q2⟩, _⟩ _
      rw [Nat.zero_add] at q1 q2
      rw [if_pos (by omega)] at q1; rw [Nat.min_eq_left (by omega), List.nil_append] at q2
      have hmap := (groupStep (nGrps l - 1) xss.flatten u (by omega) q2 q1).map (fun y => xss ++ [y])
      simp only [map_eq_bind_pure_comp, Function.comp_def] at hmap
      refine hmap.conseq le_rfl ?_
      rintro v xss' c2 ⟨y, ⟨e1, e2, e3⟩, rfl⟩ _
      simp only [hlast.2.1, hlast.2.2, lt_irrefl, ↓reduceIte] at e1 e2 e3
      exact ⟨e1, by rwa [List.flatten_append, List.flatten_singleton], e3⟩
    · rintro v xss' c ⟨u, xss, c1, c2, ⟨_, hc1⟩, _, ⟨e1, e2, hc2⟩, _, rfl⟩ _
      refine ⟨e1, e2, cost_mono (cost_add hc1 hc2) ?_ (by rw [Nat.add_mul, Nat.one_mul])⟩
      unfold TREE_LEAVES_CYC_TOP
      cases h : (List.range (nGrps l - 1)).any (fun k => decide (opn / 12 = 0 + k)) with
      | false => simp; split_ifs <;> omega
      | true => have hne := hdisj h; simp [hne]; omega
  have hleaves : TopRun t1 (collect <$> seqM grpF (nGrps l) 0)
      (nGrps l * GRP_STEPS_TOP + ACTIVE_DELTA_STEPS_TOP)
      (fun u ys c => u.pc = entSG.ht_tree + 0x118#64 ∧
        (∃ xs, TreeT.Live.LeavesInv F l tree 0x100000 m.toNat opn (-1) (BitVec.ofNat 64 opn) s (htN l) xs u ∧
          ys.1 = xs.map Prod.fst ∧ ActiveAt u l ys.2) ∧
        Cost c (TREE_LEAVES_CYC_TOP l) (nGrps l * (12 * (htL l * (htW l - 1) + 1) + 13))) :=
    (hleavesLoop.map collect).conseq le_rfl (fun u ys c ⟨xss, ⟨q1, q2, q3⟩, hys⟩ _ => by
      have htr := q2.trace; rw [if_pos hop] at htr
      exact ⟨q1, ⟨xss.flatten, q2, by rw [hys], by rw [hys]; exact htr⟩, q3⟩)
  unfold htTreeU
  rw [eL]
  have hmid : TopRun t1 (do
      let lv ← collect <$> seqM grpF (nGrps l) 0
      let top ← fullUP (upCtx (htCtx l tree lv.1) (htHeight l) (l + 1) tr lf) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)
      pure (⟨lv.2, top⟩ : TreeU))
      ((nGrps l * GRP_STEPS_TOP + ACTIVE_DELTA_STEPS_TOP) + (84 + msS l + 273))
      (fun t r c =>
        Ret s t callerClob (uMem ++ [(0x1600, 0x1780), (0x3600, 0x38d0), (0x4000, 0x41a0), (0x5c00, 0x5f28),
          (0x70000, 0x87400), (activeBase l, activeBase (l + 1)),
          (ADDR_HT_HEAP.toNat + 64, ADDR_HT_HEAP.toNat + 64 * tip0 l), (MS_STATE, RETRY_END), stk s 304]) ∧
        Cost c (TREE_LEAVES_CYC_TOP l + msK l + 360) (trBl l + mTop l) ∧
        ActiveAt t l r.active ∧
        match r.top with
        | none => t.getReg .x10 = 0#64
        | some (p, a) => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_HT_HEAP (htShape l) p ∧
            WDigs t ((decodeHWotsTarget (l + 1) cr a).getD []) (htL (l + 1))) := by
    refine hleaves.bind_flat (m₂ := 84 + msS l + 273) ?_
    rintro t2 lv c2 ⟨p2, ⟨xs, I2, hnds, act⟩, hc2⟩ _
    obtain ⟨t3, a3, p3, r3, m3, x10, x11, x12⟩ := trT_cold t2 p2 I2.regs C.F8 (by omega) C.Fhi
    obtain ⟨t4, a4, p4, ra4, r4, m4⟩ := call_step_cold treeAt_SG.ht_tree_c3
      (by have h := sgTree_cold_hi 6 (by decide); simpa [BitVec.add_assoc] using h) t3 p3
    have M4 : ∀ b, t4.getMem b = t2.getMem b := fun b => (m4 b).trans (m3 b)
    have R4 : RegsPreserved callerClob t2 t4 := r3.trans r4 (by decide) (by decide)
    have k4 : ∀ r ≠ Reg.x1, t4.getReg r = t3.getReg r := fun r hr => r4 r (by simpa using hr)
    have sp4 : t4.getReg .x2 = BitVec.ofNat 64 F := (R4 _ (by decide)).trans I2.regs.r2
    have sp4n : (t4.getReg .x2).toNat = F := by rw [sp4, BitVec.toNat_ofNat]; omega
    have hlen := I2.len
    have ends : EndsAt t4 l lv.1 := by
      have HN : ∀ i < htN l, staged t2 i (lv.1.getD i []) ∧ ∀ x ∈ lv.1.getD i [], InChain x := by
        intro i hi
        rw [hnds, List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact hi), List.getElem_map]
        have h := I2.nodes i hi; rw [List.getD_eq_getElem _ _ (by omega)] at h; exact h
      refine ⟨by rw [hnds, List.length_map, hlen], fun i hi => (HN i hi).1.1, fun i hi => (HN i hi).2, fun i hi j hj => ?_⟩
      obtain ⟨a, b, c⟩ := (HN i hi).1.2 j hj
      exact ⟨(M4 _).trans a, (M4 _).trans b, (M4 _).trans c⟩
    have htab4 : MsTabAt t4 tab l := fun i hi => by
      have hn : (tab + BitVec.ofNat 64 (8 * i)).toNat = tab.toNat + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [M4, I2.mem _ (by simp only [TreeT.Live.treeW]; rngs; rw [hn]; omega)]; exact htab i hi
    have hmu := hup.lo; rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hmu
    have out : ∀ b : Word, (0x4900 ≤ b.toNat ∧ b.toNat < 0x49b8 ∨ 0x10000 ≤ b.toNat ∧ b.toNat < 0x50000 ∨ F + 112 ≤ b.toNat) → t4.getMem b = s.getMem b := fun b hb => by
      rw [M4, I2.mem _ (by simp only [TreeT.Live.treeW]; rngs; omega)]
    have ub : ∀ i < 0xb8, t4.getMem (ubA i) = s.getMem (ubA i) := fun i hi => out _ (by rw [ubA, BitVec.toNat_ofNat]; simp only [ADDR_UB]; omega)
    have hub4 : UBAt t4 l tr lf cr mu := ⟨(ub _ (by decide)).trans hub.hdr, (ub _ (by decide)).trans hub.tree, (ub _ (by decide)).trans hub.z0,
      (ub _ (by decide)).trans hub.z1, (ub _ (by decide)).trans hub.carry, (ub _ (by decide)).trans hub.row,
      (ub _ (by decide)).trans hub.offers, (ub _ (by decide)).trans hub.refused, (ub _ (by decide)).trans hub.state⟩
    have hup4 : UpAt t4 l mu := ⟨fun i hi => (out _ (by have := hup.hi; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans (hup.row i hi),
      hup.al, by rw [sp4n]; omega, hup.hi, fun k hk x hx => by
        have := HtS.dp_addr (l := l + 1) (by omega) hk hx; exact (out _ (by rw [BitVec.toNat_ofNat]; omega)).trans (hup.dp k hk x hx)⟩
    have run := hMs t4 l tree tr lf cr lv.1 mu tab ADDR_HT_HEAP p4 hl3 htr hrt hlf hcr hub4 hup4 htab4 ht8 (by rw [sp4n]; omega) hthi rfl ends
      ⟨by rw [sp4n]; exact C.F8, by rw [sp4n]; simp only [MS_TAB_END]; omega, by rw [sp4n]; omega⟩ (by rw [sp4n]; omega)
      ((k4 _ (by decide)).trans (x10.trans (I2.tab.trans ha6))) ((k4 _ (by decide)).trans x11) ((k4 _ (by decide)).trans x12)
    have run' := (TopRun.steps_then (a3.trans a4) run).map (fun t => (⟨lv.2, t⟩ : TreeU))
    rw [map_eq_bind_pure_comp] at run'
    refine (run'.then_steps_var (M := 13) ?_).conseq (by omega) (fun _ _ _ h _ => h)
    rintro t5 r c5 ⟨top, ⟨c30, c31, _, hc30c, hc30b, _, ⟨⟨p5, r5, m5⟩, hc5, q5⟩, _, rfl⟩, rfl⟩ _
    rw [stk, sp4n] at m5
    obtain ⟨t6, a6, p6, r6, m6, z2, zs⟩ := trX_cold t5 (by rw [p5, ra4, BitVec.add_assoc]; rfl) ((r5 _ (by decide)).trans sp4) C.F8 (by omega) C.Fhi
    have M6 : MemEqOutside (uMem ++ [(0x100000 + 64, 0x100000 + 64 * tip0 l), (MS_STATE, RETRY_END), (F - 192, F)]) t2 t6 :=
      fun b hb => by rw [m6, m5 b hb, M4]
    simp only [uMem, List.cons_append, List.nil_append, ADDR_UB, MS_STATE, RETRY_END] at M6 ⊢
    have htip : tip0 l ≤ 1024 := by interval_cases l <;> decide
    have sv : ∀ p ∈ treeSave, t6.getReg p.1 = s.getReg p.1 := fun p hp => by
      have h104 : p.2 ≤ 80 := by revert p; decide
      rw [zs p hp, ← m6, M6 _ (by rngs; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; exact I2.saved p hp
    refine ⟨13, 13, t6, le_rfl, a6, fun hk6 hc6 hkle hcle => ⟨⟨?_, fun r hr => ?_, fun b hb => ?_⟩, ?_, ?_, ?_⟩⟩
    · rw [p6, sv (.x1, 0) (by decide)]
    · by_cases h2 : r = .x2
      · rw [h2, z2, hx2]
      by_cases hs : r ∈ treeSave.map Prod.fst
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs; exact sv p hp
      · have h1 : ∀ r ∈ treeAll, r ∈ callerClob ∨ r = .x2 ∨ r ∈ treeSave.map Prod.fst := by decide
        have hA : r ∉ treeAll := fun h => (h1 r h).elim hr (fun h => h.elim h2 hs)
        rw [r6 r (by simp only [List.mem_cons, not_or]; exact ⟨h2, hs⟩), r5 r hr, R4 r hr, I2.keep r hA]
    · have hb' := hb; simp only [stk, hF, uMem, List.cons_append, List.nil_append, ADDR_UB, MS_STATE, RETRY_END] at hb'
      rw [show ADDR_HT_HEAP.toNat = 0x100000 from rfl] at hb'
      rngs at hb'
      rw [M6 b (by rngs; omega), I2.mem b (by simp only [TreeT.Live.treeW]; rngs; omega)]
    · obtain ⟨hc2a, hc2b⟩ := hc2; obtain ⟨hc5a, hc5b⟩ := hc5
      simp only [Cost, ExecCost.add, hc30b, Nat.zero_add, Nat.add_zero] at *
      refine ⟨by simp only [Nat.mul_add] at *; omega, by unfold trBl; rw [if_neg hn3]; omega⟩
    · exact TreeT.Live.preserve hl3 act (fun b lo hi => M6 b (by rngs; omega))
    · have x6 : t6.getReg .x10 = t5.getReg .x10 := r6 _ (by decide)
      cases top with
      | none => exact x6.trans q5
      | some pa =>
        obtain ⟨p, a⟩ := pa
        exact ⟨x6.trans q5.1, q5.2.1.congr m6, fun k hk => (m6 _).trans (q5.2.2 k hk)⟩
  refine (TopRun.steps_then a1 hmid).conseq (by omega) ?_
  rintro t r c ⟨c0, c', _, hc0c, hc0b, _, ⟨h1, ⟨hc'a, hc'b⟩, h3, h4⟩, _, rfl⟩ _
  exact ⟨h1, ⟨by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; omega, by simp only [ExecCost.add, hc0b, Nat.zero_add] at *; exact hc'b⟩, h3, h4⟩

end LiveTreeTop

end ShrincsGolfCandidate.S2769.Machine.SgTreeHyb
