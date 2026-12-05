import ShrincsGolfCandidate.Bgs4.Machine.SignAddresses
import ShrincsGolfCandidate.Bgs4.Machine.SignBuildTreePad

/-!
# `S = 2,899 B` `ht_build_tree`: climb, auth, push, merge and the `treehashM` subtree induction (`BuildTreeSub`)

Part 3 of the port of the Wave D `Machine/SignBuildTree.lean`. New against Wave D:
- the merge (`hbt_merge`, `rel 170..230`) is split into `hbtMergeLoad_spec` (pop `TSTACK[h]`, `rel 170..179`),
  `hbtMergeToMHash_spec` (merged-root test `rel 178..181`), `hbtMergeToGo_spec` (`skip_top` test `rel 191..195`)
  and `hbtMerge_spec` (`hbt_mh_go`, the `wireH` hash);
- `hbtSubtree_spec` simulates `Scheme.treehashM` with zero-leaf padding (`htN layer ≤ leaf` → raw answer `0`),
  under the two side conditions that keep the machine off the merged-root store and off `skip_top`:
  `layer ≠ 3 → k < height` and `layer = 3 → target ∉ subtree`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignBuildTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignBase
open ShrincsGolfCandidate.Bgs4.Machine.SignAddresses
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable (calls)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ============================================================================
    SECTION 4: Climb, Auth-Save, Push, Merge, and Post-Order Subtree Induction
    ============================================================================ -/

theorem two_mul_xor_one (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_xor, Nat.testBit_zero]
  | succ i' =>
    have hgt : 1 < 2 ^ (i' + 1) := Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide : 1 < 2)
    rw [Nat.testBit_xor, show Nat.testBit 1 (i' + 1) = false by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hgt],
      Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
    congr 1; omega

theorem two_mul_add_one_xor_one (n : Nat) : (2 * n + 1) ^^^ 1 = 2 * n := by
  rw [← two_mul_xor_one, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem nat_xor_one_ne (n : Nat) : n ^^^ 1 ≠ n := by
  intro h
  have hb := congrArg (fun x => Nat.testBit x 0) h
  rw [Nat.testBit_xor, show Nat.testBit 1 0 = true from rfl] at hb
  cases h0 : Nat.testBit n 0 <;> simp [h0] at hb

theorem nat_xor_one_symm {a b : Nat} (h : a = b ^^^ 1) : b = a ^^^ 1 := by
  rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem bv_ofNat_xor_one (a : Nat) :
    BitVec.ofNat 64 a ^^^ 1#64 = BitVec.ofNat 64 (a ^^^ 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, BitVec.getLsbD_one, Nat.testBit_xor,
    hi, decide_true, Bool.true_and]


/-- Auth-node check and conditional `write_sig_node` into `NARR[ab + h]` (`rel 137..143` → `rel 144`). -/
theorem hbtAuthCheck_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (height h nodeIdx ab : Nat) (targetLeaf : Option Nat) (nd : Node)
    (hh1 : 1 ≤ height) (hh2 : height ≤ 10) (hh : h ≤ height) (hni : nodeIdx < 4096)
    (htl_lt : ∀ tl, targetLeaf = some tl → tl < 2 ^ height)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 152))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 nodeIdx)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (hsave : ∀ tl, targetLeaf = some tl → h < height → nodeIdx = (tl / 2 ^ h) ^^^ 1 → ab + h < N_NARR) :
    ∃ (k : Nat) (t : MachineState),
      Steps image s k k t ∧ k ≤ 16 ∧
      t.pc = base + BitVec.ofNat 64 (4 * 159) ∧
      RegsPreserved [.x1, .x5, .x6, .x10] s t ∧
      HighMemEqOutside [] s t ∧
      TStackPreservedFrom 0 s t ∧
      NarrEqExcept (fun j => ∃ tl, targetLeaf = some tl ∧ h < height ∧ nodeIdx = (tl / 2 ^ h) ^^^ 1 ∧ j = ab + h) s t ∧
      (∀ tl, targetLeaf = some tl → h < height → nodeIdx = (tl / 2 ^ h) ^^^ 1 → NarrAt t (ab + h) nd) := by
  have hsubC0 := lay.seg5_sub 6 1 (by decide)
  have hsubC1 := lay.seg5_sub 7 1 (by decide)
  have hsubC2 := lay.seg5_sub 8 3 (by decide)
  have hsubAP := lay.seg5_sub 11 1 (by decide)
  have hstC0 := symRun_reloc hbtSymClimb0 hbtIndepClimb0 hsubC0 s hpc trivial
  set s1 := hbtSymClimb0.res.st.toState s (hbtSymClimb0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * (146 + 6)) - 0x1000#64))
  have hregsC0 : RegsPreserved [] s s1 := SymState.regsPreserved hbtPresClimb0 s _
  have hmemC0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilClimb0 s _
  cases targetLeaf with
  | none =>
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 159) := by
      simp only [s1, SymState.toState_pc, hbtSymClimb0.res, E.eval, CmpOp.eval, hs4, targetLeafWord,
        show BitVec.slt 0xffffffffffffffff#64 0#64 = true by decide, ↓reduceIte]
      exact bv_reloc_idx base (146 + 6) 7
    exact ⟨1, s1, hstC0, by omega, hpc1, hregsC0.mono (by simp), HighMemEqOutside.of_eq hmemC0,
      TStackPreservedFrom.of_eq hmemC0, NarrEqExcept.of_eq hmemC0, fun _ h _ _ => nomatch h⟩
  | some tl =>
    have htl_pow : tl < 2 ^ height := htl_lt tl rfl
    have htl_small : tl < 1024 := lt_of_lt_of_le htl_pow (Nat.pow_le_pow_right (by decide) hh2)
    have hnslt0 : BitVec.slt (BitVec.ofNat 64 tl) 0#64 = false := by
      rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt_small (by omega) (by decide)]; simp
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * (146 + 7)) := by
      simp only [s1, SymState.toState_pc, hbtSymClimb0.res, E.eval, CmpOp.eval, hs4, targetLeafWord,
        hnslt0, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_idx base (146 + 6) 1
    have hstC1 : Steps image s1 1 1 _ := Steps.of_eq (symRun_reloc hbtSymClimb1 hbtIndepClimb1 hsubC1 s1 hpc1 trivial) rfl rfl
    set s2 := hbtSymClimb1.res.st.toState s1 (hbtSymClimb1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * (146 + 7)) - 0x1000#64))
    have hregsC1 : RegsPreserved [] s1 s2 := SymState.regsPreserved hbtPresClimb1 s1 _
    have hmemC1 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil hbtMemNilClimb1 s1 _ a).trans (hmemC0 a)
    have hslt_h : BitVec.slt (BitVec.ofNat 64 h) (BitVec.ofNat 64 height) = decide (h < height) :=
      bv_ofNat_slt_small (by omega) (by omega)
    by_cases hlt : h < height
    · have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * (146 + 8)) := by
        simp only [s2, SymState.toState_pc, hbtSymClimb1.res, E.eval, CmpOp.eval,
          hregsC0 .x24 (by simp), hregsC0 .x19 (by simp), hs8, hs3, hslt_h, hlt, decide_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base (146 + 7) 1
      have hstC2 : Steps image s2 3 3 _ := Steps.of_eq (symRun_reloc hbtSymClimb2 hbtIndepClimb2 hsubC2 s2 hpc2 trivial) rfl rfl
      set s3 := hbtSymClimb2.res.st.toState s2 (hbtSymClimb2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (146 + 8)) - 0x1000#64))
      have hregsC2 : RegsPreserved [.x5] s2 s3 := SymState.regsPreserved hbtPresClimb2 s2 _
      have hmemC2 : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil hbtMemNilClimb2 s2 _ a).trans (hmemC1 a)
      have hsib_expr : (BitVec.ofNat 64 tl >>> ((BitVec.ofNat 64 h).toNat % 64)) ^^^ 1#64 =
          BitVec.ofNat 64 ((tl / 2 ^ h) ^^^ 1) := by
        rw [bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega : h < 64),
          bv_ofNat_shr (by omega), bv_ofNat_xor_one]
      have hsib_lt : (tl / 2 ^ h) ^^^ 1 < 4096 := by
        have hd : tl / 2 ^ h < 1024 := lt_of_le_of_lt (Nat.div_le_self _ _) htl_small
        have : (tl / 2 ^ h) ^^^ 1 ≤ tl / 2 ^ h + 1 := by
          rcases Nat.mod_two_eq_zero_or_one (tl / 2 ^ h) with hm | hm
          · have hx : tl / 2 ^ h = 2 * ((tl / 2 ^ h) / 2) := by omega
            rw [hx, two_mul_xor_one]
          · have hx : tl / 2 ^ h = 2 * ((tl / 2 ^ h) / 2) + 1 := by omega
            rw [hx, two_mul_add_one_xor_one]; omega
        omega
      by_cases hmatch : nodeIdx = (tl / 2 ^ h) ^^^ 1
      · -- MATCH: write auth node to `NARR[ab + h]`
        have hidx := hsave tl rfl hlt hmatch
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * (146 + 11)) := by
          simp only [s3, SymState.toState_pc, hbtSymClimb2.res, E.eval, CmpOp.eval, BinOp.eval,
            hregsC1 .x25 (by simp), hregsC0 .x25 (by simp), hs9,
            hregsC1 .x20 (by simp), hregsC0 .x20 (by simp), hs4, targetLeafWord,
            hregsC1 .x24 (by simp), hregsC0 .x24 (by simp), hs8, hsib_expr, hmatch,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_idx base (146 + 8) 3
        have hstAP : Steps image s3 1 1 _ := Steps.of_eq (symRun_reloc hbtSymAuthPre hbtIndepAuthPre hsubAP s3 hpc3 trivial) rfl rfl
        set s4 := hbtSymAuthPre.res.st.toState s3 (hbtSymAuthPre.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * (146 + 11)) - 0x1000#64))
        have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 158) := by
          simp only [s4, SymState.toState_pc, hbtSymAuthPre.res, E.eval]; exact bv_reloc_idx base (146 + 11) 1
        have hregsAP : RegsPreserved [.x10] s3 s4 := SymState.regsPreserved hbtPresAuthPre s3 _
        have hmemAP : ∀ a, s4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil hbtMemNilAuthPre s3 _ a).trans (hmemC2 a)
        have hregs_0_4 : RegsPreserved [.x5, .x10] s s4 :=
          (((hregsC0.mono (by simp)).trans (hregsC1.mono (by simp)) (fun _ h => h) (fun _ h => h)).trans
            (hregsC2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
            (hregsAP.mono (by decide)) (fun _ h => h) (fun _ h => h)
        have hstCall := lay.hCallWSN2 s4 hpc4
        set s5 := (s4.setReg .x1 (base + BitVec.ofNat 64 (4 * 159))).setPC wsnBase
        have hregs_4_5 : RegsPreserved [.x1] s4 s5 :=
          (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have hmem_s5 : ∀ a, s5.getMem a = s.getMem a := fun a => hmemAP a
        obtain ⟨t, hstWsn, htpc, hnarr, _, hmemW, hregsWsn⟩ :=
          writeSigNode_narr lay.hWriteSig s5 rfl (ab + h) hidx
            (by rw [hregs_4_5 .x10 (by decide)]
                simp only [s4, SymState.toState_getReg, hbtSymAuthPre.res, RegFile.get, E.eval, BinOp.eval,
                  hregsC2 .x8 (by decide), hregsC1 .x8 (by simp), hregsC0 .x8 (by simp), hs0,
                  hregsC2 .x24 (by decide), hregsC1 .x24 (by simp), hregsC0 .x24 (by simp), hs8]
                rw [bv_ofNat_add]) nd
            (by rw [hregs_4_5 .x14 (by decide), hregs_0_4 .x14 (by decide), ha4])
            (by rw [hregs_4_5 .x15 (by decide), hregs_0_4 .x15 (by decide), ha5])
            (by rw [hregs_4_5 .x16 (by decide), hregs_0_4 .x16 (by decide), ha6])
        have htpc' : t.pc = base + BitVec.ofNat 64 (4 * 159) := by
          rw [htpc]; change ((s4.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
          exact bv_add_align4 base lay.hBaseAl 159
        have hstC0' : Steps image s 1 1 s1 := Steps.of_eq hstC0 rfl rfl
        have hsteps : Steps image s 14 14 t :=
          Steps.of_eq (((((hstC0'.trans hstC1).trans hstC2).trans hstAP).trans hstCall).trans hstWsn) rfl rfl
        have hmem_s_t : ∀ a : Word, (a.toNat < 0x3000 + 32 * (ab + h) ∨ 0x3000 + 32 * (ab + h) + 24 ≤ a.toNat) →
            t.getMem a = s.getMem a := fun a ha => (hmemW a ha).trans (hmem_s5 a)
        refine ⟨14, t, hsteps, by omega, htpc',
          ((hregs_0_4.mono (by decide)).trans (hregs_4_5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
            (hregsWsn.mono (by decide)) (fun _ h => h) (fun _ h => h),
          HighMemEqOutside.of_narrWrite hidx hmem_s_t,
          TStackPreservedFrom.of_narrWrite hidx hmem_s_t,
          NarrEqExcept.of_narrWrite ⟨tl, rfl, hlt, hmatch, rfl⟩ hmem_s_t,
          fun _ _ _ _ => hnarr⟩
      · -- NO MATCH: branch at `Climb2` to `rel 144`
        have hne_bv : BitVec.ofNat 64 nodeIdx ≠ BitVec.ofNat 64 ((tl / 2 ^ h) ^^^ 1) := by
          intro heq; apply hmatch
          have := congrArg BitVec.toNat heq
          rwa [bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 159) := by
          simp only [s3, SymState.toState_pc, hbtSymClimb2.res, E.eval, CmpOp.eval, BinOp.eval,
            hregsC1 .x25 (by simp), hregsC0 .x25 (by simp), hs9,
            hregsC1 .x20 (by simp), hregsC0 .x20 (by simp), hs4, targetLeafWord,
            hregsC1 .x24 (by simp), hregsC0 .x24 (by simp), hs8, hsib_expr,
            bne_iff_ne.mpr hne_bv, ↓reduceIte]
          exact bv_reloc_idx base (146 + 8) 5
        have hstC0' : Steps image s 1 1 s1 := Steps.of_eq hstC0 rfl rfl
        exact ⟨5, s3, Steps.of_eq ((hstC0'.trans hstC1).trans hstC2) rfl rfl, by omega, hpc3,
          ((hregsC0.mono (by simp)).trans (hregsC1.mono (by simp)) (fun _ h => h) (fun _ h => h)).trans
            (hregsC2.mono (by decide)) (fun _ h => h) (fun _ h => h),
          HighMemEqOutside.of_eq hmemC2, TStackPreservedFrom.of_eq hmemC2,
          NarrEqExcept.of_eq hmemC2,
          fun tl' htl' _ hmeq => by injection htl' with heq; subst heq; exact absurd hmeq hmatch⟩
    · -- `h = height`: branch at `Climb1` to `rel 144`
      have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 159) := by
        simp only [s2, SymState.toState_pc, hbtSymClimb1.res, E.eval, CmpOp.eval,
          hregsC0 .x24 (by simp), hregsC0 .x19 (by simp), hs8, hs3, hslt_h, hlt, decide_false,
          Bool.not_false, ↓reduceIte]
        exact bv_reloc_idx base (146 + 7) 6
      have hstC0' : Steps image s 1 1 s1 := Steps.of_eq hstC0 rfl rfl
      exact ⟨2, s2, Steps.of_eq (hstC0'.trans hstC1) rfl rfl, by omega, hpc2,
        ((hregsC0.mono (by simp)).trans (hregsC1.mono (by simp)) (fun _ h => h) (fun _ h => h)),
        HighMemEqOutside.of_eq hmemC1, TStackPreservedFrom.of_eq hmemC1,
        NarrEqExcept.of_eq hmemC1,
        fun _ _ hlt' _ => absurd hlt' hlt⟩

/-- Wave 9B cache hook at `rel 159` when `cs = 0` (`keygen`) or `layer ≠ 3` (sign merged layers `0..2`):
    skips `L3_CACHE` in `≤ 2` steps/cycles, clobbers only `t0`, touches no memory. -/
theorem hbtCacheSkip_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (layer : Nat) (hl : layer < 16) (hskip : cs = 0 ∨ layer ≠ 3)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 159))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer) :
    ∃ (k : Nat) (t : MachineState),
      Steps image s k k t ∧ k ≤ 2 ∧
      t.pc = base + BitVec.ofNat 64 (4 * (159 + cs)) ∧
      RegsPreserved [.x5] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  rcases lay.hCache with rfl | ⟨rfl, hcode⟩
  · exact ⟨0, s, Steps.refl s, by omega, by simpa using hpc, RegsPreserved.refl _ s, fun _ => rfl⟩
  · have hne3 : layer ≠ 3 := hskip.resolve_left (by decide)
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 159)) hbtBlkCacheChk := by
      simpa [hbtBlkCacheChk] using CodeAt.sub hcode 0 2 (by rw [hbtCacheCode_len]; decide)
    have hst := symRun_reloc hbtSymCacheChk hbtIndepCacheChk hsub s hpc trivial
    set t := hbtSymCacheChk.res.st.toState s (hbtSymCacheChk.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 159) - 0x1000#64))
    have hne_bv : (BitVec.ofNat 64 layer != 3#64) = true := by
      rw [bne_iff_ne]; intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by omega)] at h1; simp at h1; exact hne3 h1
    refine ⟨2, t, hst, by omega, ?_, SymState.regsPreserved hbtPresCacheChk s _,
      SymState.memEq_of_nil hbtMemNilCacheChk s _⟩
    simp only [t, SymState.toState_pc, hbtSymCacheChk.res, E.eval, CmpOp.eval, hs1, hne_bv, ↓reduceIte]
    exact bv_reloc_idx base 159 13

/-- One `L3_CACHE` slot at `(h, idx)` (`0 ≤ h ≤ 9`, `idx < 2^(9 - h)`): 24 bytes at
    `ADDR_L3_CACHE + 32 * (2^(9 - h) + idx)`. -/
def L3CacheSlot (s : MachineState) (h idx : Nat) (nd : Node) : Prop :=
  let a := ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - h) + idx))
  s.getMem a = nodeLo0 nd ∧ s.getMem (a + 8#64) = nodeLo1 nd ∧
  s.getMem (a + 16#64) = BitVec.ofNat 64 (nodeHiBit nd)

theorem L3CacheSlot.of_memEq {s t : MachineState} {h idx : Nat} {nd : Node}
    (h1 : L3CacheSlot s h idx nd)
    (heq : ∀ k ∈ [0, 8, 16],
      t.getMem (ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - h) + idx)) + BitVec.ofNat 64 k) =
      s.getMem (ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - h) + idx)) + BitVec.ofNat 64 k)) :
    L3CacheSlot t h idx nd := by
  obtain ⟨ha, hb, hc⟩ := h1
  exact ⟨by rw [← ha]; simpa using heq 0 (by decide), (heq 8 (by decide)).trans hb, (heq 16 (by decide)).trans hc⟩

/-- Wave 9B cache hook at `rel 159` when `cs = 13` and `layer = 3`: writes `(a4, a5, a6)` to
    `L3_CACHE[(1 << (9 - h)) + idx]` in `13` steps/cycles. -/
theorem hbtCacheWrite_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase 13)
    (h nodeIdx : Nat) (nd : Node) (hh : h ≤ 9) (hni : nodeIdx < 2 ^ (9 - h))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 159))
    (hs1 : s.getReg .x9 = 3#64)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 nodeIdx)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ t : MachineState,
      Steps image s 13 13 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * (159 + 13)) ∧
      L3CacheSlot t h nodeIdx nd ∧
      RegsPreserved [.x5, .x6] s t ∧
      MemEqOutside [(0x80000 + 32 * (2 ^ (9 - h) + nodeIdx), 0x80000 + 32 * (2 ^ (9 - h) + nodeIdx) + 24)] s t := by
  have hcode : CodeAt image (base + BitVec.ofNat 64 (4 * 159)) hbtCacheCode :=
    (lay.hCache.resolve_left (by decide)).2
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 159)) hbtBlkCacheChk := by
    simpa [hbtBlkCacheChk] using CodeAt.sub hcode 0 2 (by rw [hbtCacheCode_len]; decide)
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 161)) hbtBlkCacheStore := by
    have h1 := CodeAt.sub hcode 2 11 (by rw [hbtCacheCode_len])
    have htake : (hbtCacheCode.drop 2).take 11 = hbtBlkCacheStore := rfl
    rw [htake] at h1
    simpa [BitVec.add_assoc, bv_ofNat_add] using h1
  have hst0 := symRun_reloc hbtSymCacheChk hbtIndepCacheChk hsub0 s hpc trivial
  set s1 := hbtSymCacheChk.res.st.toState s (hbtSymCacheChk.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 159) - 0x1000#64))
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 161) := by
    simp only [s1, SymState.toState_pc, hbtSymCacheChk.res, E.eval, CmpOp.eval, hs1,
      show ((3#64 : Word) != 3#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base 159 2
  have hr0 : RegsPreserved [.x5] s s1 := SymState.regsPreserved hbtPresCacheChk s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilCacheChk s _
  have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 h := (hr0 .x24 (by decide)).trans hs8
  have hs1_25 : s1.getReg .x25 = BitVec.ofNat 64 nodeIdx := (hr0 .x25 (by decide)).trans hs9
  have hs1_14 : s1.getReg .x14 = nodeLo0 nd := (hr0 .x14 (by decide)).trans ha4
  have hs1_15 : s1.getReg .x15 = nodeLo1 nd := (hr0 .x15 (by decide)).trans ha5
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) := (hr0 .x16 (by decide)).trans ha6
  have h2pow_le : 2 ^ (9 - h) ≤ 512 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 9 - h ≤ 9 by omega)
  have hslot_lt : 2 ^ (9 - h) + nodeIdx < 1024 := by omega
  have hsub9 : (9#64 : Word) - BitVec.ofNat 64 h = BitVec.ofNat 64 (9 - h) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, show (9#64 : Word).toNat = 9 from rfl,
      bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)]
    have : 2 ^ 64 - h + 9 = 2 ^ 64 + (9 - h) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hshl1 : (1#64 : Word) <<< ((9#64 - BitVec.ofNat 64 h).toNat % 64) = BitVec.ofNat 64 (2 ^ (9 - h)) := by
    rw [hsub9, bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, show (1#64 : Word).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
      bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  have hsh5 : (1#64 <<< ((9#64 - BitVec.ofNat 64 h).toNat % 64) + BitVec.ofNat 64 nodeIdx) <<< ((5#64 : Word).toNat % 64) =
      BitVec.ofNat 64 (32 * (2 ^ (9 - h) + nodeIdx)) := by
    rw [hshl1, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, show ((5#64 : Word).toNat % 64) = 5 from rfl, Nat.shiftLeft_eq,
      bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)]
    rw [show (2 ^ (9 - h) + nodeIdx) * 2 ^ 5 = 32 * (2 ^ (9 - h) + nodeIdx) by omega,
      Nat.mod_eq_of_lt (by omega)]
  set a0 := ADDR_L3_CACHE + BitVec.ofNat 64 (32 * (2 ^ (9 - h) + nodeIdx)) with ha0_def
  have haddr0 : BitVec.ofNat 64 (32 * (2 ^ (9 - h) + nodeIdx)) + 524288#64 = a0 := by
    rw [ha0_def, BitVec.add_comm]; rfl
  have haddr8 : BitVec.ofNat 64 (32 * (2 ^ (9 - h) + nodeIdx)) + 524296#64 = a0 + 8#64 := by
    rw [ha0_def, BitVec.add_comm ADDR_L3_CACHE, BitVec.add_assoc]; rfl
  have haddr16 : BitVec.ofNat 64 (32 * (2 ^ (9 - h) + nodeIdx)) + 524304#64 = a0 + 16#64 := by
    rw [ha0_def, BitVec.add_comm ADDR_L3_CACHE, BitVec.add_assoc]; rfl
  have ha0_nat : a0.toNat = 0x80000 + 32 * (2 ^ (9 - h) + nodeIdx) := by
    rw [ha0_def, BitVec.toNat_add, show ADDR_L3_CACHE.toNat = 0x80000 by decide, bv_ofNat_toNat_small (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have ha8_nat : (a0 + 8#64).toNat = 0x80000 + 32 * (2 ^ (9 - h) + nodeIdx) + 8 := by
    rw [BitVec.toNat_add, ha0_nat, show (8#64 : Word).toNat = 8 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have ha16_nat : (a0 + 16#64).toNat = 0x80000 + 32 * (2 ^ (9 - h) + nodeIdx) + 16 := by
    rw [BitVec.toNat_add, ha0_nat, show (16#64 : Word).toNat = 16 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have hobl1 : hbtSymCacheStore.res.obligs s1 := by
    simp only [Result.obligs, hbtSymCacheStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs1_24, hs1_25, hsh5, haddr0, haddr8, haddr16]
    exact ⟨accessValid_of_nat _ 8 (by rw [ha16_nat]; unfold MEMORY_BYTES; omega) (by rw [ha16_nat]; omega),
      accessValid_of_nat _ 8 (by rw [ha8_nat]; unfold MEMORY_BYTES; omega) (by rw [ha8_nat]; omega),
      accessValid_of_nat _ 8 (by rw [ha0_nat]; unfold MEMORY_BYTES; omega) (by rw [ha0_nat]; omega)⟩
  have hst1 := symRun_reloc hbtSymCacheStore hbtIndepCacheStore hsub1 s1 hpc1 hobl1
  set t := hbtSymCacheStore.res.st.toState s1 (hbtSymCacheStore.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 161) - 0x1000#64))
  have hne0_8 : a0 ≠ a0 + 8#64 := fun heq => by have := congrArg BitVec.toNat heq; rw [ha0_nat, ha8_nat] at this; omega
  have hne0_16 : a0 ≠ a0 + 16#64 := fun heq => by have := congrArg BitVec.toNat heq; rw [ha0_nat, ha16_nat] at this; omega
  have hne8_16 : a0 + 8#64 ≠ a0 + 16#64 := fun heq => by have := congrArg BitVec.toNat heq; rw [ha8_nat, ha16_nat] at this; omega
  refine ⟨t, Steps.of_eq (hst0.trans hst1) rfl rfl, ?_, ?_,
    (hr0.mono (by decide)).trans (SymState.regsPreserved hbtPresCacheStore s1 _) (fun _ x => x) (fun _ x => x), ?_⟩
  · simp only [t, SymState.toState_pc, hbtSymCacheStore.res, E.eval]
    exact bv_reloc_idx base 161 11
  · refine ⟨?_, ?_, ?_⟩
    · simp only [t, SymState.toState_getMem, hbtSymCacheStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs1_24, hs1_25, hs1_14, hsh5, haddr0, haddr8, haddr16, ← ha0_def, hne0_16, hne0_8, ↓reduceIte]
    · simp only [t, SymState.toState_getMem, hbtSymCacheStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs1_24, hs1_25, hs1_15, hsh5, haddr0, haddr8, haddr16, ← ha0_def, hne8_16, ↓reduceIte]
    · simp only [t, SymState.toState_getMem, hbtSymCacheStore.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs1_24, hs1_25, hs1_16, hsh5, haddr0, haddr8, haddr16, ← ha0_def, ↓reduceIte]
  · intro a ha
    rw [← hm0 a]
    exact SymState.memEqOutside s1 _ (ranges := [(0x80000 + 32 * (2 ^ (9 - h) + nodeIdx), 0x80000 + 32 * (2 ^ (9 - h) + nodeIdx) + 24)])
      (fun kv hkv b hb => by
        have hb1 := hb (0x80000 + 32 * (2 ^ (9 - h) + nodeIdx), 0x80000 + 32 * (2 ^ (9 - h) + nodeIdx) + 24) (by simp)
        simp only [hbtSymCacheStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl
        · simp only [Addr.eval, E.eval, BinOp.eval, hs1_24, hs1_25, hsh5, haddr16]
          intro heq; rw [heq, ha16_nat] at hb1; omega
        · simp only [Addr.eval, E.eval, BinOp.eval, hs1_24, hs1_25, hsh5, haddr8]
          intro heq; rw [heq, ha8_nat] at hb1; omega
        · simp only [Addr.eval, E.eval, BinOp.eval, hs1_24, hs1_25, hsh5, haddr0]
          intro heq; rw [heq, ha0_nat] at hb1; omega) a ha

/-- Combined `hbtAuthCheck_spec` + `hbtCacheSkip_spec` (`rel 152` → `rel (159 + cs)`). -/
theorem hbtAuthCheckSkip_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (layer height h nodeIdx ab : Nat) (targetLeaf : Option Nat) (nd : Node)
    (hl : layer < 16) (hskip : cs = 0 ∨ layer ≠ 3)
    (hh1 : 1 ≤ height) (hh2 : height ≤ 10) (hh : h ≤ height) (hni : nodeIdx < 4096)
    (htl_lt : ∀ tl, targetLeaf = some tl → tl < 2 ^ height)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 152))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 nodeIdx)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (hsave : ∀ tl, targetLeaf = some tl → h < height → nodeIdx = (tl / 2 ^ h) ^^^ 1 → ab + h < N_NARR) :
    ∃ (k : Nat) (t : MachineState),
      Steps image s k k t ∧ k ≤ 18 ∧
      t.pc = base + BitVec.ofNat 64 (4 * (159 + cs)) ∧
      RegsPreserved [.x1, .x5, .x6, .x10] s t ∧
      HighMemEqOutside [] s t ∧
      TStackPreservedFrom 0 s t ∧
      NarrEqExcept (fun j => ∃ tl, targetLeaf = some tl ∧ h < height ∧ nodeIdx = (tl / 2 ^ h) ^^^ 1 ∧ j = ab + h) s t ∧
      (∀ tl, targetLeaf = some tl → h < height → nodeIdx = (tl / 2 ^ h) ^^^ 1 → NarrAt t (ab + h) nd) := by
  obtain ⟨k1, s1, hst1, hk1, hpc1, hr1, hhm1, hts1, hna1, ha1⟩ :=
    hbtAuthCheck_spec lay height h nodeIdx ab targetLeaf nd hh1 hh2 hh hni htl_lt
      s hpc hs0 hs3 hs4 hs8 hs9 ha4 ha5 ha6 hsave
  obtain ⟨k2, t, hst2, hk2, hpct, hr2, hmt⟩ :=
    hbtCacheSkip_spec lay layer hl hskip s1 hpc1 ((hr1 .x9 (by decide)).trans hs1)
  refine ⟨k1 + k2, t, hst1.trans hst2, by omega, hpct,
    hr1.trans (hr2.mono (by decide)) (fun _ x => x) (fun _ x => x),
    fun a ha hnot => (hmt a).trans (hhm1 a ha hnot),
    fun j hj1 hj2 => by
      obtain ⟨a0, a8, a16⟩ := hts1 j hj1 hj2
      exact ⟨(hmt _).trans a0, (hmt _).trans a8, (hmt _).trans a16⟩,
    fun a ha1 ha2 ha3 => (hmt a).trans (hna1 a ha1 ha2 ha3),
    fun tl htl hh' hidx => by
      obtain ⟨a0, a8, a16⟩ := ha1 tl htl hh' hidx
      exact ⟨(hmt _).trans a0, (hmt _).trans a8, (hmt _).trans a16⟩⟩

/-- Push left subtree root onto `TSTACK[h]` and advance `s6` to next leaf (`rel 144..154` + `193..194` → `10`). -/
theorem hbtPushNext_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (height h baseIdx leaf : Nat) (nd : Node)
    (hh1 : 1 ≤ height) (hh2 : height ≤ 10) (hlt : h < height)
    (hbi : 2 * baseIdx < 4096) (hlf_next : leaf + 1 < 2 ^ height)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * (159 + cs)))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (2 ^ height))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * baseIdx))
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ t : MachineState,
      Steps image s 13 13 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 10) ∧
      t.getReg .x22 = BitVec.ofNat 64 (leaf + 1) ∧
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)) = nodeLo0 nd ∧
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)) = nodeLo1 nd ∧
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)) = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved [.x5, .x6, .x22] s t ∧
      MemEqOutside [(0x1600 + 32 * h, 0x1600 + 32 * h + 24)] s t := by
  have hsubNA0 := lay.seg6a_sub 0 1 (by decide)
  have hsubNA1 := lay.seg6a_sub 1 2 (by decide)
  have hsubPush := lay.seg6a_sub 3 8 (by decide)
  have hstNA0 := symRun_reloc hbtSymNoAuth0 hbtIndepNoAuth0 hsubNA0 s hpc trivial
  set s1 := hbtSymNoAuth0.res.st.toState s (hbtSymNoAuth0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * (159 + cs + 0)) - 0x1000#64))
  have hne_h : BitVec.ofNat 64 h ≠ BitVec.ofNat 64 height := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this; omega
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * (159 + cs + 1)) := by
    simp only [s1, SymState.toState_pc, hbtSymNoAuth0.res, E.eval, CmpOp.eval, hs8, hs3,
      beq_false_of_ne hne_h, Bool.false_eq_true, ↓reduceIte]
    simpa [show 159 + cs + 0 + 1 = 159 + cs + 1 by omega] using bv_reloc_idx base (159 + cs + 0) 1
  have hregsNA0 : RegsPreserved [] s s1 := SymState.regsPreserved hbtPresNoAuth0 s _
  have hmemNA0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilNoAuth0 s _
  have hstNA1 := symRun_reloc hbtSymNoAuth1 hbtIndepNoAuth1 hsubNA1 s1 hpc1 trivial
  set s2 := hbtSymNoAuth1.res.st.toState s1 (hbtSymNoAuth1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * (159 + cs + 1)) - 0x1000#64))
  have heven : (BitVec.ofNat 64 (2 * baseIdx) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]
    change (2 * baseIdx &&& 1) = 0; rw [Nat.and_one_is_mod]; omega
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * (159 + cs + 3)) := by
    simp only [s2, SymState.toState_pc, hbtSymNoAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
      hregsNA0 .x25 (by simp), hs9, heven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    simpa [show 159 + cs + 1 + 2 = 159 + cs + 3 by omega] using bv_reloc_idx base (159 + cs + 1) 2
  have hregsNA1 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved hbtPresNoAuth1 s1 _
  have hmemNA1 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil hbtMemNilNoAuth1 s1 _ a).trans (hmemNA0 a)
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hts0 : BitVec.ofNat 64 h <<< 5 + 0x1600#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h) := by
    rw [bv_ofNat_shl, BitVec.add_comm, show ADDR_TSTACK = 0x1600#64 from rfl]; congr 2; omega
  have hts8 : BitVec.ofNat 64 h <<< 5 + 0x1608#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) := by
    rw [show (0x1608#64 : Word) = 0x1600#64 + 8#64 by decide, ← BitVec.add_assoc, hts0,
      BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
  have hts16 : BitVec.ofNat 64 h <<< 5 + 0x1610#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) := by
    rw [show (0x1610#64 : Word) = 0x1600#64 + 16#64 by decide, ← BitVec.add_assoc, hts0,
      BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
  have hn0 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)).toNat = 0x1600 + 32 * h := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn8 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)).toNat = 0x1600 + 32 * h + 8 := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn16 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)).toNat = 0x1600 + 32 * h + 16 := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hs2_24 : s2.getReg .x24 = BitVec.ofNat 64 h := by rw [hregsNA1 .x24 (by decide), hregsNA0 .x24 (by simp), hs8]
  have hoblPush : hbtSymPush.res.obligs s2 := by
    simp only [Result.obligs, hbtSymPush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs2_24, hsh5, hts0, hts8, hts16]
    exact ⟨accessValid_of_nat _ 8 (by rw [hn16]; unfold MEMORY_BYTES; omega) (by rw [hn16]; omega),
      accessValid_of_nat _ 8 (by rw [hn8]; unfold MEMORY_BYTES; omega) (by rw [hn8]; omega),
      accessValid_of_nat _ 8 (by rw [hn0]; unfold MEMORY_BYTES; omega) (by rw [hn0]; omega)⟩
  have hstPush := symRun_reloc hbtSymPush hbtIndepPush hsubPush s2 hpc2 hoblPush
  set s3 := hbtSymPush.res.st.toState s2 (hbtSymPush.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (159 + cs + 3)) - 0x1000#64))
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * (229 + cs + 2)) := by
    simp only [s3, SymState.toState_pc, hbtSymPush.res, E.eval]; simpa [show 159 + cs + 3 + 69 = 229 + cs + 2 by omega] using bv_reloc_idx base (159 + cs + 3) 69
  have hregsPush : RegsPreserved [.x5, .x6] s2 s3 := SymState.regsPreserved hbtPresPush s2 _
  have hmemPush : MemEqOutside [(0x1600 + 32 * h, 0x1600 + 32 * h + 24)] s2 s3 := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha; have h1 := ha (0x1600 + 32 * h, 0x1600 + 32 * h + 24) (by simp)
    simp only [hbtSymPush.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl
    · simp only [Addr.eval, E.eval, BinOp.eval, hs2_24, hsh5, hts16]; intro heq; rw [heq, hn16] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hs2_24, hsh5, hts8]; intro heq; rw [heq, hn8] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hs2_24, hsh5, hts0]; intro heq; rw [heq, hn0] at h1; omega
  have hstNext0 := symRun_reloc hbtSymNextLeaf0 hbtIndepNextLeaf0 lay.hSeg7_2 s3
    (by rwa [show 4 * (231 + cs) = 4 * (229 + cs + 2) by omega]) trivial
  set s4 := hbtSymNextLeaf0.res.st.toState s3 (hbtSymNextLeaf0.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * (231 + cs)) - 0x1000#64))
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * (232 + cs)) := by
    simp only [s4, SymState.toState_pc, hbtSymNextLeaf0.res, E.eval]; simpa [show 231 + cs + 1 = 232 + cs by omega] using bv_reloc_idx base (231 + cs) 1
  have hstBlt := lay.hBltLeaf s4 hpc4
  set t := s4.setPC (if BitVec.slt (s4.getReg .x22) (s4.getReg .x23) then base + BitVec.ofNat 64 (4 * 10) else base + BitVec.ofNat 64 (4 * (233 + cs)))
  have hregsNext0 : RegsPreserved [.x22] s3 s4 := SymState.regsPreserved hbtPresNextLeaf0 s3 _
  have hregsNext : RegsPreserved [.x22] s3 t := fun r hr => by rw [MachineState.getReg_setPC]; exact hregsNext0 r hr
  have hmemNext : ∀ a, t.getMem a = s3.getMem a := fun a => by
    rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hbtMemNilNextLeaf0 s3 _ a
  have h2pow_lt : 2 ^ height ≤ 1024 := Nat.pow_le_pow_right (by decide) hh2
  have hs3_22 : s3.getReg .x22 = BitVec.ofNat 64 leaf := by
    rw [hregsPush .x22 (by decide), hregsNA1 .x22 (by decide), hregsNA0 .x22 (by simp), hs6]
  have hs3_23 : s3.getReg .x23 = BitVec.ofNat 64 (2 ^ height) := by
    rw [hregsPush .x23 (by decide), hregsNA1 .x23 (by decide), hregsNA0 .x23 (by simp), hs7]
  have hs4_22 : s4.getReg .x22 = BitVec.ofNat 64 (leaf + 1) := by
    simp only [s4, SymState.toState_getReg, hbtSymNextLeaf0.res, RegFile.get, E.eval, BinOp.eval, hs3_22]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  have hs4_23 : s4.getReg .x23 = BitVec.ofNat 64 (2 ^ height) := (hregsNext0 .x23 (by decide)).trans hs3_23
  have hslt_next : BitVec.slt (BitVec.ofNat 64 (leaf + 1)) (BitVec.ofNat 64 (2 ^ height)) = true := by
    rw [bv_ofNat_slt_small (by omega) (by omega)]; exact decide_eq_true hlf_next
  have hne0_16 : ADDR_TSTACK + BitVec.ofNat 64 (32 * h) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) := by
    intro heq; have := congrArg BitVec.toNat heq; rw [hn0, hn16] at this; omega
  have hne0_8 : ADDR_TSTACK + BitVec.ofNat 64 (32 * h) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) := by
    intro heq; have := congrArg BitVec.toNat heq; rw [hn0, hn8] at this; omega
  have hne8_16 : ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) := by
    intro heq; have := congrArg BitVec.toNat heq; rw [hn8, hn16] at this; omega
  refine ⟨t, Steps.of_eq ((((hstNA0.trans hstNA1).trans hstPush).trans hstNext0).trans hstBlt) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    (((hregsNA0.mono (by simp)).trans (hregsNA1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregsPush.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregsNext.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a ha => by rw [hmemNext a, hmemPush a ha, hmemNA1 a]⟩
  · change (if BitVec.slt (s4.getReg .x22) (s4.getReg .x23) then _ else _) = _
    rw [hs4_22, hs4_23, hslt_next, if_pos rfl]
  · rw [MachineState.getReg_setPC]; exact hs4_22
  · rw [hmemNext]; simp only [s3, SymState.toState_getMem, hbtSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs2_24, hsh5, hts0, hts8, hts16, hne0_16, hne0_8, ↓reduceIte]
    rw [hregsNA1 .x14 (by decide), hregsNA0 .x14 (by simp), ha4]
  · rw [hmemNext]; simp only [s3, SymState.toState_getMem, hbtSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs2_24, hsh5, hts8, hts16, hne8_16, ↓reduceIte]
    rw [hregsNA1 .x15 (by decide), hregsNA0 .x15 (by simp), ha5]
  · rw [hmemNext]; simp only [s3, SymState.toState_getMem, hbtSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs2_24, hsh5, hts16, ↓reduceIte]
    rw [hregsNA1 .x16 (by decide), hregsNA0 .x16 (by simp), ha6]


theorem bv_ofNat_sub_one (n : Nat) (h1 : 1 ≤ n) (hn : n < 0x10000000) :
    BitVec.ofNat 64 n + 18446744073709551615#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  have ha : (BitVec.ofNat 64 n).toNat = n := bv_ofNat_toNat_small hn
  have hb : (BitVec.ofNat 64 (n - 1)).toNat = n - 1 := bv_ofNat_toNat_small (by omega)
  rw [BitVec.toNat_add, ha, hb]
  show (n + 18446744073709551615) % 2 ^ 64 = n - 1
  omega

/-- `srl(-1, k)` is never a node index (`keygen`: `s4 = -1`, so the `skip_top` test never fires). -/
theorem allOnes_shr_ne (k b : Nat) (hk : k ≤ 10) (hb : b < 4096) :
    (0xffffffffffffffff#64 : Word) >>> k ≠ BitVec.ofNat 64 b := by
  intro h
  have h0 := congrArg BitVec.toNat h
  have hb' : (BitVec.ofNat 64 b).toNat = b := bv_ofNat_toNat_small (by omega)
  rw [BitVec.toNat_ushiftRight, hb', Nat.shiftRight_eq_div_pow] at h0
  have h1 : 18446744073709551615 / 2 ^ k = b := h0
  have h3 : 2 ^ k ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hk
  have h4 : 18446744073709551615 / 2 ^ 10 ≤ 18446744073709551615 / 2 ^ k :=
    Nat.div_le_div_left h3 (Nat.two_pow_pos k)
  have h5 : 18446744073709551615 / 2 ^ 10 = 18014398509481983 := by norm_num
  omega

/-- The `skip_top` comparison `srl(s4, h + 1) ≠ parent index` for a target outside the parent's subtree. -/
theorem targetLeafWord_shr_ne (targetLeaf : Option Nat) (height h baseIdx : Nat)
    (hh2 : height ≤ 10) (hlt : h < height) (hbi : baseIdx < 4096)
    (htl_lt : ∀ tl, targetLeaf = some tl → tl < 2 ^ height)
    (hout : ∀ tl, targetLeaf = some tl → tl / 2 ^ (h + 1) ≠ baseIdx) :
    targetLeafWord targetLeaf >>> (h + 1) ≠ BitVec.ofNat 64 baseIdx := by
  cases targetLeaf with
  | none => exact allOnes_shr_ne (h + 1) baseIdx (by omega) hbi
  | some tl =>
    have htl := htl_lt tl rfl
    have h2 : 2 ^ height ≤ 1024 := Nat.pow_le_pow_right (by decide) hh2
    simp only [targetLeafWord]
    rw [bv_ofNat_shr (by omega)]
    intro heq; have h1 := congrArg BitVec.toNat heq
    have ha : (BitVec.ofNat 64 (tl / 2 ^ (h + 1))).toNat = tl / 2 ^ (h + 1) :=
      bv_ofNat_toNat_small (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
    have hb' : (BitVec.ofNat 64 baseIdx).toNat = baseIdx := bv_ofNat_toNat_small (by omega)
    rw [ha, hb'] at h1
    exact hout tl rfl h1

/-- Pop the left sibling from `TSTACK[h]` (`rel 159..161` + `170..179`): `t3..t5 ← left`, `s9 ← s9 >> 1`, then the
    merged-root test `bne s8, s3 - 1` goes to `rel 180` (top merge) or `hbt_mhash` (`rel 191`). -/
theorem hbtMergeLoad_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (height h baseIdx : Nat) (left : Node)
    (hh1 : 1 ≤ height) (hh2 : height ≤ 10) (hlt : h < height)
    (hbi : 2 * baseIdx + 1 < 4096)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * (159 + cs)))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * baseIdx + 1))
    (ht0 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)) = nodeLo0 left)
    (ht8 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)) = nodeLo1 left)
    (ht16 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)) = BitVec.ofNat 64 (nodeHiBit left)) :
    ∃ t : MachineState,
      Steps image s 13 13 t ∧
      t.pc = (if h + 1 = height then base + BitVec.ofNat 64 (4 * (159 + cs + 21)) else base + BitVec.ofNat 64 (4 * (159 + cs + 32))) ∧
      t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
      t.getReg .x28 = nodeLo0 left ∧
      t.getReg .x29 = nodeLo1 left ∧
      t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit left) ∧
      RegsPreserved [.x5, .x6, .x25, .x28, .x29, .x30] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubNA0 := lay.seg6a_sub 0 1 (by decide)
  have hsubNA1 := lay.seg6a_sub 1 2 (by decide)
  have hstNA0 := symRun_reloc hbtSymNoAuth0 hbtIndepNoAuth0 hsubNA0 s hpc trivial
  set s1 := hbtSymNoAuth0.res.st.toState s (hbtSymNoAuth0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * (159 + cs + 0)) - 0x1000#64))
  have hne_h : BitVec.ofNat 64 h ≠ BitVec.ofNat 64 height := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this; omega
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * (159 + cs + 1)) := by
    simp only [s1, SymState.toState_pc, hbtSymNoAuth0.res, E.eval, CmpOp.eval, hs8, hs3,
      beq_false_of_ne hne_h, Bool.false_eq_true, ↓reduceIte]
    simpa [show 159 + cs + 0 + 1 = 159 + cs + 1 by omega] using bv_reloc_idx base (159 + cs + 0) 1
  have hregsNA0 : RegsPreserved [] s s1 := SymState.regsPreserved hbtPresNoAuth0 s _
  have hmemNA0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilNoAuth0 s _
  have hstNA1 := symRun_reloc hbtSymNoAuth1 hbtIndepNoAuth1 hsubNA1 s1 hpc1 trivial
  set s2 := hbtSymNoAuth1.res.st.toState s1 (hbtSymNoAuth1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * (159 + cs + 1)) - 0x1000#64))
  have hodd : (BitVec.ofNat 64 (2 * baseIdx + 1) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]
    change (2 * baseIdx + 1 &&& 1) = 1; rw [Nat.and_one_is_mod]; omega
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * (159 + cs + 11)) := by
    simp only [s2, SymState.toState_pc, hbtSymNoAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
      hregsNA0 .x25 (by simp), hs9, hodd, show (1#64 != 0#64) = true by decide, ↓reduceIte]
    simpa [show 159 + cs + 1 + 10 = 159 + cs + 11 by omega] using bv_reloc_idx base (159 + cs + 1) 10
  have hregsNA1 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved hbtPresNoAuth1 s1 _
  have hmemNA1 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil hbtMemNilNoAuth1 s1 _ a).trans (hmemNA0 a)
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hts0 : BitVec.ofNat 64 h <<< 5 + 0x1600#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h) := by
    rw [bv_ofNat_shl, BitVec.add_comm, show ADDR_TSTACK = 0x1600#64 from rfl]; congr 2; omega
  have hts8 : BitVec.ofNat 64 h <<< 5 + 0x1608#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) := by
    rw [show (0x1608#64 : Word) = 0x1600#64 + 8#64 by decide, ← BitVec.add_assoc, hts0,
      BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
  have hts16 : BitVec.ofNat 64 h <<< 5 + 0x1610#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) := by
    rw [show (0x1610#64 : Word) = 0x1600#64 + 16#64 by decide, ← BitVec.add_assoc, hts0,
      BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
  have hn0 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)).toNat = 0x1600 + 32 * h := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn8 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)).toNat = 0x1600 + 32 * h + 8 := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn16 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)).toNat = 0x1600 + 32 * h + 16 := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hs2_24 : s2.getReg .x24 = BitVec.ofNat 64 h := by rw [hregsNA1 .x24 (by decide), hregsNA0 .x24 (by simp), hs8]
  have hsubML := lay.seg6a_sub 11 10 (by decide)
  have hoblML : hbtSymMergeLoad.res.obligs s2 := by
    simp only [Result.obligs, hbtSymMergeLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs2_24, hsh5, hts0, hts8, hts16]
    exact ⟨accessValid_of_nat _ 8 (by rw [hn16]; unfold MEMORY_BYTES; omega) (by rw [hn16]; omega),
      accessValid_of_nat _ 8 (by rw [hn8]; unfold MEMORY_BYTES; omega) (by rw [hn8]; omega),
      accessValid_of_nat _ 8 (by rw [hn0]; unfold MEMORY_BYTES; omega) (by rw [hn0]; omega)⟩
  have hstML := symRun_reloc hbtSymMergeLoad hbtIndepMergeLoad hsubML s2 hpc2 hoblML
  set s3 := hbtSymMergeLoad.res.st.toState s2 (hbtSymMergeLoad.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * (159 + cs + 11)) - 0x1000#64))
  have hregsML : RegsPreserved [.x5, .x6, .x25, .x28, .x29, .x30] s2 s3 :=
    SymState.regsPreserved hbtPresMergeLoad s2 _
  have hmemML : ∀ a, s3.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil hbtMemNilMergeLoad s2 _ a).trans (hmemNA1 a)
  have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 height := by
    rw [hregsNA1 .x19 (by decide), hregsNA0 .x19 (by simp), hs3]
  have hs2_25 : s2.getReg .x25 = BitVec.ofNat 64 (2 * baseIdx + 1) := by
    rw [hregsNA1 .x25 (by decide), hregsNA0 .x25 (by simp), hs9]
  have hhm1 : BitVec.ofNat 64 height + 18446744073709551615#64 = BitVec.ofNat 64 (height - 1) :=
    bv_ofNat_sub_one height hh1 (by omega)
  have hregs_0_2 : RegsPreserved [.x5] s s2 :=
    (hregsNA0.mono (by simp)).trans hregsNA1 (fun _ h => h) (fun _ h => h)
  refine ⟨s3, Steps.of_eq ((hstNA0.trans hstNA1).trans hstML) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    hregs_0_2.trans hregsML (by decide) (by decide), hmemML⟩
  · by_cases hlast : h + 1 = height
    · have heq : BitVec.ofNat 64 h = BitVec.ofNat 64 (height - 1) := by congr 1; omega
      rw [if_pos hlast]
      simp only [s3, SymState.toState_pc, hbtSymMergeLoad.res, E.eval, CmpOp.eval, BinOp.eval, hs2_24, hs2_19,
        hhm1, heq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      simpa [show 159 + cs + 11 + 10 = 159 + cs + 21 by omega] using bv_reloc_idx base (159 + cs + 11) 10
    · have hne : BitVec.ofNat 64 h ≠ BitVec.ofNat 64 (height - 1) := by
        intro heq; have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this; omega
      rw [if_neg hlast]
      simp only [s3, SymState.toState_pc, hbtSymMergeLoad.res, E.eval, CmpOp.eval, BinOp.eval, hs2_24, hs2_19,
        hhm1, bne_iff_ne.mpr hne, ↓reduceIte]
      simpa [show 159 + cs + 11 + 21 = 159 + cs + 32 by omega] using bv_reloc_idx base (159 + cs + 11) 21
  · simp only [s3, SymState.toState_getReg, hbtSymMergeLoad.res, RegFile.get, E.eval, BinOp.eval, hs2_25]
    change BitVec.ofNat 64 (2 * baseIdx + 1) >>> 1 = BitVec.ofNat 64 baseIdx
    rw [bv_ofNat_shr (by omega)]; congr 1; omega
  · simp only [s3, SymState.toState_getReg, hbtSymMergeLoad.res, RegFile.get, E.eval, BinOp.eval,
      hs2_24, hsh5, hts0, hmemNA1, ht0]
  · simp only [s3, SymState.toState_getReg, hbtSymMergeLoad.res, RegFile.get, E.eval, BinOp.eval,
      hs2_24, hsh5, hts8, hmemNA1, ht8]
  · simp only [s3, SymState.toState_getReg, hbtSymMergeLoad.res, RegFile.get, E.eval, BinOp.eval,
      hs2_24, hsh5, hts16, hmemNA1, ht16]

/-- `hbtMergeLoad_spec` followed by the merged-root test's second half (`rel 180..181`: `beq s1, 3`): when the
    merge is not a merged root (`layer ≠ 3 → h + 1 < height`) control reaches `hbt_mhash` (`rel 191`). -/
theorem hbtMergeToMHash_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (layer height h baseIdx : Nat) (left : Node)
    (hl : layer < 16) (hh1 : 1 ≤ height) (hh2 : height ≤ 10) (hlt : h < height)
    (hbi : 2 * baseIdx + 1 < 4096)
    (hmrg : layer ≠ 3 → h + 1 < height)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * (159 + cs)))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * baseIdx + 1))
    (ht0 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)) = nodeLo0 left)
    (ht8 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)) = nodeLo1 left)
    (ht16 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)) = BitVec.ofNat 64 (nodeHiBit left)) :
    ∃ (k : Nat) (t : MachineState),
      Steps image s k k t ∧ k ≤ 15 ∧
      t.pc = base + BitVec.ofNat 64 (4 * (159 + cs + 32)) ∧
      t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
      t.getReg .x28 = nodeLo0 left ∧
      t.getReg .x29 = nodeLo1 left ∧
      t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit left) ∧
      RegsPreserved [.x5, .x6, .x25, .x28, .x29, .x30] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨t1, hst1, hpc1, h25, h28, h29, h30, hregs1, hmem1⟩ :=
    hbtMergeLoad_spec lay height h baseIdx left hh1 hh2 hlt hbi s hpc hs3 hs8 hs9 ht0 ht8 ht16
  by_cases hlast : h + 1 = height
  · rw [if_pos hlast] at hpc1
    have hl3 : layer = 3 := by
      by_contra hne; have := hmrg hne; omega
    have hsubMC := lay.seg6a_sub 21 2 (by decide)
    have hstMC := symRun_reloc hbtSymMergeChk hbtIndepMergeChk hsubMC t1 hpc1 trivial
    set t2 := hbtSymMergeChk.res.st.toState t1 (hbtSymMergeChk.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * (159 + cs + 21)) - 0x1000#64))
    have hregsMC : RegsPreserved [.x5] t1 t2 := SymState.regsPreserved hbtPresMergeChk t1 _
    have hmemMC : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil hbtMemNilMergeChk t1 _
    refine ⟨15, t2, Steps.of_eq (hst1.trans hstMC) rfl rfl, le_rfl, ?_,
      by rw [hregsMC .x25 (by decide), h25], by rw [hregsMC .x28 (by decide), h28],
      by rw [hregsMC .x29 (by decide), h29], by rw [hregsMC .x30 (by decide), h30],
      hregs1.trans (hregsMC.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => (hmemMC a).trans (hmem1 a)⟩
    simp only [t2, SymState.toState_pc, hbtSymMergeChk.res, E.eval, CmpOp.eval, hregs1 .x9 (by decide), hs1, hl3,
      beq_self_eq_true, ↓reduceIte]
    simpa [show 159 + cs + 21 + 11 = 159 + cs + 32 by omega] using bv_reloc_idx base (159 + cs + 21) 11
  · rw [if_neg hlast] at hpc1
    exact ⟨13, t1, hst1, by omega, hpc1, h25, h28, h29, h30, hregs1, hmem1⟩

/-- Non-`skip_top` merge dispatch: from `hbt_no_auth` (`rel 159`, odd node) to `hbt_mh_go` (`rel 201`). The
    `skip_top` test (`rel 191..195`) falls through because `layer ≠ 3`, or the target is `none` (`s4 = -1`), or
    the target is outside the parent's subtree. -/
theorem hbtMergeToGo_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (layer height h baseIdx : Nat) (left : Node) (targetLeaf : Option Nat)
    (hl : layer < 16) (hh1 : 1 ≤ height) (hh2 : height ≤ 10) (hlt : h < height)
    (hbi : 2 * baseIdx + 1 < 4096)
    (hmrg : layer ≠ 3 → h + 1 < height)
    (hnsk : layer = 3 → ∀ tl, targetLeaf = some tl → tl / 2 ^ (h + 1) ≠ baseIdx)
    (htl_lt : ∀ tl, targetLeaf = some tl → tl < 2 ^ height)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * (159 + cs)))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * baseIdx + 1))
    (ht0 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)) = nodeLo0 left)
    (ht8 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)) = nodeLo1 left)
    (ht16 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)) = BitVec.ofNat 64 (nodeHiBit left)) :
    ∃ (k : Nat) (t : MachineState),
      Steps image s k k t ∧ k ≤ 20 ∧
      t.pc = base + BitVec.ofNat 64 (4 * (159 + cs + 42)) ∧
      t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
      t.getReg .x28 = nodeLo0 left ∧
      t.getReg .x29 = nodeLo1 left ∧
      t.getReg .x30 = BitVec.ofNat 64 (nodeHiBit left) ∧
      RegsPreserved [.x5, .x6, .x25, .x28, .x29, .x30] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨k1, t1, hst1, hk1, hpc1, h25, h28, h29, h30, hregs1, hmem1⟩ :=
    hbtMergeToMHash_spec lay layer height h baseIdx left hl hh1 hh2 hlt hbi hmrg s hpc hs1 hs3 hs8 hs9 ht0 ht8 ht16
  have hsubM0 := lay.seg6a_sub 32 2 (by decide)
  have hstM0 := symRun_reloc hbtSymMHash0 hbtIndepMHash0 hsubM0 t1 hpc1 trivial
  set t2 := hbtSymMHash0.res.st.toState t1 (hbtSymMHash0.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * (159 + cs + 32)) - 0x1000#64))
  have hregsM0 : RegsPreserved [.x5] t1 t2 := SymState.regsPreserved hbtPresMHash0 t1 _
  have hmemM0 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil hbtMemNilMHash0 t1 _
  by_cases hl3 : layer = 3
  · have hpc2 : t2.pc = base + BitVec.ofNat 64 (4 * (159 + cs + 34)) := by
      simp only [t2, SymState.toState_pc, hbtSymMHash0.res, E.eval, CmpOp.eval, hregs1 .x9 (by decide), hs1, hl3,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      simpa [show 159 + cs + 32 + 2 = 159 + cs + 34 by omega] using bv_reloc_idx base (159 + cs + 32) 2
    have hsubM1 := lay.seg6a_sub 34 3 (by decide)
    have hstM1 := symRun_reloc hbtSymMHash1 hbtIndepMHash1 hsubM1 t2 hpc2 trivial
    set t3 := hbtSymMHash1.res.st.toState t2 (hbtSymMHash1.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * (159 + cs + 34)) - 0x1000#64))
    have hregsM1 : RegsPreserved [.x5] t2 t3 := SymState.regsPreserved hbtPresMHash1 t2 _
    have hmemM1 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil hbtMemNilMHash1 t2 _
    have hshamt : (BitVec.ofNat 64 h + 1#64).toNat % 64 = h + 1 := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]; omega
    have hne : targetLeafWord targetLeaf >>> (h + 1) ≠ BitVec.ofNat 64 baseIdx :=
      targetLeafWord_shr_ne targetLeaf height h baseIdx hh2 hlt (by omega) htl_lt (hnsk hl3)
    refine ⟨k1 + 5, t3, Steps.of_eq ((hst1.trans hstM0).trans hstM1) rfl rfl, by omega, ?_,
      by rw [hregsM1 .x25 (by decide), hregsM0 .x25 (by decide), h25],
      by rw [hregsM1 .x28 (by decide), hregsM0 .x28 (by decide), h28],
      by rw [hregsM1 .x29 (by decide), hregsM0 .x29 (by decide), h29],
      by rw [hregsM1 .x30 (by decide), hregsM0 .x30 (by decide), h30],
      (hregs1.trans (hregsM0.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregsM1.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => ((hmemM1 a).trans (hmemM0 a)).trans (hmem1 a)⟩
    simp only [t3, SymState.toState_pc, hbtSymMHash1.res, E.eval, CmpOp.eval, BinOp.eval,
      hregsM0 .x20 (by decide), hregs1 .x20 (by decide), hs4,
      hregsM0 .x24 (by decide), hregs1 .x24 (by decide), hs8,
      hregsM0 .x25 (by decide), h25, hshamt, bne_iff_ne.mpr hne, ↓reduceIte]
    simpa [show 159 + cs + 34 + 8 = 159 + cs + 42 by omega] using bv_reloc_idx base (159 + cs + 34) 8
  · have hne3 := bv_layer_ne_3 hl hl3
    refine ⟨k1 + 2, t2, Steps.of_eq (hst1.trans hstM0) rfl rfl, by omega, ?_,
      by rw [hregsM0 .x25 (by decide), h25], by rw [hregsM0 .x28 (by decide), h28],
      by rw [hregsM0 .x29 (by decide), h29], by rw [hregsM0 .x30 (by decide), h30],
      hregs1.trans (hregsM0.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => (hmemM0 a).trans (hmem1 a)⟩
    simp only [t2, SymState.toState_pc, hbtSymMHash0.res, E.eval, CmpOp.eval, hregs1 .x9 (by decide), hs1,
      bne_iff_ne.mpr hne3, ↓reduceIte]
    simpa [show 159 + cs + 32 + 10 = 159 + cs + 42 by omega] using bv_reloc_idx base (159 + cs + 32) 10

private theorem hbtStepAd1 {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (u : MachineState) (hupc : u.pc = base + BitVec.ofNat 64 (4 * (229 + cs))) :
    Steps image u 2 2 ((u.setReg .x24 (u.getReg .x24 + 1#64)).setPC (base + BitVec.ofNat 64 (4 * 152))) := by
  have hdec : decodeInstruction 0x001c0c13#32 = some (.base (.ADDI .x24 .x24 1#12)) := rfl
  have hf : fetch image u = some (.base (.ADDI .x24 .x24 1#12)) := by
    rw [CodeAt.fetch_at lay.hSeg7_0 0 0x001c0c13#32 rfl u
      (by rw [hupc, show (BitVec.ofNat 64 (4 * 0)) = 0#64 from rfl, BitVec.add_zero]), hdec]
  have hs : ordinaryStep u (.base (.ADDI .x24 .x24 1#12)) =
      some ((u.setReg .x24 (u.getReg .x24 + 1#64)).setPC (u.pc + 4#64)) := by
    simp only [ordinaryStep, wordResult, show signExtend12 1#12 = 1#64 by decide]; rfl
  have h1 : Steps image u 1 1 ((u.setReg .x24 (u.getReg .x24 + 1#64)).setPC (u.pc + 4#64)) :=
    Steps.step hf hs (Steps.refl _)
  have hpc1 : ((u.setReg .x24 (u.getReg .x24 + 1#64)).setPC (u.pc + 4#64)).pc =
      base + BitVec.ofNat 64 (4 * (230 + cs)) := by
    change u.pc + 4#64 = _
    rw [hupc, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add]
    congr 1; congr 1; omega
  have h2 := lay.hJmpClimb2 _ hpc1
  simpa [MachineState.setPC] using Steps.of_eq (h1.trans h2) rfl rfl

/-- Pop left sibling from `TSTACK[h]` and merge with right child (`rel 159..161` + `170..230` → `152`)
    lockstep-simulating `hQuery (wireH layer tree baseIdx h left right)` (non-merged-root, non-`skip_top`). -/
theorem hbtMerge_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (layer tree height h baseIdx : Nat) (left right : Node) (targetLeaf : Option Nat)
    (hl : layer < 16) (hh1 : 1 ≤ height) (hh2 : height ≤ 10) (hlt : h < height)
    (hbi : 2 * baseIdx + 1 < 4096)
    (hmrg : layer ≠ 3 → h + 1 < height)
    (hnsk : layer = 3 → ∀ tl, targetLeaf = some tl → tl / 2 ^ (h + 1) ≠ baseIdx)
    (htl_lt : ∀ tl, targetLeaf = some tl → tl < 2 ^ height)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * (159 + cs)))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * baseIdx + 1))
    (ha4 : s.getReg .x14 = nodeLo0 right)
    (ha5 : s.getReg .x15 = nodeLo1 right)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right))
    (ht0 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)) = nodeLo0 left)
    (ht8 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)) = nodeLo1 left)
    (ht16 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)) = BitVec.ofNat 64 (nodeHiBit left)) :
    SimRun image s (hQuery (wireH layer tree baseIdx h left right)) 65
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 152) ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
        HoutAt t ans ∧
        t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        cost.steps ≤ 65 ∧ cost.cycles ≤ 197) := by
  obtain ⟨k0, m0, hst0, hk0, hpc0, hm_25, hm_28, hm_29, hm_30, hregs0, hmem0⟩ :=
    hbtMergeToGo_spec lay layer height h baseIdx left targetLeaf hl hh1 hh2 hlt hbi hmrg hnsk htl_lt
      s hpc hs1 hs3 hs4 hs8 hs9 ht0 ht8 ht16
  have hsubGo := lay.seg6b_sub 42 25 (by decide) (by decide)
  have hoblGo : hbtSymMhGo.res.obligs m0 := by
    simp [Result.obligs, hbtSymMhGo.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstGo := symRun_reloc hbtSymMhGo hbtIndepMhGo hsubGo m0 hpc0 hoblGo
  set s3 := hbtSymMhGo.res.st.toState m0 (hbtSymMhGo.res.pc.eval m0 + (base + BitVec.ofNat 64 (4 * (159 + cs + 42)) - 0x1000#64))
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * (226 + cs)) := by
    simp only [s3, SymState.toState_pc, hbtSymMhGo.res, E.eval]; simpa [show 159 + cs + 42 + 25 = 226 + cs by omega] using bv_reloc_idx base (159 + cs + 42) 25
  have hregsGo : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x30] m0 s3 :=
    SymState.regsPreserved hbtPresMhGo m0 _
  have hmemGo : MemEqOutside [(0x1000, 0x1040)] m0 s3 := by
    apply SymState.memEqOutside m0 _
    intro kv hkv a ha; have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [hbtSymMhGo.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hfEc : fetch image s3 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at lay.hSeg6b 25 _ hbtSeg6b_25 s3 (by rw [hpc3, BitVec.add_assoc, bv_ofNat_add]; congr 1; congr 1; omega), decode_ecall]
  have hs3_5 : s3.getReg .x5 = 0#64 := by simp [s3, hbtSymMhGo.res, RegFile.get, E.eval]
  have hs3_10 : s3.getReg .x10 = ADDR_HBUF := by simp [s3, hbtSymMhGo.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s3, hbtSymMhGo.res, RegFile.get, E.eval]
  have hs3_12 : s3.getReg .x12 = ADDR_HOUT := by simp [s3, hbtSymMhGo.res, RegFile.get, E.eval, ADDR_HOUT]
  have hval : hashArgumentsValid s3 = true :=
    hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_10 hs3_11 hs3_12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hm_9 : m0.getReg .x9 = BitVec.ofNat 64 layer := by rw [hregs0 .x9 (by decide), hs1]
  have hm_18 : m0.getReg .x18 = BitVec.ofNat 64 tree := by rw [hregs0 .x18 (by decide), hs2]
  have hm_24 : m0.getReg .x24 = BitVec.ofNat 64 h := by rw [hregs0 .x24 (by decide), hs8]
  have hm_14 : m0.getReg .x14 = nodeLo0 right := by rw [hregs0 .x14 (by decide), ha4]
  have hm_15 : m0.getReg .x15 = nodeLo1 right := by rw [hregs0 .x15 (by decide), ha5]
  have hm_16 : m0.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right) := by rw [hregs0 .x16 (by decide), ha6]
  have hq : hashInput s3 = wireH layer tree baseIdx h left right := by
    rw [hashInput_eq_mkQuery s3 ADDR_HBUF 1 le_rfl hs3_10 hs3_11 (by decide) (by decide)]
    unfold wireH wireCircuit
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [s3, SymState.toState_getMem, hbtSymMhGo.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hm_9, hm_24, hm_25, hm_16, hm_30]
      rw [show (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)) = 0x1000#64 by decide]
      simp only [show (0x1000#64 : Word) ≠ 0x1038#64 by decide, show (0x1000#64 : Word) ≠ 0x1030#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1028#64 by decide, show (0x1000#64 : Word) ≠ 0x1020#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1018#64 by decide, show (0x1000#64 : Word) ≠ 0x1010#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
      have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
      have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
      have hsh41 : (41#64 : Word).toNat % 64 = 41 := rfl
      rw [hsh12, hsh16, hsh28, hsh40, hsh41]
      exact packHdr0_H_ht layer baseIdx h left right hl (by omega) (by omega)
    · simp [s3, SymState.toState_getMem, hbtSymMhGo.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hm_18]
    · simp [s3, SymState.toState_getMem, hbtSymMhGo.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hm_28, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMhGo.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hm_29, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMhGo.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hm_14, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMhGo.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hm_15, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMhGo.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMhGo.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, nodesPayloadWord]
  have hHR := hbtHashRed56_spec lay.hBaseAl (226 + cs) lay.hHoutRed
    (by have h := lay.seg6b_sub 68 1 (by decide) (by decide); rw [hbtBlkRed56_seg6, show 4 * (159 + cs + 68) = 4 * (226 + cs + 1) by omega] at h; exact h)
    (fun u hu => by have h := lay.hCallHR2 u (by rwa [show 226 + cs + 2 = 228 + cs by omega] at hu); rwa [show 229 + cs = 226 + cs + 3 by omega] at h) s3 hpc3 hfEc hs3_5 hval hq hs3_12
  have hst_0_3 : Steps image s (k0 + 25) (k0 + 25) s3 := Steps.of_eq (hst0.trans hstGo) rfl rfl
  have hpost := (SimRun.steps_then hst_0_3 hHR).then_steps
    (f := fun u => (u.setReg .x24 (u.getReg .x24 + 1#64)).setPC (base + BitVec.ofNat 64 (4 * 152)))
    (k := 2) (cyc := 2)
    (fun u _ _ ⟨_, ⟨hupc, _⟩, _, _⟩ _ => hbtStepAd1 lay u (by rw [hupc, show 226 + cs + 3 = 229 + cs by omega]))
  refine hpost.conseq (m₂ := 65) (by omega) ?_
  rintro t ans c ⟨u, c', ⟨c'', ⟨hupc, h14, h15, h16, hhout, hr, hm, hcs, hcc⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hregsPost : RegsPreserved [.x24] u ((u.setReg .x24 (u.getReg .x24 + 1#64)).setPC (base + BitVec.ofNat 64 (4 * 152))) := fun r hr' => by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by intro heq; subst heq; exact hr' (by decide))]
  have hmemPost : ∀ a, ((u.setReg .x24 (u.getReg .x24 + 1#64)).setPC (base + BitVec.ofNat 64 (4 * 152))).getMem a = u.getMem a := fun a => by
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hregs_0_3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x25, .x28, .x29, .x30] s s3 :=
    hregs0.trans hregsGo (by decide) (by decide)
  refine ⟨rfl, by rw [hregsPost .x14 (by decide), h14], by rw [hregsPost .x15 (by decide), h15],
    by rw [hregsPost .x16 (by decide), h16], hhout.of_eq hmemPost, ?_,
    by rw [hregsPost .x25 (by decide), hr .x25 (by decide), hregsGo .x25 (by decide), hm_25],
    (hregs_0_3.trans hr (by decide) (by decide)).trans (hregsPost.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a ha => by
      rw [hmemPost a, hm a (fun r hr => by simp at hr; rw [hr]; exact ha _ (by simp)),
        hmemGo a (fun r hr => by simp at hr; rw [hr]; exact ha _ (by simp)), hmem0 a], ?_, ?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      hr .x24 (by decide), hregsGo .x24 (by decide), hm_24,
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, hcc, blocks_wireH, ORACLE_QUERY_RISCV_CYCLES]; omega

def treehashMRet (targetLeaf : Option Nat) (k baseIdx : Nat)
    (root : BitVec 256) (lRes rRes : BitVec 256 × List Node × List Node) : BitVec 256 × List Node × List Node :=
  match targetLeaf with
  | none => (root, [], [])
  | some tl =>
      if tl / 2 ^ k = 2 * baseIdx then (root, lRes.2.1 ++ [merkleNodeOf rRes.1], lRes.2.2)
      else if tl / 2 ^ k = 2 * baseIdx + 1 then (root, rRes.2.1 ++ [merkleNodeOf lRes.1], rRes.2.2)
      else (root, [], [])

theorem getD_append_sing (xs : List Node) (x : Node) (h : Nat) :
    (xs ++ [x]).getD h 0 = if h < xs.length then xs.getD h 0 else if h = xs.length then x else 0 := by
  by_cases h1 : h < xs.length
  · rw [if_pos h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · by_cases h2 : h = xs.length
    · subst h2
      rw [if_neg (lt_irrefl _), if_pos rfl, List.getD_eq_getElem?_getD,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    · have hge : xs.length ≤ h := by omega
      have hsub : h - xs.length = (h - xs.length - 1) + 1 := by omega
      rw [if_neg h1, if_neg h2, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hge, hsub, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none]

theorem treehashM_ret_eq (targetLeaf : Option Nat) (k baseIdx : Nat)
    (root : BitVec 256) (lRes rRes : BitVec 256 × List Node × List Node) :
    (match targetLeaf with
      | none => pure (root, [], [])
      | some tl =>
          if tl / 2 ^ k = 2 * baseIdx then pure (root, lRes.2.1 ++ [merkleNodeOf rRes.1], lRes.2.2)
          else if tl / 2 ^ k = 2 * baseIdx + 1 then pure (root, rRes.2.1 ++ [merkleNodeOf lRes.1], rRes.2.2)
          else pure (root, [], []) : OracleComp HashSpec (BitVec 256 × List Node × List Node)) =
    pure (treehashMRet targetLeaf k baseIdx root lRes rRes) := by
  cases targetLeaf with
  | none => rfl
  | some tl => dsimp only [treehashMRet]; split_ifs <;> rfl

/-- Upper bound on RV64IM steps for a height-`k` subtree (`k ≤ 10`). -/
def subtreeMaxSteps : Nat → Nat
  | 0 => 55100
  | k + 1 => 2 * subtreeMaxSteps k + 120

/-- Upper bound on RV64IM cycles for a height-`k` subtree (`k ≤ 10`). -/
def subtreeMaxCycles : Nat → Nat
  | 0 => 314100
  | k + 1 => 2 * subtreeMaxCycles k + 260

/-- `NARR` slots written by the height-`k` subtree rooted at `baseIdx`: the target leaf's chain slots and
    auth slots `ab + h` (`h < k`) when the target lies below it, or the auth slot `ab + k` when the
    subtree is the target path's sibling at height `k`. -/
def hbtSubW (targetLeaf : Option Nat) (layer ob ab s1 height k baseIdx : Nat) (j : Nat) : Prop :=
  ∃ tl, targetLeaf = some tl ∧
    ((tl / 2 ^ k = baseIdx ∧ ((∃ ci < htL layer, j = chainIdxNat layer ob s1 ci) ∨ (∃ h < k, j = ab + h))) ∨
     (k < height ∧ tl / 2 ^ k = baseIdx ^^^ 1 ∧ j = ab + k))

theorem div_pow_succ (tl k : Nat) : tl / 2 ^ (k + 1) = (tl / 2 ^ k) / 2 := by
  rw [pow_succ, ← Nat.div_div_eq_div_mul]

theorem hbtSubW_left {targetLeaf : Option Nat} {layer ob ab s1 height k b j : Nat}
    (h : hbtSubW targetLeaf layer ob ab s1 height k (2 * b) j) :
    hbtSubW targetLeaf layer ob ab s1 height (k + 1) b j := by
  obtain ⟨tl, htl, ⟨hin, hc | ⟨h', hh', hj⟩⟩ | ⟨hk, hsib, hj⟩⟩ := h
  · exact ⟨tl, htl, Or.inl ⟨by rw [div_pow_succ, hin]; omega, Or.inl hc⟩⟩
  · exact ⟨tl, htl, Or.inl ⟨by rw [div_pow_succ, hin]; omega, Or.inr ⟨h', by omega, hj⟩⟩⟩
  · rw [two_mul_xor_one] at hsib
    exact ⟨tl, htl, Or.inl ⟨by rw [div_pow_succ, hsib]; omega, Or.inr ⟨k, by omega, hj⟩⟩⟩

theorem hbtSubW_right {targetLeaf : Option Nat} {layer ob ab s1 height k b j : Nat}
    (h : hbtSubW targetLeaf layer ob ab s1 height k (2 * b + 1) j) :
    hbtSubW targetLeaf layer ob ab s1 height (k + 1) b j := by
  obtain ⟨tl, htl, ⟨hin, hc | ⟨h', hh', hj⟩⟩ | ⟨hk, hsib, hj⟩⟩ := h
  · exact ⟨tl, htl, Or.inl ⟨by rw [div_pow_succ, hin]; omega, Or.inl hc⟩⟩
  · exact ⟨tl, htl, Or.inl ⟨by rw [div_pow_succ, hin]; omega, Or.inr ⟨h', by omega, hj⟩⟩⟩
  · rw [two_mul_add_one_xor_one] at hsib
    exact ⟨tl, htl, Or.inl ⟨by rw [div_pow_succ, hsib]; omega, Or.inr ⟨k, by omega, hj⟩⟩⟩

theorem hbtSubW_auth {targetLeaf : Option Nat} {layer ob ab s1 height k b j : Nat}
    (h : ∃ tl, targetLeaf = some tl ∧ k < height ∧ b = (tl / 2 ^ k) ^^^ 1 ∧ j = ab + k) :
    hbtSubW targetLeaf layer ob ab s1 height k b j := by
  obtain ⟨tl, htl, hk, hm, hj⟩ := h
  exact ⟨tl, htl, Or.inr ⟨hk, nat_xor_one_symm hm, hj⟩⟩

/-- Inside the subtree of the target, a slot that is neither a chain slot nor an auth slot `< k` is untouched. -/
theorem hbtSubW_not_in {targetLeaf : Option Nat} {layer ob ab s1 height k b j tl : Nat}
    (htl : targetLeaf = some tl) (hin : tl / 2 ^ k = b)
    (hjc : ∀ ci < htL layer, j ≠ chainIdxNat layer ob s1 ci) (hja : ∀ h < k, j ≠ ab + h) :
    ¬ hbtSubW targetLeaf layer ob ab s1 height k b j := by
  rintro ⟨tl', htl', ⟨_, ⟨ci, hci, hj⟩ | ⟨h, hh, hj⟩⟩ | ⟨_, hsib, _⟩⟩
  · exact hjc ci hci hj
  · exact hja h hh hj
  · rw [htl] at htl'; injection htl' with he; subst he
    rw [hin] at hsib; exact nat_xor_one_ne b hsib.symm

/-- Off the target's subtree, only the sibling auth slot `ab + k` can be written. -/
theorem hbtSubW_not_sib {targetLeaf : Option Nat} {layer ob ab s1 height k b j tl : Nat}
    (htl : targetLeaf = some tl) (hne : tl / 2 ^ k ≠ b) (hj : j ≠ ab + k) :
    ¬ hbtSubW targetLeaf layer ob ab s1 height k b j := by
  rintro ⟨tl', htl', ⟨hin, _⟩ | ⟨_, _, hj'⟩⟩
  · rw [htl] at htl'; injection htl' with he; subst he; exact hne hin
  · exact hj hj'

/-- Post-order subtree induction (`rel 10` → `rel 144`): lockstep-simulates `Scheme.treehashM`
    on the height-`k` subtree rooted at `(k, baseIdx)`, preserving `TSTACK` slots `≥ k`, the saved
    stack frame `[sp - 48, sp - 8)`, and every `NARR` slot outside `hbtSubW`. -/
theorem hbtSubtree_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (skSeed : BitVec 128) (layer tree height ob ab s1 : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (sp : Word)
    (hl : layer < 16) (hl4 : layer < 4) (hskip : cs = 0 ∨ layer ≠ 3) (hh1 : 1 ≤ height) (hh2 : height ≤ 10)
    (htl_lt : ∀ tl, targetLeaf = some tl → tl < 2 ^ height)
    (htl_pres : ∀ tl, targetLeaf = some tl → tl < htN layer)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hcfg : ∀ tl, targetLeaf = some tl →
      (∀ ci < htL layer, chainIdxNat layer ob s1 ci < N_NARR) ∧
      (∀ a b, a < htL layer → b < htL layer → chainIdxNat layer ob s1 a = chainIdxNat layer ob s1 b → a = b) ∧
      (∀ ci < htL layer, ∀ h < height, chainIdxNat layer ob s1 ci ≠ ab + h) ∧
      ab + height ≤ N_NARR ∧ ob < 2 ^ 32 ∧ s1 < 2 ^ 32) :
    ∀ (k baseIdx : Nat) (s : MachineState),
      k ≤ height → (baseIdx + 1) * 2 ^ k ≤ 2 ^ height →
      (layer ≠ 3 → k < height) →
      (layer = 3 → ∀ tl, targetLeaf = some tl → tl / 2 ^ k ≠ baseIdx) →
      s.pc = base + BitVec.ofNat 64 (4 * 10) →
      s.getReg .x2 = sp - 48#64 →
      s.getReg .x8 = BitVec.ofNat 64 ab →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x19 = BitVec.ofNat 64 height →
      s.getReg .x20 = targetLeafWord targetLeaf →
      s.getReg .x21 = BitVec.ofNat 64 ob →
      s.getReg .x22 = BitVec.ofNat 64 (baseIdx * 2 ^ k) →
      s.getReg .x23 = BitVec.ofNat 64 (2 ^ height) →
      s.getReg .x26 = BitVec.ofNat 64 (htL layer) →
      s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1) →
      s.getReg .x17 = 1#64 →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      s.getMem (htNAddr layer) = BitVec.ofNat 64 (htN layer) →
      (∀ tl, targetLeaf = some tl →
        s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1 ∧
        ∃ vf, saveV = some vf ∧ ∀ ci < htL layer, vf ci ≤ htW layer - 1 ∧
          (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) →
      SimRun image s (treehashM skSeed layer tree targetLeaf saveV k baseIdx) (subtreeMaxSteps k)
        (fun t res cost =>
          t.pc = base + BitVec.ofNat 64 (4 * (159 + cs)) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ k - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 k ∧
          t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
          t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
          (k ≠ 0 → HoutAt t res.1) ∧
          RegsPreserved hbtBodyClob s t ∧
          HighMemEqOutside (htBuildTreeMem sp) s t ∧
          NarrEqExcept (hbtSubW targetLeaf layer ob ab s1 height k baseIdx) s t ∧
          StackSavedPreserved sp s t ∧
          TStackPreservedFrom k s t ∧
          (∀ tl, targetLeaf = some tl → tl / 2 ^ k = baseIdx →
            res.2.1.length = k ∧ res.2.2.length = htL layer ∧
            (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.2.getD ci 0)) ∧
            (∀ h < k, NarrAt t (ab + h) (res.2.1.getD h 0) ∧ InMerkle (res.2.1.getD h 0))) ∧
          (∀ tl, targetLeaf = some tl → k < height → tl / 2 ^ k = baseIdx ^^^ 1 →
            NarrAt t (ab + k) (merkleNodeOf res.1)) ∧
          cost.steps ≤ subtreeMaxSteps k ∧ cost.cycles ≤ subtreeMaxCycles k) := by
  have hmem_sub : ∀ rng₁ ∈ ([(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10),
      (sp.toNat - 8, sp.toNat)] : List (Nat × Nat)),
      ∃ rng₂ ∈ htBuildTreeMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0x1000, 0x11c0), by simp [htBuildTreeMem], le_rfl, le_rfl⟩
    · exact ⟨(0x1200, 0x1220), by simp [htBuildTreeMem], le_rfl, le_rfl⟩
    · exact ⟨(0x2800, 0x2980), by simp [htBuildTreeMem], le_rfl, le_rfl⟩
    · exact ⟨(0x2a00, 0x2a80), by simp [htBuildTreeMem], le_rfl, by decide⟩
    · exact ⟨(sp.toNat - 48, sp.toNat), by simp [htBuildTreeMem], by dsimp only; omega, le_rfl⟩
  intro k
  induction k with
  | zero =>
    intro baseIdx s _ hbound hmrg hnsk hpc hsp hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs10 hs11 hs17 hsk0 hsk1 hN hsave
    have h2pow_le : 2 ^ height ≤ 1024 := Nat.pow_le_pow_right (by decide) hh2
    have hbi_lt : baseIdx < 4096 := by simp at hbound; omega
    unfold treehashM
    by_cases hpres : baseIdx < htN layer
    · rw [if_pos hpres]
      have hleaf := hbtLeaf_spec lay skSeed layer tree baseIdx ob s1 targetLeaf saveV sp
        hl hbi_lt (fun x hx => lt_of_lt_of_le (htl_lt x hx) (by omega))
        (fun h hl3 => hnsk hl3 baseIdx h (by simp)) hpres hsp_al hsp_lo hsp_hi
        s hpc hsp hs1 hs2 hs4 hs5 (by simpa using hs6) hs10 hs11 hs17 hsk0 hsk1 hN
        (fun h => by
          obtain ⟨hlt, hinj, _, _, hob, hs1b⟩ := hcfg baseIdx h
          obtain ⟨hct, vf, hvf, hdigs⟩ := hsave baseIdx h
          exact ⟨hlt, hinj, hob, hs1b, hct, vf, hvf, hdigs⟩)
      refine (SimRun.bind (ideal₂ := fun r => pure (r.1, [], r.2)) (m₂ := 18)
        (P₂ := fun _ _ _ t res c2 =>
          t.pc = base + BitVec.ofNat 64 (4 * (159 + cs)) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ 0 - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 0 ∧
          t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
          t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
          (0 ≠ 0 → HoutAt t res.1) ∧
          RegsPreserved hbtBodyClob s t ∧
          HighMemEqOutside (htBuildTreeMem sp) s t ∧
          NarrEqExcept (hbtSubW targetLeaf layer ob ab s1 height 0 baseIdx) s t ∧
          StackSavedPreserved sp s t ∧
          TStackPreservedFrom 0 s t ∧
          (∀ tl, targetLeaf = some tl → tl / 2 ^ 0 = baseIdx →
            res.2.1.length = 0 ∧ res.2.2.length = htL layer ∧
            (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.2.getD ci 0)) ∧
            (∀ h < 0, NarrAt t (ab + h) (res.2.1.getD h 0) ∧ InMerkle (res.2.1.getD h 0))) ∧
          (∀ tl, targetLeaf = some tl → 0 < height → tl / 2 ^ 0 = baseIdx ^^^ 1 →
            NarrAt t (ab + 0) (merkleNodeOf res.1)) ∧
          ∃ kA, kA ≤ 18 ∧ c2 = ⟨kA, kA, 0, 0⟩)
        hleaf (fun s1' lRes c1 ⟨hs1_pc, hlen2, hs1_14, hs1_15, hs1_16, hs1_hout, hs1_22, hs1_24, hs1_25,
            hregsL, hhighL, hnarrL, hsvL, hstL, hcyL⟩ _ => by
          obtain ⟨kA, t, hstA, hkA, htpc, hregsA, hhighA, htsA, hnarrA, hauthA⟩ :=
            hbtAuthCheckSkip_spec lay layer height 0 baseIdx ab targetLeaf (merkleNodeOf lRes.1) hl hskip hh1 hh2 (Nat.zero_le _) hbi_lt htl_lt
              s1' hs1_pc (by rw [hregsL .x8 (by decide), hs0]) (by rw [hregsL .x9 (by decide), hs1]) (by rw [hregsL .x19 (by decide), hs3])
              (by rw [hregsL .x20 (by decide), hs4]) hs1_24 hs1_25 hs1_14 hs1_15 hs1_16
              (fun tl htl _ _ => by have := (hcfg tl htl).2.2.2.1; omega)
          refine (SimRun.of_steps_val (lRes.1, [], lRes.2) hstA).conseq (m₂ := 18) hkA ?_
          rintro t' res c2 ⟨ht', rfl, rfl⟩ _
          subst t'
          have hhigh_all : HighMemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10),
              (sp.toNat - 8, sp.toNat)] s t := hhighL.trans (hhighA.mono (by simp))
          have hts_all : TStackPreservedFrom 0 s t := by
            have htsL : TStackPreservedFrom 0 s s1' := fun j _ hj =>
              have hgo : ∀ off : Nat, off < 24 →
                  s1'.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) = s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff => by
                have ha : (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)).toNat = 0x1600 + 32 * j + off := by
                  simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                exact hhighL _ (by omega) (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
              ⟨by simpa using hgo 0 (by omega), hgo 8 (by omega), hgo 16 (by omega)⟩
            exact htsL.trans htsA
          have hstk : StackSavedPreserved sp s t :=
            StackSavedPreserved.of_highMem hhigh_all hsp_al hsp_lo hsp_hi (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
          refine ⟨htpc, by rw [hregsA .x22 (by decide), hs1_22]; congr 1; simp,
            by rw [hregsA .x24 (by decide), hs1_24], by rw [hregsA .x25 (by decide), hs1_25],
            by rw [hregsA .x14 (by decide), hs1_14], by rw [hregsA .x15 (by decide), hs1_15],
            by rw [hregsA .x16 (by decide), hs1_16],
            fun h0 => absurd rfl h0,
            hregsL.trans hregsA (by decide) (by decide),
            hhigh_all.mono hmem_sub,
            (hnarrL.mono (fun j ⟨h1, ci, hci, hj⟩ => ⟨baseIdx, h1, Or.inl ⟨by simp, Or.inl ⟨ci, hci, hj⟩⟩⟩)).trans
              (hnarrA.mono (fun j ⟨tl, htl, hlt, hm, hj⟩ => ⟨tl, htl, Or.inr ⟨hlt, nat_xor_one_symm hm, hj⟩⟩)),
            hstk, hts_all, ?_, ?_, kA, hkA, rfl⟩
          · intro tl htl heq; simp only [pow_zero, Nat.div_one] at heq; subst heq
            refine ⟨rfl, by rw [hlen2, if_pos htl], fun ci hci => ?_, fun _ h0 => by omega⟩
            exact hnarrA.narrAt ((hcfg tl htl).1 ci hci)
              (fun ⟨tl', htl', _, hm, _⟩ => by
                rw [htl] at htl'; injection htl' with h'; subst h'
                simp only [pow_zero, Nat.div_one] at hm; exact nat_xor_one_ne tl hm.symm)
              (hsvL htl ci hci)
          · intro tl htl hlt hsib
            exact hauthA tl htl hlt (nat_xor_one_symm hsib))).conseq
          (m₂ := subtreeMaxSteps 0) (by unfold subtreeMaxSteps; omega) ?_
      rintro t res c ⟨s1', lRes, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hstL, hcyL⟩, _,
        ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2, kA, hkA, rfl⟩, _, rfl⟩ _
      exact ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2,
        by simp only [ExecCost.add, subtreeMaxSteps]; omega,
        by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩
    · -- EXT-PAD SECRET PAD LEAF (`htN layer ≤ baseIdx`): `padLeafM` (PRF pair `0` + 2-endpoint WOTS leaf)
      rw [if_neg hpres]
      have hpadL := hbtPadLeaf_spec lay skSeed layer tree baseIdx hl hbi_lt hpres s hpc hs1 hs2
        (by simpa using hs6) hs10 hsk0 hsk1 hN
      refine (SimRun.bind (ideal₂ := fun nd => pure (nd, ([] : List Node), ([] : List Node))) (m₂ := 18)
        (P₂ := fun _ _ _ t res c2 =>
          t.pc = base + BitVec.ofNat 64 (4 * (159 + cs)) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ 0 - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 0 ∧
          t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
          t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
          (0 ≠ 0 → HoutAt t res.1) ∧
          RegsPreserved hbtBodyClob s t ∧
          HighMemEqOutside (htBuildTreeMem sp) s t ∧
          NarrEqExcept (hbtSubW targetLeaf layer ob ab s1 height 0 baseIdx) s t ∧
          StackSavedPreserved sp s t ∧
          TStackPreservedFrom 0 s t ∧
          (∀ tl, targetLeaf = some tl → tl / 2 ^ 0 = baseIdx →
            res.2.1.length = 0 ∧ res.2.2.length = htL layer ∧
            (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.2.getD ci 0)) ∧
            (∀ h < 0, NarrAt t (ab + h) (res.2.1.getD h 0) ∧ InMerkle (res.2.1.getD h 0))) ∧
          (∀ tl, targetLeaf = some tl → 0 < height → tl / 2 ^ 0 = baseIdx ^^^ 1 →
            NarrAt t (ab + 0) (merkleNodeOf res.1)) ∧
          ∃ kA, kA ≤ 18 ∧ c2 = ⟨kA, kA, 0, 0⟩)
        hpadL (fun s1' nd c1 ⟨hs1_pc, hs1_14, hs1_15, hs1_16, hs1_hout, hs1_22, hs1_24, hs1_25,
            hregsL, hmemL, hstL, hcyL⟩ _ => by
          have hL_disj : ∀ rng ∈ ([(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980)] : List (Nat × Nat)),
              rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := by decide
          have hhighL : HighMemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10),
              (sp.toNat - 8, sp.toNat)] s s1' := fun a _ h2 => hmemL a (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;> exact h2 _ (by simp))
          have hnarrL : NarrEqExcept (hbtSubW targetLeaf layer ob ab s1 height 0 baseIdx) s s1' :=
            NarrEqExcept.of_memEqOutside hmemL hL_disj
          obtain ⟨kA, t, hstA, hkA, htpc, hregsA, hhighA, htsA, hnarrA, hauthA⟩ :=
            hbtAuthCheckSkip_spec lay layer height 0 baseIdx ab targetLeaf (merkleNodeOf nd) hl hskip hh1 hh2 (Nat.zero_le _) hbi_lt htl_lt
              s1' hs1_pc (by rw [hregsL .x8 (by decide), hs0]) (by rw [hregsL .x9 (by decide), hs1]) (by rw [hregsL .x19 (by decide), hs3])
              (by rw [hregsL .x20 (by decide), hs4]) hs1_24 hs1_25 hs1_14 hs1_15 hs1_16
              (fun tl htl _ _ => by have := (hcfg tl htl).2.2.2.1; omega)
          refine (SimRun.of_steps_val (nd, ([] : List Node), ([] : List Node)) hstA).conseq (m₂ := 18) hkA ?_
          rintro t' res c2 ⟨ht', rfl, rfl⟩ _
          subst t'
          have hhigh_all : HighMemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10),
              (sp.toNat - 8, sp.toNat)] s t := hhighL.trans (hhighA.mono (by simp))
          have hts_all : TStackPreservedFrom 0 s t := by
            have htsL : TStackPreservedFrom 0 s s1' := fun j _ hj =>
              have hgo : ∀ off : Nat, off < 24 →
                  s1'.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) = s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff => by
                have ha : (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)).toNat = 0x1600 + 32 * j + off := by
                  simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                exact hhighL _ (by omega) (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
              ⟨by simpa using hgo 0 (by omega), hgo 8 (by omega), hgo 16 (by omega)⟩
            exact htsL.trans htsA
          have hstk : StackSavedPreserved sp s t :=
            StackSavedPreserved.of_highMem hhigh_all hsp_al hsp_lo hsp_hi (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
          refine ⟨htpc, by rw [hregsA .x22 (by decide), hs1_22]; congr 1; simp,
            by rw [hregsA .x24 (by decide), hs1_24], by rw [hregsA .x25 (by decide), hs1_25],
            by rw [hregsA .x14 (by decide), hs1_14], by rw [hregsA .x15 (by decide), hs1_15],
            by rw [hregsA .x16 (by decide), hs1_16],
            fun h0 => absurd rfl h0,
            hregsL.trans hregsA (by decide) (by decide),
            hhigh_all.mono hmem_sub,
            hnarrL.trans
              (hnarrA.mono (fun j ⟨tl, htl, hlt, hm, hj⟩ => ⟨tl, htl, Or.inr ⟨hlt, nat_xor_one_symm hm, hj⟩⟩)),
            hstk, hts_all, ?_, ?_, kA, hkA, rfl⟩
          · intro tl htl heq; simp only [pow_zero, Nat.div_one] at heq; subst heq
            exact absurd (htl_pres tl htl) hpres
          · intro tl htl hlt hsib
            exact hauthA tl htl hlt (nat_xor_one_symm hsib))).conseq
          (m₂ := subtreeMaxSteps 0) (by unfold subtreeMaxSteps; omega) ?_
      rintro t res c ⟨s1', lRes, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, hstL, hcyL⟩, _,
        ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2, kA, hkA, rfl⟩, _, rfl⟩ _
      exact ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2,
        by simp only [ExecCost.add, subtreeMaxSteps]; omega,
        by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩
  | succ k ih =>
    intro baseIdx s hk_le hbound hmrg hnsk hpc hsp hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs10 hs11 hs17 hsk0 hsk1 hN hsave
    have hk_lt : k < height := by omega
    have h2pow_le : 2 ^ height ≤ 1024 := Nat.pow_le_pow_right (by decide) hh2
    have hbi_boundL : (2 * baseIdx + 1) * 2 ^ k ≤ 2 ^ height := by
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hlt : (2 * baseIdx + 1) * 2 ^ k < (baseIdx + 1) * 2 ^ (k + 1) := by
        rw [pow_succ']; nlinarith
      omega
    have hbi_boundR : (2 * baseIdx + 1 + 1) * 2 ^ k ≤ 2 ^ height := by
      have heq : (2 * baseIdx + 1 + 1) * 2 ^ k = (baseIdx + 1) * 2 ^ (k + 1) := by
        rw [pow_succ']; ring
      rw [heq]; exact hbound
    have hbi2_lt : 2 * baseIdx + 1 < 4096 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have h2 : (2 * baseIdx + 1) * 1 ≤ (2 * baseIdx + 1) * 2 ^ k := Nat.mul_le_mul_left _ h1
      omega
    -- 1. Left subtree `(k, 2 * baseIdx)`
    have hleft := ih (2 * baseIdx) s (by omega) hbi_boundL
      (fun hne => by have := hmrg hne; omega)
      (fun hl3 tl htl heq => hnsk hl3 tl htl (by rw [div_pow_succ, heq]; omega))
      hpc hsp hs0 hs1 hs2 hs3 hs4 hs5
      (by rw [hs6, show 2 * baseIdx * 2 ^ k = baseIdx * 2 ^ (k + 1) by rw [pow_succ']; ring])
      hs7 hs10 hs11 hs17 hsk0 hsk1 hN hsave
    unfold treehashM
    refine (SimRun.bind (m₂ := 13 + subtreeMaxSteps k + (65 + 18))
      (P₂ := fun _ _ _ t (res : BitVec 256 × List Node × List Node) c234 =>
        t.pc = base + BitVec.ofNat 64 (4 * (159 + cs)) ∧
        t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
        t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
        (k + 1 ≠ 0 → HoutAt t res.1) ∧
        RegsPreserved hbtBodyClob s t ∧
        HighMemEqOutside (htBuildTreeMem sp) s t ∧
        NarrEqExcept (hbtSubW targetLeaf layer ob ab s1 height (k + 1) baseIdx) s t ∧
        StackSavedPreserved sp s t ∧
        TStackPreservedFrom (k + 1) s t ∧
        (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) = baseIdx →
          res.2.1.length = k + 1 ∧ res.2.2.length = htL layer ∧
          (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.2.getD ci 0)) ∧
          (∀ h < k + 1, NarrAt t (ab + h) (res.2.1.getD h 0) ∧ InMerkle (res.2.1.getD h 0))) ∧
        (∀ tl, targetLeaf = some tl → k + 1 < height → tl / 2 ^ (k + 1) = baseIdx ^^^ 1 →
          NarrAt t (ab + (k + 1)) (merkleNodeOf res.1)) ∧
        c234.steps ≤ 13 + subtreeMaxSteps k + 65 + 18 ∧
        c234.cycles ≤ 13 + subtreeMaxCycles k + 197 + 18)
      hleft (fun s1' lRes c1
      ⟨hs1_pc, hs1_22, hs1_24, hs1_25, hs1_14, hs1_15, hs1_16, hs1_hout, hregsL, hhighL, hnarrL, hstkL, htsL,
        hinL, hsibL, hstL, hcyL⟩ _ => by
      -- 2. Push left root onto `TSTACK[k]` and advance `s6` to `(2*baseIdx + 1) * 2^k`
      have hleafL_next : ((2 * baseIdx + 1) * 2 ^ k - 1) + 1 = (2 * baseIdx + 1) * 2 ^ k := by
        have h2 : 0 < (2 * baseIdx + 1) * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
        omega
      have hleafL_lt : ((2 * baseIdx + 1) * 2 ^ k - 1) + 1 < 2 ^ height := by
        rw [hleafL_next]
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hlt : (2 * baseIdx + 1) * 2 ^ k < (baseIdx + 1) * 2 ^ (k + 1) := by
          rw [pow_succ']; nlinarith
        omega
      obtain ⟨s2, hstPush, hs2_pc, hs2_22, hs2_t0, hs2_t8, hs2_t16, hregsPush, hmemPush⟩ :=
        hbtPushNext_spec lay height k baseIdx ((2 * baseIdx + 1) * 2 ^ k - 1) (merkleNodeOf lRes.1)
          hh1 hh2 hk_lt (by omega) hleafL_lt s1' hs1_pc
          (by rw [hregsL .x19 (by decide), hs3]) hs1_22 (by rw [hregsL .x23 (by decide), hs7])
          hs1_24 hs1_25 hs1_14 hs1_15 hs1_16
      have hpush_disj : ∀ rng ∈ ([(0x1600 + 32 * k, 0x1600 + 32 * k + 24)] : List (Nat × Nat)),
          rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := fun r hr => by simp at hr; rw [hr]; left; omega
      have hnarrPush : ∀ W, NarrEqExcept W s1' s2 := fun W => NarrEqExcept.of_memEqOutside hmemPush hpush_disj
      have hhighPush : HighMemEqOutside (htBuildTreeMem sp) s1' s2 :=
        (HighMemEqOutside.of_memEqOutside hmemPush).mono (fun r hr => by
          simp at hr; rw [hr]; exact ⟨(0x1600, 0x1740), by simp [htBuildTreeMem], by omega, by omega⟩)
      have hhigh_0_2 : HighMemEqOutside (htBuildTreeMem sp) s s2 := hhighL.trans hhighPush
      have hstk_0_2 : StackSavedPreserved sp s s2 :=
        hstkL.trans (StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemPush) hsp_al hsp_lo hsp_hi
          (fun r hr => by simp at hr; rw [hr]; left; omega))
      have hts_1_2 : TStackPreservedFrom (k + 1) s1' s2 := fun j hkj hj => by
        have hgo : ∀ off : Nat, off < 24 →
            s2.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) = s1'.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff =>
          hmemPush _ (fun r hr => by
            simp at hr; rw [hr]; right
            simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        exact ⟨by simpa using hgo 0 (by omega), hgo 8 (by omega), hgo 16 (by omega)⟩
      have hregs_0_2 : RegsPreserved hbtBodyClob s s2 := hregsL.trans hregsPush (by decide) (by decide)
      -- 3. Right subtree `(k, 2 * baseIdx + 1)`
      have hright := ih (2 * baseIdx + 1) s2 (by omega) hbi_boundR
        (fun hne => by have := hmrg hne; omega)
        (fun hl3 tl htl heq => hnsk hl3 tl htl (by rw [div_pow_succ, heq]; omega))
        hs2_pc
        (by rw [hregs_0_2 .x2 (by decide), hsp]) (by rw [hregs_0_2 .x8 (by decide), hs0])
        (by rw [hregs_0_2 .x9 (by decide), hs1])
        (by rw [hregs_0_2 .x18 (by decide), hs2]) (by rw [hregs_0_2 .x19 (by decide), hs3])
        (by rw [hregs_0_2 .x20 (by decide), hs4]) (by rw [hregs_0_2 .x21 (by decide), hs5])
        (by rw [hs2_22, hleafL_next]) (by rw [hregs_0_2 .x23 (by decide), hs7])
        (by rw [hregs_0_2 .x26 (by decide), hs10]) (by rw [hregs_0_2 .x27 (by decide), hs11])
        (by rw [hregs_0_2 .x17 (by decide), hs17])
        (by rw [hhigh_0_2.getMem_low hsp_lo 16#64 (by decide), hsk0])
        (by rw [hhigh_0_2.getMem_low hsp_lo 24#64 (by decide), hsk1])
        (by rw [hhigh_0_2.getMem_htN hsp_lo layer hl4, hN])
        (fun tl htl => by
          obtain ⟨hct, vf, hvf, hdigs⟩ := hsave tl htl
          exact ⟨by rw [hhigh_0_2.getMem_ctrs6 hsp_lo]; exact hct, vf, hvf, fun ci hci =>
            ⟨(hdigs ci hci).1, by rw [hhigh_0_2.getByte_digits hsp_lo (lt_of_lt_of_le hci (htL_le_24 layer))]; exact (hdigs ci hci).2⟩⟩)
      have hstepR := SimRun.steps_then hstPush hright
      refine (SimRun.bind (m₂ := 65 + 18)
        (P₂ := fun _ _ _ t (res : BitVec 256 × List Node × List Node) c34 =>
          t.pc = base + BitVec.ofNat 64 (4 * (159 + cs)) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
          t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
          t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
          (k + 1 ≠ 0 → HoutAt t res.1) ∧
          RegsPreserved hbtBodyClob s t ∧
          HighMemEqOutside (htBuildTreeMem sp) s t ∧
          NarrEqExcept (hbtSubW targetLeaf layer ob ab s1 height (k + 1) baseIdx) s t ∧
          StackSavedPreserved sp s t ∧
          TStackPreservedFrom (k + 1) s t ∧
          (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) = baseIdx →
            res.2.1.length = k + 1 ∧ res.2.2.length = htL layer ∧
            (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.2.getD ci 0)) ∧
            (∀ h < k + 1, NarrAt t (ab + h) (res.2.1.getD h 0) ∧ InMerkle (res.2.1.getD h 0))) ∧
          (∀ tl, targetLeaf = some tl → k + 1 < height → tl / 2 ^ (k + 1) = baseIdx ^^^ 1 →
            NarrAt t (ab + (k + 1)) (merkleNodeOf res.1)) ∧
          c34.steps ≤ 65 + 18 ∧ c34.cycles ≤ 197 + 18)
        hstepR
        (fun s3 rRes c2 ⟨c2', ⟨hs3_pc, hs3_22, hs3_24, hs3_25, hs3_14, hs3_15, hs3_16, hs3_hout, hregsR, hhighR,
            hnarrR, hstkR, htsR, hinR, hsibR, hstR, hcyR⟩, _, hc2_eq⟩ _ => by
          -- 4. Merge `merkleNodeOf lRes.1` (from `TSTACK[k]`) and `merkleNodeOf rRes.1` via `wireH`
          have hts_k := htsR k le_rfl (by omega)
          have hregs_0_3 : RegsPreserved hbtBodyClob s s3 := hregs_0_2.trans hregsR (by decide) (by decide)
          have hmerge := hbtMerge_spec lay layer tree height k baseIdx (merkleNodeOf lRes.1) (merkleNodeOf rRes.1)
            targetLeaf hl hh1 hh2 hk_lt hbi2_lt hmrg hnsk htl_lt
            s3 hs3_pc (by rw [hregs_0_3 .x9 (by decide), hs1]) (by rw [hregs_0_3 .x18 (by decide), hs2])
            (by rw [hregs_0_3 .x19 (by decide), hs3]) (by rw [hregs_0_3 .x20 (by decide), hs4])
            hs3_24 hs3_25 hs3_14 hs3_15 hs3_16
            (hts_k.1.trans hs2_t0) (hts_k.2.1.trans hs2_t8) (hts_k.2.2.trans hs2_t16)
          refine (SimRun.bind (m₂ := 18)
            (P₂ := fun _ _ _ t (res : BitVec 256 × List Node × List Node) c4 =>
              t.pc = base + BitVec.ofNat 64 (4 * (159 + cs)) ∧
              t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
              t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
              t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
              t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
              t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
              t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
              (k + 1 ≠ 0 → HoutAt t res.1) ∧
              RegsPreserved hbtBodyClob s t ∧
              HighMemEqOutside (htBuildTreeMem sp) s t ∧
              NarrEqExcept (hbtSubW targetLeaf layer ob ab s1 height (k + 1) baseIdx) s t ∧
              StackSavedPreserved sp s t ∧
              TStackPreservedFrom (k + 1) s t ∧
              (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) = baseIdx →
                res.2.1.length = k + 1 ∧ res.2.2.length = htL layer ∧
                (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.2.getD ci 0)) ∧
                (∀ h < k + 1, NarrAt t (ab + h) (res.2.1.getD h 0) ∧ InMerkle (res.2.1.getD h 0))) ∧
              (∀ tl, targetLeaf = some tl → k + 1 < height → tl / 2 ^ (k + 1) = baseIdx ^^^ 1 →
                NarrAt t (ab + (k + 1)) (merkleNodeOf res.1)) ∧
              ∃ kA, kA ≤ 18 ∧ c4 = ⟨kA, kA, 0, 0⟩)
            hmerge (fun s4 mAns c3 ⟨hs4_pc, hs4_14, hs4_15, hs4_16, hs4_hout, hs4_24, hs4_25, hregsM, hmemM, hc3s, hc3c⟩ _ => by
            have hregs_0_4 : RegsPreserved hbtBodyClob s s4 := hregs_0_3.trans hregsM (by decide) (by decide)
            -- 5. Auth-check at height `k + 1`, node `baseIdx`
            obtain ⟨kA, t, hstA, hkA, htpc, hregsA, hhighA, htsA, hnarrA, hauthA⟩ :=
              hbtAuthCheckSkip_spec lay layer height (k + 1) baseIdx ab targetLeaf (merkleNodeOf mAns) hl hskip
                hh1 hh2 hk_le (by omega) htl_lt s4 hs4_pc
                (by rw [hregs_0_4 .x8 (by decide), hs0]) (by rw [hregs_0_4 .x9 (by decide), hs1])
                (by rw [hregs_0_4 .x19 (by decide), hs3]) (by rw [hregs_0_4 .x20 (by decide), hs4])
                hs4_24 hs4_25 hs4_14 hs4_15 hs4_16
                (fun tl htl hk1 _ => by have := (hcfg tl htl).2.2.2.1; omega)
            set root := mAns
            set retVal := treehashMRet targetLeaf k baseIdx root lRes rRes
            change SimRun image s4 (match targetLeaf with
              | none => pure (root, [], [])
              | some tl =>
                  if tl / 2 ^ k = 2 * baseIdx then pure (root, lRes.2.1 ++ [merkleNodeOf rRes.1], lRes.2.2)
                  else if tl / 2 ^ k = 2 * baseIdx + 1 then pure (root, rRes.2.1 ++ [merkleNodeOf lRes.1], rRes.2.2)
                  else pure (root, [], [])) 18 _
            rw [treehashM_ret_eq targetLeaf k baseIdx root lRes rRes]
            refine (SimRun.of_steps_val retVal hstA).conseq (m₂ := 18) hkA ?_
            rintro t' res c4 ⟨ht', rfl, rfl⟩ _
            subst t'
            have hmerge_disj : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)),
                rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := by decide
            have hnarrM : ∀ W, NarrEqExcept W s3 s4 := fun W => NarrEqExcept.of_memEqOutside hmemM hmerge_disj
            have hhighM : HighMemEqOutside (htBuildTreeMem sp) s3 s4 :=
              (HighMemEqOutside.of_memEqOutside hmemM).mono (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact ⟨(0x1000, 0x11c0), by simp [htBuildTreeMem], le_rfl, by omega⟩
                · exact ⟨(0x1200, 0x1220), by simp [htBuildTreeMem], le_rfl, le_rfl⟩)
            have hstkM : StackSavedPreserved sp s3 s4 :=
              StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemM) hsp_al hsp_lo hsp_hi
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (left; omega))
            have hstkA : StackSavedPreserved sp s4 t :=
              StackSavedPreserved.of_highMem hhighA hsp_al hsp_lo hsp_hi (by simp)
            have htsM : TStackPreservedFrom (k + 1) s3 s4 :=
              TStackPreservedFrom.of_memEqOutside hmemM (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide)
            have hts_all : TStackPreservedFrom (k + 1) s t :=
              (((htsL.mono (by omega)).trans hts_1_2).trans (htsR.mono (by omega))).trans (htsM.trans (htsA.mono (Nat.zero_le _)))
            have hret1 : retVal.1 = root := by
              cases targetLeaf with | none => rfl | some tl => dsimp only [retVal, treehashMRet]; split_ifs <;> rfl
            have hpres3 : ∀ j nd, j < N_NARR →
                (¬ ∃ tl, targetLeaf = some tl ∧ k + 1 < height ∧ baseIdx = (tl / 2 ^ (k + 1)) ^^^ 1 ∧ j = ab + (k + 1)) →
                NarrAt s3 j nd → NarrAt t j nd := fun j nd hj hW hn =>
              hnarrA.narrAt hj hW ((hnarrM (fun _ => False)).narrAt hj (fun h => h) hn)
            refine ⟨htpc,
              by rw [hregsA .x22 (by decide), hregsM .x22 (by decide), hs3_22]
                 congr 1; rw [pow_succ']; ring_nf,
              by rw [hregsA .x24 (by decide), hs4_24], by rw [hregsA .x25 (by decide), hs4_25],
              by rw [hregsA .x14 (by decide), hs4_14, hret1],
              by rw [hregsA .x15 (by decide), hs4_15, hret1],
              by rw [hregsA .x16 (by decide), hs4_16, hret1],
              fun _ => by rw [hret1]; exact hs4_hout.of_highMem hhighA (by simp),
              hregs_0_4.trans hregsA (by decide) (by decide),
              ((hhigh_0_2.trans hhighR).trans hhighM).trans (hhighA.mono (by simp)),
              ((hnarrL.mono (fun j hj => hbtSubW_left hj)).trans (hnarrPush _)).trans
                (((hnarrR.mono (fun j hj => hbtSubW_right hj)).trans (hnarrM _)).trans
                  (hnarrA.mono (fun j hj => hbtSubW_auth hj))),
              ((hstk_0_2.trans hstkR).trans hstkM).trans hstkA,
              hts_all, ?_, ?_, kA, hkA, rfl⟩
            · -- Case A: `tl / 2^(k+1) = baseIdx`
              intro tl htl hP
              obtain ⟨hcLt, _, hcDisj, habN, _, _⟩ := hcfg tl htl
              have hnoAuth : ∀ j, ¬ ∃ tl', targetLeaf = some tl' ∧ k + 1 < height ∧
                  baseIdx = (tl' / 2 ^ (k + 1)) ^^^ 1 ∧ j = ab + (k + 1) := fun j ⟨tl', htl', _, hm, _⟩ => by
                rw [htl] at htl'; injection htl' with h'; subst h'
                rw [hP] at hm; exact nat_xor_one_ne baseIdx hm.symm
              have hsplit : tl / 2 ^ k = 2 * baseIdx ∨ tl / 2 ^ k = 2 * baseIdx + 1 := by
                rw [div_pow_succ] at hP; omega
              rcases hsplit with hL | hR
              · -- `tl` in LEFT child; RIGHT child wrote auth `k`
                have hret_eq : retVal = (root, lRes.2.1 ++ [merkleNodeOf rRes.1], lRes.2.2) := by
                  simp [retVal, treehashMRet, htl, hL]
                rw [hret_eq]
                obtain ⟨hlAuthLen, hlSvLen, hlCh, hlAu⟩ := hinL tl htl hL
                have hrAu := hsibR tl htl hk_lt (by rw [two_mul_add_one_xor_one]; exact hL)
                have hpresL : ∀ j nd, j < N_NARR → j ≠ ab + k → NarrAt s1' j nd → NarrAt t j nd := fun j nd hj hjk hn =>
                  hpres3 j nd hj (hnoAuth j) (hnarrR.narrAt hj (hbtSubW_not_sib htl (by omega) hjk)
                    ((hnarrPush (fun _ => False)).narrAt hj (fun h => h) hn))
                refine ⟨by simp [hlAuthLen], hlSvLen, fun ci hci => ?_, fun h hh => ?_⟩
                · exact hpresL _ _ (hcLt ci hci) (hcDisj ci hci k hk_lt) (hlCh ci hci)
                · rw [getD_append_sing, hlAuthLen]
                  by_cases hhk : h < k
                  · simp only [hhk, ↓reduceIte]
                    exact ⟨hpresL _ _ (by omega) (by omega) (hlAu h hhk).1, (hlAu h hhk).2⟩
                  · have heqk : h = k := by omega
                    subst heqk; simp only [lt_irrefl, ↓reduceIte]
                    exact ⟨hpres3 _ _ (by omega) (hnoAuth _) hrAu, inMerkle_merkleNodeOf _⟩
              · -- `tl` in RIGHT child; LEFT child wrote auth `k`
                have hneLR : tl / 2 ^ k ≠ 2 * baseIdx := by omega
                have hret_eq : retVal = (root, rRes.2.1 ++ [merkleNodeOf lRes.1], rRes.2.2) := by
                  simp [retVal, treehashMRet, htl, hneLR, hR]
                rw [hret_eq]
                have hlAu := hsibL tl htl hk_lt (by rw [two_mul_xor_one]; exact hR)
                obtain ⟨hrAuthLen, hrSvLen, hrCh, hrAu⟩ := hinR tl htl hR
                refine ⟨by simp [hrAuthLen], hrSvLen, fun ci hci => ?_, fun h hh => ?_⟩
                · exact hpres3 _ _ (hcLt ci hci) (hnoAuth _) (hrCh ci hci)
                · rw [getD_append_sing, hrAuthLen]
                  by_cases hhk : h < k
                  · simp only [hhk, ↓reduceIte]
                    exact ⟨hpres3 _ _ (by omega) (hnoAuth _) (hrAu h hhk).1, (hrAu h hhk).2⟩
                  · have heqk : h = k := by omega
                    subst heqk; simp only [lt_irrefl, ↓reduceIte]
                    exact ⟨hpres3 _ _ (by omega) (hnoAuth _)
                      (hnarrR.narrAt (by omega)
                        (hbtSubW_not_in htl hR (fun ci hci he => hcDisj ci hci h hk_lt he.symm) (fun h' hh' => by omega))
                        ((hnarrPush (fun _ => False)).narrAt (by omega) (fun h => h) hlAu)),
                      inMerkle_merkleNodeOf _⟩
            · -- Case B: `k + 1 < height ∧ tl / 2^(k+1) = baseIdx ^^^ 1`
              intro tl htl hk1_lt hSib
              rw [hret1]; exact hauthA tl htl hk1_lt (nat_xor_one_symm hSib))).conseq (m₂ := 65 + 18) le_rfl ?_
          rintro t res c34 ⟨s4, mAns, c3, c4, ⟨_, _, _, _, _, _, _, _, _, hc3s, hc3c⟩, _,
            ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2, kA, hkA, rfl⟩, _, rfl⟩ _
          exact ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2,
            by simp only [ExecCost.add]; omega,
            by simp only [ExecCost.add]; omega⟩)).conseq (m₂ := 13 + subtreeMaxSteps k + (65 + 18)) le_rfl ?_
      rintro t res c234 ⟨s3, rRes, c2, c34, ⟨c2', ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstR, hcyR⟩, _, rfl⟩, _,
        ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2, hst34, hcy34⟩, _, rfl⟩ _
      exact ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2,
        by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add]; omega⟩)).conseq
      (m₂ := subtreeMaxSteps (k + 1)) (by dsimp only [subtreeMaxSteps]; omega) ?_
    rintro t res c ⟨s1', lRes, c1, c234, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstL, hcyL⟩, _,
      ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2, hst234, hcy234⟩, _, rfl⟩ _
    exact ⟨htpc, h22, h24, h25, h14, h15, h16, hho, hr, hhi, hna, hstk, hts, hc1, hc2,
      by simp only [ExecCost.add, subtreeMaxSteps]; omega,
      by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.SignBuildTree
