import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeSign

/-!
# `S = 2,899 B` `ht_build_tree`: `skip_top` on the top layer (`layer = 3`, sign) (`BuildTreeSkip`)

`CONTRACT_2899.md` §5.4: when signing layer 3, the target leaf's chains stop at the revealed node
(`beq s1, 3` at `rel 85`), its `wireWotsLeaf` is not hashed (`rel 108..110`), and no `wireH` whose subtree
contains the target is hashed (`rel 191..200`); the skipped node is the zero node in `a4..a6`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BuildTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable (calls)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Off the target's subtree, `treehashM` with a target is `treehashM` without one (same queries, same value). -/
theorem treehashM_off_target (skSeed : BitVec 128) (layer tree tl : Nat) (sv : Option (Nat → Nat)) :
    ∀ (k base : Nat), tl / 2 ^ k ≠ base →
      treehashM skSeed layer tree (some tl) sv k base = treehashM skSeed layer tree none none k base := by
  intro k
  induction k with
  | zero =>
    intro base hne
    have hne' : tl ≠ base := by simpa using hne
    unfold treehashM
    simp only [if_neg hne']
  | succ k ih =>
    intro base hne
    have hL : tl / 2 ^ k ≠ 2 * base := by rw [div_pow_succ] at hne; omega
    have hR : tl / 2 ^ k ≠ 2 * base + 1 := by rw [div_pow_succ] at hne; omega
    unfold treehashM
    rw [ih (2 * base) hL, ih (2 * base + 1) hR]
    simp only [if_neg hL, if_neg hR]

/-- `skip_top` merge (`layer = 3`, the parent `(h + 1, baseIdx)` is an ancestor of the target): `rel 159..161`,
    `170..181`, `191..200` → `hbt_climb` (`rel 152`) with the zero node in `a4..a6`. No `wireH` is queried. -/
theorem hbtMergeSkip_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (layer height h baseIdx tl : Nat) (left : Node)
    (hl3 : layer = 3) (hh1 : 1 ≤ height) (hh2 : height ≤ 10) (hlt : h < height)
    (hbi : 2 * baseIdx + 1 < 4096)
    (htl : tl < 2 ^ height) (hin : tl / 2 ^ (h + 1) = baseIdx)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 159))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 tl)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * baseIdx + 1))
    (ht0 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)) = nodeLo0 left)
    (ht8 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)) = nodeLo1 left)
    (ht16 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)) = BitVec.ofNat 64 (nodeHiBit left)) :
    ∃ (k : Nat) (t : MachineState),
      Steps image s k k t ∧ k ≤ 25 ∧
      t.pc = base + BitVec.ofNat 64 (4 * 152) ∧
      t.getReg .x14 = 0#64 ∧ t.getReg .x15 = 0#64 ∧ t.getReg .x16 = 0#64 ∧
      t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
      RegsPreserved [.x5, .x6, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have h2pow : 2 ^ height ≤ 1024 := Nat.pow_le_pow_right (by decide) hh2
  obtain ⟨k1, t1, hst1, hk1, hpc1, h25, _, _, _, hregs1, hmem1⟩ :=
    hbtMergeToMHash_spec lay layer height h baseIdx left (by omega) hh1 hh2 hlt hbi (fun hne => absurd hl3 hne)
      s hpc hs1 hs3 hs8 hs9 ht0 ht8 ht16
  have hsubM0 := lay.seg6_sub 32 2 (by decide)
  have hstM0 := symRun_reloc hbtSymMHash0 hbtIndepMHash0 hsubM0 t1 hpc1 trivial
  set t2 := hbtSymMHash0.res.st.toState t1 (hbtSymMHash0.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * (159 + 32)) - 0x1000#64))
  have hregsM0 : RegsPreserved [.x5] t1 t2 := SymState.regsPreserved hbtPresMHash0 t1 _
  have hmemM0 : ∀ a, t2.getMem a = t1.getMem a := SymState.memEq_of_nil hbtMemNilMHash0 t1 _
  have hpc2 : t2.pc = base + BitVec.ofNat 64 (4 * (159 + 34)) := by
    simp only [t2, SymState.toState_pc, hbtSymMHash0.res, E.eval, CmpOp.eval, hregs1 .x9 (by decide), hs1, hl3,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base (159 + 32) 2
  have hsubM1 := lay.seg6_sub 34 3 (by decide)
  have hstM1 := symRun_reloc hbtSymMHash1 hbtIndepMHash1 hsubM1 t2 hpc2 trivial
  set t3 := hbtSymMHash1.res.st.toState t2 (hbtSymMHash1.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * (159 + 34)) - 0x1000#64))
  have hregsM1 : RegsPreserved [.x5] t2 t3 := SymState.regsPreserved hbtPresMHash1 t2 _
  have hmemM1 : ∀ a, t3.getMem a = t2.getMem a := SymState.memEq_of_nil hbtMemNilMHash1 t2 _
  have hshamt : (BitVec.ofNat 64 h + 1#64).toNat % 64 = h + 1 := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]; omega
  have heqsh : BitVec.ofNat 64 tl >>> (h + 1) = BitVec.ofNat 64 baseIdx := by
    rw [bv_ofNat_shr (by omega), hin]
  have hpc3 : t3.pc = base + BitVec.ofNat 64 (4 * (159 + 37)) := by
    simp only [t3, SymState.toState_pc, hbtSymMHash1.res, E.eval, CmpOp.eval, BinOp.eval,
      hregsM0 .x20 (by decide), hregs1 .x20 (by decide), hs4,
      hregsM0 .x24 (by decide), hregs1 .x24 (by decide), hs8,
      hregsM0 .x25 (by decide), h25, hshamt, heqsh, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base (159 + 34) 3
  have hsubSM := lay.seg6_sub 37 5 (by decide)
  have hstSM := symRun_reloc hbtSymSkipMerge hbtIndepSkipMerge hsubSM t3 hpc3 trivial
  set t4 := hbtSymSkipMerge.res.st.toState t3 (hbtSymSkipMerge.res.pc.eval t3 + (base + BitVec.ofNat 64 (4 * (159 + 37)) - 0x1000#64))
  have hregsSM : RegsPreserved [.x14, .x15, .x16, .x24] t3 t4 := SymState.regsPreserved hbtPresSkipMerge t3 _
  have hmemSM : ∀ a, t4.getMem a = t3.getMem a := SymState.memEq_of_nil hbtMemNilSkipMerge t3 _
  have ht3_24 : t3.getReg .x24 = BitVec.ofNat 64 h := by
    rw [hregsM1 .x24 (by decide), hregsM0 .x24 (by decide), hregs1 .x24 (by decide), hs8]
  have hregs_1_3 : RegsPreserved [.x5, .x6, .x25, .x28, .x29, .x30] s t3 :=
    (hregs1.trans (hregsM0.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregsM1.mono (by decide)) (fun _ h => h) (fun _ h => h)
  refine ⟨k1 + 10, t4, Steps.of_eq (((hst1.trans hstM0).trans hstM1).trans hstSM) rfl rfl, by omega, ?_,
    by simp [t4, hbtSymSkipMerge.res, RegFile.get, E.eval],
    by simp [t4, hbtSymSkipMerge.res, RegFile.get, E.eval],
    by simp [t4, hbtSymSkipMerge.res, RegFile.get, E.eval], ?_,
    by rw [hregsSM .x25 (by decide), hregsM1 .x25 (by decide), hregsM0 .x25 (by decide), h25],
    hregs_1_3.trans hregsSM (by decide) (by decide),
    fun a => (((hmemSM a).trans (hmemM1 a)).trans (hmemM0 a)).trans (hmem1 a)⟩
  · simp only [t4, SymState.toState_pc, hbtSymSkipMerge.res, E.eval]
    have := bv_reloc_sub base (159 + 37) 44 (by decide) (by decide)
    simpa using this
  · simp only [t4, SymState.toState_getReg, hbtSymSkipMerge.res, RegFile.get, E.eval, BinOp.eval, ht3_24]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]

/-- `skip_top` chain body on the layer-3 target leaf (`rel 60..85` → `hbt_chain_done`, `rel 98`): the chain
    runs only its first `maxStep - vf ci` steps; the reached node is saved to `NARR` and stays in `a4..a6`. -/
theorem hbtChainBodySkip_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (layer tree leaf ci maxStep ob s1 : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (sd : Node) (sp : Word)
    (hl : layer < 16) (hlf : leaf < 4096) (hci : ci < 24) (hms : maxStep ≤ 79)
    (htl_lt : ∀ x, targetLeaf = some x → x < 4096)
    (hl3 : layer = 3) (hhit : targetLeaf = some leaf) (vf : Nat → Nat) (hsv : saveV = some vf)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hsd_hi : nodeHi sd = false)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 60))
    (hsp : s.getReg .x2 = sp - 48#64)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 maxStep)
    (ha4 : s.getReg .x14 = nodeLo0 sd)
    (ha5 : s.getReg .x15 = nodeLo1 sd)
    (ha7 : s.getReg .x17 = 1#64)
    (hsave : targetLeaf = some leaf →
      chainIdxNat layer ob s1 ci < N_NARR ∧ ob < 2 ^ 32 ∧ s1 < 2 ^ 32 ∧
      s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1 ∧
      ∃ vf, saveV = some vf ∧ vf ci ≤ maxStep ∧ (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) :
    SimRun image s (chainM layer tree leaf ci 0 (maxStep - vf ci) sd) 2200
      (fun t mid cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 98) ∧
        t.getReg .x14 = nodeLo0 mid ∧
        t.getReg .x15 = nodeLo1 mid ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit mid) ∧
        RegsPreserved ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]) s t ∧
        HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 8, sp.toNat)] s t ∧
        NarrEqExcept (fun j => j = chainIdxNat layer ob s1 ci) s t ∧
        NarrAt t (chainIdxNat layer ob s1 ci) mid ∧
        cost.steps ≤ 2200 ∧ cost.cycles ≤ (200 + 158 * maxStep)) := by
  have hrcMem_disj : ∀ rng ∈ runChainMem, rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := fun r hr => by
    simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  have hsubSO := lay.seg0_sub 60 8 (by decide)
  have hstSO := symRun_reloc hbtSymSeedOk hbtIndepSeedOk hsubSO s hpc trivial
  set s1' := hbtSymSeedOk.res.st.toState s (hbtSymSeedOk.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 60) - 0x1000#64))
  have hregsSO : RegsPreserved [.x7, .x10, .x11, .x16] s s1' := SymState.regsPreserved hbtPresSeedOk s _
  have hmemSO : ∀ a, s1'.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilSeedOk s _
  have hs1_16 : s1'.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sd) := by
    simp only [s1', SymState.toState_getReg, hbtSymSeedOk.res, RegFile.get, E.eval]
    rw [nodeHiBit, hsd_hi]; rfl
  have hs1_10 : s1'.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
    simp only [s1', SymState.toState_getReg, hbtSymSeedOk.res, RegFile.get, E.eval, BinOp.eval, hs1, hs6, hs8]
    exact packHdr0_F_ht layer leaf ci hl hlf (by omega)
  have hs1_11 : s1'.getReg .x11 = BitVec.ofNat 64 tree := by
    simp [s1', hbtSymSeedOk.res, RegFile.get, E.eval, hs2]
  have hs1_14 : s1'.getReg .x14 = nodeLo0 sd := by rw [hregsSO .x14 (by decide), ha4]
  have hs1_15 : s1'.getReg .x15 = nodeLo1 sd := by rw [hregsSO .x15 (by decide), ha5]
  obtain ⟨hidx, hob32, hs132, hctrs, vf', hvf_eq, hvle, hdig⟩ := hsave hhit
  have hvf : vf = vf' := by rw [hsv] at hvf_eq; exact Option.some.inj hvf_eq
  subst hvf
  set v := vf ci with hv_def
  set pre := maxStep - v with hpre_def
  set idx := chainIdxNat layer ob s1 ci
  have hpc1 : s1'.pc = base + BitVec.ofNat 64 (4 * 68) := by
    simp only [s1', SymState.toState_pc, hbtSymSeedOk.res, E.eval, CmpOp.eval, hs6, hs4, hhit,
      targetLeafWord, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base 60 8
  have hsp40_eq : (sp - 48#64) + 40#64 = sp - 8#64 := by bv_omega
  have hsp8_nat : (sp - 8#64).toNat = sp.toNat - 8 := by
    rw [BitVec.toNat_sub, show (8#64 : Word).toNat = 8 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
  have hsubSP0 := lay.seg0_sub 68 4 (by decide)
  have hoblSP0 : hbtSymSavePre0.res.obligs s1' := by
    simp only [Result.obligs, hbtSymSavePre0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hregsSO .x2 (by decide), hsp, hsp40_eq]
    exact accessValid_of_nat _ 8 (by rw [hsp8_nat]; omega) (by rw [hsp8_nat]; omega)
  have hstSP0 := symRun_reloc hbtSymSavePre0 hbtIndepSavePre0 hsubSP0 s1' hpc1 hoblSP0
  set s2 := hbtSymSavePre0.res.st.toState s1' (hbtSymSavePre0.res.pc.eval s1' + (base + BitVec.ofNat 64 (4 * 68) - 0x1000#64))
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 72) := by
    simp only [s2, SymState.toState_pc, hbtSymSavePre0.res, E.eval]; exact bv_reloc_idx base 68 4
  have hregsSP0 : RegsPreserved [.x5] s1' s2 := SymState.regsPreserved hbtPresSavePre0 s1' _
  have hmemSP0 : MemEqOutside [(sp.toNat - 8, sp.toNat)] s1' s2 := by
    apply SymState.memEqOutside s1' _
    intro kv hkv a ha
    have h1 := ha (sp.toNat - 8, sp.toNat) (by simp)
    simp only [hbtSymSavePre0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    simp only [Addr.eval, E.eval, BinOp.eval, hregsSO .x2 (by decide), hsp, hsp40_eq]
    intro heq; rw [heq, hsp8_nat] at h1; omega
  have hs2_sp40 : s2.getMem (sp - 8#64) = packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
    simp only [s2, SymState.toState_getMem, hbtSymSavePre0.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hregsSO .x2 (by decide), hsp, hsp40_eq, ↓reduceIte, hs1_10]
  have hs2_t0 : s2.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
    simp only [s2, SymState.toState_getReg, hbtSymSavePre0.res, RegFile.get, E.eval, BinOp.eval,
      hregsSO .x24 (by decide), hs8, ADDR_DIGITS]
    exact BitVec.add_comm _ _
  have hflbu1 : fetch image s2 = some (.base (.LBU .x6 .x5 0#12)) := by
    rw [lay.fetch_seg0 72 _ (by decide) hbtSeg0_72 s2 hpc2, decode_lbu_x6_x5_0]
  have hdig_addr : s2.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
    rw [hs2_t0]; simp [signExtend12]
  have hv_lbu1 : accessValid (s2.getReg .x5 + signExtend12 0#12) 1 = true := by
    rw [hdig_addr]
    exact accessValid_of_nat _ 1 (by
      simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega) (by omega)
  have hstLbu1 := Steps.of_lbu hflbu1 hv_lbu1
  set s3 := (s2.setReg .x6 ((s2.getByte (s2.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s2.pc + 4#64)
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 73) := by
    change s2.pc + 4#64 = _; rw [hpc2, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 72) + 4#64 = BitVec.ofNat 64 (4 * 73) by decide]
  have hdig_s2 : s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
    rw [hmemSP0.getByte (fun r hr => by simp at hr; rw [hr]; omega) _
      (fun r hr => by
        simp at hr; rw [hr]; left
        simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
    unfold MachineState.getByte; rw [hmemSO]
  have hs3_t1 : s3.getReg .x6 = BitVec.ofNat 64 v := by
    dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hdig_addr, hdig_s2]
    apply BitVec.eq_of_toNat_eq
    rw [bv_zeroExtend8_toNat, hdig, bv_ofNat_toNat_small (by omega)]
  have hsubSP1 := lay.seg0_sub 73 2 (by decide)
  have hstSP1 := symRun_reloc hbtSymSavePre1 hbtIndepSavePre1 hsubSP1 s3 hpc3 trivial
  set s4 := hbtSymSavePre1.res.st.toState s3 (hbtSymSavePre1.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 73) - 0x1000#64))
  have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 75) := by
    simp only [s4, SymState.toState_pc, hbtSymSavePre1.res, E.eval]; exact bv_reloc_idx base 73 2
  have hregs3 : RegsPreserved [.x6] s2 s3 :=
    (setReg_regsPreserved (by decide) s2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hregsSP1 : RegsPreserved [.x12, .x13] s3 s4 := SymState.regsPreserved hbtPresSavePre1 s3 _
  have hregs_0_4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x16] s s4 :=
    (((hregsSO.mono (by decide)).trans (hregsSP0.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregs3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregsSP1.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmem_0_4 : MemEqOutside [(sp.toNat - 8, sp.toNat)] s s4 := fun a ha => by
    rw [SymState.memEq_of_nil hbtMemNilSavePre1 s3 _ a]
    change ((s2.setReg _ _).setPC _).getMem a = _
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSP0 a ha, hmemSO a]
  have hstCall1 := lay.hCallRC1 s4 hpc4
  set s5 := (s4.setReg .x1 (base + BitVec.ofNat 64 (4 * 76))).setPC rcBase
  have hregs_4_5 : RegsPreserved [.x1] s4 s5 :=
    (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hst_0_5 : Steps image s 16 16 s5 :=
    Steps.of_eq ((((hstSO.trans hstSP0).trans hstLbu1).trans hstSP1).trans hstCall1) rfl rfl
  have hrc1_raw := runChain_spec lay.hRunChain KIND_F_HT layer tree leaf ci 1 0 pre sd
    (by decide) hl hlf (by omega) (by decide) (by omega) s5 rfl
    (by rw [hregs_4_5 .x10 (by decide), hregsSP1 .x10 (by decide), hregs3 .x10 (by decide),
            hregsSP0 .x10 (by decide), hs1_10])
    (by rw [hregs_4_5 .x11 (by decide), hregsSP1 .x11 (by decide), hregs3 .x11 (by decide),
            hregsSP0 .x11 (by decide), hs1_11])
    (by rw [hregs_4_5 .x12 (by decide)]; simp [s4, hbtSymSavePre1.res, RegFile.get, E.eval])
    (by rw [hregs_4_5 .x13 (by decide)]
        simp only [s4, SymState.toState_getReg, hbtSymSavePre1.res, RegFile.get, E.eval, BinOp.eval, hs3_t1]
        rw [hregs3 .x27 (by decide), hregsSP0 .x27 (by decide), hregsSO .x27 (by decide), hs11]
        exact bv_ofNat_sub hvle (by omega))
    (by rw [hregs_4_5 .x14 (by decide), hregs_0_4 .x14 (by decide), ha4])
    (by rw [hregs_4_5 .x15 (by decide), hregs_0_4 .x15 (by decide), ha5])
    (by rw [hregs_4_5 .x16 (by decide), hregsSP1 .x16 (by decide), hregs3 .x16 (by decide),
            hregsSP0 .x16 (by decide), hs1_16])
    (by rw [hregs_4_5 .x17 (by decide), hregs_0_4 .x17 (by decide), ha7])
  rw [chainWireM_F] at hrc1_raw
  have hrc1 := SimRun.steps_then hst_0_5 hrc1_raw
  rw [← bind_pure (chainM layer tree leaf ci 0 pre sd)]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 40)
    (P₂ := fun _ mid c1 t a' c2 =>
      a' = mid ∧
      (t.pc = base + BitVec.ofNat 64 (4 * 98) ∧
        t.getReg .x14 = nodeLo0 mid ∧
        t.getReg .x15 = nodeLo1 mid ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit mid) ∧
        RegsPreserved ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]) s t ∧
        HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 8, sp.toNat)] s t ∧
        NarrEqExcept (fun j => j = idx) s t ∧
        NarrAt t idx mid) ∧
      c1.steps + c2.steps ≤ 2200 ∧ c1.cycles + c2.cycles ≤ (200 + 158 * maxStep))
    hrc1 (fun u1 mid c1 ⟨c1', ⟨hu1_pc, hu1_14, hu1_15, hu1_16, hregsRC1, hmemRC1, hc1'⟩, _, hc1_eq⟩ _ => by
    have hu1_pc' : u1.pc = base + BitVec.ofNat 64 (4 * 76) := by
      rw [hu1_pc]; change ((s4.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_add_align4 base lay.hBaseAl 76
    have hregs_0_u1 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s u1 :=
      ((hregs_0_4.mono (by decide)).trans (hregs_4_5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregsRC1.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hmem_0_u1 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 8, sp.toNat)] s u1 := fun a ha => by
      rw [hmemRC1 a (fun r hr => by simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp))]
      change s4.getMem a = _; exact hmem_0_4 a (fun r hr => by simp at hr; rw [hr]; exact ha _ (by simp))
    -- inline `chain_idx` (`rel 70..76`)
    have hctrs_u1 : u1.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1 := by
      rw [hmem_0_u1 _ (fun r hr => by
        have ha : (ADDR_CTRS + 48#64).toNat = 0x1380 := by decide
        rw [ha]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> (dsimp only; omega)), hctrs]
    obtain ⟨u2, kci, hstCI, hkci, hpc_u2, hu2_10, hregsCI, hmemCI⟩ :=
      chainIdxBuild_spec lay.hSeg1 u1 hu1_pc' layer ob s1 ci (by omega) hob32 hs132 (by omega)
        (by rw [hregs_0_u1 .x9 (by decide), hs1]) (by rw [hregs_0_u1 .x21 (by decide), hs5])
        (by rw [hregs_0_u1 .x24 (by decide), hs8]) hctrs_u1
    have hpc_u2' : u2.pc = base + BitVec.ofNat 64 (4 * 83) := by
      rw [hpc_u2, BitVec.add_assoc]; rfl
    have hstCallWsn := lay.hCallWSN1 u2 hpc_u2'
    set u3 := (u2.setReg .x1 (base + BitVec.ofNat 64 (4 * 84))).setPC wsnBase
    have hregs_u2_u3 : RegsPreserved [.x1] u2 u3 :=
      (setReg_regsPreserved (by decide) u2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    obtain ⟨u4, hstWsn, hu4_pc, hu4_narr, _, hu4_mem, hregsWsn⟩ :=
      writeSigNode_narr lay.hWriteSig u3 rfl idx hidx
        (by rw [hregs_u2_u3 .x10 (by decide), hu2_10]) mid
        (by rw [hregs_u2_u3 .x14 (by decide), hregsCI .x14 (by decide), hu1_14])
        (by rw [hregs_u2_u3 .x15 (by decide), hregsCI .x15 (by decide), hu1_15])
        (by rw [hregs_u2_u3 .x16 (by decide), hregsCI .x16 (by decide), hu1_16])
    have hu4_pc' : u4.pc = base + BitVec.ofNat 64 (4 * 84) := by
      rw [hu4_pc]; change ((u2.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_add_align4 base lay.hBaseAl 84
    have hmem_u1_u4 : ∀ a : Word, (a.toNat < 0x3000 + 32 * idx ∨ 0x3000 + 32 * idx + 24 ≤ a.toNat) →
        u4.getMem a = u1.getMem a := fun a ha => by
      rw [hu4_mem a ha]; change u2.getMem a = _; exact hmemCI a
    have hregs_u1_u4 : RegsPreserved [.x1, .x5, .x6, .x10] u1 u4 :=
      ((hregsCI.mono (by decide)).trans (hregs_u2_u3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregsWsn.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hregs_0_u4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s u4 :=
      hregs_0_u1.trans hregs_u1_u4 (by decide) (by decide)
    have hhigh_0_u4 : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 8, sp.toNat)] s u4 :=
      (HighMemEqOutside.of_memEqOutside hmem_0_u1).trans (HighMemEqOutside.of_narrWrite hidx hmem_u1_u4)
    have hnarr_0_u4 : NarrEqExcept (fun j => targetLeaf = some leaf ∧ j = idx) s u4 :=
      (NarrEqExcept.of_memEqOutside hmem_0_u1 (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> (dsimp only; omega))).trans
        (NarrEqExcept.of_narrWrite ⟨hhit, rfl⟩ hmem_u1_u4)
    -- `skip_top` (`rel 84..85`): `layer = 3`, so `beq s1, 3` jumps to `hbt_chain_done` with the mid node
    have hsubSK := lay.seg2_sub 0 2 (by decide)
    have hstSK : Steps image u4 2 2 _ :=
      Steps.of_eq (symRun_reloc hbtSymSkipChk hbtIndepSkipChk hsubSK u4 hu4_pc' trivial) rfl rfl
    set u4s := hbtSymSkipChk.res.st.toState u4 (hbtSymSkipChk.res.pc.eval u4 + (base + BitVec.ofNat 64 (4 * 84) - 0x1000#64))
    have hpc_u4s : u4s.pc = base + BitVec.ofNat 64 (4 * 98) := by
      simp only [u4s, SymState.toState_pc, hbtSymSkipChk.res, E.eval, CmpOp.eval,
        hregs_0_u4 .x9 (by decide), hs1, hl3, beq_self_eq_true, ↓reduceIte]
      exact bv_reloc_idx base 84 14
    have hregsSK : RegsPreserved [.x5] u4 u4s := SymState.regsPreserved hbtPresSkipChk u4 _
    have hmemSK : ∀ a, u4s.getMem a = u4.getMem a := SymState.memEq_of_nil hbtMemNilSkipChk u4 _
    have hst_u1 : Steps image u1 (kci + 10) (kci + 10) u4s :=
      Steps.of_eq (((hstCI.trans hstCallWsn).trans hstWsn).trans hstSK) (by omega) (by omega)
    refine (SimRun.of_steps_val mid hst_u1).conseq (m₂ := 40) (by omega) ?_
    rintro t a' c2 ⟨rfl, rfl, rfl⟩ _
    obtain ⟨hb1s, hb1c⟩ := runChain_bounds 1 0 pre c1' hc1'
    refine ⟨rfl, ⟨hpc_u4s, by rw [hregsSK .x14 (by decide), hregs_u1_u4 .x14 (by decide), hu1_14],
      by rw [hregsSK .x15 (by decide), hregs_u1_u4 .x15 (by decide), hu1_15],
      by rw [hregsSK .x16 (by decide), hregs_u1_u4 .x16 (by decide), hu1_16],
      hregs_0_u4.trans (hregsSK.mono (by decide)) (fun _ h => h) (fun _ h => h),
      hhigh_0_u4.trans (HighMemEqOutside.of_eq hmemSK),
      (hnarr_0_u4.mono (fun j hj => hj.2)).trans (NarrEqExcept.of_eq hmemSK),
      (NarrEqExcept.of_eq (W := fun _ => False) hmemSK).narrAt hidx (fun h => h) hu4_narr⟩, ?_, ?_⟩
    · rw [hc1_eq]; simp only [ExecCost.add]; omega
    · rw [hc1_eq]; simp only [ExecCost.add]; omega)).conseq (m₂ := 2200) (by omega) ?_
  rintro t res c ⟨u1, mid, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hc1'⟩, _, rfl⟩, _,
    ⟨rfl, ⟨hpc', h14, h15, h16, hr, hh, hnarr, hnat⟩, hst2, hcy2⟩, _, rfl⟩ _
  exact ⟨hpc', h14, h15, h16, hr, hh, hnarr, hnat,
    by simp only [ExecCost.add] at hst2 ⊢; omega,
    by simp only [ExecCost.add] at hcy2 ⊢; omega⟩


/-! ### `skip_top` leaf: `leafSkipM` (`rel 10..110` → `hbt_zero_leaf` → `rel 152`) -/

/-- The first `saved.length` chain slots of the target leaf hold the saved (revealed) chain nodes. -/
def SkipInv (layer ob s1 : Nat) (saved : List Node) (s : MachineState) : Prop :=
  ∀ ci < saved.length, NarrAt s (chainIdxNat layer ob s1 ci) (saved.reverse.getD ci 0)

theorem SkipInv.of_narr {layer ob s1 : Nat} {saved : List Node} {s t : MachineState}
    (h : SkipInv layer ob s1 saved s) (hn : NarrEqExcept (fun _ => False) s t)
    (hlt : ∀ ci < saved.length, chainIdxNat layer ob s1 ci < N_NARR) : SkipInv layer ob s1 saved t :=
  fun ci hci => hn.narrAt (hlt ci hci) (fun h => h) (h ci hci)

theorem prfFrame_sub (sp : Word) :
    ∀ rng₁ ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] : List (Nat × Nat)),
      ∃ rng₂ ∈ htBuildTreeMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [htBuildTreeMem], le_rfl, by decide⟩
  · exact ⟨(0x1200, 0x1220), by simp [htBuildTreeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2a00, 0x2a80), by simp [htBuildTreeMem], le_rfl, by decide⟩

theorem chainFrame_sub (sp : Word) :
    ∀ rng₁ ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (sp.toNat - 8, sp.toNat)] : List (Nat × Nat)),
      ∃ rng₂ ∈ htBuildTreeMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [htBuildTreeMem], le_rfl, by decide⟩
  · exact ⟨(0x1200, 0x1220), by simp [htBuildTreeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2800, 0x2980), by simp [htBuildTreeMem], le_rfl, le_rfl⟩
  · exact ⟨(sp.toNat - 48, sp.toNat), by simp [htBuildTreeMem], by dsimp only; omega, le_rfl⟩

/-- Fine footprint of the leaf phase of `ht_build_tree`: `HBUF[0, 64)`, `HOUT`, `EBUF`, `ODD_SEED`, the `a0` spill
    slot `[sp - 8, sp)`. Disjoint from `TSTACK`, `CHILD` and the saved registers `[sp - 48, sp - 8)`. -/
def hbtLeafFineMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)]

theorem fine5_sub (sp : Word) :
    ∀ rng₁ ∈ hbtLeafFineMem sp, ∃ rng₂ ∈ htBuildTreeMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := fun r hr => by
  simp only [hbtLeafFineMem, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x11c0), by simp [htBuildTreeMem], le_rfl, by decide⟩
  · exact ⟨(0x1200, 0x1220), by simp [htBuildTreeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2800, 0x2980), by simp [htBuildTreeMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2a00, 0x2a80), by simp [htBuildTreeMem], le_rfl, by decide⟩
  · exact ⟨(sp.toNat - 48, sp.toNat), by simp [htBuildTreeMem], by dsimp only; omega, le_rfl⟩

theorem prfFine_sub (sp : Word) :
    ∀ rng₁ ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] : List (Nat × Nat)),
      ∃ rng₂ ∈ hbtLeafFineMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨(0x1000, 0x1040), by simp [hbtLeafFineMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [hbtLeafFineMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2a00, 0x2a10), by simp [hbtLeafFineMem], le_rfl, le_rfl⟩

theorem chainFine_sub (sp : Word) :
    ∀ rng₁ ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (sp.toNat - 8, sp.toNat)] : List (Nat × Nat)),
      ∃ rng₂ ∈ hbtLeafFineMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2 := fun r hr => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨(0x1000, 0x1040), by simp [hbtLeafFineMem], le_rfl, le_rfl⟩
  · exact ⟨(0x1200, 0x1220), by simp [hbtLeafFineMem], le_rfl, le_rfl⟩
  · exact ⟨(0x2800, 0x2980), by simp [hbtLeafFineMem], le_rfl, le_rfl⟩
  · exact ⟨(sp.toNat - 8, sp.toNat), by simp [hbtLeafFineMem], le_rfl, le_rfl⟩

theorem TStackPreservedFrom.of_highMem {k : Nat} {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : HighMemEqOutside ranges s t) (hdisj : ∀ rng ∈ ranges, rng.2 ≤ 0x1600 ∨ 0x1740 ≤ rng.1) :
    TStackPreservedFrom k s t := by
  intro j _ hj
  have hgo : ∀ off : Nat, off < 24 →
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) =
        s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff => by
    have ha := tstack_toNat j off hj (by omega)
    exact h _ (by rw [ha]; omega) fun rng hrng => by
      rw [ha]; rcases hdisj rng hrng with hlt | hge <;> omega
  exact ⟨by simpa using hgo 0 (by omega), hgo 8 (by omega), hgo 16 (by omega)⟩

/-- One `skip_top` chain of the target leaf: chain body (`hbtChainBodySkip_spec`) + `hbt_chain_done`
    (`rel 98..107`); the reached node is appended to the saved list. -/
theorem hbtChainSkipDone_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (layer tree leaf ci L maxStep ob s1 : Nat) (vf : Nat → Nat) (sd : Node) (saved : List Node) (sp : Word)
    (hl : layer < 16) (hl3 : layer = 3) (hlf : leaf < 4096) (hci : ci < L) (hL2 : L ≤ 24) (hms : maxStep ≤ 79)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hsd_hi : nodeHi sd = false) (hlen : saved.length = ci)
    (hlt : ∀ c < L, chainIdxNat layer ob s1 c < N_NARR)
    (hinj : ∀ a b, a < L → b < L → chainIdxNat layer ob s1 a = chainIdxNat layer ob s1 b → a = b)
    (hob : ob < 2 ^ 32) (hs1b : s1 < 2 ^ 32) (hv : vf ci ≤ maxStep)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 60))
    (hsp : s.getReg .x2 = sp - 48#64)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf saved.reverse))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 L)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 maxStep)
    (ha4 : s.getReg .x14 = nodeLo0 sd)
    (ha5 : s.getReg .x15 = nodeLo1 sd)
    (ha7 : s.getReg .x17 = 1#64)
    (hctrs : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1)
    (hdig : (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hinv : SkipInv layer ob s1 saved s) :
    SimRun image s (chainM layer tree leaf ci 0 (maxStep - vf ci) sd) 2210
      (fun t mid cost =>
        t.pc = (if ci + 1 < L then base + BitVec.ofNat 64 (4 * 18) else base + BitVec.ofNat 64 (4 * 108)) ∧
        t.getReg .x24 = BitVec.ofNat 64 (ci + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf (mid :: saved).reverse) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
        HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (sp.toNat - 8, sp.toNat)] s t ∧
        NarrEqExcept (fun j => j = chainIdxNat layer ob s1 ci) s t ∧
        SkipInv layer ob s1 (mid :: saved) t ∧
        cost.steps ≤ 2210 ∧ cost.cycles ≤ (210 + 158 * maxStep)) := by
  have hcb := hbtChainBodySkip_spec lay layer tree leaf ci maxStep ob s1 (some leaf) (some vf) sd sp hl hlf
    (by omega) hms (fun x hx => by cases hx; exact hlf) hl3 rfl vf rfl hsp_al hsp_lo hsp_hi hsd_hi
    s hpc hsp hs1 hs2 hs4 hs5 hs6 hs8 hs11 ha4 ha5 ha7
    (fun _ => ⟨hlt ci hci, hob, hs1b, hctrs, vf, rfl, hv, hdig⟩)
  rw [← bind_pure (chainM layer tree leaf ci 0 (maxStep - vf ci) sd)]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 10)
    (P₂ := fun _ mid _ t a' c2 =>
      a' = mid ∧
      (t.pc = (if ci + 1 < L then base + BitVec.ofNat 64 (4 * 18) else base + BitVec.ofNat 64 (4 * 108)) ∧
        t.getReg .x24 = BitVec.ofNat 64 (ci + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf (mid :: saved).reverse) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
        HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (sp.toNat - 8, sp.toNat)] s t ∧
        NarrEqExcept (fun j => j = chainIdxNat layer ob s1 ci) s t ∧
        SkipInv layer ob s1 (mid :: saved) t) ∧
      c2 = ⟨10, 10, 0, 0⟩)
    hcb (fun u mid c1 ⟨hu_pc, h14, h15, h16, hregsCB, hhighCB, hnarrCB, hnatCB, hstCB, hcyCB⟩ _ => by
      obtain ⟨t, hstD, htpc, ht24, ht25, _, _, hregsD, hmemD⟩ :=
        hbtChainDone_spec lay ci L saved mid hci hL2 hlen u hu_pc
          (by rw [hregsCB .x24 (by decide), hs8]) (by rw [hregsCB .x25 (by decide), hs9])
          (by rw [hregsCB .x26 (by decide), hs10]) h14 h15 h16
      have hD_disj : ∀ rng ∈ ([(0x2800 + 16 * ci, 0x2800 + 16 * ci + 16)] : List (Nat × Nat)),
          rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := fun r hr => by simp at hr; rw [hr]; left; omega
      have hnarr_s_t : NarrEqExcept (fun j => j = chainIdxNat layer ob s1 ci) s t :=
        hnarrCB.trans (NarrEqExcept.of_memEqOutside hmemD hD_disj)
      have hnat_t : NarrAt t (chainIdxNat layer ob s1 ci) mid :=
        (NarrEqExcept.of_memEqOutside (W := fun _ => False) hmemD hD_disj).narrAt (hlt ci hci) (fun h => h) hnatCB
      have hregs_s_t : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t :=
        hregsCB.trans hregsD (by decide) (by decide)
      have hhigh_s_t : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (sp.toNat - 8, sp.toNat)] s t :=
        (hhighCB.mono (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
            · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩
            · exact ⟨(sp.toNat - 8, sp.toNat), by simp, le_rfl, le_rfl⟩)).trans
          ((HighMemEqOutside.of_memEqOutside hmemD).mono (fun r hr => by
            simp at hr; rw [hr]; exact ⟨(0x2800, 0x2980), by simp, by omega, by omega⟩))
      have hinv_t : SkipInv layer ob s1 (mid :: saved) t := by
        intro c hc
        rw [getD_rev_cons saved mid c, hlen]
        simp only [List.length_cons, hlen] at hc
        by_cases hlt' : c < ci
        · simp only [hlt', ↓reduceIte]
          exact hnarr_s_t.narrAt (hlt c (by omega))
            (fun he => by have := hinj _ _ (by omega) hci he; omega) (hinv c (by omega))
        · have heq : c = ci := by omega
          rw [heq]; simp only [lt_irrefl, ↓reduceIte]; exact hnat_t
      refine (SimRun.of_steps_val mid hstD).conseq le_rfl ?_
      rintro t' a' c2 ⟨ht', rfl, rfl⟩ _
      subst ht'
      exact ⟨rfl, ⟨htpc, ht24, ht25, hregs_s_t, hhigh_s_t, hnarr_s_t, hinv_t⟩, rfl⟩)).conseq (m₂ := 2210) (by omega) ?_
  rintro t res c ⟨u, mid, c1, c2, ⟨_, _, _, _, _, _, _, _, hstCB, hcyCB⟩, _, ⟨rfl, hpost, rfl⟩, _, rfl⟩ _
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpost
  exact ⟨h1, h2, h3, h4, h5, h6, h7, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩

/-- Postcondition of the `skip_top` pair loop (chains `n0 .. L - 1` still to run at the start). -/
def HbtPairSkipPost (base : Word) (layer ob s1 L : Nat) (sp : Word) (n0 : Nat)
    (s t : MachineState) (res : List Node) : Prop :=
  t.pc = base + BitVec.ofNat 64 (4 * 108) ∧
  res.length = L ∧
  RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
  HighMemEqOutside (hbtLeafFineMem sp) s t ∧
  NarrEqExcept (fun j => ∃ ci, n0 ≤ ci ∧ ci < L ∧ j = chainIdxNat layer ob s1 ci) s t ∧
  (∀ ci < L, NarrAt t (chainIdxNat layer ob s1 ci) (res.getD ci 0))

theorem HbtPairSkipPost.of_step {base : Word} {layer ob s1 L : Nat} {sp : Word} {n0 n1 : Nat}
    {s u t : MachineState} {res : List Node}
    (hregs : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s u)
    (hhigh : HighMemEqOutside (hbtLeafFineMem sp) s u)
    (hnarr : NarrEqExcept (fun j => ∃ ci, n0 ≤ ci ∧ ci < L ∧ j = chainIdxNat layer ob s1 ci) s u)
    (hn : n0 ≤ n1)
    (h : HbtPairSkipPost base layer ob s1 L sp n1 u t res) :
    HbtPairSkipPost base layer ob s1 L sp n0 s t res :=
  ⟨h.1, h.2.1, hregs.trans h.2.2.1 (fun _ h => h) (fun _ h => h), hhigh.trans h.2.2.2.1,
    hnarr.trans (h.2.2.2.2.1.mono (fun j ⟨ci, h1, h2, h3⟩ => ⟨ci, by omega, h2, h3⟩)), h.2.2.2.2.2⟩

/-- `skip_top` pair loop (`rel 18..107` repeated) lockstep-simulating `Scheme.leafSkipM.goPairs`. -/
theorem hbtPairLoopSkip_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (skSeed : BitVec 128) (layer tree leaf L maxStep ob s1 : Nat) (vf : Nat → Nat) (sp : Word)
    (hl : layer < 16) (hl3 : layer = 3) (hlf : leaf < 4096) (hL1 : 1 ≤ L) (hL2 : L ≤ 24) (hms : maxStep ≤ 79)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hlt : ∀ ci < L, chainIdxNat layer ob s1 ci < N_NARR)
    (hinj : ∀ a b, a < L → b < L → chainIdxNat layer ob s1 a = chainIdxNat layer ob s1 b → a = b)
    (hob : ob < 2 ^ 32) (hs1b : s1 < 2 ^ 32) (hvle : ∀ ci < L, vf ci ≤ maxStep) :
    ∀ (rem pair : Nat) (saved : List Node) (s : MachineState),
      pair + rem = (L + 1) / 2 →
      saved.length = (if rem = 0 then L else 2 * pair) →
      s.pc = (if rem = 0 then base + BitVec.ofNat 64 (4 * 108) else base + BitVec.ofNat 64 (4 * 18)) →
      s.getReg .x2 = sp - 48#64 →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x20 = BitVec.ofNat 64 leaf →
      s.getReg .x21 = BitVec.ofNat 64 ob →
      s.getReg .x22 = BitVec.ofNat 64 leaf →
      s.getReg .x24 = BitVec.ofNat 64 saved.length →
      s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf saved.reverse) →
      s.getReg .x26 = BitVec.ofNat 64 L →
      s.getReg .x27 = BitVec.ofNat 64 maxStep →
      s.getReg .x17 = 1#64 →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1 →
      (∀ ci < L, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) →
      SkipInv layer ob s1 saved s →
      SimRun image s (leafSkipM.goPairs skSeed layer tree leaf vf L maxStep pair rem saved) (4500 * rem)
        (fun t res cost =>
          HbtPairSkipPost base layer ob s1 L sp saved.length s t res ∧
          cost.steps ≤ 4500 * rem ∧ cost.cycles ≤ (650 + 316 * maxStep) * rem) := by
  intro rem
  induction rem with
  | zero =>
    intro pair saved s hpr hlen hpc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinv
    simp only [↓reduceIte] at hlen hpc
    unfold leafSkipM.goPairs
    refine (SimRun.of_steps_val saved.reverse (Steps.refl s)).conseq (m₂ := 4500 * 0) (by omega) ?_
    rintro t res c ⟨ht, rfl, rfl⟩ _
    subst t
    exact ⟨⟨hpc, by rw [List.length_reverse, hlen], RegsPreserved.refl _ s, HighMemEqOutside.refl _ s,
      NarrEqExcept.refl _ s, fun ci hci => hinv ci (by omega)⟩, by omega, by omega⟩
  | succ rem ih =>
    intro pair saved s hpr hlen hpc hsp hs1 hs2 hs4 hs5 hs6 hs8 hs9 hs10 hs11 hs17 hsk0 hsk1 hctrs hdigs hinv
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hlen hpc
    have h0lt : 2 * pair < L := by omega
    have hp16 : pair < 16 := by omega
    have hprf := hbtPrfStep_spec lay skSeed layer tree leaf pair hl hlf hp16 s hpc hs1 hs2 hs6
      (by rw [hs8, hlen]) hsk0 hsk1
    unfold leafSkipM.goPairs
    refine (SimRun.bind (m₂ := 2210 + (6 + 2210 + 4500 * rem))
      (P₂ := fun _ _ _ t res c =>
        HbtPairSkipPost base layer ob s1 L sp saved.length s t res ∧
        c.steps ≤ 2210 + (6 + 2210 + 4500 * rem) ∧ c.cycles ≤ (210 + 158 * maxStep) + (6 + (210 + 158 * maxStep) + (650 + 316 * maxStep) * rem))
      hprf (fun sA ans cA ⟨hA_pc, hA_14, hA_15, hA_o0, hA_o1, hregsA, hmemA, hcA⟩ _ => by
      have hfineA : HighMemEqOutside (hbtLeafFineMem sp) s sA :=
        (HighMemEqOutside.of_memEqOutside hmemA).mono (prfFine_sub sp)
      have hhighA : HighMemEqOutside (htBuildTreeMem sp) s sA := hfineA.mono (fine5_sub sp)
      have hnarrA : ∀ W, NarrEqExcept W s sA := fun W => NarrEqExcept.of_memEqOutside hmemA pairRanges_disj
      have hinvA : SkipInv layer ob s1 saved sA := hinv.of_narr (hnarrA _) (fun ci hci => hlt ci (by omega))
      have hc0 := hbtChainSkipDone_spec lay layer tree leaf (2 * pair) L maxStep ob s1 vf
        (seedNode (ans.extractLsb' 0 128)) saved sp
        hl hl3 hlf h0lt hL2 hms hsp_al hsp_lo hsp_hi (nodeHi_seedNode _) hlen hlt hinj hob hs1b (hvle _ h0lt)
        sA hA_pc (by rw [hregsA .x2 (by decide), hsp]) (by rw [hregsA .x9 (by decide), hs1])
        (by rw [hregsA .x18 (by decide), hs2]) (by rw [hregsA .x20 (by decide), hs4])
        (by rw [hregsA .x21 (by decide), hs5]) (by rw [hregsA .x22 (by decide), hs6])
        (by rw [hregsA .x24 (by decide), hs8, hlen]) (by rw [hregsA .x25 (by decide), hs9])
        (by rw [hregsA .x26 (by decide), hs10]) (by rw [hregsA .x27 (by decide), hs11])
        hA_14 hA_15 (by rw [hregsA .x17 (by decide), hs17])
        (by rw [hhighA.getMem_ctrs6 hsp_lo, hctrs])
        (by rw [hhighA.getByte_digits hsp_lo (by omega)]; exact hdigs _ h0lt)
        hinvA
      refine (SimRun.bind (m₂ := 6 + 2210 + 4500 * rem)
        (P₂ := fun _ _ _ t res c =>
          HbtPairSkipPost base layer ob s1 L sp saved.length s t res ∧
          c.steps ≤ 6 + 2210 + 4500 * rem ∧ c.cycles ≤ 6 + (210 + 158 * maxStep) + (650 + 316 * maxStep) * rem)
        hc0 (fun sB m0 cB ⟨hB_pc, hB_24, hB_25, hregsB, hhighB, hnarrB, hinvB, hstB, hcyB⟩ _ => by
        have hregs_s_B : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s sB :=
          hregsA.trans hregsB (by decide) (by decide)
        have hfine_s_B : HighMemEqOutside (hbtLeafFineMem sp) s sB := hfineA.trans (hhighB.mono (chainFine_sub sp))
        have hhigh_s_B : HighMemEqOutside (htBuildTreeMem sp) s sB := hfine_s_B.mono (fine5_sub sp)
        have hnarr_s_B : NarrEqExcept (fun j => ∃ ci, saved.length ≤ ci ∧ ci < L ∧ j = chainIdxNat layer ob s1 ci) s sB :=
          (hnarrA _).trans (hnarrB.mono (fun j hj => ⟨2 * pair, by omega, h0lt, hj⟩))
        by_cases h1lt : 2 * pair + 1 < L
        · rw [if_pos h1lt] at hB_pc
          rw [if_pos h1lt]
          obtain ⟨sC, hstC, hC_pc, hC_14, hC_15, hregsC, hmemC⟩ :=
            hbtOddSeedStep_spec lay pair hp16 sB hB_pc hB_24
          have hB_o0 : sB.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) := by
            rw [hhighB ADDR_ODD_SEED (by decide) (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl
              · decide
              · decide
              · decide
              · left; simp [ADDR_ODD_SEED]; omega), hA_o0]
          have hB_o1 : sB.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) := by
            rw [hhighB (ADDR_ODD_SEED + 8#64) (by decide) (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl
              · decide
              · decide
              · decide
              · left; simp [ADDR_ODD_SEED]; omega), hA_o1]
          have hregs_s_C : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s sC :=
            hregs_s_B.trans hregsC (fun _ h => h) (by decide)
          have hfine_s_C : HighMemEqOutside (hbtLeafFineMem sp) s sC := hfine_s_B.trans (HighMemEqOutside.of_eq hmemC)
          have hhigh_s_C : HighMemEqOutside (htBuildTreeMem sp) s sC := hfine_s_C.mono (fine5_sub sp)
          have hinvC : SkipInv layer ob s1 (m0 :: saved) sC :=
            hinvB.of_narr (NarrEqExcept.of_eq hmemC) (fun ci hci => hlt ci (by simp only [List.length_cons, hlen] at hci; omega))
          have hc1 := hbtChainSkipDone_spec lay layer tree leaf (2 * pair + 1) L maxStep ob s1 vf
            (seedNode (ans.extractLsb' 128 128)) (m0 :: saved) sp
            hl hl3 hlf h1lt hL2 hms hsp_al hsp_lo hsp_hi (nodeHi_seedNode _) (by simp [hlen]) hlt hinj hob hs1b
            (hvle _ h1lt)
            sC hC_pc (by rw [hregs_s_C .x2 (by decide), hsp]) (by rw [hregs_s_C .x9 (by decide), hs1])
            (by rw [hregs_s_C .x18 (by decide), hs2]) (by rw [hregs_s_C .x20 (by decide), hs4])
            (by rw [hregs_s_C .x21 (by decide), hs5]) (by rw [hregs_s_C .x22 (by decide), hs6])
            (by rw [hregsC .x24 (by decide), hB_24]) (by rw [hregsC .x25 (by decide), hB_25])
            (by rw [hregs_s_C .x26 (by decide), hs10]) (by rw [hregs_s_C .x27 (by decide), hs11])
            (by rw [hC_14, hB_o0]) (by rw [hC_15, hB_o1]) (by rw [hregs_s_C .x17 (by decide), hs17])
            (by rw [hhigh_s_C.getMem_ctrs6 hsp_lo, hctrs])
            (by rw [hhigh_s_C.getByte_digits hsp_lo (by omega)]; exact hdigs _ h1lt)
            hinvC
          refine (SimRun.bind (m₂ := 4500 * rem)
            (P₂ := fun _ _ _ t res c =>
              HbtPairSkipPost base layer ob s1 L sp saved.length s t res ∧
              c.steps ≤ 4500 * rem ∧ c.cycles ≤ (650 + 316 * maxStep) * rem)
            (SimRun.steps_then hstC hc1)
            (fun sD m1 cD ⟨cD', ⟨hD_pc, hD_24, hD_25, hregsD, hhighD, hnarrD, hinvD, hstD, hcyD⟩, _, hcD_eq⟩ _ => by
              have hregs_s_D : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s sD :=
                hregs_s_C.trans hregsD (fun _ h => h) (fun _ h => h)
              have hfine_s_D : HighMemEqOutside (hbtLeafFineMem sp) s sD :=
                hfine_s_C.trans (hhighD.mono (chainFine_sub sp))
              have hhigh_s_D : HighMemEqOutside (htBuildTreeMem sp) s sD := hfine_s_D.mono (fine5_sub sp)
              have hnarr_s_D : NarrEqExcept (fun j => ∃ ci, saved.length ≤ ci ∧ ci < L ∧ j = chainIdxNat layer ob s1 ci) s sD :=
                (hnarr_s_B.trans (NarrEqExcept.of_eq hmemC)).trans
                  (hnarrD.mono (fun j hj => ⟨2 * pair + 1, by omega, h1lt, hj⟩))
              have hrec := ih (pair + 1) (m1 :: m0 :: saved) sD (by omega)
                (by simp only [List.length_cons, hlen]; split_ifs <;> omega)
                (by rw [hD_pc]; by_cases hrem0 : rem = 0
                    · have : ¬ (2 * pair + 1 + 1 < L) := by omega
                      simp [hrem0, this]
                    · have : 2 * pair + 1 + 1 < L := by omega
                      simp [hrem0, this])
                (by rw [hregs_s_D .x2 (by decide), hsp]) (by rw [hregs_s_D .x9 (by decide), hs1])
                (by rw [hregs_s_D .x18 (by decide), hs2]) (by rw [hregs_s_D .x20 (by decide), hs4])
                (by rw [hregs_s_D .x21 (by decide), hs5]) (by rw [hregs_s_D .x22 (by decide), hs6])
                (by rw [hD_24]; simp [hlen]) hD_25
                (by rw [hregs_s_D .x26 (by decide), hs10]) (by rw [hregs_s_D .x27 (by decide), hs11])
                (by rw [hregs_s_D .x17 (by decide), hs17])
                (by rw [hhigh_s_D.getMem_low hsp_lo 16#64 (by decide), hsk0])
                (by rw [hhigh_s_D.getMem_low hsp_lo 24#64 (by decide), hsk1])
                (by rw [hhigh_s_D.getMem_ctrs6 hsp_lo, hctrs])
                (fun ci hci => by rw [hhigh_s_D.getByte_digits hsp_lo (by omega)]; exact hdigs ci hci)
                hinvD
              refine hrec.conseq le_rfl ?_
              rintro t res c ⟨hpost, hstr, hcyr⟩ _
              exact ⟨HbtPairSkipPost.of_step hregs_s_D hfine_s_D hnarr_s_D (by simp only [List.length_cons]; omega) hpost, hstr, hcyr⟩)).conseq
            (m₂ := 6 + 2210 + 4500 * rem) (by omega) ?_
          rintro t res c ⟨sD, m1, cD, cR, ⟨cD', ⟨_, _, _, _, _, _, _, hstD, hcyD⟩, _, rfl⟩, _,
            ⟨hpost, hstr, hcyr⟩, _, rfl⟩ _
          exact ⟨hpost, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
        · have hrem0 : rem = 0 := by omega
          subst hrem0
          rw [if_neg h1lt] at hB_pc
          rw [if_neg h1lt]
          have hrec := ih (pair + 1) (m0 :: saved) sB (by omega) (by simp [hlen]; omega) (by simpa using hB_pc)
            (by rw [hregs_s_B .x2 (by decide), hsp]) (by rw [hregs_s_B .x9 (by decide), hs1])
            (by rw [hregs_s_B .x18 (by decide), hs2]) (by rw [hregs_s_B .x20 (by decide), hs4])
            (by rw [hregs_s_B .x21 (by decide), hs5]) (by rw [hregs_s_B .x22 (by decide), hs6])
            (by rw [hB_24]; simp [hlen]) hB_25
            (by rw [hregs_s_B .x26 (by decide), hs10]) (by rw [hregs_s_B .x27 (by decide), hs11])
            (by rw [hregs_s_B .x17 (by decide), hs17])
            (by rw [hhigh_s_B.getMem_low hsp_lo 16#64 (by decide), hsk0])
            (by rw [hhigh_s_B.getMem_low hsp_lo 24#64 (by decide), hsk1])
            (by rw [hhigh_s_B.getMem_ctrs6 hsp_lo, hctrs])
            (fun ci hci => by rw [hhigh_s_B.getByte_digits hsp_lo (by omega)]; exact hdigs ci hci)
            hinvB
          refine hrec.conseq (m₂ := 6 + 2210 + 4500 * 0) (by omega) ?_
          rintro t res c ⟨hpost, hstr, hcyr⟩ _
          exact ⟨HbtPairSkipPost.of_step hregs_s_B hfine_s_B hnarr_s_B (by simp only [List.length_cons]; omega) hpost, by omega, by omega⟩)).conseq
        le_rfl ?_
      rintro t res c ⟨sB, m0, cB, cR, ⟨_, _, _, _, _, _, _, hstB, hcyB⟩, _, ⟨hpost, hstr, hcyr⟩, _, rfl⟩ _
      exact ⟨hpost, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩)).conseq
      (m₂ := 4500 * (rem + 1)) (by omega) ?_
    rintro t res c ⟨sA, ans, cA, cR, ⟨_, _, _, _, _, _, _, hcA⟩, _, ⟨hpost, hstr, hcyr⟩, _, rfl⟩ _
    exact ⟨hpost, by rw [hcA]; simp only [ExecCost.add]; omega, by rw [hcA]; simp only [ExecCost.add, Nat.mul_add, Nat.mul_one]; omega⟩

/-- Postcondition of the `skip_top` target leaf. -/
def HbtLeafSkipPost (base : Word) (layer ob s1 : Nat) (sp : Word) (leaf : Nat)
    (s t : MachineState) (res : List Node) : Prop :=
  t.pc = base + BitVec.ofNat 64 (4 * 152) ∧
  res.length = htL layer ∧
  t.getReg .x14 = 0#64 ∧ t.getReg .x15 = 0#64 ∧ t.getReg .x16 = 0#64 ∧
  t.getReg .x22 = BitVec.ofNat 64 leaf ∧ t.getReg .x24 = 0#64 ∧ t.getReg .x25 = BitVec.ofNat 64 leaf ∧
  RegsPreserved hbtBodyClob s t ∧
  HighMemEqOutside (hbtLeafFineMem sp) s t ∧
  NarrEqExcept (fun j => ∃ ci < htL layer, j = chainIdxNat layer ob s1 ci) s t ∧
  (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.getD ci 0))

/-- `skip_top` target leaf (`layer = 3`): `rel 10..110` + `hbt_zero_leaf` / `hbt_leaf_ready` → `hbt_climb`
    (`rel 152`), lockstep-simulating `Scheme.leafSkipM`: every chain stops at its revealed node (saved to `NARR`),
    no `wireWotsLeaf` is hashed and the leaf value in `a4..a6` is the zero node. -/
theorem hbtLeafSkip_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (skSeed : BitVec 128) (layer tree leaf ob s1 : Nat) (vf : Nat → Nat) (sp : Word)
    (hl : layer < 16) (hl3 : layer = 3) (hlf : leaf < 4096) (hpres : leaf < htN layer)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hlt : ∀ ci < htL layer, chainIdxNat layer ob s1 ci < N_NARR)
    (hinj : ∀ a b, a < htL layer → b < htL layer → chainIdxNat layer ob s1 a = chainIdxNat layer ob s1 b → a = b)
    (hob : ob < 2 ^ 32) (hs1b : s1 < 2 ^ 32) (hvle : ∀ ci < htL layer, vf ci ≤ htW layer - 1)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 10))
    (hsp : s.getReg .x2 = sp - 48#64)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL layer))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1))
    (hs17 : s.getReg .x17 = 1#64)
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hN : s.getMem (htNAddr layer) = BitVec.ofNat 64 (htN layer))
    (hctrs : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1)
    (hdigs : ∀ ci < htL layer, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) :
    SimRun image s (leafSkipM skSeed layer tree leaf vf) 55000
      (fun t res cost =>
        HbtLeafSkipPost base layer ob s1 sp leaf s t res ∧
        cost.steps ≤ 55000 ∧ cost.cycles ≤ (1400 + (650 + 316 * (htW layer - 1)) * ((htL layer + 1) / 2))) := by
  have hL1 : 1 ≤ htL layer := htL_ge_1 layer
  have hL2 : htL layer ≤ 24 := htL_le_24 layer
  have hms : htW layer - 1 ≤ 79 := htW_sub1_le_79 layer
  have hnp : 1 ≤ (htL layer + 1) / 2 ∧ (htL layer + 1) / 2 ≤ 12 := by omega
  obtain ⟨_, _, _, s0', hstHead, hpc0', hregsHead, hmemHead⟩ := hbtLeafHead_spec lay layer leaf hl hlf s hpc hs1 hs6 hN
  have hpc0 : s0'.pc = base + BitVec.ofNat 64 (4 * 16) := by rw [hpc0', if_pos hpres]
  have hsubInit := lay.seg0_sub 16 2 (by decide)
  have hstInit := symRun_reloc hbtSymLeafInit hbtIndepLeafInit hsubInit s0' hpc0 trivial
  set s1' := hbtSymLeafInit.res.st.toState s0' (hbtSymLeafInit.res.pc.eval s0' + (base + BitVec.ofNat 64 (4 * 16) - 0x1000#64))
  have hpc1 : s1'.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [s1', SymState.toState_pc, hbtSymLeafInit.res, E.eval]; exact bv_reloc_idx base 16 2
  have hregsInit : RegsPreserved [.x5, .x6, .x24, .x25] s s1' :=
    hregsHead.trans (SymState.regsPreserved hbtPresLeafInit s0' _) (by decide) (by decide)
  have hmemInit : ∀ a, s1'.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil hbtMemNilLeafInit s0' _ a).trans (hmemHead a)
  have hstHI : Steps image s 8 8 s1' := Steps.of_eq (hstHead.trans hstInit) rfl rfl
  have hpairs := hbtPairLoopSkip_spec lay skSeed layer tree leaf (htL layer) (htW layer - 1) ob s1 vf sp
    hl hl3 hlf hL1 hL2 hms hsp_al hsp_lo hsp_hi hlt hinj hob hs1b hvle ((htL layer + 1) / 2) 0 [] s1' (by omega)
    (by rw [if_neg (by omega)]; rfl)
    (by rw [if_neg (by omega)]; exact hpc1)
    (by rw [hregsInit .x2 (by decide), hsp]) (by rw [hregsInit .x9 (by decide), hs1])
    (by rw [hregsInit .x18 (by decide), hs2]) (by rw [hregsInit .x20 (by decide), hs4])
    (by rw [hregsInit .x21 (by decide), hs5]) (by rw [hregsInit .x22 (by decide), hs6])
    (by simp [s1', hbtSymLeafInit.res, RegFile.get, E.eval])
    (by simp [s1', hbtSymLeafInit.res, RegFile.get, E.eval, hiMaskOf])
    (by rw [hregsInit .x26 (by decide), hs10]) (by rw [hregsInit .x27 (by decide), hs11])
    (by rw [hregsInit .x17 (by decide), hs17])
    (by rw [hmemInit, hsk0]) (by rw [hmemInit, hsk1]) (by rw [hmemInit, hctrs])
    (fun ci hci => by unfold MachineState.getByte; rw [hmemInit]; exact hdigs ci hci)
    (fun ci hci => by cases hci)
  unfold leafSkipM
  dsimp only
  rw [← bind_pure (leafSkipM.goPairs skSeed layer tree leaf vf (htL layer) (htW layer - 1) 0 ((htL layer + 1) / 2) [])]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 8)
    (P₂ := fun _ pres _ t a' c2 =>
      a' = pres ∧ HbtLeafSkipPost base layer ob s1 sp leaf s t pres ∧ c2 = ⟨8, 8, 0, 0⟩)
    (SimRun.steps_then hstHI hpairs)
    (fun u pres c1 ⟨c1', ⟨⟨hu_pc, hlenP, hregsP, hhighP, hnarrP, hinvP⟩, hstP, hcyP⟩, _, _⟩ _ => by
      have hu_9 : u.getReg .x9 = BitVec.ofNat 64 layer := by
        rw [hregsP .x9 (by decide), hregsInit .x9 (by decide), hs1]
      have hu_20 : u.getReg .x20 = BitVec.ofNat 64 leaf := by
        rw [hregsP .x20 (by decide), hregsInit .x20 (by decide), hs4]
      have hu_22 : u.getReg .x22 = BitVec.ofNat 64 leaf := by
        rw [hregsP .x22 (by decide), hregsInit .x22 (by decide), hs6]
      -- `rel 108..110`: target leaf on layer 3 → `hbt_zero_leaf`
      have hsub0 := lay.seg4_sub 10 1 (by decide)
      have hst0 := symRun_reloc hbtSymPostChain0 hbtIndepPostChain0 hsub0 u hu_pc trivial
      set v1 := hbtSymPostChain0.res.st.toState u (hbtSymPostChain0.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 108) - 0x1000#64))
      have hregs0 : RegsPreserved [] u v1 := SymState.regsPreserved hbtPresPostChain0 u _
      have hmem0 : ∀ a, v1.getMem a = u.getMem a := SymState.memEq_of_nil hbtMemNilPostChain0 u _
      have hpcv1 : v1.pc = base + BitVec.ofNat 64 (4 * 109) := by
        simp only [v1, SymState.toState_pc, hbtSymPostChain0.res, E.eval, CmpOp.eval, hu_22, hu_20,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 108 1
      have hsub1 := lay.seg4_sub 11 2 (by decide)
      have hst1 := symRun_reloc hbtSymPostChain1 hbtIndepPostChain1 hsub1 v1 hpcv1 trivial
      set v2 := hbtSymPostChain1.res.st.toState v1 (hbtSymPostChain1.res.pc.eval v1 + (base + BitVec.ofNat 64 (4 * 109) - 0x1000#64))
      have hregs1 : RegsPreserved [.x5] v1 v2 := SymState.regsPreserved hbtPresPostChain1 v1 _
      have hmem1 : ∀ a, v2.getMem a = v1.getMem a := SymState.memEq_of_nil hbtMemNilPostChain1 v1 _
      have hpcv2 : v2.pc = base + BitVec.ofNat 64 (4 * 147) := by
        simp only [v2, SymState.toState_pc, hbtSymPostChain1.res, E.eval, CmpOp.eval, hregs0 .x9 (by simp), hu_9,
          hl3, beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 109 38
      have hsubZ := lay.seg5_sub 1 5 (by decide)
      have hstZ := symRun_reloc hbtSymZeroLeaf hbtIndepZeroLeaf hsubZ v2 hpcv2 trivial
      set v3 := hbtSymZeroLeaf.res.st.toState v2 (hbtSymZeroLeaf.res.pc.eval v2 + (base + BitVec.ofNat 64 (4 * (146 + 1)) - 0x1000#64))
      have hregsZ : RegsPreserved [.x14, .x15, .x16, .x24, .x25] v2 v3 := SymState.regsPreserved hbtPresZeroLeaf v2 _
      have hmemZ : ∀ a, v3.getMem a = v2.getMem a := SymState.memEq_of_nil hbtMemNilZeroLeaf v2 _
      have hst_u : Steps image u 8 8 v3 := Steps.of_eq ((hst0.trans hst1).trans hstZ) rfl rfl
      have hv3_pc : v3.pc = base + BitVec.ofNat 64 (4 * 152) := by
        simp only [v3, SymState.toState_pc, hbtSymZeroLeaf.res, E.eval]; exact bv_reloc_idx base (146 + 1) 5
      have hv3_14 : v3.getReg .x14 = 0#64 := by simp [v3, hbtSymZeroLeaf.res, RegFile.get, E.eval]
      have hv3_15 : v3.getReg .x15 = 0#64 := by simp [v3, hbtSymZeroLeaf.res, RegFile.get, E.eval]
      have hv3_16 : v3.getReg .x16 = 0#64 := by simp [v3, hbtSymZeroLeaf.res, RegFile.get, E.eval]
      have hv3_24 : v3.getReg .x24 = 0#64 := by simp [v3, hbtSymZeroLeaf.res, RegFile.get, E.eval]
      have hv3_25 : v3.getReg .x25 = BitVec.ofNat 64 leaf := by
        simp only [v3, SymState.toState_getReg, hbtSymZeroLeaf.res, RegFile.get, E.eval]
        rw [hregs1 .x22 (by decide), hregs0 .x22 (by simp), hu_22]
      have hregs_u_v2 : RegsPreserved [.x5] u v2 := hregs0.trans hregs1 (by simp) (fun _ h => h)
      have hregs_u_v3 : RegsPreserved [.x5, .x14, .x15, .x16, .x24, .x25] u v3 :=
        hregs_u_v2.trans hregsZ (by decide) (by decide)
      have hmem_u_v3 : ∀ a, v3.getMem a = u.getMem a := fun a => ((hmemZ a).trans (hmem1 a)).trans (hmem0 a)
      have hregs_s_u : RegsPreserved hbtBodyClob s u := hregsInit.trans hregsP (by decide) (by decide)
      refine (SimRun.of_steps_val pres hst_u).conseq le_rfl ?_
      rintro t a' c2 ⟨ht, rfl, rfl⟩ _
      subst ht
      exact ⟨rfl, ⟨hv3_pc, hlenP, hv3_14, hv3_15, hv3_16,
        by rw [hregs_u_v3 .x22 (by decide), hu_22], hv3_24, hv3_25,
        hregs_s_u.trans hregs_u_v3 (fun _ h => h) (by decide),
        ((HighMemEqOutside.of_eq hmemInit).trans hhighP).trans (HighMemEqOutside.of_eq hmem_u_v3),
        ((NarrEqExcept.of_eq hmemInit).trans (hnarrP.mono (fun j ⟨ci, _, h2, h3⟩ => ⟨ci, h2, h3⟩))).trans
          (NarrEqExcept.of_eq hmem_u_v3),
        fun ci hci => (NarrEqExcept.of_eq (W := fun _ => False) hmem_u_v3).narrAt (hlt ci hci) (fun h => h)
          (hinvP ci hci)⟩, rfl⟩)).conseq (m₂ := 55000) (by omega) ?_
  rintro t res c ⟨u, pres, c1, c2, ⟨c1', ⟨_, hstP, hcyP⟩, _, rfl⟩, _, ⟨rfl, hpost, rfl⟩, _, rfl⟩ _
  exact ⟨hpost, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩

/-- `hbt_no_auth` at the tree top (`s8 = s3`): `beq s8, s3, hbt_tree_done` (`rel 159` → `rel 233`). -/
theorem hbtTreeDone_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (height : Nat) (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 159))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 height) :
    ∃ t : MachineState,
      Steps image s 1 1 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 233) ∧
      RegsPreserved [] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubNA0 := lay.seg6_sub 0 1 (by decide)
  have hstNA0 := symRun_reloc hbtSymNoAuth0 hbtIndepNoAuth0 hsubNA0 s hpc trivial
  refine ⟨_, hstNA0, ?_, SymState.regsPreserved hbtPresNoAuth0 s _, SymState.memEq_of_nil hbtMemNilNoAuth0 s _⟩
  simp only [SymState.toState_pc, hbtSymNoAuth0.res, E.eval, CmpOp.eval, hs8, hs3, beq_self_eq_true, ↓reduceIte]
  exact bv_reloc_idx base (159 + 0) 74

/-- The registers and memory cells `ht_build_tree` only reads during a layer-3 sign call. -/
def HbtEnv (skSeed : BitVec 128) (layer tree height ob ab s1 tl : Nat) (vf : Nat → Nat) (sp : Word)
    (s : MachineState) : Prop :=
  s.getReg .x2 = sp - 48#64 ∧
  s.getReg .x8 = BitVec.ofNat 64 ab ∧
  s.getReg .x9 = BitVec.ofNat 64 layer ∧
  s.getReg .x18 = BitVec.ofNat 64 tree ∧
  s.getReg .x19 = BitVec.ofNat 64 height ∧
  s.getReg .x20 = BitVec.ofNat 64 tl ∧
  s.getReg .x21 = BitVec.ofNat 64 ob ∧
  s.getReg .x23 = BitVec.ofNat 64 (2 ^ height) ∧
  s.getReg .x26 = BitVec.ofNat 64 (htL layer) ∧
  s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1) ∧
  s.getReg .x17 = 1#64 ∧
  s.getMem 16#64 = skSeed.extractLsb' 0 64 ∧
  s.getMem 24#64 = skSeed.extractLsb' 64 64 ∧
  s.getMem (htNAddr layer) = BitVec.ofNat 64 (htN layer) ∧
  s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1 ∧
  (∀ ci < htL layer, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)

theorem HbtEnv.step {skSeed : BitVec 128} {layer tree height ob ab s1 tl : Nat} {vf : Nat → Nat} {sp : Word}
    {s u : MachineState} (h : HbtEnv skSeed layer tree height ob ab s1 tl vf sp s)
    (hl4 : layer < 4) (hsp_lo : 0x6000 ≤ sp.toNat - 48)
    (hregs : RegsPreserved hbtBodyClob s u) (hhigh : HighMemEqOutside (htBuildTreeMem sp) s u) :
    HbtEnv skSeed layer tree height ob ab s1 tl vf sp u := by
  obtain ⟨h2, h8, h9, h18, h19, h20, h21, h23, h26, h27, h17, hk0, hk1, hN, hct, hdg⟩ := h
  exact ⟨by rw [hregs .x2 (by decide), h2], by rw [hregs .x8 (by decide), h8], by rw [hregs .x9 (by decide), h9],
    by rw [hregs .x18 (by decide), h18], by rw [hregs .x19 (by decide), h19], by rw [hregs .x20 (by decide), h20],
    by rw [hregs .x21 (by decide), h21], by rw [hregs .x23 (by decide), h23], by rw [hregs .x26 (by decide), h26],
    by rw [hregs .x27 (by decide), h27], by rw [hregs .x17 (by decide), h17],
    by rw [hhigh.getMem_low hsp_lo 16#64 (by decide), hk0], by rw [hhigh.getMem_low hsp_lo 24#64 (by decide), hk1],
    by rw [hhigh.getMem_htN hsp_lo layer hl4, hN], by rw [hhigh.getMem_ctrs6 hsp_lo, hct],
    fun ci hci => by
      rw [hhigh.getByte_digits hsp_lo (lt_of_lt_of_le hci (htL_le_24 layer))]; exact hdg ci hci⟩

/-! ### `skip_top` subtree induction: `treehashSkipM` -/

/-- Postcondition of the `skip_top` subtree `(k, baseIdx)` that contains the target (state at `hbt_no_auth`). -/
def HbtSkipSubPost (base : Word) (layer ob ab s1 height tl : Nat) (sp : Word) (k baseIdx : Nat)
    (s t : MachineState) (res : List Node × List Node) : Prop :=
  t.pc = base + BitVec.ofNat 64 (4 * 159) ∧
  t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ k - 1) ∧
  t.getReg .x24 = BitVec.ofNat 64 k ∧
  t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
  t.getReg .x14 = 0#64 ∧ t.getReg .x15 = 0#64 ∧ t.getReg .x16 = 0#64 ∧
  RegsPreserved hbtBodyClob s t ∧
  HighMemEqOutside (htBuildTreeMem sp) s t ∧
  NarrEqExcept (hbtSubW (some tl) layer ob ab s1 height k baseIdx) s t ∧
  StackSavedPreserved sp s t ∧
  TStackPreservedFrom k s t ∧
  res.1.length = k ∧
  res.2.length = htL layer ∧
  (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.getD ci 0)) ∧
  (∀ h < k, NarrAt t (ab + h) (res.1.getD h 0))

/-- `skip_top` subtree induction (`layer = 3`, the target `tl` lies in the subtree `(k, baseIdx)`): from
    `hbt_leaf_loop` to `hbt_no_auth`, lockstep-simulating `Scheme.treehashSkipM`. Sibling subtrees are built in
    full (`hbtSubtree_spec`) and saved as auth nodes; no ancestor of the target is hashed (zero node in `a4..a6`). -/
theorem hbtSkipSubtree_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (skSeed : BitVec 128) (layer tree height ob ab s1 tl : Nat) (vf : Nat → Nat) (sp : Word)
    (hl3 : layer = 3) (hh1 : 1 ≤ height) (hh2 : height ≤ 10)
    (htl_lt : tl < 2 ^ height) (htl_pres : tl < htN layer)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hcLt : ∀ ci < htL layer, chainIdxNat layer ob s1 ci < N_NARR)
    (hcInj : ∀ a b, a < htL layer → b < htL layer → chainIdxNat layer ob s1 a = chainIdxNat layer ob s1 b → a = b)
    (hcDisj : ∀ ci < htL layer, ∀ h < height, chainIdxNat layer ob s1 ci ≠ ab + h)
    (habN : ab + height ≤ N_NARR) (hob : ob < 2 ^ 32) (hs1b : s1 < 2 ^ 32)
    (hvle : ∀ ci < htL layer, vf ci ≤ htW layer - 1) :
    ∀ (k baseIdx : Nat) (s : MachineState),
      k ≤ height → (baseIdx + 1) * 2 ^ k ≤ 2 ^ height → tl / 2 ^ k = baseIdx →
      s.pc = base + BitVec.ofNat 64 (4 * 10) →
      s.getReg .x22 = BitVec.ofNat 64 (baseIdx * 2 ^ k) →
      HbtEnv skSeed layer tree height ob ab s1 tl vf sp s →
      SimRun image s (treehashSkipM skSeed layer tree tl vf k baseIdx) (subtreeMaxSteps k)
        (fun t res cost =>
          HbtSkipSubPost base layer ob ab s1 height tl sp k baseIdx s t res ∧
          cost.steps ≤ subtreeMaxSteps k ∧ cost.cycles ≤ subtreeMaxCycles layer k) := by
  have hl : layer < 16 := by omega
  have hl4 : layer < 4 := by omega
  have h2pow_le : 2 ^ height ≤ 1024 := Nat.pow_le_pow_right (by decide) hh2
  have htl' : ∀ x, some tl = some x → x < 2 ^ height := fun x hx => by cases hx; exact htl_lt
  have htlp' : ∀ x, some tl = some x → x < htN layer := fun x hx => by cases hx; exact htl_pres
  have hcfg' : ∀ x, some tl = some x →
      (∀ ci < htL layer, chainIdxNat layer ob s1 ci < N_NARR) ∧
      (∀ a b, a < htL layer → b < htL layer → chainIdxNat layer ob s1 a = chainIdxNat layer ob s1 b → a = b) ∧
      (∀ ci < htL layer, ∀ h < height, chainIdxNat layer ob s1 ci ≠ ab + h) ∧
      ab + height ≤ N_NARR ∧ ob < 2 ^ 32 ∧ s1 < 2 ^ 32 := fun _ _ => ⟨hcLt, hcInj, hcDisj, habN, hob, hs1b⟩
  intro k
  induction k with
  | zero =>
    intro baseIdx s _ hbound hin hpc hs6 henv
    obtain ⟨e2, e8, e9, e18, e19, e20, e21, e23, e26, e27, e17, ek0, ek1, eN, ect, edg⟩ := henv
    have hbt : tl = baseIdx := by simpa using hin
    subst hbt
    have hbi_lt : tl < 4096 := by omega
    have hleaf := hbtLeafSkip_spec lay skSeed layer tree tl ob s1 vf sp hl hl3 hbi_lt htl_pres hsp_al hsp_lo hsp_hi
      hcLt hcInj hob hs1b hvle s hpc e2 e9 e18 e20 e21 (by simpa using hs6) e26 e27 e17 ek0 ek1 eN ect edg
    unfold treehashSkipM
    refine (SimRun.bind (ideal₂ := fun saved => pure (([] : List Node), saved)) (m₂ := 16)
      (P₂ := fun _ _ _ t res c2 =>
        HbtSkipSubPost base layer ob ab s1 height tl sp 0 tl s t res ∧ ∃ kA, kA ≤ 16 ∧ c2 = ⟨kA, kA, 0, 0⟩)
      hleaf (fun u saved c1
        ⟨⟨hu_pc, hlenS, hu14, hu15, hu16, hu22, hu24, hu25, hregsL, hhighL, hnarrL, hsvL⟩, hstL, hcyL⟩ _ => by
        obtain ⟨kA, t, hstA, hkA, htpc, hregsA, hhighA, htsA, hnarrA, hauthA⟩ :=
          hbtAuthCheck_spec lay height 0 tl ab (some tl) (0 : Node) hh1 hh2 (Nat.zero_le _) hbi_lt htl'
            u hu_pc (by rw [hregsL .x8 (by decide), e8]) (by rw [hregsL .x19 (by decide), e19])
            ((hregsL .x20 (by decide)).trans e20) hu24 hu25
            (by rw [hu14, nodeLo0_zero]) (by rw [hu15, nodeLo1_zero]) (by rw [hu16, nodeHiBit_zero])
            (fun _ _ _ _ => by omega)
        refine (SimRun.of_steps_val (([] : List Node), saved) hstA).conseq (m₂ := 16) hkA ?_
        rintro t' res c2 ⟨ht', rfl, rfl⟩ _
        rw [ht']
        have hnoW : ∀ j, ¬ ∃ tl', some tl = some tl' ∧ 0 < height ∧ tl = (tl' / 2 ^ 0) ^^^ 1 ∧ j = ab + 0 :=
          fun j ⟨tl', htl'', _, hm, _⟩ => by
            cases htl''; simp only [pow_zero, Nat.div_one] at hm; exact nat_xor_one_ne tl hm.symm
        have hfine_all : HighMemEqOutside (hbtLeafFineMem sp) s t := hhighL.trans (hhighA.mono (by simp))
        refine ⟨⟨htpc, by rw [hregsA .x22 (by decide), hu22]; (congr 1 <;> simp),
          by rw [hregsA .x24 (by decide), hu24], by rw [hregsA .x25 (by decide), hu25],
          by rw [hregsA .x14 (by decide), hu14], by rw [hregsA .x15 (by decide), hu15],
          by rw [hregsA .x16 (by decide), hu16],
          hregsL.trans hregsA (fun _ h => h) (by decide),
          hfine_all.mono (fine5_sub sp),
          (hnarrL.mono (fun j ⟨ci, hci, hj⟩ => ⟨tl, rfl, Or.inl ⟨by simp, Or.inl ⟨ci, hci, hj⟩⟩⟩)).trans
            (hnarrA.mono (fun j hj => absurd hj (hnoW j))),
          StackSavedPreserved.of_highMem hfine_all hsp_al hsp_lo hsp_hi (fun r hr => by
            simp only [hbtLeafFineMem, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega),
          TStackPreservedFrom.of_highMem hfine_all (fun r hr => by
            simp only [hbtLeafFineMem, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega),
          rfl, hlenS,
          fun ci hci => hnarrA.narrAt (hcLt ci hci) (hnoW _) (hsvL ci hci),
          fun _ h0 => by omega⟩, kA, hkA, rfl⟩)).conseq
        (m₂ := subtreeMaxSteps 0) (by unfold subtreeMaxSteps; omega) ?_
    rintro t res c ⟨u, saved, c1, c2, ⟨_, hstL, hcyL⟩, _, ⟨hpost, kA, hkA, rfl⟩, _, rfl⟩ _
    exact ⟨hpost, by simp only [ExecCost.add, subtreeMaxSteps]; omega,
      by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩
  | succ k ih =>
    intro baseIdx s hk_le hbound hin hpc hs6 henv
    have hk_lt : k < height := by omega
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
    have hleafL_next : ((2 * baseIdx + 1) * 2 ^ k - 1) + 1 = (2 * baseIdx + 1) * 2 ^ k := by
      have h2 : 0 < (2 * baseIdx + 1) * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
      omega
    have hleafL_lt : ((2 * baseIdx + 1) * 2 ^ k - 1) + 1 < 2 ^ height := by
      rw [hleafL_next]
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hlt : (2 * baseIdx + 1) * 2 ^ k < (baseIdx + 1) * 2 ^ (k + 1) := by
        rw [pow_succ']; nlinarith
      omega
    have hs6' : s.getReg .x22 = BitVec.ofNat 64 (2 * baseIdx * 2 ^ k) := by
      rw [hs6, show 2 * baseIdx * 2 ^ k = baseIdx * 2 ^ (k + 1) by rw [pow_succ']; ring]
    have hsplit : tl / 2 ^ k = 2 * baseIdx ∨ tl / 2 ^ k = 2 * baseIdx + 1 := by
      rw [div_pow_succ] at hin; omega
    have hnoW : ∀ j, ¬ ∃ tl', some tl = some tl' ∧ k + 1 < height ∧
        baseIdx = (tl' / 2 ^ (k + 1)) ^^^ 1 ∧ j = ab + (k + 1) := fun j ⟨tl', htl'', _, hm, _⟩ => by
      cases htl''; rw [hin] at hm; exact nat_xor_one_ne baseIdx hm.symm
    have hpush_disj : ∀ rng ∈ ([(0x1600 + 32 * k, 0x1600 + 32 * k + 24)] : List (Nat × Nat)),
        rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := fun r hr => by simp at hr; rw [hr]; left; omega
    obtain ⟨e2, e8, e9, e18, e19, e20, e21, e23, e26, e27, e17, ek0, ek1, eN, ect, edg⟩ := id henv
    unfold treehashSkipM
    rcases hsplit with hL | hR
    · -- TARGET IN THE LEFT CHILD: skip subtree, then the right sibling in full
      have hneR : tl / 2 ^ k ≠ 2 * baseIdx + 1 := by omega
      rw [if_pos hL, ← treehashM_off_target skSeed layer tree tl (some vf) k (2 * baseIdx + 1) hneR]
      have hleftS := ih (2 * baseIdx) s (by omega) hbi_boundL hL hpc hs6' henv
      refine (SimRun.bind (m₂ := 13 + subtreeMaxSteps k + 41)
        (P₂ := fun _ _ _ t res c =>
          HbtSkipSubPost base layer ob ab s1 height tl sp (k + 1) baseIdx s t res ∧
          c.steps ≤ 13 + subtreeMaxSteps k + 41 ∧ c.cycles ≤ 13 + subtreeMaxCycles layer k + 41)
        hleftS (fun u1 lRes c1
          ⟨⟨hu1_pc, hu1_22, hu1_24, hu1_25, hu1_14, hu1_15, hu1_16, hregsL, hhighL, hnarrL, hstkL, htsL,
            hlAuthLen, hlSvLen, hlCh, hlAu⟩, hstL, hcyL⟩ _ => by
        obtain ⟨u2, hstPush, hu2_pc, hu2_22, hu2_t0, hu2_t8, hu2_t16, hregsPush, hmemPush⟩ :=
          hbtPushNext_spec lay height k baseIdx ((2 * baseIdx + 1) * 2 ^ k - 1) (0 : Node)
            hh1 hh2 hk_lt (by omega) hleafL_lt u1 hu1_pc
            (by rw [hregsL .x19 (by decide), e19]) hu1_22 (by rw [hregsL .x23 (by decide), e23])
            hu1_24 hu1_25 (by rw [hu1_14, nodeLo0_zero]) (by rw [hu1_15, nodeLo1_zero])
            (by rw [hu1_16, nodeHiBit_zero])
        have hnarrPush : ∀ W, NarrEqExcept W u1 u2 := fun W => NarrEqExcept.of_memEqOutside hmemPush hpush_disj
        have hhighPush : HighMemEqOutside (htBuildTreeMem sp) u1 u2 :=
          (HighMemEqOutside.of_memEqOutside hmemPush).mono (fun r hr => by
            simp at hr; rw [hr]; exact ⟨(0x1600, 0x1740), by simp [htBuildTreeMem], by omega, by omega⟩)
        have hstkPush : StackSavedPreserved sp u1 u2 :=
          StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemPush) hsp_al hsp_lo hsp_hi
            (fun r hr => by simp at hr; rw [hr]; left; omega)
        have hts_1_2 : TStackPreservedFrom (k + 1) u1 u2 := fun j hkj hj => by
          have hgo : ∀ off : Nat, off < 24 →
              u2.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) = u1.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff =>
            hmemPush _ (fun r hr => by
              simp at hr; rw [hr]; right
              simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          exact ⟨by simpa using hgo 0 (by omega), hgo 8 (by omega), hgo 16 (by omega)⟩
        have hregs_0_2 : RegsPreserved hbtBodyClob s u2 := hregsL.trans hregsPush (by decide) (by decide)
        have hhigh_0_2 : HighMemEqOutside (htBuildTreeMem sp) s u2 := hhighL.trans hhighPush
        obtain ⟨f2, f8, f9, f18, f19, f20, f21, f23, f26, f27, f17, fk0, fk1, fN, fct, fdg⟩ :=
          henv.step hl4 hsp_lo hregs_0_2 hhigh_0_2
        have hright := hbtSubtree_spec lay skSeed layer tree height ob ab s1 (some tl) (some vf) sp
          hl hl4 hh1 hh2 htl' htlp' hsp_al hsp_lo hsp_hi hcfg'
          k (2 * baseIdx + 1) u2 (by omega) hbi_boundR (fun hne => absurd hl3 hne)
          (fun _ x hx => by cases hx; exact hneR) hu2_pc
          f2 f8 f9 f18 f19 f20 f21 (by rw [hu2_22, hleafL_next]) f23 f26 f27 f17 fk0 fk1 fN
          (fun _ _ => ⟨fct, vf, rfl, fun ci hci => ⟨hvle ci hci, fdg ci hci⟩⟩)
        refine (SimRun.bind (m₂ := 41)
          (P₂ := fun _ _ _ t res c =>
            HbtSkipSubPost base layer ob ab s1 height tl sp (k + 1) baseIdx s t res ∧
            c.steps ≤ 41 ∧ c.cycles ≤ 41)
          (SimRun.steps_then hstPush hright)
          (fun u3 rRes c2 ⟨c2', ⟨hu3_pc, hu3_22, hu3_24, hu3_25, hu3_14, hu3_15, hu3_16, _, hregsR, hhighR,
              hnarrR, hstkR, htsR, hinR, hsibR, hstR, hcyR⟩, _, hc2_eq⟩ _ => by
            have hregs_0_3 : RegsPreserved hbtBodyClob s u3 := hregs_0_2.trans hregsR (by decide) (by decide)
            have hhigh_0_3 : HighMemEqOutside (htBuildTreeMem sp) s u3 := hhigh_0_2.trans hhighR
            obtain ⟨g2, g8, g9, g18, g19, g20, g21, g23, g26, g27, g17, gk0, gk1, gN, gct, gdg⟩ :=
              henv.step hl4 hsp_lo hregs_0_3 hhigh_0_3
            have hts_k := htsR k le_rfl (by omega)
            obtain ⟨kM, u4, hstM, hkM, hu4_pc, hu4_14, hu4_15, hu4_16, hu4_24, hu4_25, hregsM, hmemM⟩ :=
              hbtMergeSkip_spec lay layer height k baseIdx tl (0 : Node) hl3 hh1 hh2 hk_lt hbi2_lt htl_lt hin
                u3 hu3_pc g9 g19 g20 hu3_24 hu3_25
                (hts_k.1.trans hu2_t0) (hts_k.2.1.trans hu2_t8) (hts_k.2.2.trans hu2_t16)
            obtain ⟨kA, t, hstA, hkA, htpc, hregsA, hhighA, htsA, hnarrA, hauthA⟩ :=
              hbtAuthCheck_spec lay height (k + 1) baseIdx ab (some tl) (0 : Node) hh1 hh2 hk_le (by omega) htl'
                u4 hu4_pc (by rw [hregsM .x8 (by decide), g8]) (by rw [hregsM .x19 (by decide), g19])
                ((hregsM .x20 (by decide)).trans g20) hu4_24 hu4_25
                (by rw [hu4_14, nodeLo0_zero]) (by rw [hu4_15, nodeLo1_zero]) (by rw [hu4_16, nodeHiBit_zero])
                (fun _ _ hk1 _ => by omega)
            refine (SimRun.of_steps_val (lRes.1 ++ [merkleNodeOf rRes.1], lRes.2) (hstM.trans hstA)).conseq
              (m₂ := 41) (by omega) ?_
            rintro t' res c ⟨ht', rfl, rfl⟩ _
            rw [ht']
            have hnarrM : ∀ W, NarrEqExcept W u3 u4 := fun W => NarrEqExcept.of_eq hmemM
            have hpres3 : ∀ j nd, j < N_NARR → NarrAt u3 j nd → NarrAt t j nd := fun j nd hj hn =>
              hnarrA.narrAt hj (hnoW j) ((hnarrM (fun _ => False)).narrAt hj (fun h => h) hn)
            have hrAu := hsibR tl rfl hk_lt (by rw [two_mul_add_one_xor_one]; exact hL)
            have hpresL : ∀ j nd, j < N_NARR → j ≠ ab + k → NarrAt u1 j nd → NarrAt t j nd := fun j nd hj hjk hn =>
              hpres3 j nd hj (hnarrR.narrAt hj (hbtSubW_not_sib rfl hneR hjk)
                ((hnarrPush (fun _ => False)).narrAt hj (fun h => h) hn))
            have hstkM : StackSavedPreserved sp u3 u4 := fun off hoff => hmemM _
            have hstkA : StackSavedPreserved sp u4 t :=
              StackSavedPreserved.of_highMem hhighA hsp_al hsp_lo hsp_hi (by simp)
            have htsM : TStackPreservedFrom (k + 1) u3 u4 := TStackPreservedFrom.of_eq hmemM
            refine ⟨⟨htpc,
              by rw [hregsA .x22 (by decide), hregsM .x22 (by decide), hu3_22]
                 congr 1; rw [pow_succ']; ring_nf,
              by rw [hregsA .x24 (by decide), hu4_24], by rw [hregsA .x25 (by decide), hu4_25],
              by rw [hregsA .x14 (by decide), hu4_14], by rw [hregsA .x15 (by decide), hu4_15],
              by rw [hregsA .x16 (by decide), hu4_16],
              (hregs_0_3.trans hregsM (fun _ h => h) (by decide)).trans hregsA (fun _ h => h) (by decide),
              (hhigh_0_3.trans (HighMemEqOutside.of_eq hmemM)).trans (hhighA.mono (by simp)),
              ((hnarrL.mono (fun j hj => hbtSubW_left hj)).trans (hnarrPush _)).trans
                (((hnarrR.mono (fun j hj => hbtSubW_right hj)).trans (hnarrM _)).trans
                  (hnarrA.mono (fun j hj => hbtSubW_auth hj))),
              (((hstkL.trans hstkPush).trans hstkR).trans hstkM).trans hstkA,
              (((htsL.mono (by omega)).trans hts_1_2).trans (htsR.mono (by omega))).trans
                (htsM.trans (htsA.mono (Nat.zero_le _))),
              by simp [hlAuthLen], hlSvLen, fun ci hci => ?_, fun h hh => ?_⟩,
              by show kM + kA ≤ 41; omega, by show kM + kA ≤ 41; omega⟩
            · exact hpresL _ _ (hcLt ci hci) (hcDisj ci hci k hk_lt) (hlCh ci hci)
            · rw [getD_append_sing, hlAuthLen]
              by_cases hhk : h < k
              · simp only [hhk, ↓reduceIte]
                exact hpresL _ _ (by omega) (by omega) (hlAu h hhk)
              · have heqk : h = k := by omega
                subst heqk; simp only [lt_irrefl, ↓reduceIte]
                exact hpres3 _ _ (by omega) hrAu)).conseq (m₂ := 13 + subtreeMaxSteps k + 41) le_rfl ?_
        rintro t res c ⟨u3, rRes, c2, c3, ⟨c2', ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstR, hcyR⟩, _, rfl⟩, _,
          ⟨hpost, hst3, hcy3⟩, _, rfl⟩ _
        exact ⟨hpost, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩)).conseq
        (m₂ := subtreeMaxSteps (k + 1)) (by dsimp only [subtreeMaxSteps]; omega) ?_
      rintro t res c ⟨u1, lRes, c1, c23, ⟨_, hstL, hcyL⟩, _, ⟨hpost, hst23, hcy23⟩, _, rfl⟩ _
      exact ⟨hpost, by simp only [ExecCost.add, subtreeMaxSteps]; omega,
        by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩
    · -- TARGET IN THE RIGHT CHILD: the left sibling in full, then the skip subtree
      have hneL : tl / 2 ^ k ≠ 2 * baseIdx := by omega
      rw [if_neg hneL, ← treehashM_off_target skSeed layer tree tl (some vf) k (2 * baseIdx) hneL]
      have hleft := hbtSubtree_spec lay skSeed layer tree height ob ab s1 (some tl) (some vf) sp
        hl hl4 hh1 hh2 htl' htlp' hsp_al hsp_lo hsp_hi hcfg'
        k (2 * baseIdx) s (by omega) hbi_boundL (fun hne => absurd hl3 hne)
        (fun _ x hx => by cases hx; exact hneL) hpc
        e2 e8 e9 e18 e19 e20 e21 hs6' e23 e26 e27 e17 ek0 ek1 eN
        (fun _ _ => ⟨ect, vf, rfl, fun ci hci => ⟨hvle ci hci, edg ci hci⟩⟩)
      refine (SimRun.bind (m₂ := 13 + subtreeMaxSteps k + 41)
        (P₂ := fun _ _ _ t res c =>
          HbtSkipSubPost base layer ob ab s1 height tl sp (k + 1) baseIdx s t res ∧
          c.steps ≤ 13 + subtreeMaxSteps k + 41 ∧ c.cycles ≤ 13 + subtreeMaxCycles layer k + 41)
        hleft (fun u1 lRes c1
          ⟨hu1_pc, hu1_22, hu1_24, hu1_25, hu1_14, hu1_15, hu1_16, _, hregsL, hhighL, hnarrL, hstkL, htsL,
            hinL, hsibL, hstL, hcyL⟩ _ => by
        obtain ⟨u2, hstPush, hu2_pc, hu2_22, hu2_t0, hu2_t8, hu2_t16, hregsPush, hmemPush⟩ :=
          hbtPushNext_spec lay height k baseIdx ((2 * baseIdx + 1) * 2 ^ k - 1) (merkleNodeOf lRes.1)
            hh1 hh2 hk_lt (by omega) hleafL_lt u1 hu1_pc
            (by rw [hregsL .x19 (by decide), e19]) hu1_22 (by rw [hregsL .x23 (by decide), e23])
            hu1_24 hu1_25 hu1_14 hu1_15 hu1_16
        have hnarrPush : ∀ W, NarrEqExcept W u1 u2 := fun W => NarrEqExcept.of_memEqOutside hmemPush hpush_disj
        have hhighPush : HighMemEqOutside (htBuildTreeMem sp) u1 u2 :=
          (HighMemEqOutside.of_memEqOutside hmemPush).mono (fun r hr => by
            simp at hr; rw [hr]; exact ⟨(0x1600, 0x1740), by simp [htBuildTreeMem], by omega, by omega⟩)
        have hstkPush : StackSavedPreserved sp u1 u2 :=
          StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemPush) hsp_al hsp_lo hsp_hi
            (fun r hr => by simp at hr; rw [hr]; left; omega)
        have hts_1_2 : TStackPreservedFrom (k + 1) u1 u2 := fun j hkj hj => by
          have hgo : ∀ off : Nat, off < 24 →
              u2.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) = u1.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff =>
            hmemPush _ (fun r hr => by
              simp at hr; rw [hr]; right
              simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
          exact ⟨by simpa using hgo 0 (by omega), hgo 8 (by omega), hgo 16 (by omega)⟩
        have hregs_0_2 : RegsPreserved hbtBodyClob s u2 := hregsL.trans hregsPush (by decide) (by decide)
        have hhigh_0_2 : HighMemEqOutside (htBuildTreeMem sp) s u2 := hhighL.trans hhighPush
        have henv2 := henv.step hl4 hsp_lo hregs_0_2 hhigh_0_2
        have hrightS := ih (2 * baseIdx + 1) u2 (by omega) hbi_boundR hR hu2_pc
          (by rw [hu2_22, hleafL_next]) henv2
        refine (SimRun.bind (m₂ := 41)
          (P₂ := fun _ _ _ t res c =>
            HbtSkipSubPost base layer ob ab s1 height tl sp (k + 1) baseIdx s t res ∧
            c.steps ≤ 41 ∧ c.cycles ≤ 41)
          (SimRun.steps_then hstPush hrightS)
          (fun u3 rRes c2 ⟨c2', ⟨⟨hu3_pc, hu3_22, hu3_24, hu3_25, hu3_14, hu3_15, hu3_16, hregsR, hhighR,
              hnarrR, hstkR, htsR, hrAuthLen, hrSvLen, hrCh, hrAu⟩, hstR, hcyR⟩, _, hc2_eq⟩ _ => by
            have hregs_0_3 : RegsPreserved hbtBodyClob s u3 := hregs_0_2.trans hregsR (by decide) (by decide)
            have hhigh_0_3 : HighMemEqOutside (htBuildTreeMem sp) s u3 := hhigh_0_2.trans hhighR
            obtain ⟨g2, g8, g9, g18, g19, g20, g21, g23, g26, g27, g17, gk0, gk1, gN, gct, gdg⟩ :=
              henv.step hl4 hsp_lo hregs_0_3 hhigh_0_3
            have hts_k := htsR k le_rfl (by omega)
            obtain ⟨kM, u4, hstM, hkM, hu4_pc, hu4_14, hu4_15, hu4_16, hu4_24, hu4_25, hregsM, hmemM⟩ :=
              hbtMergeSkip_spec lay layer height k baseIdx tl (merkleNodeOf lRes.1) hl3 hh1 hh2 hk_lt hbi2_lt
                htl_lt hin u3 hu3_pc g9 g19 g20 hu3_24 hu3_25
                (hts_k.1.trans hu2_t0) (hts_k.2.1.trans hu2_t8) (hts_k.2.2.trans hu2_t16)
            obtain ⟨kA, t, hstA, hkA, htpc, hregsA, hhighA, htsA, hnarrA, hauthA⟩ :=
              hbtAuthCheck_spec lay height (k + 1) baseIdx ab (some tl) (0 : Node) hh1 hh2 hk_le (by omega) htl'
                u4 hu4_pc (by rw [hregsM .x8 (by decide), g8]) (by rw [hregsM .x19 (by decide), g19])
                ((hregsM .x20 (by decide)).trans g20) hu4_24 hu4_25
                (by rw [hu4_14, nodeLo0_zero]) (by rw [hu4_15, nodeLo1_zero]) (by rw [hu4_16, nodeHiBit_zero])
                (fun _ _ hk1 _ => by omega)
            refine (SimRun.of_steps_val (rRes.1 ++ [merkleNodeOf lRes.1], rRes.2) (hstM.trans hstA)).conseq
              (m₂ := 41) (by omega) ?_
            rintro t' res c ⟨ht', rfl, rfl⟩ _
            rw [ht']
            have hnarrM : ∀ W, NarrEqExcept W u3 u4 := fun W => NarrEqExcept.of_eq hmemM
            have hpres3 : ∀ j nd, j < N_NARR → NarrAt u3 j nd → NarrAt t j nd := fun j nd hj hn =>
              hnarrA.narrAt hj (hnoW j) ((hnarrM (fun _ => False)).narrAt hj (fun h => h) hn)
            have hlAu := hsibL tl rfl hk_lt (by rw [two_mul_xor_one]; exact hR)
            have hstkM : StackSavedPreserved sp u3 u4 := fun off hoff => hmemM _
            have hstkA : StackSavedPreserved sp u4 t :=
              StackSavedPreserved.of_highMem hhighA hsp_al hsp_lo hsp_hi (by simp)
            have htsM : TStackPreservedFrom (k + 1) u3 u4 := TStackPreservedFrom.of_eq hmemM
            refine ⟨⟨htpc,
              by rw [hregsA .x22 (by decide), hregsM .x22 (by decide), hu3_22]
                 congr 1; rw [pow_succ']; ring_nf,
              by rw [hregsA .x24 (by decide), hu4_24], by rw [hregsA .x25 (by decide), hu4_25],
              by rw [hregsA .x14 (by decide), hu4_14], by rw [hregsA .x15 (by decide), hu4_15],
              by rw [hregsA .x16 (by decide), hu4_16],
              (hregs_0_3.trans hregsM (fun _ h => h) (by decide)).trans hregsA (fun _ h => h) (by decide),
              (hhigh_0_3.trans (HighMemEqOutside.of_eq hmemM)).trans (hhighA.mono (by simp)),
              ((hnarrL.mono (fun j hj => hbtSubW_left hj)).trans (hnarrPush _)).trans
                (((hnarrR.mono (fun j hj => hbtSubW_right hj)).trans (hnarrM _)).trans
                  (hnarrA.mono (fun j hj => hbtSubW_auth hj))),
              (((hstkL.trans hstkPush).trans hstkR).trans hstkM).trans hstkA,
              (((htsL.mono (by omega)).trans hts_1_2).trans (htsR.mono (by omega))).trans
                (htsM.trans (htsA.mono (Nat.zero_le _))),
              by simp [hrAuthLen], hrSvLen, fun ci hci => ?_, fun h hh => ?_⟩,
              by show kM + kA ≤ 41; omega, by show kM + kA ≤ 41; omega⟩
            · exact hpres3 _ _ (hcLt ci hci) (hrCh ci hci)
            · rw [getD_append_sing, hrAuthLen]
              by_cases hhk : h < k
              · simp only [hhk, ↓reduceIte]
                exact hpres3 _ _ (by omega) (hrAu h hhk)
              · have heqk : h = k := by omega
                subst heqk; simp only [lt_irrefl, ↓reduceIte]
                exact hpres3 _ _ (by omega)
                  (hnarrR.narrAt (by omega)
                    (hbtSubW_not_in rfl hR (fun ci hci he => hcDisj ci hci h hk_lt he.symm) (fun h' hh' => by omega))
                    ((hnarrPush (fun _ => False)).narrAt (by omega) (fun h => h) hlAu)))).conseq
            (m₂ := 13 + subtreeMaxSteps k + 41) le_rfl ?_
        rintro t res c ⟨u3, rRes, c2, c3, ⟨c2', ⟨_, hstR, hcyR⟩, _, rfl⟩, _, ⟨hpost, hst3, hcy3⟩, _, rfl⟩ _
        exact ⟨hpost, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩)).conseq
        (m₂ := subtreeMaxSteps (k + 1)) (by dsimp only [subtreeMaxSteps]; omega) ?_
      rintro t res c ⟨u1, lRes, c1, c23, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hstL, hcyL⟩, _,
        ⟨hpost, hst23, hcy23⟩, _, rfl⟩ _
      exact ⟨hpost, by simp only [ExecCost.add, subtreeMaxSteps]; omega,
        by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩

/-! ### Top level: a whole layer-3 sign call (`skip_top`) -/

/-- Postcondition of a layer-3 sign (`skip_top`) `ht_build_tree` call. -/
def HbtSkipPost (s : MachineState) (layer ob ab sI height tl : Nat)
    (t : MachineState) (res : List Node × List Node) : Prop :=
  t.pc = s.getReg .x1 &&& ~~~1#64 ∧
  t.getReg .x17 = 1#64 ∧
  RegsPreserved htBuildTreeClob s t ∧
  HbtMemFrame (s.getReg .x2) (hbtWritten (some tl) layer ob ab sI (htL layer) height) s t ∧
  res.1.length = height ∧
  res.2.length = htL layer ∧
  (∀ ci < htL layer, NarrAt t (chainIdxNat layer ob sI ci) (res.2.getD ci 0)) ∧
  (∀ h < height, NarrAt t (ab + h) (res.1.getD h 0))

/-- Top layer in `sign` (`layer = 3`, target leaf `tl`, `skip_top`): a whole `ht_build_tree` call
    lockstep-simulates `Scheme.treehashSkipM skSeed layer tree tl vf height 0`. The target's revealed chain nodes
    and the `height` auth nodes end up in `NARR`; neither the target's `wireWotsLeaf`, nor its chain tails, nor any
    `wireH` on the target's root path is queried (the ideal `treehashSkipM` issues none of them). -/
theorem htBuildTreeSkip_spec {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase)
    (skSeed : BitVec 128) (layer tree height ob ab sI tl : Nat) (vf : Nat → Nat)
    (hl3 : layer = 3) (hh1 : 1 ≤ height) (hh2 : height ≤ 10)
    (htl_lt : tl < 2 ^ height) (htl_pres : tl < htN layer)
    (s : MachineState) (hpc : s.pc = base)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x6000 ≤ (s.getReg .x2).toNat - 48)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 ab)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 tl)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL layer))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hN : s.getMem (htNAddr layer) = BitVec.ofNat 64 (htN layer))
    (hsI : sI < htL layer) (hob : 9 + layer < ob) (hab : ob + htL layer - 1 ≤ ab) (habN : ab + height ≤ N_NARR)
    (hctrs : s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 sI)
    (hvf : ∀ ci < htL layer, vf ci ≤ htW layer - 1 ∧
      (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) :
    SimRun image s (treehashSkipM skSeed layer tree tl vf height 0) (htBuildTreeMaxSteps height)
      (fun t res cost =>
        HbtSkipPost s layer ob ab sI height tl t res ∧
        cost.steps ≤ htBuildTreeMaxSteps height ∧
        cost.cycles ≤ htBuildTreeMaxCycles layer height) := by
  have hl4 : layer < 4 := by omega
  obtain ⟨s1, hstPro, hpc1, hregsPro, hmemPro, hsp_saved, hs1_2, hs1_22, hs1_23, hs1_17⟩ :=
    hbtPrologue_spec lay height hh1 hh2 s hpc hsp_al hsp_lo hsp_hi hs3
  set sp := s.getReg .x2 with hspdef
  have hhighPro : HighMemEqOutside (htBuildTreeMem sp) s s1 :=
    (HighMemEqOutside.of_memEqOutside hmemPro).mono (fun r hr => by
      simp at hr; rw [hr]; exact ⟨(sp.toNat - 48, sp.toNat), by simp [htBuildTreeMem], le_rfl, le_rfl⟩)
  have hnarrPro : ∀ W, NarrEqExcept W s s1 := fun W =>
    NarrEqExcept.of_memEqOutside hmemPro (fun r hr => by simp at hr; rw [hr]; right; omega)
  have hcfg : (∀ ci < htL layer, chainIdxNat layer ob sI ci < N_NARR) ∧
      (∀ a b, a < htL layer → b < htL layer → chainIdxNat layer ob sI a = chainIdxNat layer ob sI b → a = b) ∧
      (∀ ci < htL layer, ∀ h < height, chainIdxNat layer ob sI ci ≠ ab + h) ∧
      ob < 2 ^ 32 ∧ sI < 2 ^ 32 := by
    have hL24 := htL_le_24 layer
    have habN' := habN
    unfold N_NARR at habN' ⊢
    refine ⟨fun ci hci => ?_, fun a b ha hb h => ?_, fun ci hci h hh => ?_, by omega, by omega⟩
    · unfold chainIdxNat; split_ifs <;> omega
    · unfold chainIdxNat at h; split_ifs at h <;> omega
    · unfold chainIdxNat; split_ifs <;> omega
  obtain ⟨hcLt, hcInj, hcDisj, hob32, hsI32⟩ := hcfg
  have henv1 : HbtEnv skSeed layer tree height ob ab sI tl vf sp s1 :=
    ⟨hs1_2, by rw [hregsPro .x8 (by decide), hs0], by rw [hregsPro .x9 (by decide), hs1],
      by rw [hregsPro .x18 (by decide), hs2], by rw [hregsPro .x19 (by decide), hs3],
      by rw [hregsPro .x20 (by decide), hs4], by rw [hregsPro .x21 (by decide), hs5], hs1_23,
      by rw [hregsPro .x26 (by decide), hs10], by rw [hregsPro .x27 (by decide), hs11], hs1_17,
      by rw [hhighPro.getMem_low hsp_lo 16#64 (by decide), hsk0],
      by rw [hhighPro.getMem_low hsp_lo 24#64 (by decide), hsk1],
      by rw [hhighPro.getMem_htN hsp_lo layer hl4, hN],
      by rw [hhighPro.getMem_ctrs6 hsp_lo, hctrs],
      fun ci hci => by
        rw [hhighPro.getByte_digits hsp_lo (lt_of_lt_of_le hci (htL_le_24 layer))]; exact (hvf ci hci).2⟩
  have hsub := hbtSkipSubtree_spec lay skSeed layer tree height ob ab sI tl vf sp hl3 hh1 hh2 htl_lt htl_pres
    hsp_al hsp_lo hsp_hi hcLt hcInj hcDisj habN hob32 hsI32 (fun ci hci => (hvf ci hci).1)
    height 0 s1 le_rfl (by simp) (Nat.div_eq_of_lt htl_lt) hpc1 hs1_22 henv1
  rw [← bind_pure (treehashSkipM skSeed layer tree tl vf height 0)]
  refine (SimRun.steps_then hstPro
    (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 8)
      (P₂ := fun _ r _ t a' c2 =>
        a' = r ∧ HbtSkipPost s layer ob ab sI height tl t r ∧ c2 = ⟨8, 8, 0, 0⟩)
      hsub (fun u r c1
        ⟨⟨hu_pc, hu_22, hu_24, hu_25, hu_14, hu_15, hu_16, hregsS, hhighS, hnarrS, hstkS, htsS,
          hlenA, hlenS, hCh, hAu⟩, hstS, hcyS⟩ _ => by
        obtain ⟨u', hstTD, hu'_pc, hregsTD, hmemTD⟩ :=
          hbtTreeDone_spec lay height u hu_pc
            (by rw [hregsS .x19 (by decide), hregsPro .x19 (by decide), hs3]) hu_24
        obtain ⟨t, hstEpi, htpc, ht_ra, ht_sp, ht_22, ht_23, ht_24, ht_25, hregsEpi, hmemEpi⟩ :=
          hbtEpilogue_spec lay sp hsp_al hsp_lo hsp_hi u' hu'_pc
            (by rw [hregsTD .x2 (by simp), hregsS .x2 (by decide), hs1_2])
        refine (SimRun.of_steps_val r (hstTD.trans hstEpi)).conseq le_rfl ?_
        rintro t' a' c2 ⟨ht', rfl, rfl⟩ _
        rw [ht']
        have hmem_u_t : ∀ a, t.getMem a = u.getMem a := fun a => (hmemEpi a).trans (hmemTD a)
        have hstkU : ∀ off ∈ ([0#64, 8#64, 16#64, 24#64, 32#64] : List Word),
            u'.getMem (sp - 48#64 + off) = s1.getMem (sp - 48#64 + off) := fun off hoff => by
          rw [hmemTD]; exact hstkS off hoff
        have hstk0 : u'.getMem (sp - 48#64) = s1.getMem (sp - 48#64) := by
          have := hstkU 0#64 (by simp); simpa only [BitVec.add_zero] using this
        have hregs_1_u : RegsPreserved hbtBodyClob s1 u' :=
          hregsS.trans hregsTD (fun _ h => h) (by simp)
        refine ⟨rfl, ⟨by rw [htpc, hstk0, hsp_saved.1],
          by rw [hregsEpi .x17 (by decide), hregs_1_u .x17 (by decide), hs1_17], ?_,
          ⟨(hhighPro.trans hhighS).trans (HighMemEqOutside.of_eq hmem_u_t),
            ((hnarrPro _).trans (hnarrS.mono (fun j hj => by
              obtain ⟨tl', htl'', ⟨_, hc | ⟨h', hh', hj'⟩⟩ | ⟨hlt, _, _⟩⟩ := hj
              · exact ⟨by simp, Or.inl hc⟩
              · exact ⟨by simp, Or.inr ⟨h', hh', hj'⟩⟩
              · exact absurd hlt (lt_irrefl _)))).trans (NarrEqExcept.of_eq hmem_u_t)⟩,
          hlenA, hlenS,
          fun ci hci => (NarrEqExcept.of_eq (W := fun _ => False) hmem_u_t).narrAt (hcLt ci hci) (fun h => h)
            (hCh ci hci),
          fun h hh => (NarrEqExcept.of_eq (W := fun _ => False) hmem_u_t).narrAt (by omega) (fun h => h)
            (hAu h hh)⟩, rfl⟩
        intro r hr
        by_cases h1 : r = .x1; · subst h1; rw [ht_ra, hstk0, hsp_saved.1]
        by_cases h2 : r = .x2; · subst h2; exact ht_sp.trans hspdef
        by_cases h22 : r = .x22; · subst h22; rw [ht_22, hstkU 8#64 (by simp), hsp_saved.2.1]
        by_cases h23 : r = .x23; · subst h23; rw [ht_23, hstkU 16#64 (by simp), hsp_saved.2.2.1]
        by_cases h24 : r = .x24; · subst h24; rw [ht_24, hstkU 24#64 (by simp), hsp_saved.2.2.2.1]
        by_cases h25 : r = .x25; · subst h25; rw [ht_25, hstkU 32#64 (by simp), hsp_saved.2.2.2.2]
        have hnotE : r ∉ ([.x1, .x2, .x22, .x23, .x24, .x25] : List Reg) := by simp [h1, h2, h22, h23, h24, h25]
        have hnotB : r ∉ hbtBodyClob := hbtBodyClob_of_htBuildTreeClob r hr h1 h2 h22 h23 h24 h25
        have h17 : r ≠ .x17 := fun h => hr (by subst h; decide)
        have hnotP : r ∉ ([.x2, .x17, .x22, .x23] : List Reg) := by simp [h2, h17, h22, h23]
        rw [hregsEpi r hnotE, hregs_1_u r hnotB, hregsPro r hnotP]))).conseq
    (m₂ := htBuildTreeMaxSteps height) (by unfold htBuildTreeMaxSteps; omega) ?_
  rintro t res c ⟨c', ⟨u, r, c1, c2, ⟨_, hstS, hcyS⟩, _, ⟨rfl, hpost, rfl⟩, _, rfl⟩, _, rfl⟩ _
  exact ⟨hpost, by simp only [ExecCost.add, htBuildTreeMaxSteps]; omega,
    by simp only [ExecCost.add, htBuildTreeMaxCycles]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.BuildTree
