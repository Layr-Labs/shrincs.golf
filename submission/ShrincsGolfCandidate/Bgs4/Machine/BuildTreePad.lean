import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeLeaf

/-!
# EXT-PAD: the secret pad leaf `hbt_pad_leaf` (`BuildTreePad`)

The layer-3 top tree has `htN 3 = 416` present leaves; leaves `416..511` are **secret pad leaves**
(`Scheme.padLeafM`): `ans ← PRF_HT(layer, tree, leaf, pair 0, skSeed)`, then the 2-endpoint WOTS leaf
`wireWotsLeaf layer tree leaf [seedNode ans[0,128), seedNode ans[128,256)]`, consumed through `merkleNodeOf`.

Machine (the 25-word rewrite of `emit_pad_leaf`, identical in `keygen` and `sign` up to the closing jump): rel `15`
of `ht_build_tree` is `bgeu s6, N, hbt_pad_leaf` (layout field `hPad`). The routine writes the PRF block to `HBUF`
and sets `a2 = t1 - 1024 = EBUF` (`t1 = 0x2c00` from the `hbt_leaf_loop` head) and `t0 = 16·L` (`rel 0..16`),
zeroes `EBUF[0..16·L)` top down, leaving `t0 = 0` (`rel 17..20`, `hpl_zero`), hashes the PRF block straight into
`EBUF[0..32)` (`rel 21..22`), sets `s9 = 0` (`rel 23`) and jumps to `hbt_wl` (`rel 24`, layout field), where the
already-proved WOTS-leaf path
(`hbtLeafHash_spec`) hashes `wireWotsLeaf layer tree leaf (padEnds L ans)`, the same query as the 2-endpoint one
(`wireWotsLeaf_padEnds`: zero endpoints add neither payload nor hi bits).

Main result: `hbtPadLeaf_spec` (`rel 10` → `rel 152`, lockstep with `padLeafM`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BuildTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### 1. The 2-endpoint pad query equals its zero-padded machine form -/

/-- The machine's pad endpoints: the two PRF seed halves followed by `L - 2` zero nodes. -/
def padEnds (L : Nat) (a : BitVec 256) : List Node :=
  seedNode (a.extractLsb' 0 128) :: seedNode (a.extractLsb' 128 128) :: List.replicate (L - 2) 0

theorem padEnds_length (L : Nat) (hL : 2 ≤ L) (a : BitVec 256) : (padEnds L a).length = L := by
  simp [padEnds]; omega

private theorem hiMaskOf_eq_zero_aux : ∀ (xs : List Node) (base acc : Nat), (∀ x ∈ xs, nodeHiBit x = 0) →
    (xs.zipIdx base).foldl (fun r (nd, idx) => r + nodeHiBit nd * 2 ^ idx) acc = acc := by
  intro xs
  induction xs with
  | nil => intro _ _ _; rfl
  | cons x xs ih =>
    intro base acc h
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [h x (by simp), Nat.zero_mul, Nat.add_zero]
    exact ih (base + 1) acc (fun y hy => h y (by simp [hy]))

theorem hiMaskOf_eq_zero (xs : List Node) (h : ∀ x ∈ xs, nodeHiBit x = 0) : hiMaskOf xs = 0 := by
  unfold hiMaskOf; exact hiMaskOf_eq_zero_aux xs 0 0 h

theorem hiMaskOf_padEnds (L : Nat) (a : BitVec 256) : hiMaskOf (padEnds L a) = 0 := by
  apply hiMaskOf_eq_zero
  intro x hx
  simp only [padEnds, List.mem_cons, List.mem_replicate] at hx
  rcases hx with rfl | rfl | ⟨_, rfl⟩
  · exact nodeHiBit_seedNode _
  · exact nodeHiBit_seedNode _
  · exact nodeHiBit_zero

theorem hiMaskOf_pad2 (a : BitVec 256) :
    hiMaskOf [seedNode (a.extractLsb' 0 128), seedNode (a.extractLsb' 128 128)] = 0 := by
  apply hiMaskOf_eq_zero
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> exact nodeHiBit_seedNode _

theorem nodesPayloadWord_padEnds (L : Nat) (a : BitVec 256) (j : Nat) :
    nodesPayloadWord (padEnds L a) j =
      nodesPayloadWord [seedNode (a.extractLsb' 0 128), seedNode (a.extractLsb' 128 128)] j := by
  unfold nodesPayloadWord padEnds
  rcases Nat.lt_or_ge (j / 2) 2 with h | h
  · have h01 : j / 2 = 0 ∨ j / 2 = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  · obtain ⟨n, hn⟩ : ∃ n, j / 2 = n + 2 := ⟨j / 2 - 2, by omega⟩
    rw [hn]
    by_cases hlt : n < L - 2
    · simp only [List.getElem?_cons_succ, List.getElem?_replicate, hlt, ↓reduceIte, List.getElem?_nil]
      split <;> decide
    · simp [List.getElem?_replicate, hlt]

/-- The machine's zero-padded pad query is the scheme's 2-endpoint pad query. -/
theorem wireWotsLeaf_padEnds (layer tree leaf L : Nat) (a : BitVec 256) :
    wireWotsLeaf layer tree leaf (padEnds L a) =
      wireWotsLeaf layer tree leaf [seedNode (a.extractLsb' 0 128), seedNode (a.extractLsb' 128 128)] := by
  unfold wireWotsLeaf wireCircuit
  apply mkQuery_congr; intro w _
  rw [hiMaskOf_padEnds, hiMaskOf_pad2, nodesPayloadWord_padEnds]

theorem padEnds_getD_ge2 (L : Nat) (a : BitVec 256) (i : Nat) (hi : 2 ≤ i) :
    (padEnds L a).getD i 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
  simp only [padEnds, List.getD_cons_succ]
  rw [List.getD_eq_getElem?_getD]
  by_cases hlt : n < L - 2 <;> simp [List.getElem?_replicate, hlt]

theorem htL_ge_20 (layer : Nat) : 20 ≤ htL layer := by
  match layer with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htL]

/-! ### 2. Code slices and symbolic blocks of `hbt_pad_leaf` -/

theorem padCode_sub {image : Image} {pb : Word} (h : CodeAt image pb hbtPadCode) (i len : Nat)
    (hi : i + len ≤ 24) :
    CodeAt image (pb + BitVec.ofNat 64 (4 * i)) ((hbtPadCode.drop i).take len) :=
  CodeAt.sub h i len (by rw [hbtPadCode_len]; exact hi)

/-- `rel 0..16`: the PRF block in `HBUF`, `a0 = HBUF`, `a2 = t1 - 1024 = EBUF`, `t0 = 16·L`. -/
def hbtBlkPadA : List (BitVec 32) := (hbtPadCode.drop 0).take 17
/-- `rel 17..20`: `hpl_zero` (`addi t0, t0, -8; add t4, a2, t0; sd zero, 0(t4); bnez t0, hpl_zero`). -/
def hbtBlkPadZ : List (BitVec 32) := (hbtPadCode.drop 17).take 4
/-- `rel 21`: `li a1, 64` (the `ecall` is `rel 22`). -/
def hbtBlkPadB : List (BitVec 32) := (hbtPadCode.drop 21).take 1
/-- `rel 23`: `li s9, 0` (hi mask of the pad endpoints). -/
def hbtBlkPadC : List (BitVec 32) := (hbtPadCode.drop 23).take 1

set_option maxRecDepth 8000 in
shrincs_block hbtSymPadA := symRun {} hbtBlkPadA 0x1000#64 20
set_option maxRecDepth 8000 in
shrincs_block hbtSymPadZ := symRun {} hbtBlkPadZ 0x1000#64 6
set_option maxRecDepth 8000 in
shrincs_block hbtSymPadB := symRun {} hbtBlkPadB 0x1000#64 2
set_option maxRecDepth 8000 in
shrincs_block hbtSymPadC := symRun {} hbtBlkPadC 0x1000#64 2

set_option maxRecDepth 8000 in
theorem hbtIndepPadA : allPcIndep hbtBlkPadA = true := rfl
set_option maxRecDepth 8000 in
theorem hbtIndepPadZ : allPcIndep hbtBlkPadZ = true := rfl
set_option maxRecDepth 8000 in
theorem hbtIndepPadB : allPcIndep hbtBlkPadB = true := rfl
set_option maxRecDepth 8000 in
theorem hbtIndepPadC : allPcIndep hbtBlkPadC = true := rfl

theorem hbtPresPadA : regFilePreserved [.x5, .x7, .x10, .x12, .x28] hbtSymPadA.res.st.regs = true := by
  decide
theorem hbtPresPadZ : regFilePreserved [.x5, .x29] hbtSymPadZ.res.st.regs = true := by decide
theorem hbtPresPadB : regFilePreserved [.x11] hbtSymPadB.res.st.regs = true := by decide
theorem hbtMemNilPadB : hbtSymPadB.res.st.mem = [] := rfl
theorem hbtPresPadC : regFilePreserved [.x25] hbtSymPadC.res.st.regs = true := by decide
theorem hbtMemNilPadC : hbtSymPadC.res.st.mem = [] := rfl

set_option maxRecDepth 8000 in
theorem hbtPadCode_22 : hbtPadCode[22]? = some 0x00000073#32 := rfl

/-- The pad PRF header as the rewrite computes it: `((leaf << 4) | layer) << 12 | 1`. -/
theorem padHdr_eq (layer leaf : Nat) (hl : layer < 16) (hlf : leaf < 4096) :
    (((BitVec.ofNat 64 leaf <<< 4) ||| BitVec.ofNat 64 layer) <<< 12) ||| 1#64 =
      packHdr0 TAG_PRF 0 layer leaf 0 0 0 := by
  rw [← packHdr0_prfHt layer leaf 0 hl hlf (by decide)]
  have hl' : layer < 2 ^ 4 := by norm_num; omega
  have hb4 : leaf * 2 ^ 4 < 2 ^ 64 := by
    calc leaf * 2 ^ 4 ≤ 4095 * 2 ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  have hb12 : (layer + leaf * 2 ^ 4) * 2 ^ 12 < 2 ^ 64 := by
    calc (layer + leaf * 2 ^ 4) * 2 ^ 12 ≤ (15 + 4095 * 2 ^ 4) * 2 ^ 12 := by gcongr <;> omega
      _ < 2 ^ 64 := by norm_num
  have hc1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  have hc2a : 1 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 1 + layer * 2 ^ 12 ≤ 1 + 15 * 2 ^ 12 := by omega
      _ < 2 ^ 16 := by norm_num
  have hc2 : leaf * 2 ^ 16 < 2 ^ 64 := by
    calc leaf * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  have hc3a : 1 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 28 := by
    calc 1 + layer * 2 ^ 12 + leaf * 2 ^ 16 ≤ 1 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 28 := by norm_num
  rw [BitVec.or_comm (BitVec.ofNat 64 leaf <<< 4), bv_or_shift_eq_add hl' (by decide) hb4,
    BitVec.or_comm _ 1#64, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
    bv_or_shift_eq_add (by decide : 1 < 2 ^ 12) (by decide) hb12,
    bv_or_shift_eq_add (by decide : 1 < 2 ^ 12) (by decide) hc1,
    bv_or_shift_eq_add hc2a (by decide) hc2,
    bv_or_shift_eq_add hc3a (by decide) (by norm_num : 0 * 2 ^ 28 < 2 ^ 64)]
  congr 1
  ring

/-! ### 3. The head into `hbt_pad_leaf` and the `EBUF` zero loop `hpl_zero` -/

/-- `hbt_leaf_loop` head for a pad leaf (`rel 10..15` of `ht_build_tree`): as `hbtLeafHead_spec`, and the head
    leaves `t1 = HT_PARAMS = 0x2c00` (the pad routine derives `EBUF = t1 - 1024` from it). -/
theorem hbtPadHead_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (layer leaf : Nat) (hl : layer < 16) (hlf : leaf < 4096) (hpad : ¬ leaf < htN layer)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 10))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hN : s.getMem (htNAddr layer) = BitVec.ofNat 64 (htN layer)) :
    ∃ pb : Word, CodeAt image pb hbtPadCode ∧
      (∀ u, u.pc = pb + BitVec.ofNat 64 (4 * 24) →
        Steps image u 1 1 (u.setPC (base + BitVec.ofNat 64 (4 * 111)))) ∧
      ∃ t : MachineState, Steps image s 6 6 t ∧ t.pc = pb ∧ t.getReg .x6 = 0x2c00#64 ∧
        RegsPreserved [.x5, .x6] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨pb, hpcode, hbr, hj⟩ := lay.hPad
  refine ⟨pb, hpcode, hj, ?_⟩
  have hsubHead := lay.seg0_sub 10 5 (by decide)
  have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hNaddr : BitVec.ofNat 64 layer <<< 7 + 11344#64 = htNAddr layer := htNAddr_eq_shl layer hl
  have hNnat := htNAddr_toNat layer hl
  have hoblHead : hbtSymLeafHead.res.obligs s := by
    simp only [Result.obligs, hbtSymLeafHead.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs1, hsh7, hNaddr]
    exact accessValid_of_nat _ 8 (by rw [hNnat]; unfold MEMORY_BYTES; omega) (by rw [hNnat]; omega)
  have hstHead := symRun_reloc hbtSymLeafHead hbtIndepLeafHead hsubHead s hpc hoblHead
  set s0' := hbtSymLeafHead.res.st.toState s (hbtSymLeafHead.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
  have hpc0 : s0'.pc = base + BitVec.ofNat 64 (4 * 15) := by
    simp only [s0', SymState.toState_pc, hbtSymLeafHead.res, E.eval]
    exact bv_reloc_idx base 10 5
  have hregsHead : RegsPreserved [.x5, .x6] s s0' := SymState.regsPreserved hbtPresLeafHead s _
  have hmemHead : ∀ a, s0'.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilLeafHead s _
  have hx22 : s0'.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hregsHead .x22 (by decide), hs6]
  have hx5 : s0'.getReg .x5 = BitVec.ofNat 64 (htN layer) := by
    simp only [s0', SymState.toState_getReg, hbtSymLeafHead.res, RegFile.get, E.eval, BinOp.eval, hs1, hsh7,
      hNaddr, hN]
  have hx6 : s0'.getReg .x6 = 0x2c00#64 := by
    simp [s0', SymState.toState_getReg, hbtSymLeafHead.res, RegFile.get, E.eval, BinOp.eval]
  have hult : BitVec.ult (BitVec.ofNat 64 leaf) (BitVec.ofNat 64 (htN layer)) = decide (leaf < htN layer) := by
    rw [bv_ofNat_ult_small (by omega) (by have := htN_le_1024 layer; omega)]
  have hst := hbr s0' hpc0
  refine ⟨_, Steps.of_eq (hstHead.trans hst) rfl rfl, ?_, ?_,
    hregsHead.trans (setPC_regsPreserved [] s0' _) (fun _ h => h) (by simp),
    fun a => MachineState.getMem_setPC.trans (hmemHead a)⟩
  · rw [show ∀ (u : MachineState) (p : Word), (u.setPC p).pc = p from fun _ _ => rfl, hx22, hx5, hult]
    simp [hpad]
  · rw [MachineState.getReg_setPC]; exact hx6

/-- `hpl_zero` (`rel 17..20`): with `t0 = 8·k` and `a2 = EBUF`, zeroes the dwords `EBUF[8·j]`, `j < k`, top down,
    and leaves `t0 = 0` (the `HASH` selector of the following `ecall`). -/
theorem hbtPadZeroLoop_spec {image : Image} {pb : Word} (hpcode : CodeAt image pb hbtPadCode) :
    ∀ (k : Nat) (s : MachineState), 1 ≤ k → k ≤ 48 →
      s.pc = pb + BitVec.ofNat 64 (4 * 17) →
      s.getReg .x5 = BitVec.ofNat 64 (8 * k) →
      s.getReg .x12 = 0x2800#64 →
      ∃ t : MachineState,
        Steps image s (4 * k) (4 * k) t ∧
        t.pc = pb + BitVec.ofNat 64 (4 * 21) ∧
        t.getReg .x5 = 0#64 ∧
        (∀ j < k, t.getMem (BitVec.ofNat 64 (0x2800 + 8 * j)) = 0#64) ∧
        RegsPreserved [.x5, .x29] s t ∧
        MemEqOutside [(0x2800, 0x2800 + 8 * k)] s t := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k' ih =>
    intro s _ hk hpc hx5 hx12
    have hsub := padCode_sub hpcode 17 4 (by decide)
    have haddr : (0x2800#64 : Word) + s.getReg .x5 + 0xfffffffffffffff8#64 =
        BitVec.ofNat 64 (0x2800 + 8 * k') := by
      rw [hx5, show (0x2800#64 : Word) = BitVec.ofNat 64 0x2800 from rfl, bv_ofNat_add,
        bv_ofNat_add_neg8 (by omega) (by omega)]
      exact congrArg _ (by omega)
    have hx5' : s.getReg .x5 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * k') := by
      rw [hx5, bv_ofNat_add_neg8 (by omega) (by omega)]
      exact congrArg _ (by omega)
    have haDst : (BitVec.ofNat 64 (0x2800 + 8 * k')).toNat = 0x2800 + 8 * k' := by
      simp only [BitVec.toNat_ofNat]; omega
    have hobl : hbtSymPadZ.res.obligs s := by
      simp only [Result.obligs, hbtSymPadZ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx12,
        haddr, BitVec.add_zero]
      exact accessValid_of_nat _ 8 (by rw [haDst]; unfold MEMORY_BYTES; omega) (by rw [haDst]; omega)
    have hst1 := symRun_reloc hbtSymPadZ hbtIndepPadZ hsub s hpc hobl
    have hz_st : hbtSymPadZ.res.steps = 4 := rfl
    have hz_cy : hbtSymPadZ.res.cycles = 4 := rfl
    set s1 := hbtSymPadZ.res.st.toState s (hbtSymPadZ.res.pc.eval s + (pb + BitVec.ofNat 64 (4 * 17) - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x29] s s1 := SymState.regsPreserved hbtPresPadZ s _
    have hmem1 : MemEqOutside [(0x2800 + 8 * k', 0x2800 + 8 * (k' + 1))] s s1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h1 := ha (0x2800 + 8 * k', 0x2800 + 8 * (k' + 1)) (by simp)
      simp only [hbtSymPadZ.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      simp only [Addr.eval, E.eval, BinOp.eval, hx12, haddr, BitVec.add_zero]
      intro heq; rw [heq, haDst] at h1; omega
    have hs1_wrote : s1.getMem (BitVec.ofNat 64 (0x2800 + 8 * k')) = 0#64 := by
      simp [s1, SymState.toState_getMem, hbtSymPadZ.res, memEval, Addr.eval, E.eval, BinOp.eval, hx12, haddr]
    have hs1_5 : s1.getReg .x5 = BitVec.ofNat 64 (8 * k') := by
      simp only [s1, SymState.toState_getReg, hbtSymPadZ.res, RegFile.get, E.eval, BinOp.eval, hx5']
    have hs1_12 : s1.getReg .x12 = 0x2800#64 := by rw [hregs1 .x12 (by decide), hx12]
    cases k' with
    | zero =>
      refine ⟨s1, Steps.of_eq hst1 (by omega) (by omega), ?_, by simpa using hs1_5, ?_, hregs1,
        fun a ha => hmem1 a (fun r hr => by
          simp at hr; rw [hr]; have := ha (0x2800, 0x2800 + 8 * (0 + 1)) (by simp); omega)⟩
      · simp only [s1, SymState.toState_pc, hbtSymPadZ.res, E.eval, CmpOp.eval, BinOp.eval, hx5']
        simp
        exact bv_reloc_idx pb 17 4
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_wrote
    | succ k'' =>
      have hne0 : BitVec.ofNat 64 (8 * (k'' + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      have hpc1 : s1.pc = pb + BitVec.ofNat 64 (4 * 17) := by
        simp only [s1, SymState.toState_pc, hbtSymPadZ.res, E.eval, CmpOp.eval, BinOp.eval, hx5']
        simp [hne0]
      obtain ⟨t, hst2, htpc, ht5, htwrote, hregs2, hmem2⟩ :=
        ih s1 (by omega) (by omega) hpc1 hs1_5 hs1_12
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by rw [hz_st]; omega) (by rw [hz_cy]; omega), htpc, ht5, ?_,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), fun a ha => by
          have h1 := ha (0x2800, 0x2800 + 8 * (k'' + 1 + 1)) (by simp)
          rw [hmem2 a (fun r hr => by simp at hr; rw [hr]; omega),
            hmem1 a (fun r hr => by simp at hr; rw [hr]; omega)]⟩
      intro j hj
      by_cases hjk : j = k'' + 1
      · subst hjk
        rw [hmem2 _ (fun r hr => by simp at hr; rw [hr]; right; have := haDst; omega), hs1_wrote]
      · exact htwrote j (by omega)

/-! ### 4. The pad leaf: `rel 10` → `rel 152`, lockstep with `Scheme.padLeafM` -/

theorem hbtPadLeaf_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (skSeed : BitVec 128) (layer tree leaf : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hpad : ¬ leaf < htN layer)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 10))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL layer))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hN : s.getMem (htNAddr layer) = BitVec.ofNat 64 (htN layer)) :
    SimRun image s (padLeafM skSeed layer tree leaf) 700
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 152) ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
        HoutAt t ans ∧
        t.getReg .x22 = BitVec.ofNat 64 leaf ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        RegsPreserved hbtBodyClob s t ∧
        MemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980)] s t ∧
        cost.steps ≤ 700 ∧ cost.cycles ≤ 2000) := by
  have hL20 : 20 ≤ htL layer := htL_ge_20 layer
  have hL2 : 2 ≤ htL layer := by omega
  have hL24 : htL layer ≤ 24 := htL_le_24 layer
  -- head (`rel 10..15`): `leaf ≥ N`, so `bgeu s6, N` enters `hbt_pad_leaf` at `pb` with `t1 = 0x2c00`
  obtain ⟨pb, hpcode, hj, s0, hst0, hpc0', hs0_6, hregs0, hmem0⟩ :=
    hbtPadHead_spec lay layer leaf hl hlf hpad s hpc hs1 hs6 hN
  have hpc0 : s0.pc = pb + BitVec.ofNat 64 (4 * 0) := by rw [hpc0']; simp
  have hs0_9 : s0.getReg .x9 = BitVec.ofNat 64 layer := by rw [hregs0 .x9 (by decide), hs1]
  have hs0_18 : s0.getReg .x18 = BitVec.ofNat 64 tree := by rw [hregs0 .x18 (by decide), hs2]
  have hs0_22 : s0.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hregs0 .x22 (by decide), hs6]
  have hs0_26 : s0.getReg .x26 = BitVec.ofNat 64 (htL layer) := by rw [hregs0 .x26 (by decide), hs10]
  -- `rel 0..16`: the PRF block, `a2 = EBUF`, `t0 = 16·L`
  have hsubA := padCode_sub hpcode 0 17 (by decide)
  have hoblA : hbtSymPadA.res.obligs s0 := by
    simp [Result.obligs, hbtSymPadA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstA := symRun_reloc hbtSymPadA hbtIndepPadA hsubA s0 hpc0 hoblA
  have hA_st : hbtSymPadA.res.steps = 17 := rfl
  have hA_cy : hbtSymPadA.res.cycles = 17 := rfl
  set s1 := hbtSymPadA.res.st.toState s0 (hbtSymPadA.res.pc.eval s0 + (pb + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
  have hpc1 : s1.pc = pb + BitVec.ofNat 64 (4 * 17) := by
    simp only [s1, SymState.toState_pc, hbtSymPadA.res, E.eval]; exact bv_reloc_idx pb 0 17
  have hregsA : RegsPreserved [.x5, .x7, .x10, .x12, .x28] s0 s1 :=
    SymState.regsPreserved hbtPresPadA s0 _
  have hmemA : MemEqOutside [(0x1000, 0x1040)] s0 s1 := by
    apply SymState.memEqOutside s0 _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [hbtSymPadA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hs1_10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, hbtSymPadA.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_12 : s1.getReg .x12 = 0x2800#64 := by
    simp [s1, hbtSymPadA.res, RegFile.get, E.eval, BinOp.eval, hs0_6]
  have hs1_5 : s1.getReg .x5 = BitVec.ofNat 64 (8 * (2 * htL layer)) := by
    simp only [s1, SymState.toState_getReg, hbtSymPadA.res, RegFile.get, E.eval, BinOp.eval, hs0_26]
    rw [show (4#64 : Word).toNat % 64 = 4 from rfl, bv_ofNat_shl]
    congr 1; omega
  -- `rel 17..20`: zero `EBUF[0..16·L)` top down; `t0 = 0` on exit
  obtain ⟨s2, hst2, hpc2, hs2_5, hzero2, hregs2, hmem2⟩ :=
    hbtPadZeroLoop_spec hpcode (2 * htL layer) s1 (by omega) (by omega) hpc1 hs1_5 hs1_12
  -- `rel 21`: `li a1, 64`
  have hsubB := padCode_sub hpcode 21 1 (by decide)
  have hstB := symRun_reloc hbtSymPadB hbtIndepPadB hsubB s2 hpc2 trivial
  have hB_st : hbtSymPadB.res.steps = 1 := rfl
  have hB_cy : hbtSymPadB.res.cycles = 1 := rfl
  set s3 := hbtSymPadB.res.st.toState s2 (hbtSymPadB.res.pc.eval s2 + (pb + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
  have hpc3 : s3.pc = pb + BitVec.ofNat 64 (4 * 22) := by
    simp only [s3, SymState.toState_pc, hbtSymPadB.res, E.eval]; exact bv_reloc_idx pb 21 1
  have hregsB : RegsPreserved [.x11] s2 s3 := SymState.regsPreserved hbtPresPadB s2 _
  have hmemB : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil hbtMemNilPadB s2 _
  have hfEc : fetch image s3 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hpcode 22 _ hbtPadCode_22 s3 hpc3, decode_ecall]
  have hs3_5 : s3.getReg .x5 = 0#64 := by rw [hregsB .x5 (by decide), hs2_5]
  have hs3_10 : s3.getReg .x10 = ADDR_HBUF := by
    rw [hregsB .x10 (by decide), hregs2 .x10 (by decide), hs1_10]
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s3, hbtSymPadB.res, RegFile.get, E.eval]
  have hs3_12 : s3.getReg .x12 = ADDR_EBUF := by
    rw [hregsB .x12 (by decide), hregs2 .x12 (by decide), hs1_12]; rfl
  have hval : hashArgumentsValid s3 = true :=
    hashArgumentsValid_of s3 ADDR_HBUF ADDR_EBUF 1 hs3_10 hs3_11 hs3_12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hmem13 : ∀ a : Word, a.toNat < 0x2800 → s3.getMem a = s1.getMem a := fun a ha => by
    rw [hmemB a, hmem2 a (fun r hr => by simp at hr; rw [hr]; left; exact ha)]
  have hhdr := padHdr_eq layer leaf hl hlf
  have hq : hashInput s3 = wirePrfHt layer tree leaf 0 skSeed := by
    rw [hashInput_eq_mkQuery s3 ADDR_HBUF 1 le_rfl hs3_10 hs3_11 (by decide) (by decide)]
    unfold wirePrfHt wirePrf
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [hmem13 _ (by decide)]
    · simp only [s1, SymState.toState_getMem, hbtSymPadA.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs0_9, hs0_22]
      rw [show (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)) = 0x1000#64 by decide]
      simp only [show (0x1000#64 : Word) ≠ 0x1038#64 by decide, show (0x1000#64 : Word) ≠ 0x1030#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1028#64 by decide, show (0x1000#64 : Word) ≠ 0x1020#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1018#64 by decide, show (0x1000#64 : Word) ≠ 0x1010#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
      have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      rw [hsh4, hsh12]
      exact hhdr
    · simp [s1, SymState.toState_getMem, hbtSymPadA.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hs0_18]
    · simp [s1, SymState.toState_getMem, hbtSymPadA.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hmem0, hsk0]
    · simp [s1, SymState.toState_getMem, hbtSymPadA.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hmem0, hsk1]
    · simp [s1, SymState.toState_getMem, hbtSymPadA.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s1, SymState.toState_getMem, hbtSymPadA.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s1, SymState.toState_getMem, hbtSymPadA.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s1, SymState.toState_getMem, hbtSymPadA.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
  have hst03 : Steps image s (6 + 17 + 4 * (2 * htL layer) + 1) (6 + 17 + 4 * (2 * htL layer) + 1) s3 :=
    Steps.of_eq (((hst0.trans hstA).trans hst2).trans hstB) (by rw [hA_st, hB_st]) (by rw [hA_cy, hB_cy])
  have hPreHash := SimRun.steps_then hst03 (SimRun.of_hash hfEc hs3_5 hval hq)
  unfold padLeafM
  refine (SimRun.bind
    (ideal₂ := fun ans => hQuery (wireWotsLeaf layer tree leaf
      [seedNode (ans.extractLsb' 0 128), seedNode (ans.extractLsb' 128 128)])) (m₂ := 452)
    (P₂ := fun _ _ _ t ans c =>
      t.pc = base + BitVec.ofNat 64 (4 * 152) ∧
      t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      HoutAt t ans ∧
      t.getReg .x22 = BitVec.ofNat 64 leaf ∧
      t.getReg .x24 = 0#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 leaf ∧
      RegsPreserved hbtBodyClob s t ∧
      MemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980)] s t ∧
      c.steps ≤ 452 ∧ c.cycles ≤ 1302)
    hPreHash (fun sH ans _ ⟨_, ⟨hsH_eq, _⟩, _, _⟩ _ => by
      subst hsH_eq
      set L := htL layer with hLdef
      have hw := writeHash_getMem_words s3 ans
      rw [hs3_12] at hw
      have hpcH : (writeHash s3 ans).pc = pb + BitVec.ofNat 64 (4 * 23) := by
        rw [writeHash_pc, hpc3, BitVec.add_assoc,
          show BitVec.ofNat 64 (4 * 22) + 4#64 = BitVec.ofNat 64 (4 * 23) by decide]
      -- `rel 23`: `li s9, 0`
      have hsubC := padCode_sub hpcode 23 1 (by decide)
      have hstC := symRun_reloc hbtSymPadC hbtIndepPadC hsubC (writeHash s3 ans) hpcH trivial
      set s4 := hbtSymPadC.res.st.toState (writeHash s3 ans)
        (hbtSymPadC.res.pc.eval (writeHash s3 ans) + (pb + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
      have hpc4 : s4.pc = pb + BitVec.ofNat 64 (4 * 24) := by
        simp only [s4, SymState.toState_pc, hbtSymPadC.res, E.eval]; exact bv_reloc_idx pb 23 1
      have hregsC : RegsPreserved [.x25] (writeHash s3 ans) s4 := SymState.regsPreserved hbtPresPadC _ _
      have hmemC : ∀ a, s4.getMem a = (writeHash s3 ans).getMem a := SymState.memEq_of_nil hbtMemNilPadC _ _
      have hs4_25 : s4.getReg .x25 = 0#64 := by simp [s4, hbtSymPadC.res, RegFile.get, E.eval]
      -- `rel 24`: `j hbt_wl`
      have hstJ := hj s4 hpc4
      set s5 := s4.setPC (base + BitVec.ofNat 64 (4 * 111))
      have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 111) := rfl
      have hregs_s3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] s s3 :=
        ((hregs0.trans hregsA (by decide) (by decide)).trans hregs2 (fun _ h => h) (by decide)).trans hregsB
          (fun _ h => h) (by decide)
      have hregs_s5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x25, .x28, .x29] s s5 :=
        (((hregs_s3.trans (writeHash_regsPreserved [] s3 ans) (by decide) (by simp)).trans hregsC
          (fun _ h => h) (by decide)).trans (setPC_regsPreserved [] s4 _) (fun _ h => h) (by simp))
      have hmem_s5 : ∀ a, s5.getMem a = (writeHash s3 ans).getMem a := fun a => by
        rw [MachineState.getMem_setPC, hmemC a]
      have hebuf : ∀ i < L,
          s5.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 ((padEnds L ans).getD i 0) ∧
          s5.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 ((padEnds L ans).getD i 0) := by
        intro i hi
        rcases Nat.lt_or_ge i 2 with hi2 | hi2
        · have h01 : i = 0 ∨ i = 1 := by omega
          rcases h01 with rfl | rfl
          · refine ⟨?_, ?_⟩
            · rw [show ADDR_EBUF + BitVec.ofNat 64 (16 * 0) = ADDR_EBUF by decide, hmem_s5, hw.1]
              simp only [padEnds, List.getD_cons_zero]; rw [nodeLo0_seedNode_lo]
            · rw [show ADDR_EBUF + BitVec.ofNat 64 (16 * 0 + 8) = ADDR_EBUF + 8#64 by decide, hmem_s5, hw.2.1]
              simp only [padEnds, List.getD_cons_zero]; rw [nodeLo1_seedNode_lo]
          · refine ⟨?_, ?_⟩
            · rw [show ADDR_EBUF + BitVec.ofNat 64 (16 * 1) = ADDR_EBUF + 16#64 by decide, hmem_s5, hw.2.2.1]
              simp only [padEnds, List.getD_cons_succ, List.getD_cons_zero]; rw [nodeLo0_seedNode_hi]
            · rw [show ADDR_EBUF + BitVec.ofNat 64 (16 * 1 + 8) = ADDR_EBUF + 24#64 by decide, hmem_s5,
                hw.2.2.2]
              simp only [padEnds, List.getD_cons_succ, List.getD_cons_zero]; rw [nodeLo1_seedNode_hi]
        · rw [padEnds_getD_ge2 L ans i hi2, nodeLo0_zero, nodeLo1_zero]
          have hz0 := hzero2 (2 * i) (by omega)
          have hz1 := hzero2 (2 * i + 1) (by omega)
          have ha0 : ADDR_EBUF + BitVec.ofNat 64 (16 * i) = BitVec.ofNat 64 (0x2800 + 8 * (2 * i)) := by
            rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 from rfl, bv_ofNat_add]; congr 1; omega
          have ha1 : ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8) = BitVec.ofNat 64 (0x2800 + 8 * (2 * i + 1)) := by
            rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 from rfl, bv_ofNat_add]; congr 1; omega
          have hn0 : (BitVec.ofNat 64 (0x2800 + 8 * (2 * i))).toNat = 0x2800 + 8 * (2 * i) := by
            simp only [BitVec.toNat_ofNat]; omega
          have hn1 : (BitVec.ofNat 64 (0x2800 + 8 * (2 * i + 1))).toNat = 0x2800 + 8 * (2 * i + 1) := by
            simp only [BitVec.toNat_ofNat]; omega
          have hne : ∀ (x : Nat), 0x2820 ≤ x → x < 0x2980 → ∀ (d : Word), d.toNat < 32 →
              BitVec.ofNat 64 x ≠ ADDR_EBUF + d := by
            intro x hx1 hx2 d hd heq
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat, BitVec.toNat_add, ADDR_EBUF] at this
            omega
          refine ⟨?_, ?_⟩
          · rw [ha0, hmem_s5, writeHash_getMem_ne s3 ans _
              (by rw [hs3_12, ← BitVec.add_zero ADDR_EBUF]; exact hne _ (by omega) (by omega) _ (by decide))
              (by rw [hs3_12]; exact hne _ (by omega) (by omega) _ (by decide))
              (by rw [hs3_12]; exact hne _ (by omega) (by omega) _ (by decide))
              (by rw [hs3_12]; exact hne _ (by omega) (by omega) _ (by decide)), hmemB]
            exact hz0
          · rw [ha1, hmem_s5, writeHash_getMem_ne s3 ans _
              (by rw [hs3_12, ← BitVec.add_zero ADDR_EBUF]; exact hne _ (by omega) (by omega) _ (by decide))
              (by rw [hs3_12]; exact hne _ (by omega) (by omega) _ (by decide))
              (by rw [hs3_12]; exact hne _ (by omega) (by omega) _ (by decide))
              (by rw [hs3_12]; exact hne _ (by omega) (by omega) _ (by decide)), hmemB]
            exact hz1
      have hLH := hbtLeafHash_spec lay layer tree leaf L (padEnds L ans) hl hlf (by omega) hL24
        (padEnds_length L hL2 ans) (htWotsLeafBlocks_eq_div layer) s5 hpc5
        (by rw [hregs_s5 .x9 (by decide), hs1]) (by rw [hregs_s5 .x18 (by decide), hs2])
        (by rw [hregs_s5 .x22 (by decide), hs6])
        (by rw [hiMaskOf_padEnds]; exact (show s5.getReg .x25 = s4.getReg .x25 from MachineState.getReg_setPC).trans hs4_25)
        (by rw [hregs_s5 .x26 (by decide), hs10]) hebuf
      rw [wireWotsLeaf_padEnds] at hLH
      have hstH5 : Steps image (writeHash s3 ans) (1 + 1) (1 + 1) s5 :=
        Steps.of_eq (hstC.trans hstJ) rfl rfl
      refine (SimRun.steps_then hstH5 hLH).conseq (by omega) ?_
      rintro t a2 c ⟨c', ⟨htpc, h14, h15, h16, h24, h25, hhout, hregsL, hmemL, hstL, hcyL⟩, _, rfl⟩ _
      refine ⟨htpc, h14, h15, h16, hhout,
        by rw [hregsL .x22 (by decide), hregs_s5 .x22 (by decide), hs6], h24, h25,
        (hregs_s5.trans hregsL (by decide) (by decide)), fun a ha => ?_,
        by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
      have ha1 := ha (0x1000, 0x11c0) (by simp)
      have ha2 := ha (0x1200, 0x1220) (by simp)
      have ha3 := ha (0x2800, 0x2980) (by simp)
      have hne3 : ∀ d : Word, d.toNat < 32 → a ≠ ADDR_EBUF + d := by
        intro d hd heq
        have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, ADDR_EBUF, BitVec.toNat_ofNat] at this
        omega
      rw [hmemL a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> assumption),
        hmem_s5 a,
        writeHash_getMem_ne s3 ans a
          (by rw [hs3_12, ← BitVec.add_zero ADDR_EBUF]; exact hne3 _ (by decide))
          (by rw [hs3_12]; exact hne3 _ (by decide))
          (by rw [hs3_12]; exact hne3 _ (by decide))
          (by rw [hs3_12]; exact hne3 _ (by decide)),
        hmemB a,
        hmem2 a (fun r hr => by simp at hr; rw [hr]; omega),
        hmemA a (fun r hr => by simp at hr; rw [hr]; omega), hmem0 a])).conseq (by omega) ?_
  rintro t ans2 c ⟨_, ans, c₁, c₂, ⟨c₁', ⟨rfl, rfl⟩, _, rfl⟩, _, ⟨htpc, h14, h15, h16, hhout, h22, h24, h25,
    hregs, hmem, hst2', hcy2⟩, _, rfl⟩ _
  refine ⟨htpc, h14, h15, h16, hhout, h22, h24, h25, hregs, hmem, ?_, ?_⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, blocks_wirePrfHt, ORACLE_QUERY_RISCV_CYCLES]; omega

end ShrincsGolfCandidate.Bgs4.Machine.BuildTree
