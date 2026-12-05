import ShrincsGolfCandidate.Bgs4.Machine.SignBuildTreeLeaf

/-!
# EXT-PAD: the secret pad leaf `hbt_pad_leaf` (`BuildTreePad`)

The layer-3 top tree has `htN 3 = 416` present leaves; leaves `416..511` are **secret pad leaves**
(`Scheme.padLeafM`): `ans ← PRF_HT(layer, tree, leaf, pair 0, skSeed)`, then the 2-endpoint WOTS leaf
`wireWotsLeaf layer tree leaf [seedNode ans[0,128), seedNode ans[128,256)]`, consumed through `merkleNodeOf`.

Machine (`d180_asm.py`, `emit_pad_leaf`, appended after every existing routine so no existing PC moves): rel `15`
of `ht_build_tree` is `bgeu s6, N, hbt_pad_leaf` (layout field `hPad`). The routine hashes the PRF block
(`rel 0..21`), copies the 4 answer dwords into `EBUF[0..1]` and zeroes `EBUF[2..L-1]` (`rel 22..38`), sets
`s9 = 0` (`rel 39`) and jumps to `hbt_wl` (`rel 40`, layout field), where the already-proved WOTS-leaf path
(`hbtLeafHash_spec`) hashes `wireWotsLeaf layer tree leaf (padEnds L ans)`, the same query as the 2-endpoint one
(`wireWotsLeaf_padEnds`: zero endpoints add neither payload nor hi bits).

Main result: `hbtPadLeaf_spec` (`rel 10` → `rel 152`, lockstep with `padLeafM`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignBuildTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignBase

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
    (hi : i + len ≤ 40) :
    CodeAt image (pb + BitVec.ofNat 64 (4 * i)) ((hbtPadCode.drop i).take len) :=
  CodeAt.sub h i len (by rw [hbtPadCode_len]; exact hi)

/-- `rel 0..20`: the PRF block in `HBUF` + `HASH` arguments (`ecall` at `rel 21`). -/
def hbtBlkPadA : List (BitVec 32) := (hbtPadCode.drop 0).take 21
/-- `rel 22..35`: `EBUF[0..1] ← HOUT`, `t3 = EBUF + 32`, `t4 = EBUF + 16·L`. -/
def hbtBlkPadB : List (BitVec 32) := (hbtPadCode.drop 22).take 14
/-- `rel 36..38`: `hpl_zero` (`sd zero, 0(t3); addi t3, t3, 8; bltu t3, t4, hpl_zero`). -/
def hbtBlkPadZ : List (BitVec 32) := (hbtPadCode.drop 36).take 3
/-- `rel 39`: `li s9, 0` (hi mask of the pad endpoints). -/
def hbtBlkPadC : List (BitVec 32) := (hbtPadCode.drop 39).take 1

set_option maxRecDepth 8000 in
shrincs_block hbtSymPadA := symRun {} hbtBlkPadA 0x1000#64 24
set_option maxRecDepth 8000 in
shrincs_block hbtSymPadB := symRun {} hbtBlkPadB 0x1000#64 16
set_option maxRecDepth 8000 in
shrincs_block hbtSymPadZ := symRun {} hbtBlkPadZ 0x1000#64 4
set_option maxRecDepth 8000 in
shrincs_block hbtSymPadC := symRun {} hbtBlkPadC 0x1000#64 2

set_option maxRecDepth 8000 in
theorem hbtIndepPadA : allPcIndep hbtBlkPadA = true := rfl
set_option maxRecDepth 8000 in
theorem hbtIndepPadB : allPcIndep hbtBlkPadB = true := rfl
set_option maxRecDepth 8000 in
theorem hbtIndepPadZ : allPcIndep hbtBlkPadZ = true := rfl
set_option maxRecDepth 8000 in
theorem hbtIndepPadC : allPcIndep hbtBlkPadC = true := rfl

theorem hbtPresPadA : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] hbtSymPadA.res.st.regs = true := by
  decide
theorem hbtPresPadB : regFilePreserved [.x5, .x6, .x7, .x28, .x29] hbtSymPadB.res.st.regs = true := by decide
theorem hbtPresPadZ : regFilePreserved [.x28] hbtSymPadZ.res.st.regs = true := by decide
theorem hbtPresPadC : regFilePreserved [.x25] hbtSymPadC.res.st.regs = true := by decide
theorem hbtMemNilPadC : hbtSymPadC.res.st.mem = [] := rfl

set_option maxRecDepth 8000 in
theorem hbtPadCode_21 : hbtPadCode[21]? = some 0x00000073#32 := rfl

/-! ### 3. The `EBUF` zero loop `hpl_zero` -/

/-- `hpl_zero` (`rel 36..38`): zeros `rem` dwords from `0x2820 + 8·done` up to `0x2820 + 8·nW`. -/
theorem hbtPadZeroLoop_spec {image : Image} {pb : Word} (hpcode : CodeAt image pb hbtPadCode)
    (nW : Nat) (hW : nW ≤ 44) :
    ∀ (rem done : Nat) (s : MachineState),
      1 ≤ rem → done + rem = nW →
      s.pc = pb + BitVec.ofNat 64 (4 * 36) →
      s.getReg .x28 = BitVec.ofNat 64 (0x2820 + 8 * done) →
      s.getReg .x29 = BitVec.ofNat 64 (0x2820 + 8 * nW) →
      ∃ t : MachineState,
        Steps image s (3 * rem) (3 * rem) t ∧
        t.pc = pb + BitVec.ofNat 64 (4 * 39) ∧
        (∀ j < rem, t.getMem (BitVec.ofNat 64 (0x2820 + 8 * (done + j))) = 0#64) ∧
        RegsPreserved [.x28] s t ∧
        MemEqOutside [(0x2820 + 8 * done, 0x2820 + 8 * nW)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro done s _ hsum hpc hx28 hx29
    have hsub := padCode_sub hpcode 36 3 (by decide)
    have haDst : (BitVec.ofNat 64 (0x2820 + 8 * done)).toNat = 0x2820 + 8 * done := by
      simp only [BitVec.toNat_ofNat]; omega
    have hobl : hbtSymPadZ.res.obligs s := by
      simp only [Result.obligs, hbtSymPadZ.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx28, BitVec.add_zero]
      exact accessValid_of_nat _ 8 (by rw [haDst]; unfold MEMORY_BYTES; omega) (by rw [haDst]; omega)
    have hst1 := symRun_reloc hbtSymPadZ hbtIndepPadZ hsub s hpc hobl
    have hz_st : hbtSymPadZ.res.steps = 3 := rfl
    have hz_cy : hbtSymPadZ.res.cycles = 3 := rfl
    set s1 := hbtSymPadZ.res.st.toState s (hbtSymPadZ.res.pc.eval s + (pb + BitVec.ofNat 64 (4 * 36) - 0x1000#64))
    have hregs1 : RegsPreserved [.x28] s s1 := SymState.regsPreserved hbtPresPadZ s _
    have hmem1 : MemEqOutside [(0x2820 + 8 * done, 0x2820 + 8 * (done + 1))] s s1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h1 := ha (0x2820 + 8 * done, 0x2820 + 8 * (done + 1)) (by simp)
      simp only [hbtSymPadZ.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; simp only [Addr.eval, E.eval, hx28, BitVec.add_zero]; intro heq; rw [heq, haDst] at h1; omega
    have hs1_wrote : s1.getMem (BitVec.ofNat 64 (0x2820 + 8 * done)) = 0#64 := by
      simp [s1, SymState.toState_getMem, hbtSymPadZ.res, memEval, Addr.eval, E.eval, hx28]
    have hs1_28 : s1.getReg .x28 = BitVec.ofNat 64 (0x2820 + 8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, hbtSymPadZ.res, RegFile.get, E.eval, BinOp.eval, hx28]
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        show 0x2820 + 8 * done + 8 = 0x2820 + 8 * (done + 1) by omega]
    have hult : BitVec.ult (BitVec.ofNat 64 (0x2820 + 8 * done) + 8#64)
        (BitVec.ofNat 64 (0x2820 + 8 * nW)) = decide (rem' ≠ 0) := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        bv_ofNat_ult_small (by omega) (by omega)]
      by_cases h0 : rem' = 0 <;> simp [h0] <;> omega
    cases rem' with
    | zero =>
      refine ⟨s1, Steps.of_eq hst1 (by omega) (by omega), ?_, ?_, hregs1, fun a ha => hmem1 a (fun r hr => by
        simp at hr; rw [hr]; have := ha (0x2820 + 8 * done, 0x2820 + 8 * nW) (by simp); omega)⟩
      · simp only [s1, SymState.toState_pc, hbtSymPadZ.res, E.eval, CmpOp.eval, BinOp.eval, hx28, hx29,
          hult, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx pb 36 3
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_wrote
    | succ rem'' =>
      have hpc1 : s1.pc = pb + BitVec.ofNat 64 (4 * 36) := by
        simp only [s1, SymState.toState_pc, hbtSymPadZ.res, E.eval, CmpOp.eval, BinOp.eval, hx28, hx29,
          hult, ne_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, not_false_eq_true, decide_true, ↓reduceIte]
        have := bv_reloc_sub pb 36 0 (by decide) (by decide)
        simpa using this
      obtain ⟨t, hst2, htpc, htwrote, hregs2, hmem2⟩ :=
        ih (done + 1) s1 (by omega) (by omega) hpc1 hs1_28 (by rw [hregs1 .x29 (by decide), hx29])
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by rw [hz_st]; omega) (by rw [hz_cy]; omega), htpc, ?_,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), fun a ha => by
          have h1 := ha (0x2820 + 8 * done, 0x2820 + 8 * nW) (by simp)
          rw [hmem2 a (fun r hr => by simp at hr; rw [hr]; omega),
            hmem1 a (fun r hr => by simp at hr; rw [hr]; omega)]⟩
      intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        rw [hmem2 _ (fun r hr => by simp at hr; rw [hr]; left; rw [haDst]; omega), hs1_wrote]
      | succ j' =>
        have h1 := htwrote j' (by omega)
        rwa [show done + 1 + j' = done + (j' + 1) by omega] at h1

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
  -- head (`rel 10..15`): `leaf ≥ N`, so `bgeu s6, N` enters `hbt_pad_leaf` at `pb`
  obtain ⟨pb, hpcode, hj, s0, hst0, hpc0', hregs0, hmem0⟩ :=
    hbtLeafHead_spec lay layer leaf hl hlf s hpc hs1 hs6 hN
  have hpc0 : s0.pc = pb + BitVec.ofNat 64 (4 * 0) := by rw [hpc0', if_neg hpad]; simp
  have hs0_9 : s0.getReg .x9 = BitVec.ofNat 64 layer := by rw [hregs0 .x9 (by decide), hs1]
  have hs0_18 : s0.getReg .x18 = BitVec.ofNat 64 tree := by rw [hregs0 .x18 (by decide), hs2]
  have hs0_22 : s0.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hregs0 .x22 (by decide), hs6]
  -- `rel 0..20`: the PRF block
  have hsubA := padCode_sub hpcode 0 21 (by decide)
  have hoblA : hbtSymPadA.res.obligs s0 := by
    simp [Result.obligs, hbtSymPadA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstA := symRun_reloc hbtSymPadA hbtIndepPadA hsubA s0 hpc0 hoblA
  set s1 := hbtSymPadA.res.st.toState s0 (hbtSymPadA.res.pc.eval s0 + (pb + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
  have hpc1 : s1.pc = pb + BitVec.ofNat 64 (4 * 21) := by
    simp only [s1, SymState.toState_pc, hbtSymPadA.res, E.eval]; exact bv_reloc_idx pb 0 21
  have hregsA : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s0 s1 :=
    SymState.regsPreserved hbtPresPadA s0 _
  have hmemA : MemEqOutside [(0x1000, 0x1040)] s0 s1 := by
    apply SymState.memEqOutside s0 _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [hbtSymPadA.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hfEc : fetch image s1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hpcode 21 _ hbtPadCode_21 s1 hpc1, decode_ecall]
  have hs1_5 : s1.getReg .x5 = 0#64 := by simp [s1, hbtSymPadA.res, RegFile.get, E.eval]
  have hs1_10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, hbtSymPadA.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s1, hbtSymPadA.res, RegFile.get, E.eval]
  have hs1_12 : s1.getReg .x12 = ADDR_HOUT := by simp [s1, hbtSymPadA.res, RegFile.get, E.eval, ADDR_HOUT]
  have hval : hashArgumentsValid s1 = true :=
    hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_10 hs1_11 hs1_12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hhdr := packHdr0_prfHt layer leaf 0 hl hlf (by decide)
  rw [show (BitVec.ofNat 64 0 <<< 28 : Word) = 0#64 by decide, BitVec.or_zero] at hhdr
  have hq : hashInput s1 = wirePrfHt layer tree leaf 0 skSeed := by
    rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hs1_10 hs1_11 (by decide) (by decide)]
    unfold wirePrfHt wirePrf
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [s1, SymState.toState_getMem, hbtSymPadA.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs0_9, hs0_22]
      rw [show (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)) = 0x1000#64 by decide]
      simp only [show (0x1000#64 : Word) ≠ 0x1038#64 by decide, show (0x1000#64 : Word) ≠ 0x1030#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1028#64 by decide, show (0x1000#64 : Word) ≠ 0x1020#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1018#64 by decide, show (0x1000#64 : Word) ≠ 0x1010#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
      rw [hsh12, hsh16]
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
  have hPreHash := SimRun.steps_then (Steps.of_eq (hst0.trans hstA) rfl rfl : Steps image s 27 27 s1)
    (SimRun.of_hash hfEc hs1_5 hval hq)
  unfold padLeafM
  refine (SimRun.bind
    (ideal₂ := fun ans => hQuery (wireWotsLeaf layer tree leaf
      [seedNode (ans.extractLsb' 0 128), seedNode (ans.extractLsb' 128 128)])) (m₂ := 650)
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
      c.steps ≤ 650 ∧ c.cycles ≤ 1700)
    hPreHash (fun sH ans _ ⟨_, ⟨hsH_eq, _⟩, _, _⟩ _ => by
      subst hsH_eq
      set L := htL layer with hLdef
      have hL20' : 20 ≤ L := htL_ge_20 layer
      have hL24' : L ≤ 24 := htL_le_24 layer
      have hw := writeHash_getMem_words s1 ans
      rw [hs1_12] at hw
      have hpcH : (writeHash s1 ans).pc = pb + BitVec.ofNat 64 (4 * 22) := by
        rw [writeHash_pc, hpc1, BitVec.add_assoc,
          show BitVec.ofNat 64 (4 * 21) + 4#64 = BitVec.ofNat 64 (4 * 22) by decide]
      -- `rel 22..35`: `EBUF[0..1] ← HOUT`, loop bounds
      have hsubB := padCode_sub hpcode 22 14 (by decide)
      have hoblB : hbtSymPadB.res.obligs (writeHash s1 ans) := by
        simp [Result.obligs, hbtSymPadB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      have hstB := symRun_reloc hbtSymPadB hbtIndepPadB hsubB (writeHash s1 ans) hpcH hoblB
      set s2 := hbtSymPadB.res.st.toState (writeHash s1 ans)
        (hbtSymPadB.res.pc.eval (writeHash s1 ans) + (pb + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
      have hpc2 : s2.pc = pb + BitVec.ofNat 64 (4 * 36) := by
        simp only [s2, SymState.toState_pc, hbtSymPadB.res, E.eval]; exact bv_reloc_idx pb 22 14
      have hregsB : RegsPreserved [.x5, .x6, .x7, .x28, .x29] (writeHash s1 ans) s2 :=
        SymState.regsPreserved hbtPresPadB (writeHash s1 ans) _
      have hmemB : MemEqOutside [(0x2800, 0x2820)] (writeHash s1 ans) s2 := by
        apply SymState.memEqOutside (writeHash s1 ans) _
        intro kv hkv a ha
        have h1 := ha (0x2800, 0x2820) (by simp)
        simp only [hbtSymPadB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl <;>
          (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
      have hs2_e : s2.getMem 0x2800#64 = ans.extractLsb' 0 64 ∧ s2.getMem 0x2808#64 = ans.extractLsb' 64 64 ∧
          s2.getMem 0x2810#64 = ans.extractLsb' 128 64 ∧ s2.getMem 0x2818#64 = ans.extractLsb' 192 64 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [s2, SymState.toState_getMem, hbtSymPadB.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HOUT] at hw ⊢
        · exact hw.1
        · exact hw.2.1
        · exact hw.2.2.1
        · exact hw.2.2.2
      have hsH_26 : (writeHash s1 ans).getReg .x26 = BitVec.ofNat 64 L := by
        rw [writeHash_getReg, hregsA .x26 (by decide), hregs0 .x26 (by decide), hs10]
      have hs2_28 : s2.getReg .x28 = BitVec.ofNat 64 (0x2820 + 8 * 0) := by
        simp [s2, hbtSymPadB.res, RegFile.get, E.eval, BinOp.eval]
      have hs2_29 : s2.getReg .x29 = BitVec.ofNat 64 (0x2820 + 8 * (2 * L - 4)) := by
        simp only [s2, SymState.toState_getReg, hbtSymPadB.res, RegFile.get, E.eval, BinOp.eval, hsH_26]
        rw [show (4#64 : Word).toNat % 64 = 4 from rfl, bv_ofNat_shl]
        rw [show (0x2800#64 : Word) = BitVec.ofNat 64 0x2800 from rfl, bv_ofNat_add]
        congr 1; omega
      -- `rel 36..38`: zero `EBUF[2..L-1]`
      obtain ⟨s3, hst3, hpc3, hzero3, hregs3, hmem3⟩ :=
        hbtPadZeroLoop_spec hpcode (2 * L - 4) (by omega) (2 * L - 4) 0 s2 (by omega) (by omega) hpc2 hs2_28 hs2_29
      -- `rel 39`: `li s9, 0`
      have hsubC := padCode_sub hpcode 39 1 (by decide)
      have hstC := symRun_reloc hbtSymPadC hbtIndepPadC hsubC s3 hpc3 trivial
      set s4 := hbtSymPadC.res.st.toState s3 (hbtSymPadC.res.pc.eval s3 + (pb + BitVec.ofNat 64 (4 * 39) - 0x1000#64))
      have hpc4 : s4.pc = pb + BitVec.ofNat 64 (4 * 40) := by
        simp only [s4, SymState.toState_pc, hbtSymPadC.res, E.eval]; exact bv_reloc_idx pb 39 1
      have hregsC : RegsPreserved [.x25] s3 s4 := SymState.regsPreserved hbtPresPadC s3 _
      have hmemC : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil hbtMemNilPadC s3 _
      have hs4_25 : s4.getReg .x25 = 0#64 := by simp [s4, hbtSymPadC.res, RegFile.get, E.eval]
      -- `rel 40`: `j hbt_wl`
      have hstJ := hj s4 hpc4
      set s5 := s4.setPC (base + BitVec.ofNat 64 (4 * 111))
      have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 111) := rfl
      have hregs_B3 : RegsPreserved [.x5, .x6, .x7, .x28, .x29] (writeHash s1 ans) s3 :=
        RegsPreserved.trans hregsB hregs3 (fun _ h => h) (by decide)
      have hregs_B4 : RegsPreserved [.x5, .x6, .x7, .x25, .x28, .x29] (writeHash s1 ans) s4 :=
        RegsPreserved.trans hregs_B3 hregsC (by decide) (by decide)
      have hregs_H5 : RegsPreserved [.x5, .x6, .x7, .x25, .x28, .x29] (writeHash s1 ans) s5 :=
        RegsPreserved.trans hregs_B4 (setPC_regsPreserved [] s4 _) (fun _ h => h) (by simp)
      have hregs_01 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s s1 :=
        RegsPreserved.trans hregs0 hregsA (by decide) (fun _ h => h)
      have hregs_0H : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s (writeHash s1 ans) :=
        RegsPreserved.trans hregs_01 (writeHash_regsPreserved [] s1 ans) (fun _ h => h) (by simp)
      have hregs_s5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x25, .x28, .x29] s s5 :=
        RegsPreserved.trans hregs_0H hregs_H5 (by decide) (by decide)
      have hmem_s5_low : ∀ a : Word, a.toNat < 0x2820 → s5.getMem a = s2.getMem a := fun a ha => by
        rw [MachineState.getMem_setPC, hmemC a, hmem3 a (fun r hr => by simp at hr; rw [hr]; omega)]
      have hebuf : ∀ i < L,
          s5.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 ((padEnds L ans).getD i 0) ∧
          s5.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 ((padEnds L ans).getD i 0) := by
        intro i hi
        rcases Nat.lt_or_ge i 2 with hi2 | hi2
        · have h01 : i = 0 ∨ i = 1 := by omega
          rcases h01 with rfl | rfl
          · refine ⟨?_, ?_⟩
            · rw [show ADDR_EBUF + BitVec.ofNat 64 (16 * 0) = 0x2800#64 by decide,
                hmem_s5_low _ (by decide), hs2_e.1]
              simp only [padEnds, List.getD_cons_zero]; rw [nodeLo0_seedNode_lo]
            · rw [show ADDR_EBUF + BitVec.ofNat 64 (16 * 0 + 8) = 0x2808#64 by decide,
                hmem_s5_low _ (by decide), hs2_e.2.1]
              simp only [padEnds, List.getD_cons_zero]; rw [nodeLo1_seedNode_lo]
          · refine ⟨?_, ?_⟩
            · rw [show ADDR_EBUF + BitVec.ofNat 64 (16 * 1) = 0x2810#64 by decide,
                hmem_s5_low _ (by decide), hs2_e.2.2.1]
              simp only [padEnds, List.getD_cons_succ, List.getD_cons_zero]; rw [nodeLo0_seedNode_hi]
            · rw [show ADDR_EBUF + BitVec.ofNat 64 (16 * 1 + 8) = 0x2818#64 by decide,
                hmem_s5_low _ (by decide), hs2_e.2.2.2]
              simp only [padEnds, List.getD_cons_succ, List.getD_cons_zero]; rw [nodeLo1_seedNode_hi]
        · rw [padEnds_getD_ge2 L ans i hi2, nodeLo0_zero, nodeLo1_zero]
          have hz0 := hzero3 (2 * (i - 2)) (by omega)
          have hz1 := hzero3 (2 * (i - 2) + 1) (by omega)
          rw [show ADDR_EBUF + BitVec.ofNat 64 (16 * i) = BitVec.ofNat 64 (0x2820 + 8 * (0 + 2 * (i - 2))) by
              rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 from rfl, bv_ofNat_add]; congr 1; omega,
            show ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8) = BitVec.ofNat 64 (0x2820 + 8 * (0 + (2 * (i - 2) + 1))) by
              rw [show ADDR_EBUF = BitVec.ofNat 64 0x2800 from rfl, bv_ofNat_add]; congr 1; omega]
          exact ⟨by rw [MachineState.getMem_setPC, hmemC]; exact hz0,
            by rw [MachineState.getMem_setPC, hmemC]; exact hz1⟩
      have hLH := hbtLeafHash_spec lay layer tree leaf L (padEnds L ans) hl hlf (by omega) hL24
        (padEnds_length L hL2 ans) (htWotsLeafBlocks_eq_div layer) s5 hpc5
        (by rw [hregs_s5 .x9 (by decide), hs1]) (by rw [hregs_s5 .x18 (by decide), hs2])
        (by rw [hregs_s5 .x22 (by decide), hs6])
        (by rw [hiMaskOf_padEnds]; exact (show s5.getReg .x25 = s4.getReg .x25 from MachineState.getReg_setPC).trans hs4_25)
        (by rw [hregs_s5 .x26 (by decide), hs10]) hebuf
      rw [wireWotsLeaf_padEnds] at hLH
      have hstH5 : Steps image (writeHash s1 ans) (14 + 3 * (2 * L - 4) + 1 + 1) (14 + 3 * (2 * L - 4) + 1 + 1) s5 :=
        Steps.of_eq (((hstB.trans hst3).trans hstC).trans hstJ) rfl rfl
      refine (SimRun.steps_then hstH5 hLH).conseq (by omega) ?_
      rintro t a2 c ⟨c', ⟨htpc, h14, h15, h16, h24, h25, hhout, hregsL, hmemL, hstL, hcyL⟩, _, rfl⟩ _
      refine ⟨htpc, h14, h15, h16, hhout,
        by rw [hregsL .x22 (by decide), hregs_s5 .x22 (by decide), hs6], h24, h25,
        (hregs_s5.trans hregsL (by decide) (by decide)), fun a ha => ?_,
        by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
      have ha1 := ha (0x1000, 0x11c0) (by simp)
      have ha2 := ha (0x1200, 0x1220) (by simp)
      have ha3 := ha (0x2800, 0x2980) (by simp)
      rw [hmemL a (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> assumption),
        MachineState.getMem_setPC, hmemC a,
        hmem3 a (fun r hr => by simp at hr; rw [hr]; omega),
        hmemB a (fun r hr => by simp at hr; rw [hr]; omega),
        writeHash_getMem_ne s1 ans a
          (by rw [hs1_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs1_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs1_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs1_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2),
        hmemA a (fun r hr => by simp at hr; rw [hr]; omega), hmem0 a])).conseq (by omega) ?_
  rintro t ans2 c ⟨_, ans, c₁, c₂, ⟨c₁', ⟨rfl, rfl⟩, _, rfl⟩, _, ⟨htpc, h14, h15, h16, hhout, h22, h24, h25,
    hregs, hmem, hst2, hcy2⟩, _, rfl⟩ _
  refine ⟨htpc, h14, h15, h16, hhout, h22, h24, h25, hregs, hmem, ?_, ?_⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, blocks_wirePrfHt, ORACLE_QUERY_RISCV_CYCLES]; omega

end ShrincsGolfCandidate.Bgs4.Machine.SignBuildTree
