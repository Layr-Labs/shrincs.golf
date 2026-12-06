import ShrincsGolfCandidate.Cubic3S.Scheme
import ShrincsGolfCandidate.Cubic3S.Machine.KeygenTree

/-!
# `Cubic3S` Keygen End-to-End Machine Refinement (`KeygenProof.lean`)

Connects `KeygenTree.kgStart_spec` to `Scheme.keygenIdeal` and `Submission.run submission .keygen sk`:
1. `kgIdealLocal_eq_keygenIdeal`: exact `OracleComp` equality between `kgIdealLocal (skSeedOf sk)` and
   `Scheme.keygenIdeal sk` (query-for-query identical!).
2. `keygen_execSim`: `ExecSim` between `Riscv.execute keygenImage CYCLE_LIMIT (initialState submission .keygen sk)`
   and `Scheme.keygenIdeal sk`, with:
   - `e.exit = .success`
   - `some (readOutput cubicSizes layout .keygen e.state) = pkOpt`
   - `e.compressions = KEYGEN_BLOCKS` (`395,135`)
   - `e.cycles ≤ CYCLE_LIMIT`
3. `keygen_run_eq_eval`: exact `evalWithAnswerFn` output & compression equivalence.
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.KeygenProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Scheme
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.LeafOps
open ShrincsGolfCandidate.Cubic3S.Machine.RunChain
open ShrincsGolfCandidate.Cubic3S.Machine.KeygenLeaf
open ShrincsGolfCandidate.Cubic3S.Machine.KeygenTree

/-! ============================================================================
    SECTION 1: Exact `OracleComp` Equality `kgIdealLocal = keygenIdeal`
    ============================================================================ -/

private theorem kgWotsPrfQuery_eq (leaf pair : Nat) (skSeed : BitVec 128) :
    kgWotsPrfQuery leaf pair skSeed = wireWotsPrf 3 0 leaf pair skSeed := by
  unfold kgWotsPrfQuery wireWotsPrf TAG_WOTS_PRF
  apply mkQuery_congr; intro k _
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

private theorem seedNode_eq_zeroExtend (x : BitVec 128) :
    x.zeroExtend 129 = seedNode x := by
  apply BitVec.eq_of_toNat_eq
  rw [seedNode_toNat]
  change (BitVec.setWidth 129 x).toNat = x.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]

private theorem kgWotsPkQuery_eq (leaf : Nat) (eps : List Node) :
    kgWotsPkQuery leaf eps = wireWotsPk 3 0 leaf eps := by
  unfold kgWotsPkQuery wireWotsPk TAG_WOTS_PK kgNodesHiMask nodesHiMask
  apply mkQuery_congr; intro k _
  split_ifs <;> rfl

private theorem kgPadLeafQuery_eq (leaf : Nat) (s0 s1 : BitVec 128) :
    kgPadLeafQuery leaf s0 s1 = wirePadLeaf leaf s0 s1 := by
  unfold kgPadLeafQuery wirePadLeaf TAG_WOTS_PK
  apply mkQuery_congr; intro k _
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

private theorem kgHtNodeQuery_eq (h node : Nat) (lt rt : Node) :
    kgHtNodeQuery h node lt rt = wireHtNode 3 0 h node lt rt := by
  unfold kgHtNodeQuery pairQuery wireHtNode TAG_HT_NODE
  apply mkQuery_congr; intro k _
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

private theorem chainComp_eq_wotsChainM (leaf ci : Nat) :
    ∀ steps start nd,
      chainComp (7 + 3 * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24) 0 1 start steps nd =
      wotsChainM 3 0 leaf ci start steps nd := by
  intro steps
  induction steps with
  | zero => intro _ _; rfl
  | succ steps ih =>
    intro start nd
    unfold chainComp wotsChainM
    dsimp only
    have hq : (LeafOps.mkQuery 1 (by decide) fun j =>
        match j with
        | 0 => BitVec.ofNat 64 (7 + 3 * 2 ^ 8 + leaf * 2 ^ 12 + ci * 2 ^ 24 + start * 2 ^ 32 + nodeHiBit nd * 2 ^ 40)
        | 1 => BitVec.ofNat 64 0
        | 2 => nodeLo0 nd
        | 3 => nodeLo1 nd
        | _ => 0) = wireWotsChain 3 0 leaf ci start nd := by
      unfold wireWotsChain TAG_WOTS_CH
      apply mkQuery_congr; intro k _
      match k with
      | 0 | 1 | 2 | 3 | _ + 4 => rfl
    exact congr (congrArg Bind.bind (congrArg qQuery hq)) (by
      funext ans
      have hred : (if start < 1 then step1NodeOf ans else chainNodeOf ans) = wotsChainRed start ans := by
        unfold wotsChainRed
        by_cases h0 : start = 0
        · subst h0; simp
        · have h1 : ¬ (start < 1) := by omega
          simp [h0, h1]
      rw [hred]
      exact ih (start + 1) _)

private theorem kgChainSteps_eq (ci : Nat) : kgChainSteps ci = htBase 3 ci - 1 := by
  unfold kgChainSteps htBase htWLo htLHi
  simp only
  split_ifs <;> omega

private theorem kgWotsChains_eq (skSeed : BitVec 128) (leaf : Nat) :
    ∀ rem ci cached eps,
      (do let r ← kgWotsChains skSeed leaf rem ci cached eps; pure (r, ([] : List Node))) =
      wotsLeafChainsGo skSeed 3 0 leaf none false rem ci cached eps [] := by
  intro rem
  induction rem with
  | zero => intro _ _ _; simp [kgWotsChains, wotsLeafChainsGo]
  | succ rem ih =>
    intro ci cached eps
    simp only [kgWotsChains, wotsLeafChainsGo]
    by_cases hpar : ci % 2 = 0
    · simp only [hpar, ↓reduceIte, bind_assoc, pure_bind]
      rw [kgWotsPrfQuery_eq]
      change (qQuery _ >>= _) = (qQuery _ >>= _)
      congr 1; funext ans
      rw [seedNode_eq_zeroExtend, kgChainSteps_eq, chainComp_eq_wotsChainM]
      congr 1; funext top
      exact ih (ci + 1) (ans.extractLsb' 128 128) (top :: eps)
    · simp only [hpar, ↓reduceIte, bind_assoc, pure_bind]
      rw [seedNode_eq_zeroExtend, kgChainSteps_eq, chainComp_eq_wotsChainM]
      congr 1; funext top
      exact ih (ci + 1) cached (top :: eps)

private theorem kgBuildLeaf_eq (skSeed : BitVec 128) (leaf : Nat) :
    (do let nd ← kgBuildLeaf skSeed leaf; pure (nd, ([] : List Node))) =
    htBuildLeafM skSeed 3 0 leaf none false := by
  unfold kgBuildLeaf htBuildLeafM
  rw [← kgWotsChains_eq]
  simp only [bind_assoc, pure_bind]
  congr 1

private theorem kgPadLeaf_eq (skSeed : BitVec 128) (leaf : Nat) :
    kgPadLeaf skSeed leaf = padLeafM skSeed leaf := by
  unfold kgPadLeaf padLeafM
  rw [kgWotsPrfQuery_eq]
  change (qQuery _ >>= _) = (qQuery _ >>= _)
  congr 1

private theorem kgSubtree_eq_htSubtreeM (skSeed : BitVec 128) :
    ∀ h base,
      (do let (nd, raw) ← kgSubtree skSeed h base; pure (nd, raw, ([] : List Node), ([] : List Node))) =
      htSubtreeM skSeed 3 0 none none h base := by
  intro h
  induction h with
  | zero =>
    intro base
    simp only [kgSubtree, htSubtreeM, htN, true_and]
    by_cases hpad : 480 ≤ base
    · simp only [hpad, ↓reduceIte, bind_assoc, pure_bind, kgPadLeaf_eq]
    · simp only [hpad, ↓reduceIte, bind_assoc, pure_bind]
      have hb := kgBuildLeaf_eq skSeed base
      have hmap : (do let nd ← kgBuildLeaf skSeed base; pure (nd, (0 : BitVec 256), ([] : List Node), ([] : List Node))) =
                  (do let p ← (do let nd ← kgBuildLeaf skSeed base; pure (nd, ([] : List Node)));
                      pure (p.1, (0 : BitVec 256), ([] : List Node), p.2)) := by
        simp
      rw [hmap, hb]
      congr 1
  | succ h ih =>
    intro base
    simp only [kgSubtree, htSubtreeM, bind_assoc, pure_bind]
    have hl : (do let pL ← kgSubtree skSeed h (2 * base)
                  let pR ← kgSubtree skSeed h (2 * base + 1)
                  let ans ← qQuery (kgHtNodeQuery h base pL.1 pR.1)
                  pure (merkleNodeOf ans, ans, ([] : List Node), ([] : List Node))) =
              (do let tL ← (do let (nd, raw) ← kgSubtree skSeed h (2 * base); pure (nd, raw, ([] : List Node), ([] : List Node)))
                  let tR ← (do let (nd, raw) ← kgSubtree skSeed h (2 * base + 1); pure (nd, raw, ([] : List Node), ([] : List Node)))
                  let ans ← qQuery (kgHtNodeQuery h base tL.1 tR.1)
                  pure (merkleNodeOf ans, ans, ([] : List Node), ([] : List Node))) := by
      simp
    rw [hl, ih (2 * base), ih (2 * base + 1)]
    congr 1

theorem kgIdealLocal_eq_keygenIdeal (sk : SecretKey) :
    kgIdealLocal (skSeedOf sk) = keygenIdeal sk := by
  unfold kgIdealLocal keygenIdeal
  have hht : htHeight 3 = 9 := rfl
  rw [hht, ← kgSubtree_eq_htSubtreeM (skSeedOf sk) 9 0]
  simp

/-! ============================================================================
    SECTION 2: Initial State & Output Readback Bridges
    ============================================================================ -/

theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]; rfl

private theorem getMem_eq_of_bytes (s : MachineState) (a : Word) (w : Word)
    (hal : a.toNat % 8 = 0) (hbd : a.toNat + 8 < 2 ^ 64)
    (hb : ∀ k < 8, s.getByte (a + BitVec.ofNat 64 k) = w.extractLsb' (8 * k) 8) :
    s.getMem a = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hk : i / 8 < 8 := by omega
  have hm : i % 8 < 8 := Nat.mod_lt i (by decide)
  have h1 := getByte_aligned_eq s a hal 0 (i / 8) hk (by omega)
  have haEq : BitVec.ofNat 64 (a.toNat + (8 * 0 + i / 8)) = a + BitVec.ofNat 64 (i / 8) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  rw [haEq, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h1
  have h2 := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h1.symm.trans (hb (i / 8) hk))
  rw [extractByte_getLsbD, BitVec.getLsbD_extractLsb'] at h2
  simp only [hm, decide_true, Bool.true_and, show i / 8 * 8 + i % 8 = i by omega,
    show 8 * (i / 8) + i % 8 = i by omega] at h2
  exact h2

private theorem initialState_keygen_skSeed (sk : SecretKey) :
    SkSeedAt (initialState submission .keygen sk) (skSeedOf sk) := by
  have hlen : (bytes sk).length = 32 := by simp [bytes]
  have hbyte : ∀ j < 16,
      (initialState submission .keygen sk).getByte (ADDR_SK_SEED + BitVec.ofNat 64 j) =
      (skSeedOf sk).extractLsb' (8 * j) 8 := by
    intro j hj
    unfold initialState inputBuffers
    simp only [List.foldl_cons, List.foldl_nil, MachineState.getByte, MachineState.getMem_setReg]
    change ((Riscv.initialMachine.writeBytesAsWords _ _).writeBytesAsWords ADDR_SK_SEED (bytes sk)).getByte
        (ADDR_SK_SEED + BitVec.ofNat 64 j) = _
    rw [getByte_writeBytesAsWords_eq _ ADDR_SK_SEED (bytes sk) (by decide) (by rw [hlen]; simp [ADDR_SK_SEED]) j (by omega)]
    simp only [bytes, List.getElem?_map, List.getElem?_range (by omega : j < 32),
      Option.map_some, Option.getD_some]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [skSeedOf, BitVec.getLsbD_extractLsb', show 8 * j + i < 128 by omega]
  refine ⟨?_, ?_⟩
  · apply getMem_eq_of_bytes _ ADDR_SK_SEED _ (by decide) (by decide)
    intro k hk
    rw [hbyte k (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', show 8 * k + i < 64 by omega]
  · apply getMem_eq_of_bytes _ (ADDR_SK_SEED + 8#64) _ (by decide) (by decide)
    intro k hk
    have ha : (ADDR_SK_SEED + 8#64) + BitVec.ofNat 64 k = ADDR_SK_SEED + BitVec.ofNat 64 (8 + k) := by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_SK_SEED, BitVec.toNat_add]; omega
    rw [ha, hbyte (8 + k) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', show 8 * k + i < 64 by omega, show 64 + (8 * k + i) = 8 * (8 + k) + i by omega]

private theorem readOutput_keygen_eq (t : MachineState) (pk : PublicKey)
    (h0 : t.getMem ADDR_PK = pk.extractLsb' 0 64)
    (h8 : t.getMem (ADDR_PK + 8#64) = pk.extractLsb' 64 64) :
    readOutput submission.sizes submission.layout .keygen t = pk := by
  change Riscv.readBuffer t 0 16 = pk
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t 0 16 i (by omega)]
  have hj : i / 8 < 16 := by omega
  have hm : i % 8 < 8 := Nat.mod_lt i (by decide)
  by_cases hlo : i < 64
  · have h1 := getByte_aligned_eq t ADDR_PK (by decide) 0 (i / 8) (by omega) (by simp [ADDR_PK]; omega)
    have ha : BitVec.ofNat 64 (ADDR_PK.toNat + (8 * 0 + i / 8)) = BitVec.ofNat 64 (0 + i / 8) := by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_PK]
    rw [ha, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, h0] at h1
    rw [h1, extractByte_getLsbD, BitVec.getLsbD_extractLsb']
    simp [hm, show i / 8 * 8 + i % 8 = i by omega, hlo]
  · have h1 := getByte_aligned_eq t (ADDR_PK + 8#64) (by decide) 0 (i / 8 - 8) (by omega) (by simp [ADDR_PK]; omega)
    have ha : BitVec.ofNat 64 ((ADDR_PK + 8#64).toNat + (8 * 0 + (i / 8 - 8))) = BitVec.ofNat 64 (0 + i / 8) := by
      apply BitVec.eq_of_toNat_eq; simp [ADDR_PK]; omega
    rw [ha, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, h8] at h1
    rw [h1, extractByte_getLsbD, BitVec.getLsbD_extractLsb']
    simp [hm, show 64 + ((i / 8 - 8) * 8 + i % 8) = i by omega, show (i / 8 - 8) * 8 + i % 8 < 64 by omega]

/-! ============================================================================
    SECTION 3: Top-Level `keygen` `ExecSim`, Compression, & Output Theorems
    ============================================================================ -/

theorem instructionCycles_le_four (instr : Instruction) : instructionCycles instr ≤ 4 := by
  cases instr with
  | base b => cases b <;> simp [instructionCycles]
  | word w _ _ _ => cases w <;> simp [instructionCycles]
  | sraiw _ _ _ => simp [instructionCycles]

theorem execute_cycles_le (h : Hash) (image : Image) :
    ∀ fuel s,
      (evalWithAnswerFn h (Riscv.execute image fuel s)).cycles ≤
        4 * fuel + ORACLE_QUERY_RISCV_CYCLES * (evalWithAnswerFn h (Riscv.execute image fuel s)).compressions := by
  intro fuel
  induction fuel with
  | zero => intro s; simp [Riscv.execute]
  | succ n ih =>
    intro s
    unfold Riscv.execute
    cases hf : fetch image s with
    | none => simp
    | some instr =>
      have hc := instructionCycles_le_four instr
      cases instr with
      | base b =>
        cases b with
        | ECALL =>
          simp only
          by_cases h1 : (decide (s.getReg .x5 = 0) && hashArgumentsValid s) = true
          · simp only [h1, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Execution.charge]
            have hq : evalWithAnswerFn h (HashSpec.query (hashInput s)) = h (hashInput s) := rfl
            rw [hq]
            have hrec := ih (writeHash s (h (hashInput s)))
            rw [Nat.mul_add ORACLE_QUERY_RISCV_CYCLES]; omega
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : s.getReg .x5 = 1
            · simp only [h2, ↓reduceIte, evalWithAnswerFn_pure]; omega
            · simp only [h2, ↓reduceIte, evalWithAnswerFn_pure]; omega
        | _ =>
          simp only
          cases hs : ordinaryStep s _ with
          | none => simp; omega
          | some nxt =>
            simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Execution.charge, Nat.zero_add]
            have hrec := ih nxt
            omega
      | word _ _ _ _ | sraiw _ _ _ =>
        simp only
        cases hs : ordinaryStep s _ with
        | none => simp; omega
        | some nxt =>
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Execution.charge, Nat.zero_add]
          have hrec := ih nxt
          omega

theorem execute_fuel_mono (h : Hash) (image : Image) :
    ∀ fuel s,
      (evalWithAnswerFn h (Riscv.execute image fuel s)).exit ≠ .unfinished →
      ∀ fuel', fuel ≤ fuel' →
        evalWithAnswerFn h (Riscv.execute image fuel' s) =
        evalWithAnswerFn h (Riscv.execute image fuel s) := by
  intro fuel
  induction fuel with
  | zero => intro s hne; exact absurd rfl hne
  | succ n ih =>
    intro s hne fuel' hle
    obtain ⟨n', rfl⟩ : ∃ n', fuel' = n' + 1 := ⟨fuel' - 1, by omega⟩
    unfold Riscv.execute at hne ⊢
    cases hf : fetch image s with
    | none => simp
    | some instr =>
      rw [hf] at hne
      cases instr with
      | base b =>
        cases b with
        | ECALL =>
          simp only at hne ⊢
          by_cases h1 : (decide (s.getReg .x5 = 0) && hashArgumentsValid s) = true
          · simp only [h1, ↓reduceIte, evalWithAnswerFn_bind, evalWithAnswerFn_pure, Execution.charge] at hne ⊢
            have hq : evalWithAnswerFn h (HashSpec.query (hashInput s)) = h (hashInput s) := rfl
            rw [hq] at hne ⊢
            rw [ih (writeHash s (h (hashInput s))) hne n' (by omega)]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        | _ =>
          simp only at hne ⊢
          cases hs : ordinaryStep s _ with
          | none => rfl
          | some nxt =>
            rw [hs] at hne
            simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Execution.charge] at hne ⊢
            rw [ih nxt hne n' (by omega)]
      | word _ _ _ _ | sraiw _ _ _ =>
        simp only at hne ⊢
        cases hs : ordinaryStep s _ with
        | none => rfl
        | some nxt =>
          rw [hs] at hne
          simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Execution.charge] at hne ⊢
          rw [ih nxt hne n' (by omega)]

theorem kgSubFuel_9_val : kgSubFuel 9 = 15462200 := rfl

theorem keygen_execSim (sk : SecretKey) (fuel : Nat) (hfuel : kgSubFuel 9 + 41 ≤ fuel) :
    ExecSim
      (fun e pkOpt blks _ =>
        e.exit = .success ∧
        some (readOutput submission.sizes submission.layout .keygen e.state) = pkOpt ∧
        e.compressions = KEYGEN_BLOCKS ∧
        e.compressions = blks)
      (Riscv.execute (submission.image .keygen) fuel (initialState submission .keygen sk))
      (keygenIdeal sk) := by
  change ExecSim _ (Riscv.execute keygenImage fuel (initialState submission .keygen sk)) (keygenIdeal sk)
  rw [← kgIdealLocal_eq_keygenIdeal sk]
  have hpc : (initialState submission .keygen sk).pc = KG_PC_start := by
    unfold initialState inputBuffers
    simp only [List.foldl_cons, List.foldl_nil, MachineState.pc_setReg, pc_writeBytesAsWords]
    rfl
  have hsp : (initialState submission .keygen sk).getReg .x2 = BitVec.ofNat 64 MEMORY_BYTES := by
    unfold initialState submission
    rw [MachineState.getReg_setReg_eq (by decide : Reg.x2 ≠ Reg.x0)]
    rfl
  have hsk : SkSeedAt (initialState submission .keygen sk) (skSeedOf sk) := initialState_keygen_skSeed sk
  have hsim := kgStart_spec (skSeedOf sk) (initialState submission .keygen sk) hpc hsp hsk
  have hexec := hsim fuel (by omega) pure
    (fun e pkOpt blks _ =>
      e.exit = .success ∧
      some (readOutput submission.sizes submission.layout .keygen e.state) = pkOpt ∧
      e.compressions = KEYGEN_BLOCKS ∧
      e.compressions = blks)
    (fun t pkOpt c ⟨hf, h5, h10, hsome, hpk, hblk⟩ hst => by
      have hrem : ∃ rem, fuel - c.steps = rem + 1 := ⟨fuel - c.steps - 1, by omega⟩
      rcases hrem with ⟨rem, hremEq⟩
      rw [hremEq, execute_halt rem hf h5]
      refine .pure ?_
      simp only [Execution.charge, h10, Nat.add_zero]
      have hpkEq : some (readOutput submission.sizes submission.layout .keygen t) = pkOpt := by
        cases pkOpt with
        | none => simp at hsome
        | some pk =>
          have hmem := hpk pk rfl
          exact congrArg some (readOutput_keygen_eq t pk hmem.1 hmem.2)
      exact ⟨rfl, hpkEq, by rw [hblk]; rfl, trivial⟩)
  change ExecSim _ (Riscv.execute keygenImage fuel (initialState submission .keygen sk)) (kgIdealLocal (skSeedOf sk))
  rw [← bind_pure (kgIdealLocal (skSeedOf sk))]
  exact hexec

private theorem keygen_cycles_lt_aux (h : Hash) (sk : SecretKey) (fuel lim : Nat)
    (hf1 : kgSubFuel 9 + 41 ≤ fuel) (hf2 : fuel ≤ lim)
    (hbd : 4 * fuel + ORACLE_QUERY_RISCV_CYCLES * KEYGEN_BLOCKS < lim) :
    (evalWithAnswerFn h (Riscv.execute (submission.image .keygen) lim (initialState submission .keygen sk))).cycles < lim := by
  have hshort := (keygen_execSim sk fuel hf1).eval h
  have hne : (evalWithAnswerFn h (Riscv.execute (submission.image .keygen) fuel
      (initialState submission .keygen sk))).exit ≠ .unfinished := by
    rw [hshort.1]; decide
  have heq := execute_fuel_mono h (submission.image .keygen) fuel
    (initialState submission .keygen sk) hne lim hf2
  have hle := execute_cycles_le h (submission.image .keygen) fuel
    (initialState submission .keygen sk)
  rw [heq]
  have hblk : (evalWithAnswerFn h (Riscv.execute (submission.image .keygen) fuel
      (initialState submission .keygen sk))).compressions = KEYGEN_BLOCKS := hshort.2.2.1
  rw [hblk] at hle
  omega

theorem run_eval_fields (h : Hash) (sub : Submission) (p : Program) (inp : Input sub.sizes p) :
    let e := evalWithAnswerFn h (Riscv.execute (sub.image p) CYCLE_LIMIT (initialState sub p inp))
    (evalWithAnswerFn h (sub.run p inp)).output =
      (if e.exit = .success then some (readOutput sub.sizes sub.layout p e.state) else none) ∧
    (evalWithAnswerFn h (sub.run p inp)).compressions = e.compressions ∧
    (evalWithAnswerFn h (sub.run p inp)).cycles = e.cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact ⟨rfl, rfl, rfl⟩

theorem keygen_cycles_lt (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).cycles < CYCLE_LIMIT := by
  rw [(run_eval_fields h submission .keygen sk).2.2]
  exact keygen_cycles_lt_aux h sk (kgSubFuel 9 + 41) CYCLE_LIMIT le_rfl
    (by rw [kgSubFuel_9_val]; unfold CYCLE_LIMIT; omega)
    (by rw [kgSubFuel_9_val]; unfold ORACLE_QUERY_RISCV_CYCLES KEYGEN_BLOCKS CYCLE_LIMIT; omega)

end ShrincsGolfCandidate.Cubic3S.Machine.KeygenProof
