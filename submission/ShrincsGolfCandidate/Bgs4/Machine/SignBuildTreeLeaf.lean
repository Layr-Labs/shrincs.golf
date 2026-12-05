import ShrincsGolfCandidate.Bgs4.Machine.SignBuildTreeDefs

/-!
# `S = 2,899 B` `ht_build_tree`: HT leaf computation (`BuildTreeLeaf`)

Part 2 of the port of the Wave D `Machine/SignBuildTree.lean`: `rel 10..151 → 152` (`hbt_climb`) against
`Scheme.leafM` for a present leaf (`leaf < htN layer`, read from `HT_PARAMS[layer].N`), and the zero leaf
(`htN layer ≤ leaf`, `hbt_zero_leaf`). All lemmas here are for the non-`skip_top` paths: on the target leaf
they assume `layer ≠ 3` (`hns`), which is what makes `beq s1, 3` at `rel 85` and `rel 110` fall through.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignBuildTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.SignBase
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable (calls)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem htN_le_1024 (layer : Nat) : htN layer ≤ 1024 := by
  match layer with | 0 | 1 | 2 => decide | _ + 3 => simp [htN]

theorem bv_layer_ne_3 {layer : Nat} (hl : layer < 16) (h : layer ≠ 3) : BitVec.ofNat 64 layer ≠ 3#64 := by
  intro heq; have h1 := congrArg BitVec.toNat heq
  rw [bv_ofNat_toNat_small (by omega)] at h1
  have h3 : (3#64 : Word).toNat = 3 := rfl
  rw [h3] at h1; exact h h1

theorem hbtPrfStep_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (skSeed : BitVec 128) (layer tree leaf pair : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hp : pair < 16)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 18))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64) :
    SimRun image s (hQuery (wirePrfHt layer tree leaf pair skSeed)) 38
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 60) ∧
        t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
        t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
        cost = ⟨38, 167, 1, 1⟩) := by
  have hsubPar := lay.seg0_sub 18 2 (by decide)
  have hsubPre := lay.seg0_sub 20 24 (by decide)
  have hsubPost := lay.seg0_sub 45 11 (by decide)
  have hstPar := symRun_reloc hbtSymChainPar hbtIndepChainPar hsubPar s hpc trivial
  set s1 := hbtSymChainPar.res.st.toState s (hbtSymChainPar.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
  have heven : (BitVec.ofNat 64 (2 * pair) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]
    change (2 * pair &&& 1) = 0; rw [Nat.and_one_is_mod]; omega
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 20) := by
    simp only [s1, SymState.toState_pc, hbtSymChainPar.res, E.eval, CmpOp.eval, BinOp.eval,
      hs8, heven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base 18 2
  have hregsPar : RegsPreserved [.x5] s s1 := SymState.regsPreserved hbtPresChainPar s _
  have hmemPar : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilChainPar s _
  have hoblPre : hbtSymPrfPre.res.obligs s1 := by
    simp [Result.obligs, hbtSymPrfPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstPre := symRun_reloc hbtSymPrfPre hbtIndepPrfPre hsubPre s1 hpc1 hoblPre
  set s2 := hbtSymPrfPre.res.st.toState s1 (hbtSymPrfPre.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 20) - 0x1000#64))
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 44) := by
    simp only [s2, SymState.toState_pc, hbtSymPrfPre.res, E.eval]
    exact bv_reloc_idx base 20 24
  have hregsPre : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s1 s2 :=
    SymState.regsPreserved hbtPresPrfPre s1 _
  have hmemPre : MemEqOutside [(0x1000, 0x1040)] s1 s2 := by
    apply SymState.memEqOutside s1 _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [hbtSymPrfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hfEc : fetch image s2 = some (.base .ECALL) := by
    rw [lay.fetch_seg0 44 _ (by decide) hbtSeg0_44 s2 hpc2, decode_ecall]
  have hs2_5 : s2.getReg .x5 = 0#64 := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval]
  have hs2_10 : s2.getReg .x10 = ADDR_HBUF := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval]
  have hs2_12 : s2.getReg .x12 = ADDR_HOUT := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hval : hashArgumentsValid s2 = true :=
    hashArgumentsValid_of s2 ADDR_HBUF ADDR_HOUT 1 hs2_10 hs2_11 hs2_12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 layer := by rw [hregsPar .x9 (by decide), hs1]
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 tree := by rw [hregsPar .x18 (by decide), hs2]
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hregsPar .x22 (by decide), hs6]
  have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 (2 * pair) := by rw [hregsPar .x24 (by decide), hs8]
  have hq : hashInput s2 = wirePrfHt layer tree leaf pair skSeed := by
    rw [hashInput_eq_mkQuery s2 ADDR_HBUF 1 le_rfl hs2_10 hs2_11 (by decide) (by decide)]
    unfold wirePrfHt wirePrf
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs1_9, hs1_22, hs1_24]
      rw [show (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)) = 0x1000#64 by decide]
      simp only [show (0x1000#64 : Word) ≠ 0x1038#64 by decide, show (0x1000#64 : Word) ≠ 0x1030#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1028#64 by decide, show (0x1000#64 : Word) ≠ 0x1020#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1018#64 by decide, show (0x1000#64 : Word) ≠ 0x1010#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
      have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
      have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
      rw [hsh1, hsh12, hsh16, hsh28, bv_ofNat_shr (by omega), show 2 * pair / 2 ^ 1 = pair by omega]
      exact packHdr0_prfHt layer leaf pair hl hlf (by omega)
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hs1_18]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hmemPar, hsk0]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hmemPar, hsk1]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
  have hPreHash := SimRun.steps_then (Steps.of_eq (hstPar.trans hstPre) rfl rfl : Steps image s 26 26 s2)
    (SimRun.of_hash hfEc hs2_5 hval hq)
  rw [← bind_pure (hQuery (wirePrfHt layer tree leaf pair skSeed))]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 11)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = base + BitVec.ofNat 64 (4 * 60) ∧
      t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
      t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
      t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
      t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
      c₂ = ⟨11, 11, 0, 0⟩)
    hPreHash (fun sHash ans _ ⟨_, ⟨hsH_eq, _⟩, _, _⟩ _ => by
      subst hsH_eq
      have hpcH : (writeHash s2 ans).pc = base + BitVec.ofNat 64 (4 * 45) := by
        rw [writeHash_pc, hpc2, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 44) + 4#64 = BitVec.ofNat 64 (4 * 45) by decide]
      have hoblPost : hbtSymPrfPost.res.obligs (writeHash s2 ans) := by
        simp [Result.obligs, hbtSymPrfPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      have hstPost : Steps image (writeHash s2 ans) 11 11 _ :=
        Steps.of_eq (symRun_reloc hbtSymPrfPost hbtIndepPrfPost hsubPost (writeHash s2 ans) hpcH hoblPost) rfl rfl
      have hw := writeHash_getMem_words s2 ans
      rw [hs2_12] at hw
      refine (SimRun.of_steps_val ans hstPost).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      set pcPost := hbtSymPrfPost.res.pc.eval (writeHash s2 ans) + (base + BitVec.ofNat 64 (4 * 45) - 0x1000#64)
      have hregsPost : RegsPreserved [.x6, .x7, .x14, .x15, .x28] (writeHash s2 ans) (hbtSymPrfPost.res.st.toState (writeHash s2 ans) pcPost) :=
        SymState.regsPreserved hbtPresPrfPost (writeHash s2 ans) pcPost
      have hmemPost : MemEqOutside [(0x2a00, 0x2a10)] (writeHash s2 ans) (hbtSymPrfPost.res.st.toState (writeHash s2 ans) pcPost) := by
        apply SymState.memEqOutside (writeHash s2 ans) pcPost
        intro kv hkv a ha
        have h1 := ha (0x2a00, 0x2a10) (by simp)
        simp only [hbtSymPrfPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;>
          (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
      refine ⟨ha', ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simp only [SymState.toState_pc, hbtSymPrfPost.res, E.eval]; exact bv_reloc_idx base 45 15
      · simp only [SymState.toState_getReg, hbtSymPrfPost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hw.1, nodeLo0_seedNode_lo]
      · simp only [SymState.toState_getReg, hbtSymPrfPost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hw.2.1, nodeLo1_seedNode_lo]
      · simp only [SymState.toState_getMem, hbtSymPrfPost.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_ODD_SEED]
        have hne : (0x2a00#64 : Word) ≠ 0x2a08#64 := by decide
        simp only [hne, ↓reduceIte]
        rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by decide, hw.2.2.1, nodeLo0_seedNode_hi]
      · simp only [SymState.toState_getMem, hbtSymPrfPost.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_ODD_SEED,
          show (0x2a00#64 + 8#64 : Word) = 0x2a08#64 by decide, ↓reduceIte]
        rw [show (0x1218#64 : Word) = ADDR_HOUT + 24#64 by decide, hw.2.2.2, nodeLo1_seedNode_hi]
      · exact (((hregsPar.mono (by decide)).trans (hregsPre.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (writeHash_regsPreserved _ s2 ans) (fun _ h => h) (fun _ h => h)).trans (hregsPost.mono (by decide)) (fun _ h => h) (fun _ h => h)
      · intro a ha
        have ha1 := ha (0x1000, 0x1040) (by simp)
        have ha2 := ha (0x1200, 0x1220) (by simp)
        have ha3 := ha (0x2a00, 0x2a10) (by simp)
        rw [hmemPost a (fun r hr => by simp at hr; rwa [hr]),
          writeHash_getMem_ne s2 ans a
            (by rw [hs2_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
            (by rw [hs2_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
            (by rw [hs2_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
            (by rw [hs2_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2),
          hmemPre a (fun r hr => by simp at hr; rwa [hr]), hmemPar a])).conseq (m₂ := 38) (by omega) ?_
  rintro t ans cost ⟨_, _, c₁, c₂, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, hpc', h14, h15, ho0, ho1, hr, hm, rfl⟩, _, rfl⟩ _
  exact ⟨hpc', h14, h15, ho0, ho1, hr, hm,
    by simp [ExecCost.add, blocks_wirePrfHt, ORACLE_QUERY_RISCV_CYCLES]⟩

theorem hbtOddSeedStep_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (pair : Nat) (hp : pair < 16)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 18))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair + 1)) :
    ∃ t : MachineState,
      Steps image s 6 6 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 60) ∧
      t.getReg .x14 = s.getMem ADDR_ODD_SEED ∧
      t.getReg .x15 = s.getMem (ADDR_ODD_SEED + 8#64) ∧
      RegsPreserved [.x5, .x6, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubPar := lay.seg0_sub 18 2 (by decide)
  have hsubOdd := lay.seg0_sub 56 4 (by decide)
  have hstPar := symRun_reloc hbtSymChainPar hbtIndepChainPar hsubPar s hpc trivial
  set s1 := hbtSymChainPar.res.st.toState s (hbtSymChainPar.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
  have hodd : (BitVec.ofNat 64 (2 * pair + 1) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]
    change (2 * pair + 1 &&& 1) = 1; rw [Nat.and_one_is_mod]; omega
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 56) := by
    simp only [s1, SymState.toState_pc, hbtSymChainPar.res, E.eval, CmpOp.eval, BinOp.eval,
      hs8, hodd, show (1#64 != 0#64) = true by decide, ↓reduceIte]
    exact bv_reloc_idx base 18 38
  have hregsPar : RegsPreserved [.x5] s s1 := SymState.regsPreserved hbtPresChainPar s _
  have hmemPar : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilChainPar s _
  have hoblOdd : hbtSymOddSeed.res.obligs s1 := by
    simp [Result.obligs, hbtSymOddSeed.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstOdd := symRun_reloc hbtSymOddSeed hbtIndepOddSeed hsubOdd s1 hpc1 hoblOdd
  refine ⟨_, Steps.of_eq (hstPar.trans hstOdd) rfl rfl, ?_, ?_, ?_,
    hregsPar.trans (SymState.regsPreserved hbtPresOddSeed s1 _) (by decide) (by decide),
    fun a => (SymState.memEq_of_nil hbtMemNilOddSeed s1 _ a).trans (hmemPar a)⟩
  · simp only [SymState.toState_pc, hbtSymOddSeed.res, E.eval]; exact bv_reloc_idx base 56 4
  · simp only [SymState.toState_getReg, hbtSymOddSeed.res, RegFile.get, E.eval, BinOp.eval]
    rw [hmemPar, show (0x2a00#64 : Word) = ADDR_ODD_SEED from rfl]
  · simp only [SymState.toState_getReg, hbtSymOddSeed.res, RegFile.get, E.eval, BinOp.eval]
    rw [hmemPar, show (0x2a08#64 : Word) = ADDR_ODD_SEED + 8#64 by decide]


/-- `run_chain`'s exact cost, as bounds. -/
theorem runChain_bounds (thr start n : Nat) (c : ExecCost)
    (hc : c = if n = 0 then ⟨2, 2, 0, 0⟩ else
      ((ExecCost.mk 13 13 0 0).add (rcLoopCost thr start n)).add ⟨1, 1, 0, 0⟩) :
    c.steps ≤ 14 + 26 * n ∧ c.cycles ≤ 14 + 158 * n := by
  subst hc; exact ⟨(runChain_cost_le thr start n).1, (runChain_cost_le thr start n).2.1⟩

/-- HT `F` chain with `thr = 1` is `Scheme.chainM`. -/
theorem chainWireM_F (layer tree leaf ci start n : Nat) (nd : Node) :
    chainWireM KIND_F_HT layer tree leaf ci 1 start n nd = chainM layer tree leaf ci start n nd :=
  chainWireM_eq_chainM_ht layer tree leaf ci n start nd

/-- Execute one WOTS chain body (`rel 54..89` → `rel 90`) lockstep-simulating `chainWithSave`.
    On the target leaf the mid node goes to `NARR[chainIdxNat layer ob s1 ci]`. -/
theorem hbtChainBody_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (layer tree leaf ci maxStep ob s1 : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (sd : Node) (sp : Word)
    (hl : layer < 16) (hlf : leaf < 4096) (hci : ci < 24) (hms : maxStep ≤ 79)
    (htl_lt : ∀ x, targetLeaf = some x → x < 4096)
    (hns : targetLeaf = some leaf → layer ≠ 3)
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
    SimRun image s
      (chainWithSave layer tree leaf ci maxStep (leafSaveV targetLeaf saveV leaf) sd) 2200
      (fun t res cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 98) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]) s t ∧
        HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 8, sp.toNat)] s t ∧
        NarrEqExcept (fun j => targetLeaf = some leaf ∧ j = chainIdxNat layer ob s1 ci) s t ∧
        (targetLeaf = some leaf → ∃ mid, res.2 = some mid ∧ NarrAt t (chainIdxNat layer ob s1 ci) mid) ∧
        (targetLeaf ≠ some leaf → res.2 = none) ∧
        cost.steps ≤ 2200 ∧ cost.cycles ≤ 12700) := by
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
  by_cases hhit : targetLeaf = some leaf
  · -- SAVE PATH: `targetLeaf = some leaf`
    obtain ⟨hidx, hob32, hs132, hctrs, vf, hvf_eq, hvle, hdig⟩ := hsave hhit
    rw [leafSaveV_hit hhit hvf_eq]; unfold chainWithSave; dsimp only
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
    refine (SimRun.bind (m₂ := 42 + 26 * v)
      (P₂ := fun _ _ c1 t (res : Node × Option Node) c2 =>
        t.pc = base + BitVec.ofNat 64 (4 * 98) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]) s t ∧
        HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 8, sp.toNat)] s t ∧
        NarrEqExcept (fun j => targetLeaf = some leaf ∧ j = idx) s t ∧
        (targetLeaf = some leaf → ∃ mid, res.2 = some mid ∧ NarrAt t idx mid) ∧
        (targetLeaf ≠ some leaf → res.2 = none) ∧
        c1.steps + c2.steps ≤ 2200 ∧ c1.cycles + c2.cycles ≤ 12700)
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
      -- `skip_top` test (`rel 84..85`): `layer ≠ 3` on the target leaf, so `beq s1, 3` falls through
      have hsubSK := lay.seg2_sub 0 2 (by decide)
      have hstSK : Steps image u4 2 2 _ :=
        Steps.of_eq (symRun_reloc hbtSymSkipChk hbtIndepSkipChk hsubSK u4 hu4_pc' trivial) rfl rfl
      set u4s := hbtSymSkipChk.res.st.toState u4 (hbtSymSkipChk.res.pc.eval u4 + (base + BitVec.ofNat 64 (4 * 84) - 0x1000#64))
      have hne_l3 : BitVec.ofNat 64 layer ≠ 3#64 := bv_layer_ne_3 hl (hns hhit)
      have hpc_u4s : u4s.pc = base + BitVec.ofNat 64 (4 * 86) := by
        simp only [u4s, SymState.toState_pc, hbtSymSkipChk.res, E.eval, CmpOp.eval,
          hregs_0_u4 .x9 (by decide), hs1, beq_false_of_ne hne_l3, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 84 2
      have hregsSK : RegsPreserved [.x5] u4 u4s := SymState.regsPreserved hbtPresSkipChk u4 _
      have hmemSK : ∀ a, u4s.getMem a = u4.getMem a := SymState.memEq_of_nil hbtMemNilSkipChk u4 _
      have hsubSM0 := lay.seg2_sub 2 3 (by decide)
      have hstSM0 : Steps image u4s 3 3 _ :=
        Steps.of_eq (symRun_reloc hbtSymSaveMid0 hbtIndepSaveMid0 hsubSM0 u4s hpc_u4s trivial) rfl rfl
      set u5 := hbtSymSaveMid0.res.st.toState u4s (hbtSymSaveMid0.res.pc.eval u4s + (base + BitVec.ofNat 64 (4 * 86) - 0x1000#64))
      have hpc_u5 : u5.pc = base + BitVec.ofNat 64 (4 * 89) := by
        simp only [u5, SymState.toState_pc, hbtSymSaveMid0.res, E.eval]; exact bv_reloc_idx base 86 3
      have hregsSM0 : RegsPreserved [.x5] u4 u5 :=
        hregsSK.trans (SymState.regsPreserved hbtPresSaveMid0 u4s _) (fun _ h => h) (fun _ h => h)
      have hmemSM0 : ∀ a, u5.getMem a = u4.getMem a := fun a =>
        (SymState.memEq_of_nil hbtMemNilSaveMid0 u4s _ a).trans (hmemSK a)
      have hu5_t0 : u5.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
        simp only [u5, SymState.toState_getReg, hbtSymSaveMid0.res, RegFile.get, E.eval, BinOp.eval,
          hregsSK .x24 (by decide), hregs_0_u4 .x24 (by decide), hs8, ADDR_DIGITS]
        exact BitVec.add_comm _ _
      have hflbu2 : fetch image u5 = some (.base (.LBU .x13 .x5 0#12)) := by
        rw [CodeAt.fetch_at lay.hSeg2 5 _ hbtSeg2_5 u5 (by rw [hpc_u5, BitVec.add_assoc, bv_ofNat_add]),
          decode_lbu_x13_x5_0]
      have hdig_addr2 : u5.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
        rw [hu5_t0]; simp [signExtend12]
      have hv_lbu2 : accessValid (u5.getReg .x5 + signExtend12 0#12) 1 = true := by
        rw [hdig_addr2]; simpa [hdig_addr] using hv_lbu1
      have hstLbu2 := Steps.of_lbu hflbu2 hv_lbu2
      set u6 := (u5.setReg .x13 ((u5.getByte (u5.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u5.pc + 4#64)
      have hpc_u6 : u6.pc = base + BitVec.ofNat 64 (4 * 90) := by
        change u5.pc + 4#64 = _; rw [hpc_u5, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 89) + 4#64 = BitVec.ofNat 64 (4 * 90) by decide]
      have hdig_u5 : u5.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
        unfold MachineState.getByte
        set a := ADDR_DIGITS + BitVec.ofNat 64 ci
        have ha : a.toNat = 0x1300 + ci := by simp only [a, ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hal : (alignToDword a).toNat = (0x1300 + ci) / 8 * 8 := by rw [alignToDword_toNat, ha]; omega
        rw [hmemSM0, hhigh_0_u4 (alignToDword a) (by omega) (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> omega)]
      have hu6_a3 : u6.getReg .x13 = BitVec.ofNat 64 v := by
        dsimp only [u6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hdig_addr2, hdig_u5]
        apply BitVec.eq_of_toNat_eq
        rw [bv_zeroExtend8_toNat, hdig, bv_ofNat_toNat_small (by omega)]
      have hregs_u5_u6 : RegsPreserved [.x13] u5 u6 :=
        (setReg_regsPreserved (by decide) u5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hsubSM1 := lay.seg2_sub 6 3 (by decide)
      have hu6_x2 : u6.getReg .x2 = sp - 48#64 := by
        rw [hregs_u5_u6 .x2 (by decide), hregsSM0 .x2 (by decide), hregs_0_u4 .x2 (by decide), hsp]
      have hoblSM1 : hbtSymSaveMid1.res.obligs u6 := by
        simp only [Result.obligs, hbtSymSaveMid1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu6_x2, hsp40_eq]
        exact accessValid_of_nat _ 8 (by rw [hsp8_nat]; omega) (by rw [hsp8_nat]; omega)
      have hstSM1 : Steps image u6 3 3 _ :=
        Steps.of_eq (symRun_reloc hbtSymSaveMid1 hbtIndepSaveMid1 hsubSM1 u6 hpc_u6 hoblSM1) rfl rfl
      set u7 := hbtSymSaveMid1.res.st.toState u6 (hbtSymSaveMid1.res.pc.eval u6 + (base + BitVec.ofNat 64 (4 * 90) - 0x1000#64))
      have hpc_u7 : u7.pc = base + BitVec.ofNat 64 (4 * 93) := by
        simp only [u7, SymState.toState_pc, hbtSymSaveMid1.res, E.eval]; exact bv_reloc_idx base 90 3
      have hregsSM1 : RegsPreserved [.x10, .x11, .x12] u6 u7 := SymState.regsPreserved hbtPresSaveMid1 u6 _
      have hmemSM1 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil hbtMemNilSaveMid1 u6 _
      have hu6_sp40 : u6.getMem (sp - 8#64) = packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
        dsimp only [u6]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSM0]
        rw [hmem_u1_u4 (sp - 8#64) (by rw [hsp8_nat]; unfold N_NARR at hidx; omega)]
        rw [hmemRC1 (sp - 8#64) (fun r hr => by
          right; rw [hsp8_nat]; simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> omega)]
        change s4.getMem (sp - 8#64) = _
        rw [SymState.memEq_of_nil hbtMemNilSavePre1 s3 _]
        dsimp only [s3]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs2_sp40]
      have hstCall2 := lay.hCallRC2 u7 hpc_u7
      set u8 := (u7.setReg .x1 (base + BitVec.ofNat 64 (4 * 94))).setPC rcBase
      have hregs_u7_u8 : RegsPreserved [.x1] u7 u8 :=
        (setReg_regsPreserved (by decide) u7 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hregs_u4_u8 : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13] u4 u8 :=
        (((hregsSM0.mono (by decide)).trans (hregs_u5_u6.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsSM1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregs_u7_u8.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hmem_u4_u8 : ∀ a, u8.getMem a = u4.getMem a := fun a => by
        dsimp only [u8]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSM1 a]
        dsimp only [u6]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSM0 a]
      have hst_u1_u8 : Steps image u1 (kci + 18) (kci + 18) u8 :=
        Steps.of_eq (((((((hstCI.trans hstCallWsn).trans hstWsn).trans hstSK).trans hstSM0).trans hstLbu2).trans hstSM1).trans hstCall2)
          (by omega) (by omega)
      have hrc2_raw := runChain_spec lay.hRunChain KIND_F_HT layer tree leaf ci 1 pre v mid
        (by decide) hl hlf (by omega) (by decide) (by omega) u8 rfl
        (by rw [hregs_u7_u8 .x10 (by decide)]
            simp only [u7, SymState.toState_getReg, hbtSymSaveMid1.res, RegFile.get, E.eval, BinOp.eval,
              hu6_x2, hsp40_eq, hu6_sp40])
        (by rw [hregs_u7_u8 .x11 (by decide)]
            simp only [u7, SymState.toState_getReg, hbtSymSaveMid1.res, RegFile.get, E.eval,
              hregs_u5_u6 .x18 (by decide), hregsSM0 .x18 (by decide), hregs_0_u4 .x18 (by decide), hs2])
        (by rw [hregs_u7_u8 .x12 (by decide)]
            simp only [u7, SymState.toState_getReg, hbtSymSaveMid1.res, RegFile.get, E.eval, BinOp.eval,
              hu6_a3, hregs_u5_u6 .x27 (by decide), hregsSM0 .x27 (by decide), hregs_0_u4 .x27 (by decide), hs11]
            exact bv_ofNat_sub hvle (by omega))
        (by rw [hregs_u7_u8 .x13 (by decide), hregsSM1 .x13 (by decide), hu6_a3])
        (by rw [hregs_u4_u8 .x14 (by decide), hregs_u1_u4 .x14 (by decide), hu1_14])
        (by rw [hregs_u4_u8 .x15 (by decide), hregs_u1_u4 .x15 (by decide), hu1_15])
        (by rw [hregs_u4_u8 .x16 (by decide), hregs_u1_u4 .x16 (by decide), hu1_16])
        (by rw [hregs_u4_u8 .x17 (by decide), hregs_0_u4 .x17 (by decide), ha7])
      rw [chainWireM_F] at hrc2_raw
      have hrc2 := SimRun.steps_then hst_u1_u8 hrc2_raw
      have hsubJump := lay.seg3_sub 0 1 (by decide)
      have hrc2_j := SimRun.then_steps hrc2 (f := fun u9 =>
        hbtSymSaveJump.res.st.toState u9 (hbtSymSaveJump.res.pc.eval u9 + (base + BitVec.ofNat 64 (4 * 94) - 0x1000#64)))
        (k := 1) (cyc := 1)
        (fun u9 _ _ ⟨_, ⟨hu9_pc, _⟩, _, _⟩ _ => by
          have hu9_pc' : u9.pc = base + BitVec.ofNat 64 (4 * 94) := by
            rw [hu9_pc]; change ((u7.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
            rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
            exact bv_add_align4 base lay.hBaseAl 94
          exact Steps.of_eq (symRun_reloc hbtSymSaveJump hbtIndepSaveJump hsubJump u9 hu9_pc' trivial) rfl rfl)
      rw [show (do let e ← chainM layer tree leaf ci pre v mid; pure (e, some mid)) =
          (fun e => (e, some mid)) <$> chainM layer tree leaf ci pre v mid by
        simp [map_eq_bind_pure_comp]]
      refine (hrc2_j.map (fun e => (e, some mid))).conseq (m₂ := 42 + 26 * v) (by omega) ?_
      rintro u10 res c2 ⟨e, ⟨u9, c2a, ⟨c2', ⟨hu9_pc, hu9_14, hu9_15, hu9_16, hregsRC2, hmemRC2, hc2'⟩, _, rfl⟩, _, rfl, rfl⟩, rfl⟩ _
      set pcJ := hbtSymSaveJump.res.pc.eval u9 + (base + BitVec.ofNat 64 (4 * 94) - 0x1000#64)
      have hregsJ : RegsPreserved [] u9 (hbtSymSaveJump.res.st.toState u9 pcJ) := SymState.regsPreserved hbtPresSaveJump u9 pcJ
      have hmemJ : ∀ a, (hbtSymSaveJump.res.st.toState u9 pcJ).getMem a = u9.getMem a :=
        SymState.memEq_of_nil hbtMemNilSaveJump u9 pcJ
      have hmem_u4_u10 : MemEqOutside runChainMem u4 (hbtSymSaveJump.res.st.toState u9 pcJ) := fun a ha => by
        rw [hmemJ a, hmemRC2 a ha, hmem_u4_u8 a]
      obtain ⟨hb1s, hb1c⟩ := runChain_bounds 1 0 pre c1' hc1'
      obtain ⟨hb2s, hb2c⟩ := runChain_bounds 1 pre v c2' hc2'
      refine ⟨?_, by rw [hregsJ .x14 (by simp), hu9_14], by rw [hregsJ .x15 (by simp), hu9_15],
        by rw [hregsJ .x16 (by simp), hu9_16],
        ((hregs_0_u4.trans (hregs_u4_u8.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsRC2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsJ.mono (by simp)) (fun _ h => h) (fun _ h => h),
        hhigh_0_u4.trans ((HighMemEqOutside.of_memEqOutside hmem_u4_u10).mono (fun r hr => by
          simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl; · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
          · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩)),
        hnarr_0_u4.trans (NarrEqExcept.of_memEqOutside hmem_u4_u10 hrcMem_disj),
        fun _ => ⟨mid, rfl, (NarrEqExcept.of_memEqOutside (W := fun _ => False) hmem_u4_u10 hrcMem_disj).narrAt
          hidx (fun h => h) hu4_narr⟩,
        fun hne => absurd hhit hne,
        ?_, ?_⟩
      · simp only [pcJ, SymState.toState_pc, hbtSymSaveJump.res, E.eval]; exact bv_reloc_idx base 94 4
      · rw [hc1_eq]; simp only [ExecCost.add]; omega
      · rw [hc1_eq]; simp only [ExecCost.add]; omega)).conseq (m₂ := 2200) (by omega) ?_
    rintro t res c ⟨u1, mid, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hc1'⟩, _, rfl⟩, _,
      ⟨hpc', h14, h15, h16, hr, hh, hnarr, hsv, hnsv, hst2, hcy2⟩, _, rfl⟩ _
    exact ⟨hpc', h14, h15, h16, hr, hh, hnarr, hsv, hnsv,
      by simp only [ExecCost.add] at hst2 ⊢; omega,
      by simp only [ExecCost.add] at hcy2 ⊢; omega⟩
  · -- FULL CHAIN PATH: `targetLeaf ≠ some leaf`
    rw [leafSaveV_miss hhit]; unfold chainWithSave; dsimp only
    have hne_s4 : BitVec.ofNat 64 leaf ≠ targetLeafWord targetLeaf :=
      fun heq => hhit ((bv_ofNat_eq_targetLeafWord hlf htl_lt).mp heq)
    have hpc1 : s1'.pc = base + BitVec.ofNat 64 (4 * 95) := by
      simp only [s1', SymState.toState_pc, hbtSymSeedOk.res, E.eval, CmpOp.eval, hs6, hs4,
        bne_iff_ne.mpr hne_s4, ↓reduceIte]
      exact bv_reloc_idx base 60 35
    have hsubFP := lay.seg3_sub 1 2 (by decide)
    have hstFP := symRun_reloc hbtSymFullPre hbtIndepFullPre hsubFP s1' hpc1 trivial
    set s2 := hbtSymFullPre.res.st.toState s1' (hbtSymFullPre.res.pc.eval s1' + (base + BitVec.ofNat 64 (4 * 95) - 0x1000#64))
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 97) := by
      simp only [s2, SymState.toState_pc, hbtSymFullPre.res, E.eval]; exact bv_reloc_idx base 95 2
    have hregsFP : RegsPreserved [.x12, .x13] s1' s2 := SymState.regsPreserved hbtPresFullPre s1' _
    have hmemFP : ∀ a, s2.getMem a = s1'.getMem a := SymState.memEq_of_nil hbtMemNilFullPre s1' _
    have hstCall3 := lay.hCallRC3 s2 hpc2
    set s3 := (s2.setReg .x1 (base + BitVec.ofNat 64 (4 * 98))).setPC rcBase
    have hregs_2_3 : RegsPreserved [.x1] s2 s3 :=
      (setReg_regsPreserved (by decide) s2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hst_0_3 : Steps image s 11 11 s3 := Steps.of_eq ((hstSO.trans hstFP).trans hstCall3) rfl rfl
    have hrc_raw := runChain_spec lay.hRunChain KIND_F_HT layer tree leaf ci 1 0 maxStep sd
      (by decide) hl hlf (by omega) (by decide) (by omega) s3 rfl
      (by rw [hregs_2_3 .x10 (by decide), hregsFP .x10 (by decide), hs1_10])
      (by rw [hregs_2_3 .x11 (by decide), hregsFP .x11 (by decide), hs1_11])
      (by rw [hregs_2_3 .x12 (by decide)]; simp [s2, hbtSymFullPre.res, RegFile.get, E.eval])
      (by rw [hregs_2_3 .x13 (by decide)]
          simp only [s2, SymState.toState_getReg, hbtSymFullPre.res, RegFile.get, E.eval,
            hregsSO .x27 (by decide), hs11])
      (by rw [hregs_2_3 .x14 (by decide), hregsFP .x14 (by decide), hs1_14])
      (by rw [hregs_2_3 .x15 (by decide), hregsFP .x15 (by decide), hs1_15])
      (by rw [hregs_2_3 .x16 (by decide), hregsFP .x16 (by decide), hs1_16])
      (by rw [hregs_2_3 .x17 (by decide), hregsFP .x17 (by decide), hregsSO .x17 (by decide), ha7])
    rw [chainWireM_F] at hrc_raw
    have hrc := (SimRun.steps_then hst_0_3 hrc_raw).map (fun e => (e, (none : Option Node)))
    rw [show (do let e ← chainM layer tree leaf ci 0 maxStep sd; pure (e, (none : Option Node))) =
        (fun e => (e, (none : Option Node))) <$> chainM layer tree leaf ci 0 maxStep sd by
      simp [map_eq_bind_pure_comp]]
    refine hrc.conseq (m₂ := 2200) (by omega) ?_
    rintro t res c ⟨e, ⟨c', ⟨htpc, h14, h15, h16, hregsRC, hmemRC, hc'⟩, _, rfl⟩, rfl⟩ _
    have hmem_s_t : MemEqOutside runChainMem s t := fun a ha => by
      rw [hmemRC a ha]; change s2.getMem a = _; rw [hmemFP a, hmemSO a]
    obtain ⟨hbs, hbc⟩ := runChain_bounds 1 0 maxStep c' hc'
    refine ⟨?_, h14, h15, h16,
      (((hregsSO.mono (by decide)).trans (hregsFP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregs_2_3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregsRC.mono (by decide)) (fun _ h => h) (fun _ h => h),
      (HighMemEqOutside.of_memEqOutside hmem_s_t).mono (fun r hr => by
        simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl; · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
        · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩),
      NarrEqExcept.of_memEqOutside hmem_s_t hrcMem_disj,
      fun h => absurd h hhit,
      fun _ => rfl,
      by simp only [ExecCost.add]; omega,
      by simp only [ExecCost.add]; omega⟩
    · rw [htpc]; change ((s2.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_add_align4 base lay.hBaseAl 98
theorem hbtChainDone_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (ci L : Nat) (ends : List Node) (e : Node)
    (hci : ci < L) (hL : L ≤ 24) (hlen : ends.length = ci)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 98))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 L)
    (ha4 : s.getReg .x14 = nodeLo0 e)
    (ha5 : s.getReg .x15 = nodeLo1 e)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e)) :
    ∃ t : MachineState,
      Steps image s 10 10 t ∧
      t.pc = (if ci + 1 < L then base + BitVec.ofNat 64 (4 * 18) else base + BitVec.ofNat 64 (4 * 108)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (ci + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf (e :: ends).reverse) ∧
      t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci)) = nodeLo0 e ∧
      t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8)) = nodeLo1 e ∧
      RegsPreserved [.x5, .x6, .x24, .x25] s t ∧
      MemEqOutside [(0x2800 + 16 * ci, 0x2800 + 16 * ci + 16)] s t := by
  have hsub := lay.seg4_sub 0 10 (by decide)
  have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have haddr0 : BitVec.ofNat 64 ci <<< 4 + 0x2800#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
    rw [bv_ofNat_shl, BitVec.add_comm, show ADDR_EBUF = 0x2800#64 from rfl]; congr 2; omega
  have haddr8 : BitVec.ofNat 64 ci <<< 4 + 0x2808#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
    rw [show (0x2808#64 : Word) = 0x2800#64 + 8#64 by decide, ← BitVec.add_assoc, haddr0,
      BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
  have h0_nat : (ADDR_EBUF + BitVec.ofNat 64 (16 * ci)).toNat = 0x2800 + 16 * ci := by
    simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h8_nat : (ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8)).toNat = 0x2800 + 16 * ci + 8 := by
    simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hobl : hbtSymChainDone.res.obligs s := by
    simp only [Result.obligs, hbtSymChainDone.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs8, hsh4, haddr0, haddr8]
    refine ⟨accessValid_of_nat _ 8 (by rw [h8_nat]; unfold MEMORY_BYTES; omega) (by rw [h8_nat]; omega),
      accessValid_of_nat _ 8 (by rw [h0_nat]; unfold MEMORY_BYTES; omega) (by rw [h0_nat]; omega)⟩
  have hst := symRun_reloc hbtSymChainDone hbtIndepChainDone hsub s hpc hobl
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved hbtPresChainDone s _, ?_⟩
  · have hslt : BitVec.slt (BitVec.ofNat 64 ci + 1#64) (BitVec.ofNat 64 L) = decide (ci + 1 < L) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      exact bv_ofNat_slt_small (by omega) (by omega)
    simp only [SymState.toState_pc, hbtSymChainDone.res, E.eval, CmpOp.eval, BinOp.eval, hs8, hs10, hslt]
    by_cases hlt : ci + 1 < L
    · simp only [hlt, decide_true, ↓reduceIte]
      have hback := bv_reloc_sub base 98 80 (by decide) (by decide)
      simpa using hback
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_idx base 98 10
  · simp only [SymState.toState_getReg, hbtSymChainDone.res, RegFile.get, E.eval, BinOp.eval, hs8]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · simp only [SymState.toState_getReg, hbtSymChainDone.res, RegFile.get, E.eval, BinOp.eval, hs9, ha6, hs8]
    have hmod : (BitVec.ofNat 64 ci).toNat % 64 = ci := by rw [bv_ofNat_toNat_small (by omega)]; omega
    rw [hmod]
    have hlt_m : hiMaskOf ends.reverse < 2 ^ ci := by
      have := hiMaskOf_lt_pow ends.reverse; rwa [List.length_reverse, hlen] at this
    have hb_lt : nodeHiBit e * 2 ^ ci < 2 ^ 64 := by
      have hb : nodeHiBit e ≤ 1 := by unfold nodeHiBit; split <;> decide
      calc nodeHiBit e * 2 ^ ci ≤ 1 * 2 ^ 23 := Nat.mul_le_mul hb (Nat.pow_le_pow_right (by decide) (by omega))
        _ < 2 ^ 64 := by norm_num
    rw [bv_or_shift_eq_add hlt_m (by omega) hb_lt, List.reverse_cons, hiMaskOf_append_singleton,
      List.length_reverse, hlen]
  · simp only [SymState.toState_getMem, hbtSymChainDone.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs8, ha4, hsh4, haddr0, haddr8]
    have hne : ADDR_EBUF + BitVec.ofNat 64 (16 * ci) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
      intro h; have := congrArg BitVec.toNat h; rw [h0_nat, h8_nat] at this; omega
    simp [hne]
  · simp only [SymState.toState_getMem, hbtSymChainDone.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs8, ha5, hsh4, haddr8, ↓reduceIte]
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h1 := ha (0x2800 + 16 * ci, 0x2800 + 16 * ci + 16) (by simp)
    simp only [hbtSymChainDone.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl
    · simp only [Addr.eval, E.eval, BinOp.eval, hs8, hsh4, haddr8]; intro heq; rw [heq, h8_nat] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hs8, hsh4, haddr0]; intro heq; rw [heq, h0_nat] at h1; omega

/-- Execute the pair loop (`rel 11..92` repeated for `rem` pairs) lockstep-simulating `Scheme.leafM.goPairs`. -/

theorem getD_rev_cons (xs : List Node) (x : Node) (i : Nat) :
    (x :: xs).reverse.getD i 0 = if i < xs.length then xs.reverse.getD i 0 else if i = xs.length then x else 0 := by
  rw [List.reverse_cons]
  by_cases h1 : i < xs.length
  · have h1' : i < xs.reverse.length := by rwa [List.length_reverse]
    simp only [h1, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left h1']
  · by_cases h2 : i = xs.length
    · subst h2
      have hge : xs.reverse.length ≤ xs.length := by rw [List.length_reverse]
      simp only [lt_irrefl, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hge, List.length_reverse, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
    · have hge : xs.reverse.length ≤ i := by rw [List.length_reverse]; omega
      have hsub : i - xs.reverse.length = (i - xs.length - 1) + 1 := by rw [List.length_reverse]; omega
      simp only [h1, h2, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hge, hsub, List.getElem?_cons_succ, List.getElem?_nil,
        Option.getD_none]

theorem pairRanges_disj : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] : List (Nat × Nat)),
    rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := by decide

/-- Execute the pair loop (`rel 12..99` repeated for `rem` pairs) lockstep-simulating `Scheme.leafM.goPairs`. -/
theorem hbtPairLoop_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (skSeed : BitVec 128) (layer tree leaf L maxStep ob s1 : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (sp : Word)
    (hl : layer < 16) (hlf : leaf < 4096) (hL1 : 1 ≤ L) (hL2 : L ≤ 24) (hms : maxStep ≤ 79)
    (htl_lt : ∀ x, targetLeaf = some x → x < 4096)
    (hns : targetLeaf = some leaf → layer ≠ 3)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES) :
    ∀ (rem pair : Nat) (ends saved : List Node) (s : MachineState),
      pair + rem = (L + 1) / 2 →
      ends.length = (if rem = 0 then L else 2 * pair) →
      saved.length = (if targetLeaf = some leaf then ends.length else 0) →
      s.pc = (if rem = 0 then base + BitVec.ofNat 64 (4 * 108) else base + BitVec.ofNat 64 (4 * 18)) →
      s.getReg .x2 = sp - 48#64 →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x20 = targetLeafWord targetLeaf →
      s.getReg .x21 = BitVec.ofNat 64 ob →
      s.getReg .x22 = BitVec.ofNat 64 leaf →
      s.getReg .x24 = BitVec.ofNat 64 ends.length →
      s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse) →
      s.getReg .x26 = BitVec.ofNat 64 L →
      s.getReg .x27 = BitVec.ofNat 64 maxStep →
      s.getReg .x17 = 1#64 →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      (∀ i < ends.length,
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (ends.reverse.getD i 0) ∧
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (ends.reverse.getD i 0)) →
      (targetLeaf = some leaf →
        (∀ ci < L, chainIdxNat layer ob s1 ci < N_NARR) ∧
        (∀ a b, a < L → b < L → chainIdxNat layer ob s1 a = chainIdxNat layer ob s1 b → a = b) ∧
        ob < 2 ^ 32 ∧ s1 < 2 ^ 32 ∧
        s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1 ∧
        (∀ ci < ends.length, NarrAt s (chainIdxNat layer ob s1 ci) (saved.reverse.getD ci 0)) ∧
        ∃ vf, saveV = some vf ∧ ∀ ci < L, vf ci ≤ maxStep ∧ (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) →
      SimRun image s
        (leafM.goPairs skSeed layer tree leaf (leafSaveV targetLeaf saveV leaf)
          L maxStep pair rem ends saved) (4500 * rem)
        (fun t res cost =>
          t.pc = base + BitVec.ofNat 64 (4 * 108) ∧
          res.1.length = L ∧
          res.2.length = (if targetLeaf = some leaf then L else 0) ∧
          t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          (∀ i < L,
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
          RegsPreserved ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31]) s t ∧
          HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s t ∧
          NarrEqExcept (fun j => targetLeaf = some leaf ∧ ∃ ci, ends.length ≤ ci ∧ ci < L ∧ j = chainIdxNat layer ob s1 ci) s t ∧
          (targetLeaf = some leaf → ∀ ci < L, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.getD ci 0)) ∧
          cost.steps ≤ 4500 * rem ∧ cost.cycles ≤ 26000 * rem) := by
  intro rem
  induction rem with
  | zero =>
    intro pair ends saved s hpr hends hsaved hpc _ _ _ _ _ _ _ hs9 _ _ _ _ _ hebuf hsave
    simp only [↓reduceIte] at hends hpc
    unfold leafM.goPairs
    refine (SimRun.of_steps_val (ends.reverse, saved.reverse) (Steps.refl s)).conseq (m₂ := 4500 * 0) (by omega) ?_
    rintro t res c ⟨ht, rfl, rfl⟩ _
    subst t
    refine ⟨hpc, by rw [List.length_reverse, hends], by rw [List.length_reverse, hsaved, hends],
      hs9, fun i hi => hebuf i (by omega), RegsPreserved.refl _ s, HighMemEqOutside.refl _ s,
      NarrEqExcept.refl _ s,
      fun h => by obtain ⟨_, _, _, _, _, hs, _⟩ := hsave h; intro ci hci; exact hs ci (by omega),
      by omega, by omega⟩
  | succ rem ih =>
    intro pair ends saved s hpr hends hsaved hpc hsp hs1 hs2 hs4 hs5 hs6 hs8 hs9 hs10 hs11 hs17 hsk0 hsk1 hebuf hsave
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hends hpc
    have h0lt : 2 * pair < L := by omega
    have hp16 : pair < 16 := by omega
    -- 1. PRF step for even chain `2 * pair`
    have hprf := hbtPrfStep_spec lay skSeed layer tree leaf pair hl hlf hp16 s hpc hs1 hs2 hs6
      (by rw [hs8, hends]) hsk0 hsk1
    unfold leafM.goPairs
    refine (SimRun.bind (m₂ := 2200 + (16 + 2200 + 10 + 4500 * rem)) hprf
      (fun s1' ans c1 ⟨hs1_pc, hs1_14, hs1_15, hs1_o0, hs1_o1, hregsPrf, hmemPrf, hc1⟩ _ => by
      have hhigh_prf : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s s1' :=
        HighMemEqOutside.of_memEqOutside hmemPrf
      have hnarr_prf : ∀ W, NarrEqExcept W s s1' := fun W => NarrEqExcept.of_memEqOutside hmemPrf pairRanges_disj
      have hdig_prf : ∀ ci < 24, s1'.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := fun ci hci =>
        hmemPrf.getByte (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide)
          _ (fun r hr => by
            rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)
      have hctrs_addr : (ADDR_CTRS + 48#64).toNat = 0x1380 := by decide
      -- 2. Chain body for even chain `2 * pair`
      have hcb0 := hbtChainBody_spec lay layer tree leaf (2 * pair) maxStep ob s1 targetLeaf saveV
        (seedNode (ans.extractLsb' 0 128)) sp hl hlf (by omega) hms htl_lt hns hsp_al hsp_lo hsp_hi
        (nodeHi_seedNode _) s1' hs1_pc
        (by rw [hregsPrf .x2 (by decide), hsp]) (by rw [hregsPrf .x9 (by decide), hs1])
        (by rw [hregsPrf .x18 (by decide), hs2]) (by rw [hregsPrf .x20 (by decide), hs4])
        (by rw [hregsPrf .x21 (by decide), hs5]) (by rw [hregsPrf .x22 (by decide), hs6])
        (by rw [hregsPrf .x24 (by decide), hs8, hends]) (by rw [hregsPrf .x27 (by decide), hs11])
        hs1_14 hs1_15 (by rw [hregsPrf .x17 (by decide), hs17])
        (fun h => by
          obtain ⟨hlt, _, hob, hs1b, hct, _, vf, hvf, hdigs⟩ := hsave h
          refine ⟨hlt _ h0lt, hob, hs1b, ?_, vf, hvf, (hdigs (2 * pair) h0lt).1,
            by rw [hdig_prf (2 * pair) (by omega)]; exact (hdigs (2 * pair) h0lt).2⟩
          rw [hhigh_prf _ (by rw [hctrs_addr]; omega) (fun r hr => by
            rw [hctrs_addr]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> decide), hct])
      refine SimRun.bind (m₂ := 16 + 2200 + 10 + 4500 * rem)
        (P₂ := fun _ _ _ t (res : List Node × List Node) c =>
          t.pc = base + BitVec.ofNat 64 (4 * 108) ∧
          res.1.length = L ∧
          res.2.length = (if targetLeaf = some leaf then L else 0) ∧
          t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          (∀ i < L, t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
          HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s t ∧
          NarrEqExcept (fun j => targetLeaf = some leaf ∧ ∃ ci, ends.length ≤ ci ∧ ci < L ∧ j = chainIdxNat layer ob s1 ci) s t ∧
          (targetLeaf = some leaf → ∀ ci < L, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.getD ci 0)) ∧
          c.steps ≤ 16 + 2200 + 10 + 4500 * rem ∧
          c.cycles ≤ 16 + 12700 + 10 + 26000 * rem)
        hcb0 (fun s2 r0 c2 ⟨hs2_pc, hs2_14, hs2_15, hs2_16, hregs0, hhigh0, hnarr0, hsv0, hnsv0, hst0, hcy0⟩ _ => by
        -- 3. ChainDone for even chain `2 * pair`
        obtain ⟨s3, hstD0, hs3_pc, hs3_8, hs3_9, hs3_e0, hs3_e1, hregsD0, hmemD0⟩ :=
          hbtChainDone_spec lay (2 * pair) L ends r0.1 h0lt hL2 hends s2 hs2_pc
            (by rw [hregs0 .x24 (by decide), hregsPrf .x24 (by decide), hs8, hends])
            (by rw [hregs0 .x25 (by decide), hregsPrf .x25 (by decide), hs9])
            (by rw [hregs0 .x26 (by decide), hregsPrf .x26 (by decide), hs10])
            hs2_14 hs2_15 hs2_16
        set ends1 := r0.1 :: ends
        set saved1 := match r0.2 with | some nd => nd :: saved | none => saved
        have hD0_disj : ∀ rng ∈ ([(0x2800 + 16 * (2 * pair), 0x2800 + 16 * (2 * pair) + 16)] : List (Nat × Nat)),
            rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := fun r hr => by simp at hr; rw [hr]; left; omega
        have hregs_s_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s s3 :=
          ((hregsPrf.mono (by decide)).trans (hregs0.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
            (hregsD0.mono (by decide)) (fun _ h => h) (fun _ h => h)
        have hhigh_s_s3 : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s s3 :=
          (hhigh_prf.mono (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
              · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩
              · exact ⟨(0x2a00, 0x2a10), by simp, le_rfl, le_rfl⟩)).trans
            ((hhigh0.mono (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl
                · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
                · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩
                · exact ⟨(sp.toNat - 8, sp.toNat), by simp, le_rfl, le_rfl⟩)).trans
              ((HighMemEqOutside.of_memEqOutside hmemD0).mono (fun r hr => by
                simp at hr; rw [hr]; exact ⟨(0x2800, 0x2980), by simp, by omega, by omega⟩)))
        have hnarr_s_s3 : NarrEqExcept (fun j => targetLeaf = some leaf ∧ j = chainIdxNat layer ob s1 (2 * pair)) s s3 :=
          ((hnarr_prf _).trans hnarr0).trans (NarrEqExcept.of_memEqOutside hmemD0 hD0_disj)
        have hebuf_s3 : ∀ i < ends1.length,
            s3.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (ends1.reverse.getD i 0) ∧
            s3.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (ends1.reverse.getD i 0) := by
          intro i hi; simp only [ends1, List.length_cons, hends] at hi
          rw [getD_rev_cons ends r0.1 i, hends]
          by_cases hlt : i < 2 * pair
          · simp only [hlt, ↓reduceIte]
            have hkeep : ∀ off : Nat, off < 16 → off % 8 = 0 →
                s3.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) = s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) := fun off hoff hal => by
              have ha : (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)).toNat = 0x2800 + 16 * i + off := by
                simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              rw [hmemD0 _ (fun r hr => by simp at hr; rw [hr]; left; omega),
                hhigh0 _ (by omega) (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega),
                hmemPrf _ (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)]
            have hprev := hebuf i (by omega)
            exact ⟨by simpa using (hkeep 0 (by omega) (by omega)).trans hprev.1,
              (hkeep 8 (by omega) (by omega)).trans hprev.2⟩
          · have heq : i = 2 * pair := by omega
            subst heq; simp only [lt_irrefl, ↓reduceIte]
            exact ⟨hs3_e0, hs3_e1⟩
        have hsaved1_len : saved1.length = (if targetLeaf = some leaf then ends1.length else 0) := by
          by_cases h : targetLeaf = some leaf
          · obtain ⟨mid, hmid, _⟩ := hsv0 h
            simp [saved1, hmid, ends1, h, hsaved]
          · simp [saved1, hnsv0 h, h, hsaved]
        have hlow_s3 : ∀ a : Word, a.toNat + 8 ≤ 0x1000 → s3.getMem a = s.getMem a := fun a ha =>
          hhigh_s_s3 a (by omega) (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))
        have hsk_s3 : s3.getMem 16#64 = skSeed.extractLsb' 0 64 ∧ s3.getMem 24#64 = skSeed.extractLsb' 64 64 :=
          ⟨(hlow_s3 16#64 (by decide)).trans hsk0, (hlow_s3 24#64 (by decide)).trans hsk1⟩
        have hdig_s3 : ∀ ci < 24, s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := fun ci hci => by
          unfold MachineState.getByte
          set a := ADDR_DIGITS + BitVec.ofNat 64 ci
          have ha : a.toNat = 0x1300 + ci := by simp only [a, ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hal : (alignToDword a).toNat = (0x1300 + ci) / 8 * 8 := by rw [alignToDword_toNat, ha]; omega
          rw [hhigh_s_s3 (alignToDword a) (by omega) (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)]
        have hctrs_s3 : s3.getMem (ADDR_CTRS + 48#64) = s.getMem (ADDR_CTRS + 48#64) :=
          hhigh_s_s3 _ (by rw [hctrs_addr]; omega) (fun r hr => by
            rw [hctrs_addr]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))
        have hsave_s3 : targetLeaf = some leaf →
            (∀ ci < L, chainIdxNat layer ob s1 ci < N_NARR) ∧
            (∀ a b, a < L → b < L → chainIdxNat layer ob s1 a = chainIdxNat layer ob s1 b → a = b) ∧
            ob < 2 ^ 32 ∧ s1 < 2 ^ 32 ∧
            s3.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1 ∧
            (∀ ci < ends1.length, NarrAt s3 (chainIdxNat layer ob s1 ci) (saved1.reverse.getD ci 0)) ∧
            ∃ vf, saveV = some vf ∧ ∀ ci < L, vf ci ≤ maxStep ∧ (s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci := by
          intro h
          obtain ⟨hlt, hinj, hob, hs1b, hct, hsn, vf, hvf, hdigs⟩ := hsave h
          obtain ⟨mid, hmid, hmid_at⟩ := hsv0 h
          refine ⟨hlt, hinj, hob, hs1b, hctrs_s3.trans hct, ?_, vf, hvf,
            fun ci hci => ⟨(hdigs ci hci).1, by rw [hdig_s3 ci (by omega)]; exact (hdigs ci hci).2⟩⟩
          intro ci hci; simp only [ends1, List.length_cons, hends] at hci
          simp only [saved1, hmid]; rw [getD_rev_cons saved mid ci, hsaved, if_pos h, hends]
          by_cases hlt' : ci < 2 * pair
          · simp only [hlt', ↓reduceIte]
            exact hnarr_s_s3.narrAt (hlt ci (by omega))
              (fun ⟨_, he⟩ => by have := hinj _ _ (by omega) h0lt he; omega) (hsn ci (by omega))
          · have heq : ci = 2 * pair := by omega
            subst heq; simp only [lt_irrefl, ↓reduceIte]
            exact (NarrEqExcept.of_memEqOutside (W := fun _ => False) hmemD0 hD0_disj).narrAt
              (hlt _ h0lt) (fun h => h) hmid_at
        by_cases h1lt : 2 * pair + 1 < L
        · -- EVEN + ODD CHAIN BOTH EXIST
          simp only [h1lt, ↓reduceIte] at hs3_pc ⊢
          -- 4. Odd seed load (`rel 12..13` + `50..53` → `54`)
          obtain ⟨s4, hstOdd, hs4_pc, hs4_14, hs4_15, hregsOdd, hmemOdd⟩ :=
            hbtOddSeedStep_spec lay pair hp16 s3 hs3_pc hs3_8
          have hs3_o0 : s3.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) := by
            rw [hmemD0 ADDR_ODD_SEED (fun r hr => by simp at hr; rw [hr]; right; simp [ADDR_ODD_SEED]; omega),
              hhigh0 ADDR_ODD_SEED (by decide) (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl
                · decide
                · decide
                · left; simp [ADDR_ODD_SEED]; omega), hs1_o0]
          have hs3_o1 : s3.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) := by
            rw [hmemD0 (ADDR_ODD_SEED + 8#64) (fun r hr => by simp at hr; rw [hr]; right; simp [ADDR_ODD_SEED]; omega),
              hhigh0 (ADDR_ODD_SEED + 8#64) (by decide) (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl
                · decide
                · decide
                · left; simp [ADDR_ODD_SEED]; omega), hs1_o1]
          -- 5. Chain body for odd chain `2 * pair + 1`
          have hcb1 := hbtChainBody_spec lay layer tree leaf (2 * pair + 1) maxStep ob s1 targetLeaf saveV
            (seedNode (ans.extractLsb' 128 128)) sp hl hlf (by omega) hms htl_lt hns hsp_al hsp_lo hsp_hi
            (nodeHi_seedNode _) s4 hs4_pc
            (by rw [hregsOdd .x2 (by decide), hregs_s_s3 .x2 (by decide), hsp])
            (by rw [hregsOdd .x9 (by decide), hregs_s_s3 .x9 (by decide), hs1])
            (by rw [hregsOdd .x18 (by decide), hregs_s_s3 .x18 (by decide), hs2])
            (by rw [hregsOdd .x20 (by decide), hregs_s_s3 .x20 (by decide), hs4])
            (by rw [hregsOdd .x21 (by decide), hregs_s_s3 .x21 (by decide), hs5])
            (by rw [hregsOdd .x22 (by decide), hregs_s_s3 .x22 (by decide), hs6])
            (by rw [hregsOdd .x24 (by decide), hs3_8])
            (by rw [hregsOdd .x27 (by decide), hregs_s_s3 .x27 (by decide), hs11])
            (by rw [hs4_14, hs3_o0]) (by rw [hs4_15, hs3_o1])
            (by rw [hregsOdd .x17 (by decide), hregs_s_s3 .x17 (by decide), hs17])
            (fun h => by
              obtain ⟨hlt, _, hob, hs1b, hct, _, vf, hvf, hdigs⟩ := hsave_s3 h
              have hd : s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 (2 * pair + 1)) =
                  s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 (2 * pair + 1)) := by
                unfold MachineState.getByte; rw [hmemOdd]
              refine ⟨hlt _ h1lt, hob, hs1b, by rw [hmemOdd]; exact hct,
                vf, hvf, (hdigs (2 * pair + 1) h1lt).1, by rw [hd]; exact (hdigs (2 * pair + 1) h1lt).2⟩)
          have hst_s2_s4 : Steps image s2 16 16 s4 := Steps.of_eq (hstD0.trans hstOdd) rfl rfl
          refine (SimRun.bind (m₂ := 10 + 4500 * rem)
            (P₂ := fun _ _ _ t (res : List Node × List Node) c =>
              t.pc = base + BitVec.ofNat 64 (4 * 108) ∧
              res.1.length = L ∧
              res.2.length = (if targetLeaf = some leaf then L else 0) ∧
              t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
              (∀ i < L, t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
                t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
              RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
              HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s t ∧
              NarrEqExcept (fun j => targetLeaf = some leaf ∧ ∃ ci, ends.length ≤ ci ∧ ci < L ∧ j = chainIdxNat layer ob s1 ci) s t ∧
              (targetLeaf = some leaf → ∀ ci < L, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.getD ci 0)) ∧
              c.steps ≤ 10 + 4500 * rem ∧
              c.cycles ≤ 10 + 26000 * rem)
            (SimRun.steps_then hst_s2_s4 hcb1)
            (fun s5 r1 c3 ⟨c3', ⟨hs5_pc, hs5_14, hs5_15, hs5_16, hregs1, hhigh1, hnarr1, hsv1, hnsv1, hst1, hcy1⟩, _, hc3_eq⟩ _ => by
              -- 6. ChainDone for odd chain `2 * pair + 1`
              obtain ⟨s6, hstD1, hs6_pc, hs6_8, hs6_9, hs6_e0, hs6_e1, hregsD1, hmemD1⟩ :=
                hbtChainDone_spec lay (2 * pair + 1) L ends1 r1.1 h1lt hL2 (by simp [ends1, hends]) s5 hs5_pc
                  (by rw [hregs1 .x24 (by decide), hregsOdd .x24 (by decide), hs3_8])
                  (by rw [hregs1 .x25 (by decide), hregsOdd .x25 (by decide), hs3_9])
                  (by rw [hregs1 .x26 (by decide), hregsOdd .x26 (by decide), hregs_s_s3 .x26 (by decide), hs10])
                  hs5_14 hs5_15 hs5_16
              set ends2 := r1.1 :: ends1
              set saved2 := match r1.2 with | some nd => nd :: saved1 | none => saved1
              have hD1_disj : ∀ rng ∈ ([(0x2800 + 16 * (2 * pair + 1), 0x2800 + 16 * (2 * pair + 1) + 16)] : List (Nat × Nat)),
                  rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := fun r hr => by simp at hr; rw [hr]; left; omega
              have hregs_s_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s s6 :=
                ((hregs_s_s3.trans (hregsOdd.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
                  (hregs1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
                  (hregsD1.mono (by decide)) (fun _ h => h) (fun _ h => h)
              have hhigh_s_s6 : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s s6 :=
                hhigh_s_s3.trans ((HighMemEqOutside.of_eq hmemOdd).trans
                  ((hhigh1.mono (fun r hr => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl | rfl
                      · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
                      · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩
                      · exact ⟨(sp.toNat - 8, sp.toNat), by simp, le_rfl, le_rfl⟩)).trans
                    ((HighMemEqOutside.of_memEqOutside hmemD1).mono (fun r hr => by
                      simp at hr; rw [hr]; exact ⟨(0x2800, 0x2980), by simp, by omega, by omega⟩))))
              have hnarr_s3_s6 : NarrEqExcept (fun j => targetLeaf = some leaf ∧ j = chainIdxNat layer ob s1 (2 * pair + 1)) s3 s6 :=
                ((NarrEqExcept.of_eq hmemOdd).trans hnarr1).trans (NarrEqExcept.of_memEqOutside hmemD1 hD1_disj)
              have hlen2 : ends2.length = (if rem = 0 then L else 2 * (pair + 1)) := by
                simp only [ends2, ends1, List.length_cons, hends]; split_ifs <;> omega
              have hpc_s6 : s6.pc = (if rem = 0 then base + BitVec.ofNat 64 (4 * 108) else base + BitVec.ofNat 64 (4 * 18)) := by
                rw [hs6_pc]; by_cases hrem0 : rem = 0
                · have : ¬ (2 * pair + 1 + 1 < L) := by omega
                  simp [hrem0, this]
                · have : 2 * pair + 1 + 1 < L := by omega
                  simp [hrem0, this]
              have hlow_s6 : ∀ a : Word, a.toNat + 8 ≤ 0x1000 → s6.getMem a = s.getMem a := fun a ha =>
                hhigh_s_s6 a (by omega) (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))
              have hrec := ih (pair + 1) ends2 saved2 s6 (by omega) hlen2
                (by by_cases h : targetLeaf = some leaf
                    · obtain ⟨mid1, hmid1, _⟩ := hsv1 h
                      simp [saved2, hmid1, ends2, h, hsaved1_len]
                    · simp [saved2, hnsv1 h, h, hsaved1_len])
                hpc_s6
                (by rw [hregs_s_s6 .x2 (by decide), hsp]) (by rw [hregs_s_s6 .x9 (by decide), hs1])
                (by rw [hregs_s_s6 .x18 (by decide), hs2]) (by rw [hregs_s_s6 .x20 (by decide), hs4])
                (by rw [hregs_s_s6 .x21 (by decide), hs5]) (by rw [hregs_s_s6 .x22 (by decide), hs6])
                (by rw [hs6_8]; simp [ends2, ends1, hends])
                hs6_9 (by rw [hregs_s_s6 .x26 (by decide), hs10]) (by rw [hregs_s_s6 .x27 (by decide), hs11])
                (by rw [hregs_s_s6 .x17 (by decide), hs17])
                (by rw [hlow_s6 16#64 (by decide), hsk0])
                (by rw [hlow_s6 24#64 (by decide), hsk1])
                (by intro i hi; simp only [ends2, List.length_cons] at hi
                    rw [getD_rev_cons ends1 r1.1 i]; simp only [ends1, List.length_cons, hends] at hi ⊢
                    by_cases hlt : i < 2 * pair + 1
                    · simp only [hlt, ↓reduceIte]
                      have hkeep : ∀ off : Nat, off < 16 → off % 8 = 0 →
                          s6.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) = s3.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) := fun off hoff hal => by
                        have ha : (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)).toNat = 0x2800 + 16 * i + off := by
                          simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                        rw [hmemD1 _ (fun r hr => by simp at hr; rw [hr]; left; omega),
                          hhigh1 _ (by omega) (fun r hr => by
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega),
                          hmemOdd]
                      have hprev := hebuf_s3 i (by simp [ends1, hends]; omega)
                      have hk0 := hkeep 0 (by omega) (by omega)
                      rw [Nat.add_zero] at hk0
                      exact ⟨hk0.trans hprev.1, (hkeep 8 (by omega) (by omega)).trans hprev.2⟩
                    · have heq : i = 2 * pair + 1 := by omega
                      subst heq; simp only [lt_irrefl, ↓reduceIte]; exact ⟨hs6_e0, hs6_e1⟩)
                (by intro h
                    obtain ⟨hlt, hinj, hob, hs1b, hct, hsn, vf, hvf, hdigs⟩ := hsave_s3 h
                    obtain ⟨mid1, hmid1, hmid1_at⟩ := hsv1 h
                    have hdig_s6 : ∀ ci < 24, s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := fun ci hci => by
                      unfold MachineState.getByte
                      set a := ADDR_DIGITS + BitVec.ofNat 64 ci
                      have ha : a.toNat = 0x1300 + ci := by simp only [a, ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                      have hal : (alignToDword a).toNat = (0x1300 + ci) / 8 * 8 := by rw [alignToDword_toNat, ha]; omega
                      rw [hhigh_s_s6 (alignToDword a) (by omega) (fun r hr => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)]
                    refine ⟨hlt, hinj, hob, hs1b, ?_, ?_, vf, hvf,
                      fun ci hci => ⟨(hdigs ci hci).1, by rw [hdig_s6 ci (by omega), ← hdig_s3 ci (by omega)]; exact (hdigs ci hci).2⟩⟩
                    · rw [hhigh_s_s6 _ (by rw [hctrs_addr]; omega) (fun r hr => by
                        rw [hctrs_addr]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega))]
                      rw [← hctrs_s3]; exact hct
                    · intro ci hci; simp only [ends2, ends1, List.length_cons, hends] at hci
                      simp only [saved2, hmid1]; rw [getD_rev_cons saved1 mid1 ci, hsaved1_len, if_pos h]
                      simp only [ends1, List.length_cons, hends]
                      by_cases hlt' : ci < 2 * pair + 1
                      · simp only [hlt', ↓reduceIte]
                        exact hnarr_s3_s6.narrAt (hlt ci (by omega))
                          (fun ⟨_, he⟩ => by have := hinj _ _ (by omega) h1lt he; omega)
                          (hsn ci (by simp [ends1, hends]; omega))
                      · have heq : ci = 2 * pair + 1 := by omega
                        subst heq; simp only [lt_irrefl, ↓reduceIte]
                        exact (NarrEqExcept.of_memEqOutside (W := fun _ => False) hmemD1 hD1_disj).narrAt
                          (hlt _ h1lt) (fun h => h) hmid1_at)
              refine (SimRun.steps_then hstD1 hrec).conseq (m₂ := 10 + 4500 * rem) (by omega) ?_
              rintro t res c ⟨cR, ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsvt, hstr, hcyr⟩, _, rfl⟩ _
              exact ⟨htpc, hrl1, hrl2, ht25, htebuf,
                hregs_s_s6.trans hrt (by decide) (by decide),
                hhigh_s_s6.trans hht,
                ((hnarr_s_s3.mono (fun j ⟨h1, h2⟩ => ⟨h1, 2 * pair, by omega, h0lt, h2⟩)).trans
                  (hnarr_s3_s6.mono (fun j ⟨h1, h2⟩ => ⟨h1, 2 * pair + 1, by omega, h1lt, h2⟩))).trans
                  (hnt.mono (fun j ⟨h1, ci, hc1, hc2, hc3⟩ => ⟨h1, ci, by simp [ends2, ends1, hends] at hc1; omega, hc2, hc3⟩)),
                hsvt,
                by simp only [ExecCost.add] at hc3_eq ⊢; omega,
                by simp only [ExecCost.add] at hc3_eq ⊢; omega⟩)).conseq (m₂ := 16 + 2200 + 10 + 4500 * rem) (by omega) ?_
          rintro t res c ⟨s5, r1, c3a, c3b, ⟨c3', ⟨_, _, _, _, _, _, _, _, _, hst1, hcy1⟩, _, rfl⟩, _,
            ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsvt, hstr, hcyr⟩, _, rfl⟩ _
          exact ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsvt,
            by simp only [ExecCost.add] at hstr ⊢; omega,
            by simp only [ExecCost.add] at hcyr ⊢; omega⟩
        · -- FINAL ODD-L PAIR (`2 * pair + 1 = L`, so `rem = 0`!)
          have hrem0 : rem = 0 := by omega
          subst hrem0
          simp only [h1lt, ↓reduceIte] at hs3_pc ⊢
          have hrec := ih (pair + 1) ends1 saved1 s3 (by omega) (by simp [ends1, hends]; omega) hsaved1_len
            hs3_pc
            (by rw [hregs_s_s3 .x2 (by decide), hsp]) (by rw [hregs_s_s3 .x9 (by decide), hs1])
            (by rw [hregs_s_s3 .x18 (by decide), hs2]) (by rw [hregs_s_s3 .x20 (by decide), hs4])
            (by rw [hregs_s_s3 .x21 (by decide), hs5]) (by rw [hregs_s_s3 .x22 (by decide), hs6])
            (by rw [hs3_8]; simp [ends1, hends])
            hs3_9 (by rw [hregs_s_s3 .x26 (by decide), hs10]) (by rw [hregs_s_s3 .x27 (by decide), hs11])
            (by rw [hregs_s_s3 .x17 (by decide), hs17])
            hsk_s3.1 hsk_s3.2 hebuf_s3 hsave_s3
          refine (SimRun.steps_then hstD0 hrec).conseq (m₂ := 16 + 2200 + 10 + 4500 * 0) (by omega) ?_
          rintro t res c ⟨cR, ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsvt, hstr, hcyr⟩, _, rfl⟩ _
          exact ⟨htpc, hrl1, hrl2, ht25, htebuf,
            hregs_s_s3.trans hrt (by decide) (by decide),
            hhigh_s_s3.trans hht,
            (hnarr_s_s3.mono (fun j ⟨h1, h2⟩ => ⟨h1, 2 * pair, by omega, h0lt, h2⟩)).trans
              (hnt.mono (fun j ⟨h1, ci, hc1, hc2, hc3⟩ => ⟨h1, ci, by simp [ends1, hends] at hc1; omega, hc2, hc3⟩)),
            hsvt,
            by simp only [ExecCost.add]; omega,
            by simp only [ExecCost.add]; omega⟩))).conseq (m₂ := 4500 * (rem + 1)) (by omega) ?_
    rintro t res c ⟨s1', ans, c1, c23, ⟨_, _, _, _, _, _, _, hc1⟩, _,
      ⟨s2, r0, c2, c3, ⟨_, _, _, _, _, _, _, _, _, hst0, hcy0⟩, _,
        ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsvt, hstr, hcyr⟩, _, rfl⟩, _, rfl⟩ _
    exact ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsvt,
      by rw [hc1]; simp only [ExecCost.add]; omega,
      by rw [hc1]; simp only [ExecCost.add]; omega⟩
theorem hbtCopyLoop_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs) :
    ∀ (rem done : Nat) (s : MachineState),
      1 ≤ rem → done + rem ≤ 48 →
      s.pc = base + BitVec.ofNat 64 (4 * 125) →
      s.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * done) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) →
      s.getReg .x29 = BitVec.ofNat 64 (8 * rem) →
      ∃ t : MachineState,
        Steps image s (6 * rem) (6 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 131) ∧
        t.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + rem)) ∧
        (∀ j < rem, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + j))) =
          s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * (done + j)))) ∧
        RegsPreserved [.x7, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1010 + 8 * done, 0x1010 + 8 * (done + rem))] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro done s _ hbound hpc hx7 hx28 hx29
    have hsub := lay.seg4_sub 27 6 (by decide)
    have haSrc : (ADDR_EBUF + BitVec.ofNat 64 (8 * done)).toNat = 0x2800 + 8 * done := by
      simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have haDst : (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)).toNat = 0x1010 + 8 * done := by
      simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hobl : hbtSymLeafCp.res.obligs s := by
      simp only [Result.obligs, hbtSymLeafCp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx7, hx28, BitVec.add_zero]
      refine ⟨accessValid_of_nat _ 8 (by rw [haDst]; unfold MEMORY_BYTES; omega) (by rw [haDst]; omega),
        accessValid_of_nat _ 8 (by rw [haSrc]; unfold MEMORY_BYTES; omega) (by rw [haSrc]; omega)⟩
    have hst1 := symRun_reloc hbtSymLeafCp hbtIndepLeafCp hsub s hpc hobl
    have hcp_st : hbtSymLeafCp.res.steps = 6 := rfl
    have hcp_cy : hbtSymLeafCp.res.cycles = 6 := rfl
    set s1 := hbtSymLeafCp.res.st.toState s (hbtSymLeafCp.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 125) - 0x1000#64))
    have hregs1 : RegsPreserved [.x7, .x28, .x29, .x30] s s1 := SymState.regsPreserved hbtPresLeafCp s _
    have hmem1 : MemEqOutside [(0x1010 + 8 * done, 0x1010 + 8 * (done + 1))] s s1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h1 := ha (0x1010 + 8 * done, 0x1010 + 8 * (done + 1)) (by simp)
      simp only [hbtSymLeafCp.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; simp only [Addr.eval, E.eval, hx28, BitVec.add_zero]; intro heq; rw [heq, haDst] at h1; omega
    have hs1_wrote : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) =
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * done)) := by
      simp [s1, SymState.toState_getMem, hbtSymLeafCp.res, memEval, Addr.eval, E.eval, hx7, hx28]
    have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 (8 * rem') := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx29]
      have := bv_ofNat_add_neg8 (n := 8 * (rem' + 1)) (by omega) (by omega)
      simpa [show 8 * (rem' + 1) - 8 = 8 * rem' by omega] using this
    have hs1_7 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx7]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        show 8 * done + 8 = 8 * (done + 1) by omega]
    have hs1_28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx28]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        show 16 + 8 * done + 8 = 16 + 8 * (done + 1) by omega]
    have hrem_sub : BitVec.ofNat 64 (8 * (rem' + 1)) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * rem') := by
      have := bv_ofNat_add_neg8 (n := 8 * (rem' + 1)) (by omega) (by omega)
      simpa [show 8 * (rem' + 1) - 8 = 8 * rem' by omega] using this
    cases rem' with
    | zero =>
      refine ⟨s1, Steps.of_eq hst1 (by omega) (by omega), ?_, hs1_28, ?_, hregs1, hmem1⟩
      · simp only [s1, SymState.toState_pc, hbtSymLeafCp.res, E.eval, CmpOp.eval, BinOp.eval, hx29,
          hrem_sub, Nat.mul_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 125 6
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_wrote
    | succ rem'' =>
      have hne0 : BitVec.ofNat 64 (8 * (rem'' + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_small (by omega)] at this; simp at this
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 125) := by
        simp only [s1, SymState.toState_pc, hbtSymLeafCp.res, E.eval, CmpOp.eval, BinOp.eval, hx29,
          hrem_sub, bne_iff_ne.mpr hne0, ↓reduceIte]
        have := bv_reloc_sub base 125 0 (by decide) (by decide)
        simpa using this
      obtain ⟨t, hst2, htpc, ht28, htwrote, hregs2, hmem2⟩ :=
        ih (done + 1) s1 (by omega) (by omega) hpc1 hs1_7 hs1_28 hs1_29
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by rw [hcp_st]; omega) (by rw [hcp_cy]; omega), htpc,
        by rwa [show done + 1 + (rem'' + 1) = done + (rem'' + 1 + 1) by omega] at ht28,
        ?_, hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), ?_⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [hmem2 _ (fun r hr => by simp at hr; rw [hr]; left; rw [haDst]; omega), hs1_wrote]
        | succ j' =>
          have h1 := htwrote j' (by omega)
          rw [show done + 1 + j' = done + (j' + 1) by omega] at h1
          rw [h1, hmem1 _ (fun r hr => by
            simp at hr; rw [hr]; right
            simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      · intro a ha
        have h1 := ha (0x1010 + 8 * done, 0x1010 + 8 * (done + (rem'' + 1 + 1))) (by simp)
        rw [hmem2 a (fun r hr => by simp at hr; rw [hr]; omega),
          hmem1 a (fun r hr => by simp at hr; rw [hr]; omega)]

/-- Zero-pad loop `hbt_zp` (`rel 118..120`): zeros `rem` 64-bit words from `HBUF + 16 + 8*done` up to
    `HBUF + 8*W` (`W = 8 * htWotsLeafBlocks layer ≤ 56` words). -/
theorem hbtZeroPadLoop_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs) (W : Nat) (hW : W ≤ 56) :
    ∀ (rem done : Nat) (s : MachineState),
      1 ≤ rem → done + rem + 2 = W →
      s.pc = base + BitVec.ofNat 64 (4 * 136) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) →
      s.getReg .x29 = BitVec.ofNat 64 (0x1000 + 8 * W) →
      ∃ t : MachineState,
        Steps image s (3 * rem) (3 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 139) ∧
        (∀ j < rem, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + j))) = 0#64) ∧
        RegsPreserved [.x28] s t ∧
        MemEqOutside [(0x1010 + 8 * done, 0x1000 + 8 * W)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro done s _ hsum hpc hx28 hx29
    have hsub := lay.seg4_sub 38 3 (by decide)
    have haDst : (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)).toNat = 0x1010 + 8 * done := by
      simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hobl : hbtSymLeafZp.res.obligs s := by
      simp only [Result.obligs, hbtSymLeafZp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx28, BitVec.add_zero]
      exact accessValid_of_nat _ 8 (by rw [haDst]; unfold MEMORY_BYTES; omega) (by rw [haDst]; omega)
    have hst1 := symRun_reloc hbtSymLeafZp hbtIndepLeafZp hsub s hpc hobl
    have hzp_st : hbtSymLeafZp.res.steps = 3 := rfl
    have hzp_cy : hbtSymLeafZp.res.cycles = 3 := rfl
    set s1 := hbtSymLeafZp.res.st.toState s (hbtSymLeafZp.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 136) - 0x1000#64))
    have hregs1 : RegsPreserved [.x28] s s1 := SymState.regsPreserved hbtPresLeafZp s _
    have hmem1 : MemEqOutside [(0x1010 + 8 * done, 0x1010 + 8 * (done + 1))] s s1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h1 := ha (0x1010 + 8 * done, 0x1010 + 8 * (done + 1)) (by simp)
      simp only [hbtSymLeafZp.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; simp only [Addr.eval, E.eval, hx28, BitVec.add_zero]; intro heq; rw [heq, haDst] at h1; omega
    have hs1_wrote : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) = 0#64 := by
      simp [s1, SymState.toState_getMem, hbtSymLeafZp.res, memEval, Addr.eval, E.eval, hx28]
    have hs1_28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafZp.res, RegFile.get, E.eval, BinOp.eval, hx28]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        show 16 + 8 * done + 8 = 16 + 8 * (done + 1) by omega]
    have hult : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) + 8#64)
        (BitVec.ofNat 64 (0x1000 + 8 * W)) = decide (rem' ≠ 0) := by
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        show ADDR_HBUF = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add,
        bv_ofNat_ult_small (by omega) (by omega)]
      by_cases h0 : rem' = 0 <;> simp [h0] <;> omega
    cases rem' with
    | zero =>
      refine ⟨s1, Steps.of_eq hst1 (by omega) (by omega), ?_, ?_, hregs1, fun a ha => hmem1 a (fun r hr => by
        simp at hr; rw [hr]; have := ha (0x1010 + 8 * done, 0x1000 + 8 * W) (by simp); omega)⟩
      · simp only [s1, SymState.toState_pc, hbtSymLeafZp.res, E.eval, CmpOp.eval, BinOp.eval, hx28, hx29,
          hult, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 136 3
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_wrote
    | succ rem'' =>
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 136) := by
        simp only [s1, SymState.toState_pc, hbtSymLeafZp.res, E.eval, CmpOp.eval, BinOp.eval, hx28, hx29,
          hult, ne_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, not_false_eq_true, decide_true, ↓reduceIte]
        have := bv_reloc_sub base 136 0 (by decide) (by decide)
        simpa using this
      obtain ⟨t, hst2, htpc, htwrote, hregs2, hmem2⟩ :=
        ih (done + 1) s1 (by omega) (by omega) hpc1 hs1_28 (by rw [hregs1 .x29 (by decide), hx29])
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by rw [hzp_st]; omega) (by rw [hzp_cy]; omega), htpc, ?_,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), fun a ha => by
          have h1 := ha (0x1010 + 8 * done, 0x1000 + 8 * W) (by simp)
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

/-- The leaf byte length computed by `slli a1, s10, 4; addi a1, a1, 79; andi a1, a1, -64`
    (`= 64 · ⌈(16 + 16·L) / 64⌉`) for every `L ≤ 24`. -/
theorem leafLenWord_eq (L : Nat) (hL : L ≤ 24) :
    (BitVec.ofNat 64 L <<< 4 + 79#64) &&& 0xffffffffffffffc0#64 =
      BitVec.ofNat 64 (64 * ((16 * L + 79) / 64)) := by
  interval_cases L <;> decide

/-- `htWotsLeafBlocks` is exactly the block count `ht_build_tree` computes from `htL`. -/
theorem htWotsLeafBlocks_eq_div (layer : Nat) : (16 * htL layer + 79) / 64 = htWotsLeafBlocks layer := by
  match layer with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htL, htWotsLeafBlocks]


/-- The 4 `HOUT` dwords hold the raw 256-bit answer `a`. -/
def HoutAt (s : MachineState) (a : BitVec 256) : Prop :=
  s.getMem ADDR_HOUT = a.extractLsb' 0 64 ∧ s.getMem (ADDR_HOUT + 8#64) = a.extractLsb' 64 64 ∧
  s.getMem (ADDR_HOUT + 16#64) = a.extractLsb' 128 64 ∧ s.getMem (ADDR_HOUT + 24#64) = a.extractLsb' 192 64

theorem HoutAt.of_eq {s t : MachineState} {a : BitVec 256} (h : HoutAt s a)
    (hm : ∀ x, t.getMem x = s.getMem x) : HoutAt t a :=
  ⟨(hm _).trans h.1, (hm _).trans h.2.1, (hm _).trans h.2.2.1, (hm _).trans h.2.2.2⟩

theorem HoutAt.of_highMem {ranges : List (Nat × Nat)} {s t : MachineState} {a : BitVec 256} (h : HoutAt s a)
    (hm : HighMemEqOutside ranges s t) (hr : ∀ rng ∈ ranges, rng.2 ≤ 0x1200 ∨ 0x1220 ≤ rng.1) : HoutAt t a := by
  have go : ∀ k : Nat, k < 4 → t.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * k)) = s.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * k)) :=
    fun k hk => by
      have ha : (ADDR_HOUT + BitVec.ofNat 64 (8 * k)).toNat = 0x1200 + 8 * k := by
        simp only [ADDR_HOUT, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      exact hm _ (by rw [ha]; omega) fun rng hrng => by rw [ha]; rcases hr rng hrng with h1 | h1 <;> omega
  have g0 : t.getMem ADDR_HOUT = s.getMem ADDR_HOUT := by simpa using go 0 (by omega)
  have g1 : t.getMem (ADDR_HOUT + 8#64) = s.getMem (ADDR_HOUT + 8#64) := go 1 (by omega)
  have g2 : t.getMem (ADDR_HOUT + 16#64) = s.getMem (ADDR_HOUT + 16#64) := go 2 (by omega)
  have g3 : t.getMem (ADDR_HOUT + 24#64) = s.getMem (ADDR_HOUT + 24#64) := go 3 (by omega)
  exact ⟨g0.trans h.1, g1.trans h.2.1, g2.trans h.2.2.1, g3.trans h.2.2.2⟩

/-- `ecall` (at `base + 4k`) + `li a0, 56` + `call hout_red`, returning at `base + 4(k+3)`:
    the answer is left raw in `HOUT` and reduced to `merkleNodeOf ans` in `a4..a6`. -/
theorem hbtHashRed56_spec {image : Image} {base hrBase : Word} (hBaseAl : base.toNat % 4 = 0) (k : Nat)
    (hHR : CodeAt image hrBase houtRedCode)
    (hRed : CodeAt image (base + BitVec.ofNat 64 (4 * (k + 1))) hbtBlkRed56)
    (hCall : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * (k + 2)) →
      Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * (k + 3)))).setPC hrBase))
    (s5 : MachineState) (hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * k)) {q : Query}
    (hfEc : fetch image s5 = some (.base .ECALL)) (hs5_5 : s5.getReg .x5 = 0#64)
    (hval : hashArgumentsValid s5 = true) (hq : hashInput s5 = q) (hs5_12 : s5.getReg .x12 = ADDR_HOUT) :
    SimRun image s5 (hQuery q) 18
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * (k + 3)) ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
        HoutAt t ans ∧
        RegsPreserved [.x1, .x6, .x7, .x10, .x14, .x15, .x16, .x28, .x29] s5 t ∧
        MemEqOutside [(0x1200, 0x1220)] s5 t ∧
        cost.steps = 18 ∧ cost.cycles = ORACLE_QUERY_RISCV_CYCLES * q.blocks + 20) := by
  have hPreHash := SimRun.of_hash hfEc hs5_5 hval hq
  rw [← bind_pure (hQuery q)]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 17)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = base + BitVec.ofNat 64 (4 * (k + 3)) ∧
      t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
      t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      HoutAt t ans ∧
      RegsPreserved [.x1, .x6, .x7, .x10, .x14, .x15, .x16, .x28, .x29] s5 t ∧
      MemEqOutside [(0x1200, 0x1220)] s5 t ∧
      c₂ = ⟨17, 20, 0, 0⟩)
    hPreHash (fun sHash ans _ ⟨hsH_eq, _⟩ _ => by
      subst hsH_eq
      have hw := writeHash_getMem_words s5 ans
      rw [hs5_12] at hw
      have hpcH : (writeHash s5 ans).pc = base + BitVec.ofNat 64 (4 * (k + 1)) := by
        rw [writeHash_pc, hpc5, BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
          show 4 * k + 4 = 4 * (k + 1) by omega]
      have hstRed := symRun_reloc hbtSymRed56 hbtIndepRed56 hRed (writeHash s5 ans) hpcH trivial
      set r1 := hbtSymRed56.res.st.toState (writeHash s5 ans)
        (hbtSymRed56.res.pc.eval (writeHash s5 ans) + (base + BitVec.ofNat 64 (4 * (k + 1)) - 0x1000#64))
      have hpc_r1 : r1.pc = base + BitVec.ofNat 64 (4 * (k + 2)) := by
        simp only [r1, SymState.toState_pc, hbtSymRed56.res, E.eval]; exact bv_reloc_idx base (k + 1) 1
      have hr1_10 : r1.getReg .x10 = 56#64 := by simp [r1, hbtSymRed56.res, RegFile.get, E.eval]
      have hregsRed : RegsPreserved [.x10] (writeHash s5 ans) r1 := SymState.regsPreserved hbtPresRed56 _ _
      have hmemRed : ∀ a, r1.getMem a = (writeHash s5 ans).getMem a := SymState.memEq_of_nil hbtMemNilRed56 _ _
      have hstCall := hCall r1 hpc_r1
      set r2 := (r1.setReg .x1 (base + BitVec.ofNat 64 (4 * (k + 3)))).setPC hrBase
      have hmem_r2 : ∀ a, r2.getMem a = (writeHash s5 ans).getMem a := fun a => by
        dsimp only [r2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemRed]
      have hregs_r1_r2 : RegsPreserved [.x1] r1 r2 :=
        (setReg_regsPreserved (by decide) r1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      obtain ⟨r3, hstHR, hpc_r3, h14, h15, h16, hregsHR, hmemHR⟩ :=
        houtRed_merkle_spec hHR r2 rfl ans (by rw [hmem_r2]; exact hw.1) (by rw [hmem_r2]; exact hw.2.1)
          (by rw [hmem_r2]; exact hw.2.2.1) (by rw [hregs_r1_r2 .x10 (by decide), hr1_10])
      have hst : Steps image (writeHash s5 ans) 17 20 r3 :=
        Steps.of_eq ((hstRed.trans hstCall).trans hstHR) rfl rfl
      refine (SimRun.of_steps_val ans hst).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      refine ⟨ha', ?_, h14, h15, h16, ?_, ?_, ?_, rfl⟩
      · rw [hpc_r3]; change ((r1.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        exact bv_add_align4 base hBaseAl (k + 3)
      · exact ⟨by rw [hmemHR, hmem_r2]; exact hw.1, by rw [hmemHR, hmem_r2]; exact hw.2.1,
          by rw [hmemHR, hmem_r2]; exact hw.2.2.1, by rw [hmemHR, hmem_r2]; exact hw.2.2.2⟩
      · exact (((writeHash_regsPreserved _ s5 ans).trans (hregsRed.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregs_r1_r2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsHR.mono (by decide)) (fun _ h => h) (fun _ h => h)
      · intro a ha
        have ha2 := ha (0x1200, 0x1220) (by simp)
        rw [hmemHR a, hmem_r2 a, writeHash_getMem_ne s5 ans a
          (by rw [hs5_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs5_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs5_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs5_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)])).conseq (m₂ := 18) (by omega) ?_
  rintro t ans c ⟨_, _, c₁, c₂, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, hpc', h14, h15, h16, hh, hr, hm, rfl⟩, _, rfl⟩ _
  exact ⟨hpc', h14, h15, h16, hh, hr, hm, by simp [ExecCost.add], by simp [ExecCost.add]⟩

/-- `rel 108..110` → `rel 111` (`hbt_wl`): the `skip_top` test after the chain loop falls through whenever the
    leaf is not the target or `layer ≠ 3`. -/
theorem hbtPostChain_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (layer leaf : Nat) (targetLeaf : Option Nat)
    (hl : layer < 16) (hlf : leaf < 4096)
    (htl_lt : ∀ x, targetLeaf = some x → x < 4096)
    (hns : targetLeaf = some leaf → layer ≠ 3)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 108))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf) :
    ∃ (k : Nat) (t : MachineState),
      Steps image s k k t ∧ k ≤ 3 ∧
      t.pc = base + BitVec.ofNat 64 (4 * 111) ∧
      RegsPreserved [.x5] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub0 := lay.seg4_sub 10 1 (by decide)
  have hsub1 := lay.seg4_sub 11 2 (by decide)
  have hst0 := symRun_reloc hbtSymPostChain0 hbtIndepPostChain0 hsub0 s hpc trivial
  set s1 := hbtSymPostChain0.res.st.toState s (hbtSymPostChain0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 108) - 0x1000#64))
  have hregs0 : RegsPreserved [] s s1 := SymState.regsPreserved hbtPresPostChain0 s _
  have hmem0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilPostChain0 s _
  by_cases hhit : targetLeaf = some leaf
  · have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 109) := by
      simp only [s1, SymState.toState_pc, hbtSymPostChain0.res, E.eval, CmpOp.eval, hs6, hs4, hhit,
        targetLeafWord, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_idx base 108 1
    have hst1 := symRun_reloc hbtSymPostChain1 hbtIndepPostChain1 hsub1 s1 hpc1 trivial
    have hne_l3 : BitVec.ofNat 64 layer ≠ 3#64 := bv_layer_ne_3 hl (hns hhit)
    refine ⟨3, _, Steps.of_eq (hst0.trans hst1) rfl rfl, le_rfl, ?_,
      (hregs0.mono (by simp)).trans (SymState.regsPreserved hbtPresPostChain1 s1 _) (fun _ h => h) (fun _ h => h),
      fun a => (SymState.memEq_of_nil hbtMemNilPostChain1 s1 _ a).trans (hmem0 a)⟩
    simp only [SymState.toState_pc, hbtSymPostChain1.res, E.eval, CmpOp.eval, hregs0 .x9 (by simp), hs1,
      beq_false_of_ne hne_l3, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base 109 2
  · have hne_s4 : BitVec.ofNat 64 leaf ≠ targetLeafWord targetLeaf :=
      fun heq => hhit ((bv_ofNat_eq_targetLeafWord hlf htl_lt).mp heq)
    refine ⟨1, s1, hst0, by omega, ?_, hregs0.mono (by simp), hmem0⟩
    simp only [s1, SymState.toState_pc, hbtSymPostChain0.res, E.eval, CmpOp.eval, hs6, hs4,
      bne_iff_ne.mpr hne_s4, ↓reduceIte]
    exact bv_reloc_idx base 108 3

/-- State after `j hbt_leaf_ready` (`rel 146`). -/
def hbtLeafJSt (base : Word) (u : MachineState) : MachineState :=
  hbtSymLeafJ.res.st.toState u (hbtSymLeafJ.res.pc.eval u + (base + BitVec.ofNat 64 (4 * (146 + 0)) - 0x1000#64))

/-- State after `hbt_leaf_ready` (`rel 150..151`: `li s8, 0; mv s9, s6`). -/
def hbtLeafPostSt (base : Word) (u : MachineState) : MachineState :=
  hbtSymLeafPost.res.st.toState u (hbtSymLeafPost.res.pc.eval u + (base + BitVec.ofNat 64 (4 * (146 + 4)) - 0x1000#64))

/-- `rel 146` (`j hbt_leaf_ready`) + `rel 150..151` → `rel 152` (`hbt_climb`). -/
theorem hbtLeafJPost_steps {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * 146)) :
    Steps image u 3 3 (hbtLeafPostSt base (hbtLeafJSt base u)) ∧
    (hbtLeafPostSt base (hbtLeafJSt base u)).pc = base + BitVec.ofNat 64 (4 * 152) ∧
    (hbtLeafPostSt base (hbtLeafJSt base u)).getReg .x24 = 0#64 ∧
    (hbtLeafPostSt base (hbtLeafJSt base u)).getReg .x25 = u.getReg .x22 ∧
    RegsPreserved [.x24, .x25] u (hbtLeafPostSt base (hbtLeafJSt base u)) ∧
    (∀ a, (hbtLeafPostSt base (hbtLeafJSt base u)).getMem a = u.getMem a) := by
  have hsubJ := lay.seg5_sub 0 1 (by decide)
  have hsubP := lay.seg5_sub 4 2 (by decide)
  have hstJ := symRun_reloc hbtSymLeafJ hbtIndepLeafJ hsubJ u hpc trivial
  have hpcJ : (hbtLeafJSt base u).pc = base + BitVec.ofNat 64 (4 * (146 + 4)) := by
    simp only [hbtLeafJSt, SymState.toState_pc, hbtSymLeafJ.res, E.eval]; exact bv_reloc_idx base (146 + 0) 4
  have hstP := symRun_reloc hbtSymLeafPost hbtIndepLeafPost hsubP (hbtLeafJSt base u) hpcJ trivial
  have hregsJ : RegsPreserved [] u (hbtLeafJSt base u) := SymState.regsPreserved hbtPresLeafJ u _
  have hmemJ : ∀ a, (hbtLeafJSt base u).getMem a = u.getMem a := SymState.memEq_of_nil hbtMemNilLeafJ u _
  have hregsP : RegsPreserved [.x24, .x25] (hbtLeafJSt base u) (hbtLeafPostSt base (hbtLeafJSt base u)) :=
    SymState.regsPreserved hbtPresLeafPost _ _
  refine ⟨Steps.of_eq (hstJ.trans hstP) rfl rfl, ?_, ?_, ?_,
    (hregsJ.mono (by simp)).trans hregsP (fun _ h => h) (fun _ h => h),
    fun a => (SymState.memEq_of_nil hbtMemNilLeafPost _ _ a).trans (hmemJ a)⟩
  · simp only [hbtLeafPostSt, SymState.toState_pc, hbtSymLeafPost.res, E.eval]; exact bv_reloc_idx base (146 + 4) 2
  · simp [hbtLeafPostSt, hbtSymLeafPost.res, RegFile.get, E.eval]
  · simp only [hbtLeafPostSt, SymState.toState_getReg, hbtSymLeafPost.res, RegFile.get, E.eval]
    exact hregsJ .x22 (by simp)

theorem hbtLeafHash_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (layer tree leaf L : Nat) (endpoints : List Node)
    (hl : layer < 16) (hlf : leaf < 4096) (hL1 : 1 ≤ L) (hL2 : L ≤ 24) (hlen : endpoints.length = L)
    (hLB : (16 * L + 79) / 64 = htWotsLeafBlocks layer)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 111))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf endpoints))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 L)
    (hebuf : ∀ i < L,
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (endpoints.getD i 0) ∧
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (endpoints.getD i 0)) :
    SimRun image s (hQuery (wireWotsLeaf layer tree leaf endpoints)) 450
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 152) ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        HoutAt t ans ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220)] s t ∧
        cost.steps ≤ 450 ∧ cost.cycles ≤ 1300) := by
  have hB1 : 1 ≤ htWotsLeafBlocks layer := one_le_htWotsLeafBlocks layer
  have hBW : 2 + 2 * L ≤ 8 * htWotsLeafBlocks layer := by omega
  have hB7 : htWotsLeafBlocks layer ≤ 7 := by omega
  have hsubHdr := lay.seg4_sub 13 14 (by decide)
  have hsubZpSet := lay.seg4_sub 33 5 (by decide)
  have hsubPre := lay.seg4_sub 41 4 (by decide)
  have hsubRed := lay.seg4_sub 46 1 (by decide)
  have hoblHdr : hbtSymLeafHdr.res.obligs s := by
    simp [Result.obligs, hbtSymLeafHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstHdr := symRun_reloc hbtSymLeafHdr hbtIndepLeafHdr hsubHdr s hpc hoblHdr
  set s1 := hbtSymLeafHdr.res.st.toState s (hbtSymLeafHdr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 111) - 0x1000#64))
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 125) := by
    simp only [s1, SymState.toState_pc, hbtSymLeafHdr.res, E.eval]; exact bv_reloc_idx base 111 14
  have hregsHdr : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s1 := SymState.regsPreserved hbtPresLeafHdr s _
  have hmemHdr : MemEqOutside [(0x1000, 0x1010)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h1 := ha (0x1000, 0x1010) (by simp)
    simp only [hbtSymLeafHdr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hs1_hdr0 : s1.getMem ADDR_HBUF = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF layer leaf 0 0 (hiMaskOf endpoints) := by
    simp only [s1, SymState.toState_getMem, hbtSymLeafHdr.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_HBUF, hs1, hs6, hs9, show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
    exact packHdr0_wotsLeaf layer leaf endpoints hl hlf (by omega)
  have hs1_hdr1 : s1.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree := by
    simp [s1, SymState.toState_getMem, hbtSymLeafHdr.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2]
  have hs1_x6 : s1.getReg .x6 = ADDR_HBUF := by simp [s1, hbtSymLeafHdr.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_x7 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * 0) := by
    simp [s1, hbtSymLeafHdr.res, RegFile.get, E.eval, ADDR_EBUF]
  have hs1_x28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * 0) := by
    simp [s1, hbtSymLeafHdr.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (8 * (2 * L)) := by
    simp only [s1, SymState.toState_getReg, hbtSymLeafHdr.res, RegFile.get, E.eval, BinOp.eval, hs10]
    change BitVec.ofNat 64 L <<< 4 = _; rw [bv_ofNat_shl]; congr 1; omega
  obtain ⟨s2, hstCp, hpc2, hs2_28, hs2_cp, hregsCp, hmemCp⟩ :=
    hbtCopyLoop_spec lay (2 * L) 0 s1 (by omega) (by omega) hpc1 hs1_x7 hs1_x28 hs1_x29
  have hs2_26 : s2.getReg .x26 = BitVec.ofNat 64 L := by
    rw [hregsCp .x26 (by decide), hregsHdr .x26 (by decide), hs10]
  have hs2_6 : s2.getReg .x6 = ADDR_HBUF := by rw [hregsCp .x6 (by decide), hs1_x6]
  have hstZpSet := symRun_reloc hbtSymLeafZpSet hbtIndepLeafZpSet hsubZpSet s2 hpc2 trivial
  set s3 := hbtSymLeafZpSet.res.st.toState s2 (hbtSymLeafZpSet.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 131) - 0x1000#64))
  have hregsZpSet : RegsPreserved [.x11, .x29] s2 s3 := SymState.regsPreserved hbtPresLeafZpSet s2 _
  have hmemZpSet : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil hbtMemNilLeafZpSet s2 _
  -- `a1 = ((s10 << 4) + 79) & -64 = 64 · blocks`
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (64 * htWotsLeafBlocks layer) := by
    simp only [s3, SymState.toState_getReg, hbtSymLeafZpSet.res, RegFile.get, E.eval, BinOp.eval, hs2_26]
    change (BitVec.ofNat 64 L <<< 4 + 79#64) &&& 0xffffffffffffffc0#64 = _
    rw [leafLenWord_eq L hL2, hLB]
  -- `t4 = t1 + a1`, read back through the same symbolic expression as `a1`
  have hs3_29_11 : s3.getReg .x29 = s2.getReg .x6 + s3.getReg .x11 := by
    simp only [s3, SymState.toState_getReg, hbtSymLeafZpSet.res, RegFile.get, E.eval, BinOp.eval]
  have hs3_29 : s3.getReg .x29 = BitVec.ofNat 64 (0x1000 + 8 * (8 * htWotsLeafBlocks layer)) := by
    rw [hs3_29_11, hs2_6, hs3_11, show ADDR_HBUF = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add]
    congr 1; omega
  have hs3_28 : s3.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (2 * L)) := by
    rw [hregsZpSet .x28 (by decide), hs2_28]; simp
  -- the `bgeu t3, t4` guard of `hbt_zp`, in the exact normal form `simp` produces for the block's PC
  have hx11raw := hs3_11
  simp only [s3, SymState.toState_getReg, hbtSymLeafZpSet.res, RegFile.get, E.eval, BinOp.eval] at hx11raw
  have hult_set : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (2 * L)))
      (ADDR_HBUF + BitVec.ofNat 64 (64 * htWotsLeafBlocks layer)) =
        decide (2 + 2 * L < 8 * htWotsLeafBlocks layer) := by
    rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_ult_small (by omega) (by omega)]
    by_cases hlt : 2 + 2 * L < 8 * htWotsLeafBlocks layer <;> simp [hlt] <;> omega
  have hstZp : ∃ s4, Steps image s3 (3 * (8 * htWotsLeafBlocks layer - 2 - 2 * L))
        (3 * (8 * htWotsLeafBlocks layer - 2 - 2 * L)) s4 ∧
      s4.pc = base + BitVec.ofNat 64 (4 * 139) ∧
      (∀ w, 2 + 2 * L ≤ w → w < 8 * htWotsLeafBlocks layer →
        s4.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * w)) = 0#64) ∧
      RegsPreserved [.x28] s3 s4 ∧
      MemEqOutside [(0x1010 + 8 * (2 * L), 0x1000 + 8 * (8 * htWotsLeafBlocks layer))] s3 s4 := by
    by_cases hLeq : 2 + 2 * L = 8 * htWotsLeafBlocks layer
    · have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 139) := by
        simp only [s3, SymState.toState_pc, hbtSymLeafZpSet.res, E.eval, CmpOp.eval, BinOp.eval,
          hs2_28, hregsCp .x6 (by decide), hs1_x6, Nat.zero_add, hx11raw, hult_set,
          show ¬ (2 + 2 * L < 8 * htWotsLeafBlocks layer) by omega, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_idx base 131 8
      refine ⟨s3, by rw [show 8 * htWotsLeafBlocks layer - 2 - 2 * L = 0 by omega]; exact Steps.refl s3, hpc3,
        fun w hw1 hw2 => by omega, RegsPreserved.refl _ s3, MemEqOutside.refl _ s3⟩
    · have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 136) := by
        simp only [s3, SymState.toState_pc, hbtSymLeafZpSet.res, E.eval, CmpOp.eval, BinOp.eval,
          hs2_28, hregsCp .x6 (by decide), hs1_x6, Nat.zero_add, hx11raw, hult_set,
          show 2 + 2 * L < 8 * htWotsLeafBlocks layer by omega, decide_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 131 5
      obtain ⟨s4, hst4, hpc4, hzero, hregs4, hmem4⟩ :=
        hbtZeroPadLoop_spec lay (8 * htWotsLeafBlocks layer) (by omega)
          (8 * htWotsLeafBlocks layer - 2 - 2 * L) (2 * L) s3 (by omega) (by omega) hpc3 hs3_28 hs3_29
      refine ⟨s4, hst4, hpc4, fun w hw1 hw2 => ?_, hregs4, hmem4⟩
      have h1 := hzero (w - (2 + 2 * L)) (by omega)
      rwa [show 16 + 8 * (2 * L + (w - (2 + 2 * L))) = 8 * w by omega] at h1
  obtain ⟨s4, hst4, hpc4, hs4_zero, hregs4, hmem4⟩ := hstZp
  have hstPre := symRun_reloc hbtSymLeafPre hbtIndepLeafPre hsubPre s4 hpc4 trivial
  set s5 := hbtSymLeafPre.res.st.toState s4 (hbtSymLeafPre.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 139) - 0x1000#64))
  have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 143) := by
    simp only [s5, SymState.toState_pc, hbtSymLeafPre.res, E.eval]; exact bv_reloc_idx base 139 4
  have hregsPre : RegsPreserved [.x5, .x10, .x12] s4 s5 := SymState.regsPreserved hbtPresLeafPre s4 _
  have hmemPre : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil hbtMemNilLeafPre s4 _
  have hfEc : fetch image s5 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at lay.hSeg4 45 _ hbtSeg4_45 s5 (by rw [hpc5, BitVec.add_assoc, bv_ofNat_add]), decode_ecall]
  have hs5_5 : s5.getReg .x5 = 0#64 := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval]
  have hs5_10 : s5.getReg .x10 = ADDR_HBUF := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 (64 * htWotsLeafBlocks layer) := by
    rw [hregsPre .x11 (by decide), hregs4 .x11 (by decide), hs3_11]
  have hs5_12 : s5.getReg .x12 = ADDR_HOUT := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hHBUF : ADDR_HBUF.toNat = 0x1000 := rfl
  have hval : hashArgumentsValid s5 = true :=
    hashArgumentsValid_of s5 ADDR_HBUF ADDR_HOUT (htWotsLeafBlocks layer) hs5_10 hs5_11 hs5_12 hB1
      (by decide) (by rw [hHBUF]; unfold MEMORY_BYTES; omega) (by decide) (by decide)
  have hq : hashInput s5 = wireWotsLeaf layer tree leaf endpoints := by
    rw [hashInput_eq_mkQuery s5 ADDR_HBUF (htWotsLeafBlocks layer) hB1 hs5_10 hs5_11 (by decide)
      (by rw [hHBUF]; omega)]
    unfold wireWotsLeaf wireCircuit
    apply mkQuery_congr; intro w hw
    rw [hmemPre]
    by_cases hw0 : w = 0
    · subst hw0; simp only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ↓reduceIte]
      rw [hmem4 _ (fun r hr => by simp at hr; rw [hr]; left; simp [ADDR_HBUF]; omega), hmemZpSet,
        hmemCp _ (fun r hr => by simp at hr; rw [hr]; left; simp [ADDR_HBUF]), hs1_hdr0]
    · by_cases hw1 : w = 1
      · subst hw1; simp only [hw0, ↓reduceIte]
        rw [hmem4 _ (fun r hr => by simp at hr; rw [hr]; left; simp [ADDR_HBUF]; omega), hmemZpSet,
          hmemCp _ (fun r hr => by simp at hr; rw [hr]; left; simp [ADDR_HBUF]), hs1_hdr1]
      · simp only [hw0, hw1, ↓reduceIte, nodesPayloadWord]
        by_cases hlt : w < 2 + 2 * L
        · have hj : w - 2 < 2 * L := by omega
          have hi : (w - 2) / 2 < L := by omega
          rw [hmem4 _ (fun r hr => by
            simp at hr; rw [hr]; left; simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
            hmemZpSet]
          have hcp := hs2_cp (w - 2) hj
          rw [show 16 + 8 * (0 + (w - 2)) = 8 * w by omega, Nat.zero_add] at hcp
          rw [hcp, hmemHdr _ (fun r hr => by
            simp at hr; rw [hr]; right; simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          have he := hebuf ((w - 2) / 2) hi
          have hget : endpoints[(w - 2) / 2]? = some (endpoints.getD ((w - 2) / 2) 0) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          rw [hget]
          by_cases hev : (w - 2) % 2 = 0
          · simp only [hev, ↓reduceIte]
            rw [show 8 * (w - 2) = 16 * ((w - 2) / 2) by omega, he.1]
          · simp only [hev, ↓reduceIte]
            rw [show 8 * (w - 2) = 16 * ((w - 2) / 2) + 8 by omega, he.2]
        · rw [hs4_zero w (by omega) hw, List.getElem?_eq_none (by omega)]; rfl
  have hst_0_5 : Steps image s (14 + 6 * (2 * L) + 5 + 3 * (8 * htWotsLeafBlocks layer - 2 - 2 * L) + 4)
      (14 + 6 * (2 * L) + 5 + 3 * (8 * htWotsLeafBlocks layer - 2 - 2 * L) + 4) s5 :=
    Steps.of_eq ((((hstHdr.trans hstCp).trans hstZpSet).trans hst4).trans hstPre) rfl rfl
  have hPreHash := SimRun.steps_then hst_0_5 (SimRun.of_hash hfEc hs5_5 hval hq)
  have hregs_0_5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30] s s5 :=
    ((((hregsHdr.mono (by decide)).trans (hregsCp.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregsZpSet.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregs4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregsPre.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmem_0_5 : MemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220)] s s5 := fun a ha => by
    rw [hmemPre a,
      hmem4 a (fun r hr => by simp at hr; rw [hr]; have := ha (0x1000, 0x11c0) (by simp); omega), hmemZpSet a,
      hmemCp a (fun r hr => by simp at hr; rw [hr]; have := ha (0x1000, 0x11c0) (by simp); omega),
      hmemHdr a (fun r hr => by simp at hr; rw [hr]; have := ha (0x1000, 0x11c0) (by simp); omega)]
  have hHR := hbtHashRed56_spec lay.hBaseAl 143 lay.hHoutRed (lay.seg4_sub 46 1 (by decide))
    (fun u h => lay.hCallHR1 u h) s5 hpc5 hfEc hs5_5 hval hq hs5_12
  have hpost := (SimRun.steps_then hst_0_5 hHR).then_steps
    (f := fun u => hbtLeafPostSt base (hbtLeafJSt base u))
    (k := 3) (cyc := 3)
    (fun u _ _ ⟨_, ⟨hupc, _⟩, _, _⟩ _ => (hbtLeafJPost_steps lay u (by rw [hupc])).1)
  refine hpost.conseq (m₂ := 450) (by omega) ?_
  rintro t ans c ⟨u, c', ⟨c'', ⟨hupc, h14, h15, h16, hhout, hr, hm, hcs, hcc⟩, _, rfl⟩, _, rfl, rfl⟩ _
  obtain ⟨_, hpcP, h24P, h25P, hregsPost, hmemPost⟩ := hbtLeafJPost_steps lay u (by rw [hupc])
  refine ⟨hpcP, by rw [hregsPost .x14 (by decide), h14], by rw [hregsPost .x15 (by decide), h15],
    by rw [hregsPost .x16 (by decide), h16], h24P,
    by rw [h25P, hr .x22 (by decide), hregs_0_5 .x22 (by decide), hs6],
    hhout.of_eq hmemPost,
    (hregs_0_5.trans hr (by decide) (by decide)).trans (hregsPost.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a ha => by
      rw [hmemPost a, hm a (fun r hr => by simp at hr; rw [hr]; exact ha _ (by simp))]
      exact hmem_0_5 a ha, ?_, ?_⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, hcc, blocks_wireWotsLeaf, ORACLE_QUERY_RISCV_CYCLES]; omega

/-- `hbt_leaf_loop` head: `rel 10..14` (load `HT_PARAMS[layer].N`) + the layout's rel-`15` step
    `bgeu s6, N, hbt_pad_leaf` (EXT-PAD): present leaves fall through to `rel 16`, pad leaves enter the appended
    `hbt_pad_leaf` routine at `pb`. -/
theorem hbtLeafHead_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (layer leaf : Nat) (hl : layer < 16) (hlf : leaf < 4096)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 10))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hN : s.getMem (htNAddr layer) = BitVec.ofNat 64 (htN layer)) :
    ∃ pb : Word, CodeAt image pb hbtPadCode ∧
      (∀ u, u.pc = pb + BitVec.ofNat 64 (4 * 40) →
        Steps image u 1 1 (u.setPC (base + BitVec.ofNat 64 (4 * 111)))) ∧
      ∃ t : MachineState, Steps image s 6 6 t ∧
        t.pc = (if leaf < htN layer then base + BitVec.ofNat 64 (4 * 16) else pb) ∧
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
  have hult : BitVec.ult (BitVec.ofNat 64 leaf) (BitVec.ofNat 64 (htN layer)) = decide (leaf < htN layer) := by
    rw [bv_ofNat_ult_small (by omega) (by have := htN_le_1024 layer; omega)]
  have hst := hbr s0' hpc0
  refine ⟨_, Steps.of_eq (hstHead.trans hst) rfl rfl, ?_,
    hregsHead.trans (setPC_regsPreserved [] s0' _) (fun _ h => h) (by simp),
    fun a => MachineState.getMem_setPC.trans (hmemHead a)⟩
  rw [show ∀ (u : MachineState) (p : Word), (u.setPC p).pc = p from fun _ _ => rfl, hx22, hx5, hult]
  by_cases hlt : leaf < htN layer <;> simp [hlt]

/-- Complete HT leaf computation for a present leaf (`rel 10..151` → `rel 152`) lockstep-simulating
    `Scheme.leafM`. -/
theorem hbtLeaf_spec {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs)
    (skSeed : BitVec 128) (layer tree leaf ob s1 : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (sp : Word)
    (hl : layer < 16) (hlf : leaf < 4096)
    (htl_lt : ∀ x, targetLeaf = some x → x < 4096)
    (hns : targetLeaf = some leaf → layer ≠ 3)
    (hpres : leaf < htN layer)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 10))
    (hsp : s.getReg .x2 = sp - 48#64)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 ob)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL layer))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1))
    (hs17 : s.getReg .x17 = 1#64)
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hN : s.getMem (htNAddr layer) = BitVec.ofNat 64 (htN layer))
    (hsave : targetLeaf = some leaf →
      (∀ ci < htL layer, chainIdxNat layer ob s1 ci < N_NARR) ∧
      (∀ a b, a < htL layer → b < htL layer → chainIdxNat layer ob s1 a = chainIdxNat layer ob s1 b → a = b) ∧
      ob < 2 ^ 32 ∧ s1 < 2 ^ 32 ∧
      s.getMem (ADDR_CTRS + 48#64) = BitVec.ofNat 64 s1 ∧
      ∃ vf, saveV = some vf ∧ ∀ ci < htL layer, vf ci ≤ htW layer - 1 ∧
        (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) :
    SimRun image s
      (leafM skSeed layer tree leaf (leafSaveV targetLeaf saveV leaf)) 55000
      (fun t res cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 152) ∧
        res.2.length = (if targetLeaf = some leaf then htL layer else 0) ∧
        t.getReg .x14 = nodeLo0 (merkleNodeOf res.1) ∧
        t.getReg .x15 = nodeLo1 (merkleNodeOf res.1) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
        HoutAt t res.1 ∧
        t.getReg .x22 = BitVec.ofNat 64 leaf ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        RegsPreserved hbtBodyClob s t ∧
        HighMemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220), (0x2800, 0x2980), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s t ∧
        NarrEqExcept (fun j => targetLeaf = some leaf ∧ ∃ ci < htL layer, j = chainIdxNat layer ob s1 ci) s t ∧
        (targetLeaf = some leaf → ∀ ci < htL layer, NarrAt t (chainIdxNat layer ob s1 ci) (res.2.getD ci 0)) ∧
        cost.steps ≤ 55000 ∧ cost.cycles ≤ 314000) := by
  have hL1 : 1 ≤ htL layer := htL_ge_1 layer
  have hL2 : htL layer ≤ 24 := htL_le_24 layer
  have hms : htW layer - 1 ≤ 79 := htW_sub1_le_79 layer
  have hnp : 1 ≤ (htL layer + 1) / 2 ∧ (htL layer + 1) / 2 ≤ 12 := by omega
  -- `hbt_leaf_loop` head (`rel 10..15`): `leaf < HT_PARAMS[layer].N`, so `bgeu s6, N` falls through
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
  have hpairs := hbtPairLoop_spec lay skSeed layer tree leaf (htL layer) (htW layer - 1) ob s1 targetLeaf saveV sp
    hl hlf hL1 hL2 hms htl_lt hns hsp_al hsp_lo hsp_hi ((htL layer + 1) / 2) 0 [] [] s1' (by omega)
    (by rw [if_neg (by omega)]; rfl) (by simp)
    (by rw [if_neg (by omega)]; exact hpc1)
    (by rw [hregsInit .x2 (by decide), hsp]) (by rw [hregsInit .x9 (by decide), hs1])
    (by rw [hregsInit .x18 (by decide), hs2]) (by rw [hregsInit .x20 (by decide), hs4])
    (by rw [hregsInit .x21 (by decide), hs5]) (by rw [hregsInit .x22 (by decide), hs6])
    (by simp [s1', hbtSymLeafInit.res, RegFile.get, E.eval])
    (by simp [s1', hbtSymLeafInit.res, RegFile.get, E.eval, hiMaskOf])
    (by rw [hregsInit .x26 (by decide), hs10]) (by rw [hregsInit .x27 (by decide), hs11])
    (by rw [hregsInit .x17 (by decide), hs17])
    (by rw [hmemInit, hsk0]) (by rw [hmemInit, hsk1]) (by intro i hi; cases hi)
    (fun h => by
      obtain ⟨hlt, hinj, hob, hs1b, hct, vf, hvf, hdigs⟩ := hsave h
      exact ⟨hlt, hinj, hob, hs1b, by rw [hmemInit]; exact hct, (fun ci hci => by cases hci), vf, hvf, fun ci hci =>
        ⟨(hdigs ci hci).1, by unfold MachineState.getByte; rw [hmemInit]; exact (hdigs ci hci).2⟩⟩)
  unfold leafM
  dsimp only
  refine (SimRun.bind (SimRun.steps_then hstHI hpairs)
    (fun s2 pRes c1 ⟨c1', ⟨hs2_pc, hlen1, hlen2, hs2_25, hs2_ebuf, hregsP, hhighP, hnarrP, hsvP, hstP, hcyP⟩, _, _⟩ _ => by
      -- `skip_top` test after the chain loop (`rel 108..110`) falls through to `hbt_wl`
      obtain ⟨kP, s2', hstPC, hkP, hs2'_pc, hregsPC, hmemPC⟩ :=
        hbtPostChain_spec lay layer leaf targetLeaf hl hlf htl_lt hns s2 hs2_pc
          (by rw [hregsP .x9 (by decide), hregsInit .x9 (by decide), hs1])
          (by rw [hregsP .x20 (by decide), hregsInit .x20 (by decide), hs4])
          (by rw [hregsP .x22 (by decide), hregsInit .x22 (by decide), hs6])
      have hlh := hbtLeafHash_spec lay layer tree leaf (htL layer) pRes.1 hl hlf hL1 hL2 hlen1
        (htWotsLeafBlocks_eq_div layer) s2' hs2'_pc
        (by rw [hregsPC .x9 (by decide), hregsP .x9 (by decide), hregsInit .x9 (by decide), hs1])
        (by rw [hregsPC .x18 (by decide), hregsP .x18 (by decide), hregsInit .x18 (by decide), hs2])
        (by rw [hregsPC .x22 (by decide), hregsP .x22 (by decide), hregsInit .x22 (by decide), hs6])
        (by rw [hregsPC .x25 (by decide), hs2_25])
        (by rw [hregsPC .x26 (by decide), hregsP .x26 (by decide), hregsInit .x26 (by decide), hs10])
        (fun i hi => by rw [hmemPC, hmemPC]; exact hs2_ebuf i hi)
      have hlh' : SimRun image s2 (hQuery (wireWotsLeaf layer tree leaf pRes.1)) (3 + 450)
          (fun t ans cost =>
            t.pc = base + BitVec.ofNat 64 (4 * 152) ∧
            t.getReg .x14 = nodeLo0 (merkleNodeOf ans) ∧
            t.getReg .x15 = nodeLo1 (merkleNodeOf ans) ∧
            t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
            t.getReg .x24 = 0#64 ∧
            t.getReg .x25 = BitVec.ofNat 64 leaf ∧
            HoutAt t ans ∧
            RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30] s2 t ∧
            MemEqOutside [(0x1000, 0x11c0), (0x1200, 0x1220)] s2 t ∧
            cost.steps ≤ 453 ∧ cost.cycles ≤ 1303) := by
        refine (SimRun.steps_then hstPC hlh).conseq (by omega) ?_
        rintro t ans c ⟨c', ⟨htpc, h14, h15, h16, h24, h25, hhout, hregsL, hmemL, hstL, hcyL⟩, _, rfl⟩ _
        exact ⟨htpc, h14, h15, h16, h24, h25, hhout,
          (hregsPC.mono (by decide)).trans hregsL (fun _ h => h) (fun _ h => h),
          fun a ha => (hmemL a ha).trans (hmemPC a),
          by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩
      exact hlh'.map (fun a => (a, pRes.2)))).conseq (m₂ := 55000) (by omega) ?_
  rintro t res c ⟨s2, pRes, c1, c2, ⟨c1', ⟨_, _, hlen2, _, _, hregsP, hhighP, hnarrP, hsvP, hstP, hcyP⟩, _, rfl⟩, _,
    ⟨a, ⟨htpc, h14, h15, h16, h24, h25, hhout, hregsL, hmemL, hstL, hcyL⟩, rfl⟩, _, rfl⟩ _
  have hL_disj : ∀ rng ∈ ([(0x1000, 0x11c0), (0x1200, 0x1220)] : List (Nat × Nat)), rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1 := by
    decide
  refine ⟨htpc, hlen2, h14, h15, h16, hhout,
    by rw [hregsL .x22 (by decide), hregsP .x22 (by decide), hregsInit .x22 (by decide), hs6],
    h24, h25,
    ((hregsInit.mono (by decide)).trans (hregsP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregsL.mono (by decide)) (fun _ h => h) (fun _ h => h),
    ((HighMemEqOutside.of_eq hmemInit).trans (hhighP.mono (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(0x1000, 0x11c0), by simp, le_rfl, by omega⟩
      · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩
      · exact ⟨(0x2800, 0x2980), by simp, le_rfl, le_rfl⟩
      · exact ⟨(0x2a00, 0x2a10), by simp, le_rfl, le_rfl⟩
      · exact ⟨(sp.toNat - 8, sp.toNat), by simp, le_rfl, le_rfl⟩))).trans
      ((HighMemEqOutside.of_memEqOutside hmemL).mono (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨(0x1000, 0x11c0), by simp, le_rfl, le_rfl⟩
        · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩)),
    ((NarrEqExcept.of_eq hmemInit).trans (hnarrP.mono (fun j ⟨h1, ci, _, hc2, hc3⟩ => ⟨h1, ci, hc2, hc3⟩))).trans
      (NarrEqExcept.of_memEqOutside hmemL hL_disj),
    fun h ci hci => (NarrEqExcept.of_memEqOutside (W := fun _ => False) hmemL hL_disj).narrAt
      ((hsave h).1 ci hci) (fun h => h) (hsvP h ci hci),
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.SignBuildTree
