import ShrincsGolfCandidate.Match.Machine.RodInit
import ShrincsGolfCandidate.Match.Machine.IfaceSign
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBase
import ShrincsGolfCandidate.Match.TopP

/-! # The keygen program computes `keygenIdealS searchP`, if `ht_tree` is correct (`HtTreeSpec3`) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs hiding hashMergeM_spec_buf
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

namespace KeygenTopP

abbrev PK (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)
theorem blk {cfg : Config} {k len fuel : Nat} {r : Result} (hrun : symRun cfg ((CODE_kg_start.drop k).take len) (PK k) fuel = some r) (h : k + len ≤ 36)
    (s : MachineState) (hpc : s.pc = PK k) (ho : r.obligs s) : Steps keygenImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hrun (CodeAt.sub codeAt_KG_kg_start k len h) s hpc ho
-- The jump to the table decoder, which does the first instruction of the program at its end and comes back to the second.
shrincs_block kE := symRun {} ((CODE_kg_start.drop 0).take 1) (PK 0) 40
shrincs_block k0 := symRun {} ((CODE_kg_start.drop 1).take 7) (PK 1) 40
shrincs_block k8 := symRun {} ((CODE_kg_start.drop 8).take 2) (PK 8) 40
shrincs_block k10 := symRun ⟨true⟩ ((CODE_kg_start.drop 10).take 6) (PK 10) 40
shrincs_block k16 := symRun {} ((CODE_kg_start.drop 16).take 13) (PK 16) 40
shrincs_block k29 := symRun ⟨true⟩ ((CODE_kg_start.drop 29).take 7) (PK 29) 40

theorem rpc {t u : MachineState} (k : Nat) (h : t.pc = u.getReg .x1 &&& ~~~1#64) (hx : u.getReg .x1 = PK k) (d : PK k &&& ~~~1#64 = PK k) : t.pc = PK k := by
  rw [h, hx, d]

/-- The public key in two words. -/
theorem read_pk (t : MachineState) (ans : BitVec 256) (h0 : t.getMem 32#64 = ans.extractLsb' 0 64) (h1 : t.getMem 40#64 = ans.extractLsb' 64 64) :
    readBuffer t 32 16 = pkRootOf ans := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [readBuffer_getLsbD t 32 16 i hi]
  have hb := getByte_aligned_eq t 32#64 (by decide) (i / 64) (i % 64 / 8) (by omega) (by simp; omega)
  rw [show (32#64 : Word).toNat + (8 * (i / 64) + i % 64 / 8) = 32 + i / 8 by simp; omega] at hb
  rw [hb, extractByte_getLsbD, show i % 64 / 8 * 8 + i % 8 = i % 64 by omega]
  have hw : t.getMem (32#64 + BitVec.ofNat 64 (8 * (i / 64))) = ans.extractLsb' (64 * (i / 64)) 64 := by
    rcases (show i / 64 = 0 ∨ i / 64 = 1 by omega) with h | h <;> rw [h]
    exacts [h0, h1]
  rw [hw, BitVec.getLsbD_extractLsb', pkRootOf, BitVec.getLsbD_extractLsb']
  simp only [show i % 8 < 8 by omega, show i % 64 < 64 by omega, show i < 128 by omega, decide_true, Bool.true_and, Nat.zero_add,
    show 64 * (i / 64) + i % 64 = i by omega]

/-- The two children of the root, or zeros after a failed search. -/
theorem top_run (t : MachineState) (hpc : t.pc = PK 8) (top : Option (VT × VT))
    (h : match top with | none => t.getReg .x10 = 0#64 | some p => t.getReg .x10 = 1#64 ∧ PairAt t ADDR_L3_HEAP (htShape 3) p) :
    ∃ u n, n ≤ 8 ∧ Steps keygenImage t n n u ∧ u.pc = PK 16 ∧ u.getReg .x3 = t.getReg .x3 ∧ u.getReg .x5 = 0x50000#64 ∧ NodeAt u 0x50040#64 ((top.map nodesOf).getD (0, 0)).1 ∧
      NodeAt u 0x50060#64 ((top.map nodesOf).getD (0, 0)).2 := by
  have s1 := blk k8 (by decide) t hpc trivial
  cases top with
  | none =>
    have p1 : (k8.res.toState t).pc = PK 10 := by
      change (if (t.getReg .x10 != 0#64) = true then _ else _) = _
      rw [h]; rfl
    have x1 : (k8.res.toState t).getReg .x5 = 0x50000#64 := rfl
    have s2 := blk k10 (by decide) (k8.res.toState t) p1 (by
      simp only [Result.obligs, k10.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x1]; decide)
    refine ⟨_, 8, le_rfl, s1.trans s2, rfl, rfl, x1, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      simp only [Result.toState, SymState.toState_getMem, k10.res, memEval, Addr.eval, E.eval, x1] <;> rfl
  | some p =>
    have p1 : (k8.res.toState t).pc = PK 16 := by
      change (if (t.getReg .x10 != 0#64) = true then _ else _) = _
      rw [h.1]; rfl
    have v : ∀ (x : VT) i, VTAt t ADDR_L3_HEAP x i → NodeAt t (ADDR_L3_HEAP + BitVec.ofNat 64 (32 * i)) x.val := by
      intro x i hx
      cases x with
      | low _ _ => exact hx.1
      | up _ _ _ => exact hx.1
    exact ⟨_, 2, by decide, s1, p1, rfl, rfl, v _ _ h.2.left, v _ _ h.2.right⟩

/-- The start: the table decoder leaves the metadata row of layer 3 and the search table of the top tree at `KG_SP69`, and sets `gp = 0x1000`. -/
theorem boot_run (sk : SecretKey) : ∃ d, Steps keygenImage (initialState submission69 .keygen sk) (1 + 1870) (1 + 1870) d ∧
    d.pc = PK 1 ∧ d.getReg .x2 = BitVec.ofNat 64 KG_SP69 ∧ d.getReg .x3 = 0x1000#64 ∧ d.getReg .x15 = BitVec.ofNat 64 KG_SP69 ∧ SkSeedInMem d (skSeedOf sk) ∧
    MetaAt d (BitVec.ofNat 64 KG_SP69) 3 ∧ MsTabAt d (BitVec.ofNat 64 (KG_SP69 + 128)) 3 := by
  obtain ⟨h1, h2, h3, hleb⟩ := keygen_init sk
  set s := initialState submission69 .keygen sk
  have hb := blk kE (by decide) s h1 trivial
  obtain ⟨d, hr, hp, hx2, hx3, hx15, hw, hm, -⟩ := RodecK.kg_run (kE.res.toState s) rfl h2 (hleb.of_getMem_eq fun _ _ => rfl)
  have hlo : ∀ a : Word, a.toNat < 0xfffd00 → d.getMem a = s.getMem a := fun a ha => hm a (.inl ha)
  have hw' : ∀ i < 96, d.getMem (BitVec.ofNat 64 (KG_SP69 + 8 * i)) = kroWords.getD i 0 := hw
  refine ⟨d, hb.trans hr, hp.trans (by decide), hx2, hx3, hx15, ⟨(hlo _ (by decide)).trans h3.1, (hlo _ (by decide)).trans h3.2⟩, fun i hi => ?_, fun i hi => ?_⟩
  · rw [bv_ofNat_add, hw' i (by omega)]
    exact kro_row i hi
  · rw [bv_ofNat_add, show KG_SP69 + 128 + 8 * i = KG_SP69 + 8 * (16 + i) by omega, hw' (16 + i) (by omega)]
    exact kro_tab i hi

/-- Steps of the whole program. -/
def KG_STEPS : Nat := trCyc 3 + msCyc 3 + trBl 3 + 2000

private def hmmBlkKg : List (BitVec 32) := CODE_hash_merge_m.take 17
shrincs_block hmmSymKg := symRun {} hmmBlkKg 0x1000#64 24
private theorem hmmIndepKg : allPcIndep hmmBlkKg = true := rfl
private theorem hmmPresKg : regFilePreserved hashMergeMClob hmmSymKg.res.st.regs = true := rfl

private theorem hashMergeM_spec_buf {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_m) (s : MachineState) (hpc : s.pc = base)
    (hgp : s.getReg .x3 = 0x1000#64)
    (kind layer word1 idx1 idx2 : Nat) (l r : Node)
    (ha0 : s.getReg .x10 = packHdr0 0 kind layer idx1 idx2 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 word1)
    (ha2 : s.getReg .x12 = nodeLo0 l)
    (ha3 : s.getReg .x13 = nodeLo1 l)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r)
    (ha6 : s.getReg .x16 = nodeLo1 r)
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind layer word1 idx1 idx2 0 [l, r]
    SimRun image s (hQuery q) 19
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        t.getReg .x10 = ADDR_HBUF ∧
        t.getReg .x12 = ADDR_HOUT ∧
        t.getMem ADDR_HBUF = packHdr0 0 kind layer idx1 idx2 0 (hiMaskOf [l, r]) ∧
        t.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 ∧
        c = ⟨19, 18 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  intro q
  have hsub : CodeAt image base hmmBlkKg := by simpa [hmmBlkKg] using CodeAt.sub hcode 0 17 (by decide)
  have hobl : hmmSymKg.res.obligs s := by simp [Result.obligs, hmmSymKg.res, Oblig.all]
  have hst1 := symRun_reloc hmmSymKg hmmIndepKg hsub s hpc hobl
  set u := hmmSymKg.res.st.toState s (hmmSymKg.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 17) := by
    simp only [hu, SymState.toState_pc, hmmSymKg.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeMClob s u := SymState.regsPreserved hmmPresKg s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [hmmSymKg.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 17 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, hmmSymKg.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, hmmSymKg.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, hmmSymKg.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, hmmSymKg.res, RegFile.get, E.eval, BinOp.eval, hgp, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hbuf0 : u.getMem ADDR_HBUF = packHdr0 0 kind layer idx1 idx2 0 (hiMaskOf [l, r]) := by
    simp only [hu, SymState.toState_getMem, hmmSymKg.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, ha0, ha4, ha7, ↓reduceIte]
    exact packHdr0_or_pair_hiN kind layer idx1 idx2 0 l r
  have hbuf1 : u.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 word1 := by
    simp [hu, SymState.toState_getMem, hmmSymKg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha1]
  have hq : hashInput u = q := by
    unfold q wireCircuit
    apply hashInput_eq_mkQuery u ADDR_HBUF 1 le_rfl _ hu10 hu11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; exact hbuf0
    · simpa using hbuf1
    · simp [hu, SymState.toState_getMem, hmmSymKg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha2, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymKg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha3, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymKg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha5, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymKg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha6, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymKg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
    · simp [hu, SymState.toState_getMem, hmmSymKg.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 18) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 18 rfl (writeHash u ans) hpc2)
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [hu12] at hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [writeHash_getReg, hregs1 .x1 (by decide)]
  · rw [MachineState.getMem_setPC]; exact hw.1
  · rw [MachineState.getMem_setPC]; exact hw.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.2
  · intro reg hreg; rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 reg hreg
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a ha
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · rw [MachineState.getReg_setPC, writeHash_getReg]; exact hu10
  · rw [MachineState.getReg_setPC, writeHash_getReg]; exact hu12
  · rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans ADDR_HBUF (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide)]
    exact hbuf0
  · rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans (ADDR_HBUF + 8#64) (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide) (by rw [hu12]; decide)]
    exact hbuf1
  · simp [ExecCost.add, q, wireCircuit, mkQuery_blocks]; decide

/-- The whole program: the tree, the root hash, the public key. -/
theorem all_run (HT : HtTreeSpec3Kg) (sk : SecretKey) :
    SimRun keygenImage (initialState submission69 .keygen sk) (keygenIdealS searchP sk) KG_STEPS (fun t pk c =>
      fetch keygenImage t = some (.base .ECALL) ∧ t.getReg .x5 = 1#64 ∧ t.getReg .x10 = 0#64 ∧ readBuffer t 32 16 = pk ∧
      Cost c (trCyc 3 + msCyc 3 + 2100) (trBl 3 + 1)) := by
  obtain ⟨d, hboot, h1, h2, hgp, h15, h3, h4, h5⟩ := boot_run sk
  have hs := hboot.trans (blk k0 (by decide) d h1 trivial)
  set u := k0.res.toState d
  have u2 : u.getReg .x2 = BitVec.ofNat 64 KG_SP69 := h2
  have u3 : u.getReg .x3 = 0x1000#64 := hgp
  have u15 : u.getReg .x15 = BitVec.ofNat 64 KG_SP69 := h15
  have u16 : u.getReg .x16 = BitVec.ofNat 64 (KG_SP69 + 128) := (congrArg (· + 128#64) h2).trans (by decide)
  have hT := HT u (skSeedOf sk) 0 ADDR_L3_HEAP (BitVec.ofNat 64 KG_SP69) (BitVec.ofNat 64 (KG_SP69 + 128)) rfl
    (by decide) rfl h4 (by decide) (by rw [u2]) (by decide) h5 (by decide) (by rw [u2]; decide) (by decide) h3
    (by unfold StackMS; rw [u2]; decide) u3 rfl rfl rfl u15 u16
  unfold keygenIdealS
  refine S2795.Machine.TreeT.steps_run (m := trCyc 3 + msCyc 3 + trBl 3 + 50) hs ?_ (by unfold KG_STEPS; simp only [k0.res]; omega)
  refine SimRun.bind_flat hT ?_
  rintro t ⟨nds, mids, top⟩ c ⟨⟨t1, tReg, -⟩, hc, -, htop⟩ _
  have tgp : t.getReg .x3 = 0x1000#64 := (tReg .x3 (by decide)).trans u3
  obtain ⟨t', n, hn, st, p', x3, x5, n0, n1⟩ := top_run t (rpc 8 t1 rfl (by decide)) top htop
  dsimp only
  generalize (top.map nodesOf).getD (0, 0) = p at n0 n1 ⊢
  have hs' := blk k16 (by decide) t' p' (by
    simp only [Result.obligs, k16.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x5]; decide)
  have rd : ∀ o : Word, t'.getMem (t'.getReg .x5 + o) = t'.getMem (0x50000#64 + o) := fun o => by rw [x5]
  set v := k16.res.toState t'
  have hM := hashMergeM_spec_buf codeAt_KG_hash_merge_m v rfl (x3.trans tgp) KIND_H_HT 3 0 0 8 p.1 p.2
    (show (8 <<< 28 ||| 12800#64 : Word) = packHdr0 0 KIND_H_HT 3 0 8 0 0 by decide) rfl
    ((rd _).trans n0.1) ((rd _).trans n0.2.1) ((rd _).trans n0.2.2) ((rd _).trans n1.1) ((rd _).trans n1.2.1) ((rd _).trans n1.2.2)
  refine S2795.Machine.TreeT.steps_run (m := 25) (st.trans hs') (SimRun.bind_flat hM (m₂ := 6) (ideal₂ := fun ans => pure (pkRootOf ans)) ?_) (by simp only [k16.res]; omega)
  rintro w ans c' ⟨w1, w2, w3, -, -, -, -, -, w12, -, -, rfl⟩ _
  have hb := blk k29 (by decide) w (rpc 29 w1 rfl (by decide)) (by
    simp only [Result.obligs, k29.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, w12]; decide)
  refine (SimRun.of_steps_val (pkRootOf ans) hb).conseq (by decide) ?_
  rintro x pk c'' ⟨rfl, rfl, rfl⟩ _
  refine ⟨?_, rfl, rfl, read_pk _ ans ?_ ?_, ?_⟩
  · rw [CodeAt.fetch_at codeAt_KG_kg_start 35 _ rfl (k29.res.toState w) rfl, decode_ecall]
  · rw [← w2, ← w12]; rfl
  · rw [← w3, ← w12]; rfl
  · obtain ⟨c1, c2⟩ := hc
    simp only [Cost, ExecCost.add, k0.res, k16.res, k29.res, ORACLE_QUERY_RISCV_CYCLES] at c1 c2 ⊢
    constructor <;> omega

end KeygenTopP

theorem kg_limit : KeygenTopP.KG_STEPS < CYCLE_LIMIT ∧ ORACLE_QUERY_RISCV_CYCLES * (trBl 3 + 1) + (trCyc 3 + msCyc 3 + 2100) + 1000 < CYCLE_LIMIT := by decide +kernel

/-- **The keygen program**: output, compressions and cycles. -/
theorem keygen_sim (HT : HtTreeSpec3Kg) (sk : SecretKey) : ExecSim
    (fun e pk blks _ => e.exit = .success ∧ readBuffer e.state 32 16 = pk ∧ e.compressions = blks ∧ e.cycles < CYCLE_LIMIT)
    (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission69 .keygen sk)) (keygenIdealS searchP sk) :=
  (KeygenTopP.all_run HT sk).halt kg_limit.1 fun t pk c ⟨h1, h2, h3, h4, h5⟩ _ => by
    refine ⟨h1, h2, ?_, h4, rfl, ?_⟩
    · rw [h3]; rfl
    · have hl := kg_limit.2
      have hb := Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES h5.2
      have := h5.1
      change c.cycles + 1 < CYCLE_LIMIT
      generalize trCyc 3 = X at *
      generalize msCyc 3 = Y at *
      generalize trBl 3 = Z at *
      omega

section
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleSpec
open ShrincsGolfCandidate.S2769.Top ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

/-- `ProgOkP` for keygen. -/
theorem keygen_ok_of (HT : HtTreeSpec3Kg) : ProgOkP layout69 images69 .keygen := by
  intro h sk
  have ho := eval_run_output submission69 .keygen sk h
  have hb := eval_run_compressions submission69 .keygen sk h
  have hy := eval_run_cycles submission69 .keygen sk h
  have hc := hashCalls_run submission69 .keygen sk h
  obtain ⟨h1, h2, h3, h4⟩ := (keygen_sim HT sk).eval h
  refine ⟨?_, (hb.trans h3).trans (Base.compBlocks_map h _ _).symm, (hc.trans ((keygen_sim HT sk).hashCalls_eq h)).trans (Base.hashCalls_map h _ _).symm, hy ▸ h4⟩
  refine ho.trans ((if_pos h1).trans ?_)
  change some (readBuffer _ 32 16) = evalWithAnswerFn h (some <$> keygenIdealS searchP sk)
  rw [evalWithAnswerFn_map]; exact congrArg some h2

end

end ShrincsGolfCandidate.S2769.Machine
