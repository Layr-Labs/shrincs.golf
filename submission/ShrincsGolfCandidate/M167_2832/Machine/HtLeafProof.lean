import ShrincsGolfCandidate.M167_2832.Machine.HtLeafPair
import ShrincsGolfCandidate.M167_2832.Machine.PisStartsProof
import ShrincsGolfCandidate.M167_2832.Machine.RepSpecs

/-!
# `M167_2832` WOTS+C Leaf Proof (`HtLeafProof.lean`)

Proves `htLeaf_spec` (`CODE_ht_leaf`, 116 insns + padding) once via `HtLeafCode`, matching
`Scheme.htLeafM skSeed layer tree lf digs` (PIS-2: two PRF calls in `pis_starts`, then the chain
loop over `c = 0 .. L - 1`, then the leaf hash) for both `digs = none` (`save_sig = 0`) and
`digs = some v` (`save_sig = 1`). On layers 0 to 2 the leaf is hashed twice (`leafCall_spec`).
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafPair
open ShrincsGolfCandidate.M167_2832.Machine.PisStartsProof
open ShrincsGolfCandidate.M167_2832.Machine.RepSpecs

set_option maxRecDepth 8000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

private def htlPro  : List (BitVec 32) := CODE_ht_leaf.take 21
private def htlArgs : List (BitVec 32) := (CODE_ht_leaf.drop 24).take 7
private def htlS11  : List (BitVec 32) := (CODE_ht_leaf.drop 32).take 1
private def htlFin  : List (BitVec 32) := (CODE_ht_leaf.drop 88).take 15
private def htlEp   : List (BitVec 32) := (CODE_ht_leaf.drop 105).take 10

shrincs_block htlProSym  := symRun {} htlPro  0x1000#64 28
shrincs_block htlArgsSym := symRun {} htlArgs 0x1000#64 10
shrincs_block htlS11Sym  := symRun {} htlS11  0x1000#64 4
shrincs_block htlFinSym  := symRun {} htlFin  0x1000#64 20
shrincs_block htlEpSym   := symRun {} htlEp   0x1000#64 14

private theorem htlIndepPro  : allPcIndep htlPro  = true := rfl
private theorem htlIndepArgs : allPcIndep htlArgs = true := rfl
private theorem htlIndepS11  : allPcIndep htlS11  = true := rfl
private theorem htlIndepFin  : allPcIndep htlFin  = true := rfl
private theorem htlIndepEp   : allPcIndep htlEp   = true := rfl

private def htlProRegs : List Reg := [.x2, .x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x24]
private def htlEpRegs  : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x24, .x27]

/-- Fast `O(n)` evaluator for symbolic stack-frame store lists: evaluates all `(addr, val)` pairs
    once against `s`, then resolves any saved slot by `Nodup` on `Nat` offsets. -/
theorem memEval_sp_slot {s : MachineState} {sp : Word} {m : List (Addr × E)}
    {slots : List (Nat × Word)} {k : Nat} {v : Word}
    (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (hm : m.map (fun p => (p.1.eval s, p.2.eval s)) =
      slots.map (fun q => (BitVec.ofNat 64 (sp.toNat - q.1), q.2)))
    (hnodup : (slots.map Prod.fst).Nodup)
    (hbound : ∀ q ∈ slots, q.1 ≤ 0x100000)
    (hmem : (k, v) ∈ slots) :
    memEval s m (BitVec.ofNat 64 (sp.toNat - k)) = v := by
  induction m generalizing slots with
  | nil =>
    cases slots with
    | nil => cases hmem
    | cons _ _ => simp at hm
  | cons p ps ih =>
    cases slots with
    | nil => simp at hm
    | cons q qs =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hm
      obtain ⟨⟨hpa, hpv⟩, htail⟩ := hm
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have hqB := hbound q List.mem_cons_self
      have hqsB : ∀ r ∈ qs, r.1 ≤ 0x100000 := fun r hr => hbound r (List.mem_cons_of_mem q hr)
      simp only [List.mem_cons] at hmem
      rcases hmem with hqk | hmem'
      · subst hqk
        rw [memEval, hpa, if_pos rfl, hpv]
      · have hne_k : k ≠ q.1 := fun h => hnodup.1 (h ▸ List.mem_map.mpr ⟨(k, v), hmem', rfl⟩)
        have hkB : k ≤ 0x100000 := hqsB (k, v) hmem'
        have hne_bv : BitVec.ofNat 64 (sp.toNat - k) ≠ p.1.eval s := by
          rw [hpa]; exact bv_ofNat_ne_of_lt (by omega) (by omega) (by omega)
        rw [memEval, if_neg hne_bv]
        exact ih htail hnodup.2 hqsB hmem'

private theorem htlPresPro  : regFilePreserved htlProRegs htlProSym.res.st.regs = true := rfl
private theorem htlPresArgs : regFilePreserved callerClob htlArgsSym.res.st.regs = true := rfl
private theorem htlPresS11  : regFilePreserved [.x27] htlS11Sym.res.st.regs = true := rfl
private theorem htlPresFin  : regFilePreserved callerClob htlFinSym.res.st.regs = true := rfl
private theorem htlPresEp   : regFilePreserved htlEpRegs  htlEpSym.res.st.regs  = true := rfl
private theorem htlMemArgs  : htlArgsSym.res.st.mem = [] := rfl
private theorem htlMemS11   : htlS11Sym.res.st.mem = [] := rfl
private theorem htlMemEp    : htlEpSym.res.st.mem = [] := rfl
private theorem htlZLoopEq : (CODE_ht_leaf.drop 21).take 3 = CODE_zeroLoop := by decide

private theorem htLeafPairsM_eq (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits) :
    htLeafPairsM skSeed layer tree lf digs =
      (pisPrfPairM skSeed layer tree lf >>= fun pp =>
        htLeafChainsM layer tree lf (pp.1.extractLsb' 0 128) (pp.1.extractLsb' 128 128)
          (pp.2.extractLsb' 0 128) (pp.2.extractLsb' 128 128) digs (htL layer) 0 [] []) := by
  simp only [htLeafPairsM, pisPrfPairM, bind_assoc, pure_bind]

private theorem htLeafCall_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (layer tree lf : Nat) (ends : List Node) (u7 : MachineState)
    (hu7pc : u7.pc = baseHnm + 0x138#64 + BitVec.ofNat 64 (4 * 103))
    (hf_ec2 : fetch image u7 = some (.base .ECALL))
    (hu7_5 : u7.getReg .x5 = 0#64) (hv_ec2 : hashArgumentsValid u7 = true)
    (hq_ec2 : hashInput u7 = wireWotsLeaf layer tree lf ends)
    (hu7_10 : u7.getReg .x10 = ADDR_WBUF) (hu7_12 : u7.getReg .x12 = ADDR_HOUT)
    (hhdr : u7.getMem ADDR_WBUF = packHdr0 0 KIND_WOTS_LEAF layer lf 0 0 (hiMaskOf ends))
    (hhdr8 : u7.getMem (ADDR_WBUF + 8#64) = BitVec.ofNat 64 tree) :
    SimRun image u7 (htLeafHashM layer tree lf ends) 37
      (fun u10 raw c =>
        u10.pc = (u7.pc + 4#64 + 4#64) &&& ~~~1#64 ∧
        u10.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) raw) ∧
        u10.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) raw) ∧
        u10.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) raw)) ∧
        RegsPreserved (.x1 :: .x13 :: houtNodeC1Clob) u7 u10 ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1640)] u7 u10 ∧
        c.steps ≤ 37 ∧
        c.cycles ≤ 38 + (6 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 6 + htLeafExtra layer ∧
        c.calls = 1 + htLeafExtra layer) := by
  obtain ⟨rep1Base, hrep1, hrep1J⟩ := hc.hlRep
  have he1 : htLeafExtra layer = 1 := rfl
  have hfoldL : htLeafHashM layer tree lf ends =
      (hQuery (wireWotsLeaf layer tree lf ends) >>= fun x =>
        hQuery (wireRep KIND_WOTS_LEAF layer tree lf 0 0 x)) := by
    simp [htLeafHashM, he1, repHashM, repStepsM, wireWotsLeafRep, bind_pure]
  rw [hfoldL]
  have hhash1 := SimRun.of_hash hf_ec2 hu7_5 hv_ec2 hq_ec2
  have hbindR := hhash1.bind (ideal₂ := fun x => hQuery (wireRep KIND_WOTS_LEAF layer tree lf 0 0 x)) (m₂ := 36)
    (P₂ := fun u8 x _ u10 raw c2 =>
      u10.pc = (u8.pc + 4#64) &&& ~~~1#64 ∧
      u10.getReg .x10 = nodeLo0 (merkleNodeOf 1 raw) ∧
      u10.getReg .x11 = nodeLo1 (merkleNodeOf 1 raw) ∧
      u10.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf 1 raw)) ∧
      RegsPreserved (.x1 :: houtNodeC1Clob) u8 u10 ∧
      MemEqOutside (repRange ADDR_WBUF) u8 u10 ∧
      c2.steps ≤ 36 ∧ c2.cycles ≤ 38 + ORACLE_QUERY_RISCV_CYCLES ∧ c2.blocks = 1 ∧ c2.calls = 1)
    (fun u8 x _ hu8 _ => by
      obtain ⟨rfl, _⟩ := hu8
      have hwo := writeHash_getMem_words u7 x; rw [hu7_12] at hwo
      have hu8pc : (writeHash u7 x).pc = baseHnm + 0x138#64 + BitVec.ofNat 64 (4 * 104) := by
        rw [writeHash_pc, hu7pc, BitVec.add_assoc]; exact congrArg (baseHnm + 0x138#64 + ·) (by decide)
      obtain ⟨off, hfj, htgt⟩ := hrep1J _ hu8pc
      have hneW : ∀ (k : Nat), k ≤ 8 → ADDR_WBUF + BitVec.ofNat 64 k ≠ ADDR_HOUT ∧
          ADDR_WBUF + BitVec.ofNat 64 k ≠ ADDR_HOUT + 8#64 ∧
          ADDR_WBUF + BitVec.ofNat 64 k ≠ ADDR_HOUT + 16#64 ∧
          ADDR_WBUF + BitVec.ofNat 64 k ≠ ADDR_HOUT + 24#64 := fun k hk => by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> exact fun h => by
          have htn := congrArg BitVec.toNat h
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_WBUF, ADDR_HOUT] at htn; omega
      have hw0 := hneW 0 (by decide); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw0
      have hw8 := hneW 8 (by decide)
      exact rep1Jal_spec hrep1 (writeHash u7 x) hfj htgt ADDR_WBUF (Or.inr rfl)
        KIND_WOTS_LEAF layer tree lf 0 (hiMaskOf ends) (by decide) x
        (by rw [writeHash_getReg, hu7_10]) (by rw [writeHash_getReg, hu7_12])
        (by rw [writeHash_getMem_ne u7 x _ (by rw [hu7_12]; exact hw0.1) (by rw [hu7_12]; exact hw0.2.1)
              (by rw [hu7_12]; exact hw0.2.2.1) (by rw [hu7_12]; exact hw0.2.2.2)]; exact hhdr)
        (by rw [writeHash_getMem_ne u7 x _ (by rw [hu7_12]; exact hw8.1) (by rw [hu7_12]; exact hw8.2.1)
              (by rw [hu7_12]; exact hw8.2.2.1) (by rw [hu7_12]; exact hw8.2.2.2)]; exact hhdr8)
        hwo.1 hwo.2.1 hwo.2.2.1 hwo.2.2.2)
  refine hbindR.conseq (by decide) ?_
  rintro u10 raw c ⟨u8, x, c1, c2, ⟨rfl, rfl⟩, _, ⟨h1, h2, h3, h4, hr, hm, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
  have hbl1 : (wireWotsLeaf layer tree lf ends).blocks = 6 := blocks_wireWotsLeaf layer tree lf ends
  refine ⟨by rw [h1, writeHash_pc], by rw [he1]; exact h2, by rw [he1]; exact h3, by rw [he1]; exact h4,
    fun r hr' => (hr r (fun h => hr' (by simp only [List.mem_cons] at h ⊢; rcases h with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inr h)))).trans (writeHash_getReg u7 x r),
    fun a ha => by
      have hA := ha (0x1000, 0x1060) (by simp)
      have hB := ha (0x1600, 0x1640) (by simp)
      have hW : ADDR_WBUF.toNat = 0x1600 := rfl
      rw [hm a (fun r hr => by simp only [repRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (dsimp only at hA hB ⊢; omega)),
        writeHash_getMem_ne u7 x a (by rw [hu7_12]; rintro rfl; revert hA; decide)
        (by rw [hu7_12]; rintro rfl; revert hA; decide) (by rw [hu7_12]; rintro rfl; revert hA; decide)
        (by rw [hu7_12]; rintro rfl; revert hA; decide)],
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add, hbl1, he1]; omega,
    by simp only [ExecCost.add, hbl1, he1, hblk2],
    by simp only [ExecCost.add, he1, hcal2]⟩

theorem htLeaf_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits)
    (hly : layer < 4) (hlf : lf < 4096)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (s : MachineState)
    (hpc : s.pc = baseHnm + 0x138#64)
    (hsp : s.getReg .x2 = sp)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 layer)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 lf)
    (ha3 : s.getReg .x13 = (if digs.isSome then 1#64 else 0#64))
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (htL layer))
    (ha5 : s.getReg .x15 = BitVec.ofNat 64 (htW layer - 1))
    (hsk : SkSeedInMem s skSeed)
    (hdigs : ∀ v, digs = some v → WotsDigsInMem s v (htL layer) ∧
      (∀ c < htL layer, wotsNat v c ≤ htW layer - 1)) :
    SimRun image s (htLeafM skSeed layer tree lf digs)
      (277 + htL layer * (379 + 19 * (htW layer - 1)))
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) res.1) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) res.1) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) res.1)) ∧
        (∀ v, digs = some v → res.2.length = htL layer ∧ SgChainsInMem t res.2) ∧
        (digs = none → res.2 = []) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (htlRange sp digs.isSome) s t ∧
        c.steps ≤ 277 + htL layer * (379 + 19 * (htW layer - 1)) ∧
        c.cycles ≤ 276 + htL layer * (379 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1)) +
          (8 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 2 + htL layer * (htW layer - 1) + 6 + htLeafExtra layer ∧
        c.calls = 2 + htL layer * (htW layer - 1) + 1 + htLeafExtra layer) := by
  set base := baseHnm + 0x138#64 with hbase
  have hcode : CodeAt image base (CODE_ht_leaf.take 104) := hc.hlPre
  have hsubPre : ∀ (a b : Nat), a + b ≤ 104 →
      CodeAt image (base + BitVec.ofNat 64 (4 * a)) ((CODE_ht_leaf.drop a).take b) := fun a b hab => by
    have h := CodeAt.sub hcode a b (by change a + b ≤ (CODE_ht_leaf.take 104).length; simp [CODE_ht_leaf]; omega)
    have heq : ((CODE_ht_leaf.take 104).drop a).take b = (CODE_ht_leaf.drop a).take b := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rwa [heq] at h
  have hL_vals : htL layer = 20 ∨ htL layer = 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> simp
  have hW_lt : htW layer - 1 < 65 := by
    unfold htW; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hsp128 : sp + 0xffffffffffffff80#64 = BitVec.ofNat 64 (sp.toNat - 128) :=
    bv_add_neg_const sp _ 128 hspHi (by omega) (by decide)
  have hsp120 : sp + 0xffffffffffffff88#64 = BitVec.ofNat 64 (sp.toNat - 120) :=
    bv_add_neg_const sp _ 120 hspHi (by omega) (by decide)
  have hsp112 : sp + 0xffffffffffffff90#64 = BitVec.ofNat 64 (sp.toNat - 112) :=
    bv_add_neg_const sp _ 112 hspHi (by omega) (by decide)
  have hsp104 : sp + 0xffffffffffffff98#64 = BitVec.ofNat 64 (sp.toNat - 104) :=
    bv_add_neg_const sp _ 104 hspHi (by omega) (by decide)
  have hsp96  : sp + 0xffffffffffffffa0#64 = BitVec.ofNat 64 (sp.toNat - 96)  :=
    bv_add_neg_const sp _ 96  hspHi (by omega) (by decide)
  have hsp88  : sp + 0xffffffffffffffa8#64 = BitVec.ofNat 64 (sp.toNat - 88)  :=
    bv_add_neg_const sp _ 88  hspHi (by omega) (by decide)
  have hsp80  : sp + 0xffffffffffffffb0#64 = BitVec.ofNat 64 (sp.toNat - 80)  :=
    bv_add_neg_const sp _ 80  hspHi (by omega) (by decide)
  have hsp56  : sp + 0xffffffffffffffc8#64 = BitVec.ofNat 64 (sp.toNat - 56)  :=
    bv_add_neg_const sp _ 56  hspHi (by omega) (by decide)
  have hsp32  : sp + 0xffffffffffffffe0#64 = BitVec.ofNat 64 (sp.toNat - 32)  :=
    bv_add_neg_const sp _ 32  hspHi (by omega) (by decide)
  have hsp128_back := bv_sub128_back sp hspLo hspHi
  have hspOff : ∀ k : Nat, k ≤ 12 →
      BitVec.ofNat 64 (sp.toNat - 128) + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (sp.toNat - 128 + 8 * k) := fun k _ => by
    rw [bv_ofNat_add]
  have hspValid : ∀ k : Nat, 8 ≤ k → k ≤ 128 → k % 8 = 0 →
      accessValid (BitVec.ofNat 64 (sp.toNat - k)) 8 = true := fun k hk0 hk hk8 =>
    accessValid_of_nat _ 8
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  -- 1. Prologue (`0..20`, 21 steps)
  have hsubPro : CodeAt image base htlPro := by
    simpa [htlPro] using hsubPre 0 21 (by decide)
  have hoblPro : htlProSym.res.obligs s := by
    dsimp only [Result.obligs, htlProSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    rw [hsp, hsp32, hsp56, hsp80, hsp88, hsp96, hsp104, hsp112, hsp120, hsp128]
    exact ⟨hspValid 32 (by decide) (by omega) (by decide), hspValid 56 (by decide) (by omega) (by decide),
      hspValid 80 (by decide) (by omega) (by decide), hspValid 88 (by decide) (by omega) (by decide),
      hspValid 96 (by decide) (by omega) (by decide), hspValid 104 (by decide) (by omega) (by decide),
      hspValid 112 (by decide) (by omega) (by decide), hspValid 120 (by decide) (by omega) (by decide),
      hspValid 128 (by decide) (by omega) (by decide)⟩
  have hstPro := symRun_reloc htlProSym htlIndepPro hsubPro s hpc hoblPro
  set u0 := htlProSym.res.st.toState s (htlProSym.res.pc.eval s + (base - 0x1000#64)) with hu0
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 21) := by
    rw [hu0, SymState.toState_pc]; dsimp only [htlProSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregPro : RegsPreserved htlProRegs s u0 := SymState.regsPreserved htlPresPro s _
  have hmemPro : MemEqOutside [(sp.toNat - 128, sp.toNat - 24)] s u0 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (sp.toNat - 128, sp.toNat - 24) (by simp)
    dsimp only [htlProSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval, E.eval, BinOp.eval] at this
       rw [hsp] at this
       first | rw [hsp32] at this | rw [hsp56] at this | rw [hsp80] at this | rw [hsp88] at this
             | rw [hsp96] at this | rw [hsp104] at this | rw [hsp112] at this | rw [hsp120] at this
             | rw [hsp128] at this
       rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega)
  have hu0_slots_eq : htlProSym.res.st.mem.map (fun p => (p.1.eval s, p.2.eval s)) =
      ([(32, s.getReg .x27), (56, s.getReg .x24), (80, s.getReg .x21), (88, s.getReg .x20),
        (96, s.getReg .x19), (104, s.getReg .x18), (112, s.getReg .x9), (120, s.getReg .x8),
        (128, s.getReg .x1)] : List (Nat × Word)).map
        (fun q => (BitVec.ofNat 64 (sp.toNat - q.1), q.2)) := by
    dsimp only [htlProSym.res, List.map, Addr.eval, E.eval, BinOp.eval]
    rw [hsp, hsp32, hsp56, hsp80, hsp88, hsp96, hsp104, hsp112, hsp120, hsp128]
  have hu0_sv : ∀ k v, (k, v) ∈ ([(32, s.getReg .x27), (56, s.getReg .x24), (80, s.getReg .x21),
      (88, s.getReg .x20), (96, s.getReg .x19), (104, s.getReg .x18), (112, s.getReg .x9),
      (120, s.getReg .x8), (128, s.getReg .x1)] : List (Nat × Word)) →
      u0.getMem (BitVec.ofNat 64 (sp.toNat - k)) = v := fun k v hmem => by
    rw [hu0, SymState.toState_getMem]
    exact memEval_sp_slot hspLo hspHi hu0_slots_eq (by dsimp only [List.map]; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)) hmem
  have hu0_saved :
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 128)) = s.getReg .x1 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 120)) = s.getReg .x8 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 112)) = s.getReg .x9 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 104)) = s.getReg .x18 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 96))  = s.getReg .x19 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 88))  = s.getReg .x20 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 80))  = s.getReg .x21 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 56))  = s.getReg .x24 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 32))  = s.getReg .x27 :=
    ⟨hu0_sv _ _ (by simp), hu0_sv _ _ (by simp), hu0_sv _ _ (by simp), hu0_sv _ _ (by simp),
     hu0_sv _ _ (by simp), hu0_sv _ _ (by simp), hu0_sv _ _ (by simp), hu0_sv _ _ (by simp),
     hu0_sv _ _ (by simp)⟩
  have hu0_sp : u0.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 128) := by
    rw [hu0, SymState.toState_getReg]; dsimp only [htlProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp, hsp128]
  -- 2. Zero loop (`21..23`, 48 iterations = 144 steps)
  have hsubZL : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) CODE_zeroLoop := by
    simpa [htlZLoopEq] using hsubPre 21 3 (by decide)
  obtain ⟨u1, hstZL, hu1pc, hregZL, hzero1, hmemZL⟩ :=
    zeroLoop_spec hsubZL 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide)
      47 0x1600 (by decide) le_rfl (by decide) u0 hu0pc
      (by rw [hu0, SymState.toState_getReg]; rfl)
      (by rw [hu0, SymState.toState_getReg]; rfl)
  have hu1pc' : u1.pc = base + BitVec.ofNat 64 (4 * 24) := by
    rw [hu1pc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
  have hmem_s_u1 : MemEqOutside [(0x1600, 0x1780), (sp.toNat - 128, sp.toNat - 24)] s u1 := fun a ha => by
    rw [hmemZL a (fun r hr => by simp at hr; subst hr; exact ha (0x1600, 0x1780) (by simp)),
      hmemPro a (fun r hr => by simp at hr; subst hr; exact ha (sp.toNat - 128, sp.toNat - 24) (by simp))]
  have hreg_s_u1 : ∀ r, r ∉ htlProRegs → r ≠ .x5 → u1.getReg r = s.getReg r := fun r hr h5 => by
    rw [hregZL r (by simp [h5]), hregPro r hr]
  have hu1_reg : ∀ r v, htlProSym.res.st.regs.get r = v → r ≠ .x5 → u1.getReg r = E.eval s v := by
    intro r v hrv h5
    rw [hregZL r (by simp [h5]), hu0, SymState.toState_getReg, hrv]
  have hu1_8  : u1.getReg .x8  = BitVec.ofNat 64 layer := by
    rw [hregZL .x8 (by decide), hu0, SymState.toState_getReg]; exact ha0
  have hu1_9  : u1.getReg .x9  = BitVec.ofNat 64 tree := by
    rw [hregZL .x9 (by decide), hu0, SymState.toState_getReg]; exact ha1
  have hu1_18 : u1.getReg .x18 = BitVec.ofNat 64 lf := by
    rw [hregZL .x18 (by decide), hu0, SymState.toState_getReg]; exact ha2
  have hu1_19 : u1.getReg .x19 = (if digs.isSome then 1#64 else 0#64) := by
    rw [hregZL .x19 (by decide), hu0, SymState.toState_getReg]; exact ha3
  have hu1_20 : u1.getReg .x20 = BitVec.ofNat 64 (htL layer) := by
    rw [hregZL .x20 (by decide), hu0, SymState.toState_getReg]; exact ha4
  have hu1_21 : u1.getReg .x21 = BitVec.ofNat 64 (htW layer - 1) := by
    rw [hregZL .x21 (by decide), hu0, SymState.toState_getReg]; exact ha5
  have hu1_24 : u1.getReg .x24 = 0#64 := by
    rw [hregZL .x24 (by decide), hu0, SymState.toState_getReg]; rfl
  have hu1_sp : u1.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 128) := by
    rw [hregZL .x2 (by decide), hu0_sp]
  -- 3. `pis_starts` argument block (`24..30`, 7 steps) + `jal pis_starts` (`31`)
  have hsubArgs : CodeAt image (base + BitVec.ofNat 64 (4 * 24)) htlArgs := by
    simpa [htlArgs] using hsubPre 24 7 (by decide)
  have hstArgs := symRun_reloc htlArgsSym htlIndepArgs hsubArgs u1 hu1pc'
    (by dsimp only [Result.obligs, htlArgsSym.res, Oblig.all])
  set u2 := htlArgsSym.res.st.toState u1 (htlArgsSym.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 24)) - 0x1000#64)) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 31) := by
    rw [hu2, SymState.toState_pc]; dsimp only [htlArgsSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregArgs : RegsPreserved callerClob u1 u2 := SymState.regsPreserved htlPresArgs u1 _
  have hmemArgs : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil htlMemArgs u1 _
  have hf_ps : fetch image u2 = some (.base (.JAL .x1 0x170#21)) := by
    rw [CodeAt.fetch_at hcode 31 0x170000ef#32 rfl u2 hu2pc]; rfl
  have hstCallPs := Steps.of_jal_ra hf_ps
  set u3 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 0x170#21) with hu3
  have hu3pc : u3.pc = baseHnm + 0x324#64 := by
    change u2.pc + signExtend21 0x170#21 = baseHnm + 0x324#64
    rw [hu2pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg (baseHnm + ·) (by decide)
  have hu3_1 : u3.getReg .x1 = base + BitVec.ofNat 64 (4 * 32) := by
    rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu2pc, BitVec.add_assoc]
    exact congrArg (base + ·) (by decide)
  have hu3_reg : ∀ r, r ≠ .x1 → u3.getReg r = u2.getReg r := fun r hr => by
    rw [hu3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
  have hu3_mem : ∀ a, u3.getMem a = u2.getMem a := fun a => by
    rw [hu3, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hmem_s_u3 : MemEqOutside [(0x1600, 0x1780), (sp.toNat - 128, sp.toNat - 24)] s u3 := fun a ha => by
    rw [hu3_mem, hmemArgs]; exact hmem_s_u1 a ha
  have hu3_10 : u3.getReg .x10 = BitVec.ofNat 64 layer := by
    rw [hu3_reg .x10 (by decide), hu2, SymState.toState_getReg]
    dsimp only [htlArgsSym.res, RegFile.get, E.eval]; exact hu1_8
  have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64 tree := by
    rw [hu3_reg .x11 (by decide), hu2, SymState.toState_getReg]
    dsimp only [htlArgsSym.res, RegFile.get, E.eval]; exact hu1_9
  have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 lf := by
    rw [hu3_reg .x12 (by decide), hu2, SymState.toState_getReg]
    dsimp only [htlArgsSym.res, RegFile.get, E.eval]; exact hu1_18
  have hu3_13 : u3.getReg .x13 = BitVec.ofNat 64 (htL layer) := by
    rw [hu3_reg .x13 (by decide), hu2, SymState.toState_getReg]
    dsimp only [htlArgsSym.res, RegFile.get, E.eval]; exact hu1_20
  have hu3_14 : u3.getReg .x14 = BitVec.ofNat 64 0x1610 := by
    rw [hu3_reg .x14 (by decide), hu2, SymState.toState_getReg]; rfl
  have hu3_15 : u3.getReg .x15 = BitVec.ofNat 64 4 := by
    rw [hu3_reg .x15 (by decide), hu2, SymState.toState_getReg]; rfl
  have hu3_sk : SkSeedInMem u3 skSeed :=
    hsk.of_memEqOutside hmem_s_u3
      (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> left <;> omega)
      (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> left <;> omega)
  have hps := pisStarts_spec hc.ps u3 hu3pc skSeed layer tree lf (htL layer) 0x1610 4 hly hlf
    (by omega) (by omega) (Or.inl rfl) (by decide) (by decide) (by omega) hu3_sk
    hu3_10 hu3_11 hu3_12 hu3_13 hu3_14 hu3_15
  have hrunPs := SimRun.steps_then (hstPro.trans (hstZL.trans (hstArgs.trans hstCallPs))) hps
  -- 4. Bind `(p0, p1)` -> `li s11, 0` -> chain loop -> leaf hash -> `hout_nodem` -> epilogue
  unfold htLeafM
  rw [htLeafPairsM_eq, bind_assoc]
  have hbindPs := hrunPs.bind
    (ideal₂ := fun pp => do
      let (ends, mids) ← htLeafChainsM layer tree lf (pp.1.extractLsb' 0 128) (pp.1.extractLsb' 128 128)
          (pp.2.extractLsb' 0 128) (pp.2.extractLsb' 128 128) digs (htL layer) 0 [] []
      let raw ← htLeafHashM layer tree lf ends
      pure (raw, mids))
    (m₂ := 1 + htL layer * (115 + 19 * (htW layer - 1)) + 64)
    (P₂ := fun _ _ _ t res c2 =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) res.1) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) res.1) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) res.1)) ∧
      (∀ v, digs = some v → res.2.length = htL layer ∧ SgChainsInMem t res.2) ∧
      (digs = none → res.2 = []) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside (htlRange sp digs.isSome) s t ∧
      c2.steps ≤ 1 + htL layer * (115 + 19 * (htW layer - 1)) + 64 ∧
      c2.cycles ≤ 1 + htL layer * (115 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1)) + 65 +
        (6 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
      c2.blocks = htL layer * (htW layer - 1) + 6 + htLeafExtra layer ∧
      c2.calls = htL layer * (htW layer - 1) + 1 + htLeafExtra layer)
    (fun u4 pp c1 hP1 _ => by
      obtain ⟨c1', ⟨hu4pc, hu4_starts, hregPs, hmemPs, _, _, _, _⟩, _, rfl⟩ := hP1
      have hu4pc' : u4.pc = base + BitVec.ofNat 64 (4 * 32) := by
        rw [hu4pc, hu3_1]; exact bv_ret_align hcode 32
      have hreg_u3_u4 : ∀ r, r ∉ pisStartsClob → u4.getReg r = u3.getReg r := hregPs
      have hmem_s_u4 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (sp.toNat - 128, sp.toNat - 24)] s u4 :=
        fun a ha => by
          rw [hmemPs a (fun r hr => by
              simp at hr; rcases hr with rfl | rfl
              · exact ha (0x1000, 0x1060) (by simp)
              · have h1 := ha (0x1600, 0x1780) (by simp)
                rcases hL_vals with hL | hL <;> rw [hL] at * <;> omega),
            hmem_s_u3 a (fun r hr => by
              simp at hr; rcases hr with rfl | rfl
              · exact ha (0x1600, 0x1780) (by simp)
              · exact ha (sp.toNat - 128, sp.toNat - 24) (by simp))]
      -- `li s11, 0` (`32`)
      have hsubS11 : CodeAt image (base + BitVec.ofNat 64 (4 * 32)) htlS11 := by
        simpa [htlS11] using hsubPre 32 1 (by decide)
      have hstS11 := symRun_reloc htlS11Sym htlIndepS11 hsubS11 u4 hu4pc'
        (by dsimp only [Result.obligs, htlS11Sym.res, Oblig.all])
      set u5 := htlS11Sym.res.st.toState u4 (htlS11Sym.res.pc.eval u4 + ((base + BitVec.ofNat 64 (4 * 32)) - 0x1000#64)) with hu5
      have hu5pc : u5.pc = baseHnm + 0x138#64 + BitVec.ofNat 64 (4 * 33) := by
        rw [hu5, SymState.toState_pc]; dsimp only [htlS11Sym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hregS11 : RegsPreserved [.x27] u4 u5 := SymState.regsPreserved htlPresS11 u4 _
      have hmemS11 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil htlMemS11 u4 _
      have hu5_27 : u5.getReg .x27 = BitVec.ofNat 64 0 := by
        rw [hu5, SymState.toState_getReg]; rfl
      -- registers carried from `u1` to `u5`
      have hcarry : ∀ r, r ∉ pisStartsClob → r ∉ callerClob → r ≠ .x27 → r ≠ .x1 →
          u5.getReg r = u1.getReg r := fun r h1 h2 h3 h4 => by
        rw [hregS11 r (by simp [h3]), hreg_u3_u4 r h1, hu3_reg r h4, hregArgs r h2]
      have hwb0 : WbufPisInv u5 ([] : List Node).reverse pp.1 pp.2 (htL layer) := by
        refine ⟨fun j hj => by simp at hj, fun j _ hj2 => ?_, fun a h1 h2 h8 => ?_⟩
        · obtain ⟨h0, h8⟩ := hu4_starts j hj2
          rw [hmemS11, hmemS11, show 0x1610 + 16 * j = 0x1610 + j * 2 ^ 4 by ring,
            show 0x1618 + 16 * j = 0x1610 + j * 2 ^ 4 + 8 by ring]
          exact ⟨h0, h8⟩
        · rw [hmemS11, hmemPs (BitVec.ofNat 64 a) (fun r hr => by
              simp at hr; rcases hr with rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            hu3_mem, hmemArgs]
          exact hzero1 a (by omega) h2 h8
      have hloop := htlChainLoop_spec hc layer tree lf pp.1 pp.2 digs hly hlf sp hsp8 hspLo hspHi
        (htL layer - 1) [] [] u5 (by omega) (by simp; omega) (fun _ => by simp; omega) (fun _ => rfl)
        hu5pc
        (by rw [hcarry .x2 (by decide) (by decide) (by decide) (by decide), hu1_sp])
        (by rw [hcarry .x8 (by decide) (by decide) (by decide) (by decide), hu1_8])
        (by rw [hcarry .x9 (by decide) (by decide) (by decide) (by decide), hu1_9])
        (by rw [hcarry .x18 (by decide) (by decide) (by decide) (by decide), hu1_18])
        (by rw [hcarry .x19 (by decide) (by decide) (by decide) (by decide), hu1_19])
        (by rw [hcarry .x20 (by decide) (by decide) (by decide) (by decide), hu1_20])
        (by rw [hcarry .x21 (by decide) (by decide) (by decide) (by decide), hu1_21])
        (by rw [hcarry .x24 (by decide) (by decide) (by decide) (by decide), hu1_24]; rfl)
        (by rw [hu5_27, show htL layer - (htL layer - 1 + 1) = 0 by omega])
        hwb0
        (fun v hv => by
          obtain ⟨hd1, hd2⟩ := hdigs v hv
          refine ⟨hd1.of_memEqOutside (fun a ha => by rw [hmemS11]; exact hmem_s_u4 a ha) (fun c hcl r hr => by
            simp at hr; rcases hr with rfl | rfl | rfl <;>
              (rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)),
            hd2, fun j hj => by simp at hj⟩)
      have hloopEq : htLeafChainsM layer tree lf (pp.1.extractLsb' 0 128) (pp.1.extractLsb' 128 128)
          (pp.2.extractLsb' 0 128) (pp.2.extractLsb' 128 128) digs (htL layer) 0 [] [] =
          htLeafChainsM layer tree lf (pp.1.extractLsb' 0 128) (pp.1.extractLsb' 128 128)
          (pp.2.extractLsb' 0 128) (pp.2.extractLsb' 128 128) digs (htL layer - 1 + 1)
          (htL layer - (htL layer - 1 + 1)) [] [] := by
        rw [show htL layer - 1 + 1 = htL layer by omega, Nat.sub_self]
      rw [hloopEq]
      have hrunLoop := SimRun.steps_then hstS11 hloop
      have hbind := hrunLoop.bind
        (ideal₂ := fun em => do
          let raw ← htLeafHashM layer tree lf em.1
          pure (raw, em.2))
        (m₂ := 64)
        (P₂ := fun _ em _ t res c2 =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) res.1) ∧
          t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) res.1) ∧
          t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) res.1)) ∧
          (∀ v, digs = some v → res.2.length = htL layer ∧ SgChainsInMem t res.2) ∧
          (digs = none → res.2 = []) ∧
          RegsPreserved callerClob s t ∧
          MemEqOutside (htlRange sp digs.isSome) s t ∧
          c2.steps ≤ 64 ∧
          c2.cycles ≤ 65 + (6 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
          c2.blocks = 6 + htLeafExtra layer ∧
          c2.calls = 1 + htLeafExtra layer)
        (fun u6 em c1 hP1 _ => by
          obtain ⟨c1', ⟨hu6pc, hendsLen, hu6_24, hwb6, hsgv6, hgn6, hregLoop, hmemLoop, _, _, _, _⟩, _, rfl⟩ := hP1
          have hmem_s_u6 : MemEqOutside (htlRange sp digs.isSome) s u6 := fun a ha => by
            rw [hmemLoop a (fun r hr => by
                cases hds : digs.isSome <;> simp only [hds, Bool.false_eq_true, ↓reduceIte, htlLoopRange, htlRange,
                  List.mem_cons, List.not_mem_nil, or_false] at ha hr
                · rcases hr with rfl | rfl
                  · exact ha (0x1000, 0x1060) (by simp)
                  · have h1 := ha (0x1600, 0x1780) (by simp); omega
                · rcases hr with rfl | rfl | rfl | rfl
                  · exact ha (0x1000, 0x1060) (by simp)
                  · have h1 := ha (0x1600, 0x1780) (by simp); omega
                  · exact ha (0x5c800, 0x5cac0) (by simp)
                  · have h3 := ha (sp.toNat - 128, sp.toNat) (by simp); omega),
              hmemS11, hmem_s_u4 a (fun r hr => by
                simp at hr; rcases hr with rfl | rfl | rfl
                · cases hds : digs.isSome <;> exact ha (0x1000, 0x1060) (by simp [htlRange, hds])
                · cases hds : digs.isSome <;> exact ha (0x1600, 0x1780) (by simp [htlRange, hds])
                · have h3 : a.toNat < sp.toNat - 128 ∨ sp.toNat ≤ a.toNat := by
                    cases hds : digs.isSome <;> exact ha (sp.toNat - 128, sp.toNat) (by simp [htlRange, hds])
                  omega)]
          have hreg6 : ∀ r, r ∉ htlLoopClob → u6.getReg r = u5.getReg r := hregLoop
          have hu6_8  : u6.getReg .x8  = BitVec.ofNat 64 layer := by
            rw [hreg6 .x8 (by decide), hcarry .x8 (by decide) (by decide) (by decide) (by decide), hu1_8]
          have hu6_9  : u6.getReg .x9  = BitVec.ofNat 64 tree := by
            rw [hreg6 .x9 (by decide), hcarry .x9 (by decide) (by decide) (by decide) (by decide), hu1_9]
          have hu6_18 : u6.getReg .x18 = BitVec.ofNat 64 lf := by
            rw [hreg6 .x18 (by decide), hcarry .x18 (by decide) (by decide) (by decide) (by decide), hu1_18]
          have hu6_sp : u6.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 128) := by
            rw [hreg6 .x2 (by decide), hcarry .x2 (by decide) (by decide) (by decide) (by decide), hu1_sp]
          have hsubFin : CodeAt image (base + BitVec.ofNat 64 (4 * 88)) htlFin := by
            simpa [htlFin] using hsubPre 88 15 (by decide)
          have hstFin := symRun_reloc htlFinSym htlIndepFin hsubFin u6 hu6pc
            (by dsimp only [Result.obligs, htlFinSym.res, Oblig.all])
          set u7 := htlFinSym.res.st.toState u6 (htlFinSym.res.pc.eval u6 + ((base + BitVec.ofNat 64 (4 * 88)) - 0x1000#64)) with hu7
          have hu7pc : u7.pc = base + BitVec.ofNat 64 (4 * 103) := by
            rw [hu7, SymState.toState_pc]; dsimp only [htlFinSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
          have hregFin : RegsPreserved callerClob u6 u7 := SymState.regsPreserved htlPresFin u6 _
          have hmemFin : MemEqOutside [(0x1600, 0x1610)] u6 u7 := by
            apply SymState.memEqOutside u6 _
            intro kv hkv a ha
            have h0 := ha (0x1600, 0x1610) (by simp)
            dsimp only [htlFinSym.res] at hkv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
            rcases hkv with rfl | rfl <;>
              (intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval] at this; simp at this; omega)
          have hu7_5  : u7.getReg .x5  = 0#64      := by rw [hu7, SymState.toState_getReg]; rfl
          have hu7_10 : u7.getReg .x10 = ADDR_WBUF := by rw [hu7, SymState.toState_getReg]; rfl
          have hu7_11 : u7.getReg .x11 = 384#64    := by rw [hu7, SymState.toState_getReg]; rfl
          have hu7_12 : u7.getReg .x12 = ADDR_HOUT := by rw [hu7, SymState.toState_getReg]; rfl
          have hf_ec2 : fetch image u7 = some (.base .ECALL) := by
            rw [CodeAt.fetch_at hcode 103 0x00000073#32 rfl u7 hu7pc, decode_ecall]
          have hv_ec2 : hashArgumentsValid u7 = true :=
            hashArgumentsValid_of u7 ADDR_WBUF ADDR_HOUT 6 hu7_10 hu7_11 hu7_12 (by decide) (by decide) (by decide) (by decide) (by decide)
          have hhdr : u7.getMem 0x1600#64 = packHdr0 0 KIND_WOTS_LEAF layer lf 0 0 (hiMaskOf em.1) := by
            rw [hu7, SymState.toState_getMem]
            dsimp only [htlFinSym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte]
            dsimp only [E.eval, BinOp.eval]
            rw [hu6_8, hu6_18, hu6_24, show (12#64 : Word).toNat % 64 = 12 from by decide,
              show (16#64 : Word).toNat % 64 = 16 from by decide,
              show (40#64 : Word).toNat % 64 = 40 from by decide]
            have hhiLt : hiMaskOf em.1 < 2 ^ 24 := lt_trans (hiMaskOf_lt_pow em.1) (Nat.pow_lt_pow_right (by decide) (by omega))
            exact packHdr0_wotsLeaf layer lf (hiMaskOf em.1) (by omega) hlf hhiLt
          have hhdr8 : u7.getMem 0x1608#64 = BitVec.ofNat 64 tree := by
            rw [hu7, SymState.toState_getMem]
            dsimp only [htlFinSym.res, memEval, Addr.eval]
            simp only [BitVec.reduceEq, ↓reduceIte]
            dsimp only [E.eval]
            exact hu6_9
          have hq_ec2 : hashInput u7 = wireWotsLeaf layer tree lf em.1 := by
            unfold wireWotsLeaf wireCircuit
            apply hashInput_eq_mkQuery u7 ADDR_WBUF 6 (by decide) _ hu7_10 hu7_11 (by decide) (by decide)
            intro j hj
            by_cases hj0 : j = 0
            · subst hj0; exact hhdr
            · by_cases hj1 : j = 1
              · subst hj1; exact hhdr8
              · simp only [hj0, hj1, ↓reduceIte]
                have hadd : ADDR_WBUF + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (0x1600 + 8 * j) := by
                  rw [show ADDR_WBUF = BitVec.ofNat 64 0x1600 from rfl, bv_ofNat_add]
                rw [hadd, hmemFin _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
                by_cases hlt : (j - 2) / 2 < em.1.length
                · unfold nodesPayloadWord
                  have hge : em.1[(j - 2) / 2]? = some (em.1.getD ((j - 2) / 2) 0) := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
                  rw [hge]; dsimp only
                  have hslot := hwb6.1 ((j - 2) / 2) hlt
                  by_cases hpar : (j - 2) % 2 = 0
                  · rw [if_pos hpar, show 0x1600 + 8 * j = 0x1610 + 16 * ((j - 2) / 2) by omega]; exact hslot.1
                  · rw [if_neg hpar, show 0x1600 + 8 * j = 0x1618 + 16 * ((j - 2) / 2) by omega]; exact hslot.2
                · unfold nodesPayloadWord
                  have hnone : em.1[(j - 2) / 2]? = none := List.getElem?_eq_none (by omega)
                  rw [hnone]; dsimp only
                  exact hwb6.2 (0x1600 + 8 * j) (by omega) (by omega) (by omega)
          have hcall := htLeafCall_spec hc layer tree lf em.1 u7 (by rw [hu7pc, hbase]) hf_ec2 hu7_5 hv_ec2 hq_ec2 hu7_10 hu7_12 hhdr hhdr8
          have hhash2 := SimRun.steps_then hstFin hcall
          have hfin := SimRun.then_exists_steps hhash2 (k := 11)
            (Q := fun t raw c2 =>
              t.pc = s.getReg .x1 &&& ~~~1#64 ∧
              t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) raw) ∧
              t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) raw) ∧
              t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) raw)) ∧
              (∀ v, digs = some v → em.2.length = htL layer ∧ SgChainsInMem t em.2) ∧
              (digs = none → em.2 = []) ∧
              RegsPreserved callerClob s t ∧
              MemEqOutside (htlRange sp digs.isSome) s t ∧
              c2.steps ≤ 64 ∧
              c2.cycles ≤ 65 + (6 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
              c2.blocks = 6 + htLeafExtra layer ∧
              c2.calls = 1 + htLeafExtra layer)
            (fun u10 raw c2 hP2 _ => by
              obtain ⟨c2', ⟨hu10pc, hu10_10, hu10_11, hu10_12, hregC, hmemC, hcst, hccy, hcbl, hcca⟩, _, rfl⟩ := hP2
              have hu10pc' : u10.pc = base + BitVec.ofNat 64 (4 * 105) := by
                rw [hu10pc, hu7pc, show base + BitVec.ofNat 64 (4 * 103) + 4#64 + 4#64 = base + BitVec.ofNat 64 (4 * 105) from by
                  simp only [BitVec.add_assoc]; exact congrArg (base + ·) (by decide)]
                exact bv_ret_align hcode 105
              have hmem_u6_to_u10 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1640)] u6 u10 := fun a ha => by
                have h1 := ha (0x1600, 0x1640) (by simp)
                rw [hmemC a ha]
                exact hmemFin a (fun r hr => by simp at hr; subst hr; dsimp only at h1 ⊢; omega)
              have hmem_s_u10 : MemEqOutside (htlRange sp digs.isSome) s u10 := fun a ha => by
                rw [hmem_u6_to_u10 a (fun r hr => by
                  simp at hr; rcases hr with rfl | rfl
                  · cases hds : digs.isSome <;> exact ha (0x1000, 0x1060) (by simp [htlRange, hds])
                  · have h1 : a.toNat < 0x1600 ∨ 0x1780 ≤ a.toNat := by
                      cases hds : digs.isSome <;> exact ha (0x1600, 0x1780) (by simp [htlRange, hds])
                    omega), hmem_s_u6 a ha]
              have hu10_sp : u10.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 128) := by
                rw [hregC .x2 (by decide), hregFin .x2 (by decide), hu6_sp]
              have hu10_slot_eq : ∀ k : Nat, k ≤ 12 →
                  u10.getMem (BitVec.ofNat 64 (sp.toNat - 128 + 8 * k)) = u0.getMem (BitVec.ofNat 64 (sp.toNat - 128 + 8 * k)) := by
                intro k hk
                rw [hmem_u6_to_u10 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
                  hmemLoop _ (fun r hr => by
                    cases hds : digs.isSome <;> simp only [hds, Bool.false_eq_true, ↓reduceIte, htlLoopRange, List.mem_cons, List.not_mem_nil, or_false] at hr
                    · rcases hr with rfl | rfl <;> (right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
                    · rcases hr with rfl | rfl | rfl | rfl
                      · right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
                      · right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
                      · right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
                      · left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
                  hmemS11,
                  hmemPs _ (fun r hr => by
                    simp at hr; rcases hr with rfl | rfl <;> (right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
                  hu3_mem, hmemArgs,
                  hmemZL _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
              have hsubEp : CodeAt image (base + BitVec.ofNat 64 (4 * 105)) htlEp := by
                have h := CodeAt.sub hc.hlPost 0 10 (by decide)
                simpa [htlEp, hbase] using h
              have hoblEp : htlEpSym.res.obligs u10 := by
                dsimp only [Result.obligs, htlEpSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
                rw [hu10_sp]
                have hv : ∀ k : Nat, k ≤ 12 →
                    accessValid (BitVec.ofNat 64 (sp.toNat - 128) + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk => by
                  rw [hspOff k hk]
                  exact accessValid_of_nat _ 8
                    (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
                    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
                exact ⟨hv 12 (by decide), hv 9 (by decide), hv 6 (by decide), hv 5 (by decide),
                  hv 4 (by decide), hv 3 (by decide), hv 2 (by decide), hv 1 (by decide),
                  by simpa using hv 0 (by decide)⟩
              have hstEp := symRun_reloc htlEpSym htlIndepEp hsubEp u10 hu10pc' hoblEp
              set u11 := htlEpSym.res.st.toState u10 (htlEpSym.res.pc.eval u10 + ((base + BitVec.ofNat 64 (4 * 105)) - 0x1000#64)) with hu11
              have hu11pc : u11.pc = base + BitVec.ofNat 64 (4 * 115) := by
                rw [hu11, SymState.toState_pc]; dsimp only [htlEpSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
              have hret := Steps.of_ret hc.hlPost 10 (by decide) u11
                (by rw [hu11pc, hbase]; simp only [BitVec.add_assoc]; congr 1)
              have hregEp : RegsPreserved htlEpRegs u10 u11 := SymState.regsPreserved htlPresEp u10 _
              have hmemEp : ∀ a, u11.getMem a = u10.getMem a := SymState.memEq_of_nil htlMemEp u10 _
              refine ⟨_, 11, 11, le_rfl, Steps.of_eq (hstEp.trans hret) rfl rfl,
                ?_, ?_, ?_, ?_, ?_, hgn6, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · change u11.getReg .x1 &&& ~~~1#64 = _
                rw [hu11, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval]
                rw [hu10_sp, show BitVec.ofNat 64 (sp.toNat - 128) = BitVec.ofNat 64 (sp.toNat - 128 + 8 * 0) from by simp,
                  hu10_slot_eq 0 (by decide)]; simpa using congrArg (· &&& ~~~1#64) hu0_saved.1
              · rw [MachineState.getReg_setPC, hregEp .x10 (by decide), hu10_10]
              · rw [MachineState.getReg_setPC, hregEp .x11 (by decide), hu10_11]
              · rw [MachineState.getReg_setPC, hregEp .x12 (by decide), hu10_12]
              · intro v hv
                obtain ⟨hl2, hsg2⟩ := hsgv6 v hv
                refine ⟨hl2, fun j hj => ?_⟩
                have hj22 : j < 22 := by omega
                have hja : ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j) = BitVec.ofNat 64 (0x5c800 + 32 * j) := by
                  rw [show ADDR_SG_CHAINS = BitVec.ofNat 64 0x5c800 from rfl, bv_ofNat_add]
                have hja8 : BitVec.ofNat 64 (0x5c800 + 32 * j) + 8#64 = BitVec.ofNat 64 (0x5c808 + 32 * j) := by
                  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
                have hja16 : BitVec.ofNat 64 (0x5c800 + 32 * j) + 16#64 = BitVec.ofNat 64 (0x5c810 + 32 * j) := by
                  rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
                have hnd := hsg2 j hj
                have hnd_u10 := hnd.of_memEqOutside hmem_u6_to_u10
                  (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; rw [hja, bv_ofNat_toNat_of_lt (by omega)]; omega))
                  (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; rw [hja, hja8, bv_ofNat_toNat_of_lt (by omega)]; omega))
                  (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; rw [hja, hja16, bv_ofNat_toNat_of_lt (by omega)]; omega))
                exact ⟨by rw [MachineState.getMem_setPC, hmemEp]; exact hnd_u10.1,
                  by rw [MachineState.getMem_setPC, hmemEp]; exact hnd_u10.2.1,
                  by rw [MachineState.getMem_setPC, hmemEp]; exact hnd_u10.2.2⟩
              · intro r hr
                rw [MachineState.getReg_setPC]
                have hrest : ∀ (r' : Reg) (k : Nat), k ≤ 12 →
                    u11.getReg r' = u10.getMem (BitVec.ofNat 64 (sp.toNat - 128) + BitVec.ofNat 64 (8 * k)) →
                    u0.getMem (BitVec.ofNat 64 (sp.toNat - 128 + 8 * k)) = s.getReg r' →
                    u11.getReg r' = s.getReg r' := fun r' k hk h1 h2 => by
                  rw [h1, hspOff k hk, hu10_slot_eq k hk, h2]
                have hthru : ∀ r', r' ∉ htlEpRegs → r' ∉ Reg.x1 :: .x13 :: houtNodeC1Clob → r' ∉ callerClob → r' ∉ htlLoopClob →
                    r' ∉ pisStartsClob → r' ∉ htlProRegs → r' ≠ .x5 → r' ≠ .x1 → r' ≠ .x27 →
                    u11.getReg r' = s.getReg r' := fun r' h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
                  rw [hregEp r' h1, hregC r' h2, hregFin r' h3,
                    hreg6 r' h4, hcarry r' h5 h3 h9 h8, hreg_s_u1 r' h6 h7]
                cases r with
                | x0 | x3 | x4 | x22 | x23 | x25 | x26 =>
                  exact hthru _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide)
                | x2 =>
                  rw [hu11, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, BinOp.eval]
                  rw [hu10_sp, hsp128_back, hsp]
                | x8  => exact hrest .x8  1  (by decide) (by rw [hu11, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu10_sp]) (by simpa [show sp.toNat - 128 + 8 * 1 = sp.toNat - 120 by omega] using hu0_saved.2.1)
                | x9  => exact hrest .x9  2  (by decide) (by rw [hu11, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu10_sp]) (by simpa [show sp.toNat - 128 + 8 * 2 = sp.toNat - 112 by omega] using hu0_saved.2.2.1)
                | x18 => exact hrest .x18 3  (by decide) (by rw [hu11, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu10_sp]) (by simpa [show sp.toNat - 128 + 8 * 3 = sp.toNat - 104 by omega] using hu0_saved.2.2.2.1)
                | x19 => exact hrest .x19 4  (by decide) (by rw [hu11, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu10_sp]) (by simpa [show sp.toNat - 128 + 8 * 4 = sp.toNat - 96 by omega] using hu0_saved.2.2.2.2.1)
                | x20 => exact hrest .x20 5  (by decide) (by rw [hu11, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu10_sp]) (by simpa [show sp.toNat - 128 + 8 * 5 = sp.toNat - 88 by omega] using hu0_saved.2.2.2.2.2.1)
                | x21 => exact hrest .x21 6  (by decide) (by rw [hu11, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu10_sp]) (by simpa [show sp.toNat - 128 + 8 * 6 = sp.toNat - 80 by omega] using hu0_saved.2.2.2.2.2.2.1)
                | x24 => exact hrest .x24 9  (by decide) (by rw [hu11, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu10_sp]) (by simpa [show sp.toNat - 128 + 8 * 9 = sp.toNat - 56 by omega] using hu0_saved.2.2.2.2.2.2.2.1)
                | x27 => exact hrest .x27 12 (by decide) (by rw [hu11, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu10_sp]) (by simpa [show sp.toNat - 128 + 8 * 12 = sp.toNat - 32 by omega] using hu0_saved.2.2.2.2.2.2.2.2)
                | _ => exact absurd (by decide) hr
              · intro a ha; rw [MachineState.getMem_setPC, hmemEp]; exact hmem_s_u10 a ha
              · dsimp only [ExecCost.add, htlFinSym.res]; omega
              · dsimp only [ExecCost.add, htlFinSym.res]; omega
              · dsimp only [ExecCost.add]; omega
              · dsimp only [ExecCost.add]; omega)
          have hbind2 := hfin.bind (ideal₂ := fun raw => pure (raw, em.2)) (m₂ := 0)
            (P₂ := fun u raw _ t res c0 => t = u ∧ res = (raw, em.2) ∧ c0 = ExecCost.zero)
            (fun t raw _ _ _ => SimRun.of_steps_val (raw, em.2) (Steps.refl t))
          refine hbind2.conseq (by dsimp only [htlFinSym.res]; omega) ?_
          rintro t res c2 ⟨u, raw, c2a, c0, ⟨htpc, h10, h11, h12, hsgv, hgn, hreg, hmem, hst, hcyc, hblk, hcal⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
          exact ⟨htpc, h10, h11, h12, hsgv, hgn, hreg, hmem,
            (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
            (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
            (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
            (by dsimp only [ExecCost.add, ExecCost.zero]; omega)⟩)
      have hfold : (htLeafChainsM layer tree lf (pp.1.extractLsb' 0 128) (pp.1.extractLsb' 128 128)
          (pp.2.extractLsb' 0 128) (pp.2.extractLsb' 128 128) digs (htL layer - 1 + 1)
          (htL layer - (htL layer - 1 + 1)) [] [] >>= fun em => do
            let raw ← htLeafHashM layer tree lf em.1
            pure (raw, em.2)) =
          (do
            let (ends, mids) ← htLeafChainsM layer tree lf (pp.1.extractLsb' 0 128) (pp.1.extractLsb' 128 128)
                (pp.2.extractLsb' 0 128) (pp.2.extractLsb' 128 128) digs (htL layer - 1 + 1)
                (htL layer - (htL layer - 1 + 1)) [] []
            let raw ← htLeafHashM layer tree lf ends
            pure (raw, mids)) := rfl
      rw [← hfold]
      refine hbind.conseq (by dsimp only [htlS11Sym.res]; rw [show htL layer - 1 + 1 = htL layer by omega]) ?_
      rintro t res c ⟨u6, em, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, hst1, hcyc1, hblk1, hcal1⟩, _, rfl⟩, _,
        ⟨htpc, h10, h11, h12, hsgv, hgn, hreg, hmem, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
      rw [show htL layer - 1 + 1 = htL layer by omega] at hst1 hcyc1 hblk1 hcal1
      refine ⟨htpc, h10, h11, h12, hsgv, hgn, hreg, hmem, ?_, ?_, ?_, ?_⟩
      · dsimp only [ExecCost.add, htlS11Sym.res]; omega
      · dsimp only [ExecCost.add, htlS11Sym.res]; omega
      · dsimp only [ExecCost.add]; omega
      · dsimp only [ExecCost.add]; omega)
  refine hbindPs.conseq ?_ ?_
  · dsimp only [htlProSym.res, htlArgsSym.res, PIS_STEPS]
    have hmul : htL layer * (379 + 19 * (htW layer - 1)) = 264 * htL layer + htL layer * (115 + 19 * (htW layer - 1)) := by ring
    omega
  rintro t res c ⟨u4, pp, c1, c2, ⟨c1', ⟨_, _, _, _, hst1, hcyc1, hblk1, hcal1⟩, _, rfl⟩, _,
    ⟨htpc, h10, h11, h12, hsgv, hgn, hreg, hmem, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
  refine ⟨htpc, h10, h11, h12, hsgv, hgn, hreg, hmem, ?_, ?_, ?_, ?_⟩
  · dsimp only [ExecCost.add, htlProSym.res, htlArgsSym.res]
    unfold PIS_STEPS at hst1
    have hmul : htL layer * (379 + 19 * (htW layer - 1)) = 264 * htL layer + htL layer * (115 + 19 * (htW layer - 1)) := by ring
    omega
  · dsimp only [ExecCost.add, htlProSym.res, htlArgsSym.res]
    unfold PIS_CYCLES at hcyc1
    rw [Nat.add_mul 6] at hcyc2
    rw [Nat.add_mul 8]
    have hmul : htL layer * (379 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1)) =
        264 * htL layer + htL layer * (115 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1)) := by ring
    omega
  · dsimp only [ExecCost.add]; omega
  · dsimp only [ExecCost.add]; omega

end ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
