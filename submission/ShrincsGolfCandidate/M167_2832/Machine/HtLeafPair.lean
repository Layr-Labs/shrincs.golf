import ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain

/-!
# `M167_2832` WOTS+C Pair Loop Shard (`HtLeafPair.lean`)

Proves `htlPairLoop_spec` (`htl_pair_loop`, idx `31..159` of `CODE_ht_leaf`), handling both
even (`htL = 22`) and odd (`htL 2 = 21`) chain counts and both `digs = none` and `digs = some v`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.HtLeafPair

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

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def htlPrf      : List (BitVec 32) := (CODE_ht_leaf.drop 30).take 19
private def htlPostPrf  : List (BitVec 32) := (CODE_ht_leaf.drop 50).take 10
private def htlC1Chk    : List (BitVec 32) := (CODE_ht_leaf.drop 97).take 2
private def htlC1Par    : List (BitVec 32) := (CODE_ht_leaf.drop 99).take 2
private def htlC1Mv     : List (BitVec 32) := (CODE_ht_leaf.drop 101).take 2
private def htlHdr      : List (BitVec 32) := (CODE_ht_leaf.drop 55).take 5
private def htlPairNext : List (BitVec 32) := (CODE_ht_leaf.drop 104).take 2

shrincs_block htlPrfSym      := symRun {} htlPrf      0x1000#64 30
shrincs_block htlPostPrfSym  := symRun {} htlPostPrf  0x1000#64 16
shrincs_block htlC1ChkSym    := symRun {} htlC1Chk    0x1000#64 6
shrincs_block htlC1ParSym    := symRun {} htlC1Par    0x1000#64 6
shrincs_block htlC1MvSym     := symRun {} htlC1Mv     0x1000#64 6
shrincs_block htlHdrSym      := symRun {} htlHdr      0x1000#64 12
shrincs_block htlPairNextSym := symRun {} htlPairNext 0x1000#64 6

private theorem htlIndepPrf      : allPcIndep htlPrf      = true := rfl
private theorem htlIndepPostPrf  : allPcIndep htlPostPrf  = true := rfl
private theorem htlIndepC1Chk    : allPcIndep htlC1Chk    = true := rfl
private theorem htlIndepC1Par    : allPcIndep htlC1Par    = true := rfl
private theorem htlIndepC1Mv     : allPcIndep htlC1Mv     = true := rfl
private theorem htlIndepHdr      : allPcIndep htlHdr      = true := rfl
private theorem htlIndepPairNext : allPcIndep htlPairNext = true := rfl

private def htlPostClob : List Reg := .x25 :: .x26 :: .x27 :: callerClob
def htlPairClob : List Reg := .x23 :: .x24 :: .x25 :: .x26 :: .x27 :: callerClob

private theorem htlPresPrf      : regFilePreserved callerClob  htlPrfSym.res.st.regs      = true := rfl
private theorem htlPresPostPrf  : regFilePreserved htlPostClob htlPostPrfSym.res.st.regs  = true := rfl
private theorem htlPresC1Chk    : regFilePreserved [.x27]      htlC1ChkSym.res.st.regs    = true := rfl
private theorem htlPresC1Par   : regFilePreserved callerClob  htlC1ParSym.res.st.regs    = true := rfl
private theorem htlPresC1Par5  : regFilePreserved [.x5]      htlC1ParSym.res.st.regs    = true := rfl
private theorem htlPresC1Mv    : regFilePreserved callerClob  htlC1MvSym.res.st.regs     = true := rfl
private theorem htlPresHdr     : regFilePreserved callerClob  htlHdrSym.res.st.regs      = true := rfl
private theorem htlPresHdr2    : regFilePreserved [.x5, .x12, .x13] htlHdrSym.res.st.regs = true := rfl
private theorem htlPresPairNext : regFilePreserved [.x23]      htlPairNextSym.res.st.regs = true := rfl

private theorem htlMemPostPrf  : htlPostPrfSym.res.st.mem  = [] := rfl
private theorem htlMemC1Chk    : htlC1ChkSym.res.st.mem    = [] := rfl
private theorem htlMemC1Par    : htlC1ParSym.res.st.mem    = [] := rfl
private theorem htlMemC1Mv     : htlC1MvSym.res.st.mem     = [] := rfl
private theorem htlMemHdr      : htlHdrSym.res.st.mem      = [] := rfl
private theorem htlMemPairNext : htlPairNextSym.res.st.mem = [] := rfl


private def htLeafOnePairM (skSeed : BitVec 128) (layer tree lf pair : Nat) (digs : Option WotsDigits)
    (endsAcc midsAcc : List Node) : OracleComp HashSpec (List Node × List Node) := do
  let prf ← hQuery (wirePrfHt layer tree lf pair skSeed)
  let s0 := seedNode (prf.extractLsb' 0 128)
  let s1 := seedNode (prf.extractLsb' 128 128)
  let c0 := 2 * pair
  let c1 := 2 * pair + 1
  let (e0, m0) ←
    if c0 < htL layer then htLeafOneChainM layer tree lf c0 digs s0 else pure (0, none)
  let ends1 := if c0 < htL layer then e0 :: endsAcc else endsAcc
  let mids1 := if c0 < htL layer then (match m0 with | some m => m :: midsAcc | none => midsAcc) else midsAcc
  let (e1, m1) ←
    if c1 < htL layer then htLeafOneChainM layer tree lf c1 digs s1 else pure (0, none)
  let ends2 := if c1 < htL layer then e1 :: ends1 else ends1
  let mids2 := if c1 < htL layer then (match m1 with | some m => m :: mids1 | none => mids1) else mids1
  pure (ends2, mids2)

private theorem htLeafPairsM_unfold (skSeed : BitVec 128) (layer tree lf nPairs : Nat) (digs : Option WotsDigits)
    (rem : Nat) (endsAcc midsAcc : List Node) :
    htLeafPairsM skSeed layer tree lf nPairs digs (rem + 1) endsAcc midsAcc =
      (do let (e2, m2) ← htLeafOnePairM skSeed layer tree lf (nPairs - (rem + 1)) digs endsAcc midsAcc
          htLeafPairsM skSeed layer tree lf nPairs digs rem e2 m2) := by
  by_cases h0 : 2 * (nPairs - (rem + 1)) < htL layer <;>
    by_cases h1 : 2 * (nPairs - (rem + 1)) + 1 < htL layer <;>
    (simp [htLeafPairsM, htLeafOnePairM, h0, h1, bind_assoc, pure_bind]; try rfl)

private theorem htlOnePair_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (skSeed : BitVec 128) (layer tree lf pair : Nat) (digs : Option WotsDigits)
    (endsAcc midsAcc : List Node)
    (hly : layer < 4) (hlf : lf < 4096) (hpair : pair < (htL layer + 1) / 2)
    (hendsLen : endsAcc.length = 2 * pair)
    (hmidsLen : digs.isSome → midsAcc.length = 2 * pair)
    (hnoneMids : digs = none → midsAcc = [])
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (s : MachineState)
    (hpc : s.pc = baseHnm + 0x12c#64 + BitVec.ofNat 64 (4 * 30))
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 128))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer <<< 12)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 tree)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 lf <<< 16)
    (hs3 : s.getReg .x19 = (if digs.isSome then 1#64 else 0#64))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 (htL layer))
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (htW layer - 1))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 ((htL layer + 1) / 2))
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 pair)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf endsAcc.reverse))
    (hsk : SkSeedInMem s skSeed)
    (hwbuf : WbufEndsInv s endsAcc.reverse)
    (hdigs : ∀ v, digs = some v → WotsDigsInMem s v (htL layer) ∧
      (∀ c < htL layer, wotsNat v c ≤ htW layer - 1) ∧ SgChainsInMem s midsAcc.reverse) :
    let nPairs := (htL layer + 1) / 2
    let nCh := if 2 * pair + 1 < htL layer then 2 else 1
    SimRun image s (htLeafOnePairM skSeed layer tree lf pair digs endsAcc midsAcc)
      (260 + 38 * (htW layer - 1))
      (fun t res c =>
        t.pc = baseHnm + 0x12c#64 + BitVec.ofNat 64 (4 * (if pair + 1 < nPairs then 30 else 106)) ∧
        res.1.length = 2 * pair + nCh ∧
        t.getReg .x23 = BitVec.ofNat 64 (pair + 1) ∧
        t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf res.1.reverse) ∧
        WbufEndsInv t res.1.reverse ∧
        (∀ v, digs = some v → res.2.length = 2 * pair + nCh ∧ SgChainsInMem t res.2.reverse) ∧
        (digs = none → res.2 = []) ∧
        RegsPreserved htlPairClob s t ∧
        MemEqOutside (htlLoopRange sp digs.isSome) s t ∧
        c.steps ≤ 260 + 38 * (htW layer - 1) ∧
        c.cycles ≤ 260 + (42 + 2 * ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) + ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 1 + nCh * (htW layer - 1) ∧
        c.calls = 1 + nCh * (htW layer - 1)) := by
  intro nPairs nCh
  set base := baseHnm + 0x12c#64 with hbase
  have hcode : CodeAt image base CODE_ht_leaf := hc.hl
  have hL_vals : htL layer = 21 ∨ htL layer = 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> simp
  have hnP_eq : nPairs = 11 := by dsimp only [nPairs]; omega
  have hc0_lt : 2 * pair < htL layer := by omega
  have hW_lt : htW layer - 1 < 64 := by
    unfold htW; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hmemWeak : ∀ ch, ch < htL layer → ∀ {a : Word},
      (∀ r ∈ htlLoopRange sp digs.isSome, a.toNat < r.1 ∨ r.2 ≤ a.toNat) →
      ∀ r ∈ htlChainRange sp digs.isSome ch, a.toNat < r.1 ∨ r.2 ≤ a.toNat := by
    intro ch hch a ha r hr
    cases hds : digs.isSome <;> simp only [hds, Bool.false_eq_true, ↓reduceIte, htlLoopRange, htlChainRange,
        List.mem_cons, List.not_mem_nil, or_false] at ha hr
    · rcases hr with rfl | rfl
      · exact ha (0x1000, 0x1060) (by simp)
      · have h1 := ha (0x1610, 0x1780) (by simp); omega
    · rcases hr with rfl | rfl | rfl | rfl
      · exact ha (0x1000, 0x1060) (by simp)
      · have h1 := ha (0x1610, 0x1780) (by simp); omega
      · have h2 := ha (0x5c800, 0x5cac0) (by simp); omega
      · exact ha (sp.toNat - 24, sp.toNat) (by simp)
  -- 1. PRF setup (`31..53`, 23 steps) + `ecall` (`54`)
  have hsubPrf : CodeAt image (base + BitVec.ofNat 64 (4 * 30)) htlPrf := by
    simpa [htlPrf] using CodeAt.sub hcode 30 19 (by decide)
  have hstPrf := symRun_reloc htlPrfSym htlIndepPrf hsubPrf s hpc
    (by dsimp only [Result.obligs, htlPrfSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  set u1 := htlPrfSym.res.st.toState s (htlPrfSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 30)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 49) := by
    rw [hu1, SymState.toState_pc]; dsimp only [htlPrfSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregPrf : RegsPreserved callerClob s u1 := SymState.regsPreserved htlPresPrf s _
  have hmemPrf : MemEqOutside [(0x1000, 0x1060)] s u1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp)
    dsimp only [htlPrfSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval] at this; simp at this; omega)
  have hu1_5  : u1.getReg .x5  = 0#64      := by rw [hu1, SymState.toState_getReg]; rfl
  have hu1_10 : u1.getReg .x10 = ADDR_HBUF := by rw [hu1, SymState.toState_getReg]; rfl
  have hu1_11 : u1.getReg .x11 = 64#64     := by rw [hu1, SymState.toState_getReg]; rfl
  have hu1_12 : u1.getReg .x12 = ADDR_HOUT := by rw [hu1, SymState.toState_getReg]; rfl
  have hf_ec : fetch image u1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 49 0x00000073#32 rfl u1 hu1pc, decode_ecall]
  have hv_ec : hashArgumentsValid u1 = true :=
    hashArgumentsValid_of u1 ADDR_HBUF ADDR_HOUT 1 hu1_10 hu1_11 hu1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq_ec : hashInput u1 = wirePrfHt layer tree lf pair skSeed := by
    unfold wirePrfHt wirePrf
    apply hashInput_eq_mkQuery u1 ADDR_HBUF 1 le_rfl _ hu1_10 hu1_11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [htlPrfSym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte]
      dsimp only [E.eval, BinOp.eval]
      rw [hs0, hs2, hs7, show (28#64 : Word).toNat % 64 = 28 from by decide,
        BitVec.or_comm (BitVec.ofNat 64 layer <<< 12) 1#64]
      exact packHdr0_prfHt layer lf pair (by omega) hlf (by omega)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [htlPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, show (1 : Nat) ≠ 0 from by decide, ↓reduceIte]; exact hs1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [htlPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, show (2 : Nat) ≠ 0 from by decide, show (2 : Nat) ≠ 1 from by decide, ↓reduceIte]
      dsimp only [E.eval]; exact hsk.1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [htlPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, show (3 : Nat) ≠ 0 from by decide, show (3 : Nat) ≠ 1 from by decide,
        show (3 : Nat) ≠ 2 from by decide, ↓reduceIte]
      dsimp only [E.eval]; exact hsk.2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [htlPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, show (4 : Nat) ≠ 0 from by decide, show (4 : Nat) ≠ 1 from by decide,
        show (4 : Nat) ≠ 2 from by decide, show (4 : Nat) ≠ 3 from by decide, ↓reduceIte]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [htlPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, show (5 : Nat) ≠ 0 from by decide, show (5 : Nat) ≠ 1 from by decide,
        show (5 : Nat) ≠ 2 from by decide, show (5 : Nat) ≠ 3 from by decide, ↓reduceIte]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [htlPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, show (6 : Nat) ≠ 0 from by decide, show (6 : Nat) ≠ 1 from by decide,
        show (6 : Nat) ≠ 2 from by decide, show (6 : Nat) ≠ 3 from by decide, ↓reduceIte]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 from by decide, hu1, SymState.toState_getMem]
      dsimp only [htlPrfSym.res, memEval, Addr.eval]
      simp only [BitVec.reduceEq, show (7 : Nat) ≠ 0 from by decide, show (7 : Nat) ≠ 1 from by decide,
        show (7 : Nat) ≠ 2 from by decide, show (7 : Nat) ≠ 3 from by decide, ↓reduceIte]; rfl
  have hhash := SimRun.steps_then hstPrf (SimRun.of_hash hf_ec hu1_5 hv_ec hq_ec)
  -- 2. Bind `prf` -> PostPrf -> c0 -> C1Chk -> (optional c1) -> PairNext
  unfold htLeafOnePairM; dsimp only
  simp only [hc0_lt, ↓reduceIte]
  have hbindPrf := hhash.bind
    (ideal₂ := fun prf => do
      let s0 := seedNode (prf.extractLsb' 0 128)
      let s1 := seedNode (prf.extractLsb' 128 128)
      let (e0, m0) ← htLeafOneChainM layer tree lf (2 * pair) digs s0
      let ends1 := e0 :: endsAcc
      let mids1 := match m0 with | some m => m :: midsAcc | none => midsAcc
      let (e1, m1) ←
        if 2 * pair + 1 < htL layer then htLeafOneChainM layer tree lf (2 * pair + 1) digs s1 else pure (0, none)
      let ends2 := if 2 * pair + 1 < htL layer then e1 :: ends1 else ends1
      let mids2 := if 2 * pair + 1 < htL layer then (match m1 with | some m => m :: mids1 | none => mids1) else mids1
      pure (ends2, mids2))
    (m₂ := 237 + 38 * (htW layer - 1))
    (P₂ := fun _ _ _ t res c2 =>
      t.pc = base + BitVec.ofNat 64 (4 * (if pair + 1 < nPairs then 30 else 106)) ∧
      res.1.length = 2 * pair + nCh ∧
      t.getReg .x23 = BitVec.ofNat 64 (pair + 1) ∧
      t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf res.1.reverse) ∧
      WbufEndsInv t res.1.reverse ∧
      (∀ v, digs = some v → res.2.length = 2 * pair + nCh ∧ SgChainsInMem t res.2.reverse) ∧
      (digs = none → res.2 = []) ∧
      RegsPreserved htlPairClob s t ∧
      MemEqOutside (htlLoopRange sp digs.isSome) s t ∧
      c2.steps ≤ 237 + 38 * (htW layer - 1) ∧
      c2.cycles ≤ 237 + (42 + 2 * ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) ∧
      c2.blocks = nCh * (htW layer - 1) ∧
      c2.calls = nCh * (htW layer - 1))
    (fun w1 prf c1 hP1 _ => by
      obtain ⟨c1', ⟨rfl, _⟩, _, _⟩ := hP1
      set u2 := writeHash u1 prf with hu2
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 50) := by
        rw [hu2, writeHash_pc, hu1pc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
      have hw1_out := writeHash_getMem_words u1 prf
      rw [hu1_12] at hw1_out
      have hreg_s_u2 : RegsPreserved callerClob s u2 := fun r hr => by
        rw [hu2, writeHash_getReg, hregPrf r hr]
      have hmem_s_u2 : MemEqOutside [(0x1000, 0x1060)] s u2 := fun a ha => by
        have h0 := ha (0x1000, 0x1060) (by simp)
        rw [hu2, writeHash_getMem_ne u1 prf a]
        · exact hmemPrf a ha
        all_goals (rw [hu1_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
      -- PostPrf (`55..66`, 12 steps)
      have hsubPP : CodeAt image (base + BitVec.ofNat 64 (4 * 50)) htlPostPrf := by
        simpa [htlPostPrf] using CodeAt.sub hcode 50 10 (by decide)
      have hoblPP : htlPostPrfSym.res.obligs u2 := by
        dsimp only [Result.obligs, htlPostPrfSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
        rw [hu2, writeHash_getReg, hu1_12]; decide
      have hstPP := symRun_reloc htlPostPrfSym htlIndepPostPrf hsubPP u2 hu2pc hoblPP
      set u3 := htlPostPrfSym.res.st.toState u2 (htlPostPrfSym.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * 50)) - 0x1000#64)) with hu3
      have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * (if digs.isSome then 60 else 84)) := by
        rw [hu3, SymState.toState_pc]; dsimp only [htlPostPrfSym.res, E.eval, CmpOp.eval]
        simp only [hreg_s_u2 .x19 (by decide), hs3]
        cases digs.isSome <;> simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
          show (1#64 == 0#64) = false from rfl] <;> exact bv_reloc_off base _ _ _ rfl
      have hregPP : RegsPreserved htlPostClob u2 u3 := SymState.regsPreserved htlPresPostPrf u2 _
      have hmemPP : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil htlMemPostPrf u2 _
      have hs0p := seedNode_extract256_lo prf
      have hs1p := seedNode_extract256_hi prf
      have hpair2 : BitVec.ofNat 64 pair <<< ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 (2 * pair) := by
        simpa [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
          show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, BitVec.add_zero] using
          bv_shl_add pair 1 0 (by decide) (by omega)
      have hu3_25 : u3.getReg .x25 = nodeLo0 (seedNode (prf.extractLsb' 128 128)) := by
        rw [hu3, SymState.toState_getReg]; dsimp only [htlPostPrfSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [hu2, writeHash_getReg, hu1_12, hw1_out.2.2.1, hs1p.1]
      have hu3_26 : u3.getReg .x26 = nodeLo1 (seedNode (prf.extractLsb' 128 128)) := by
        rw [hu3, SymState.toState_getReg]; dsimp only [htlPostPrfSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [hu2, writeHash_getReg, hu1_12, hw1_out.2.2.2, hs1p.2.1]
      have hu3_27 : u3.getReg .x27 = BitVec.ofNat 64 (2 * pair) := by
        rw [hu3, SymState.toState_getReg]; dsimp only [htlPostPrfSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hreg_s_u2 .x23 (by decide), hs7, hpair2]
      have hu3_10 : u3.getReg .x10 = nodeLo0 (seedNode (prf.extractLsb' 0 128)) := by
        rw [hu3, SymState.toState_getReg]; dsimp only [htlPostPrfSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [hu2, writeHash_getReg, hu1_12, hw1_out.1, hs0p.1]
      have hu3_11 : u3.getReg .x11 = nodeLo1 (seedNode (prf.extractLsb' 0 128)) := by
        rw [hu3, SymState.toState_getReg]; dsimp only [htlPostPrfSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
        rw [hu2, writeHash_getReg, hu1_12, hw1_out.2.1, hs0p.2.1]
      have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (seedNode (prf.extractLsb' 0 128))) := by
        rw [hu3, SymState.toState_getReg, hs0p.2.2]; rfl
      have hu3_13 : u3.getReg .x13 = packHdr0 0 KIND_F_HT layer lf (2 * pair) 0 0 := by
        rw [hu3, SymState.toState_getReg]; dsimp only [htlPostPrfSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hreg_s_u2 .x8 (by decide), hs0, hreg_s_u2 .x18 (by decide), hs2,
          hreg_s_u2 .x23 (by decide), hs7, hpair2,
          show (28#64 : Word).toNat % 64 = 28 from by decide]
        exact packHdr0_fHt layer lf (2 * pair) (by omega) hlf (by omega)
      -- Chain `c0 = 2 * pair` (`off = 67`)
      have hc0 := htlOneChain_spec hc 60 0xe31ff0ef#32 0xdf1ff0ef#32
        0x1ffe30#21 0x1ffdf0#21 rfl rfl rfl rfl rfl rfl rfl
        ⟨rfl, rfl, by decide⟩ ⟨rfl, rfl, by decide⟩ rfl (by decide)
        layer tree lf (2 * pair) digs (seedNode (prf.extractLsb' 0 128)) endsAcc.reverse
        hly hlf hc0_lt (by rw [List.length_reverse, hendsLen]) sp hsp8 hspLo hspHi u3
        (fun v hv => by
          obtain ⟨hd1, hd2, _⟩ := hdigs v hv
          refine ⟨hd1.of_memEqOutside (fun a ha => by rw [hmemPP]; exact hmem_s_u2 a ha) (fun c hcl r hr => by
            simp at hr; subst hr; right
            rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega),
            hd2 (2 * pair) hc0_lt⟩)
        hu3pc
        (by rw [hregPP .x2 (by decide), hreg_s_u2 .x2 (by decide), hsp])
        (by rw [hregPP .x9 (by decide), hreg_s_u2 .x9 (by decide), hs1])
        (by rw [hregPP .x21 (by decide), hreg_s_u2 .x21 (by decide), hs5])
        (by rw [hregPP .x24 (by decide), hreg_s_u2 .x24 (by decide), hs8])
        hu3_27 hu3_10 hu3_11 hu3_12 hu3_13
      have hrunC0 := SimRun.steps_then hstPP hc0
      -- Helper for `PairNext` tail (`158..159`, 2 steps)
      have hPairNextTail : ∀ (u : MachineState),
          u.pc = base + BitVec.ofNat 64 (4 * 104) →
          u.getReg .x22 = BitVec.ofNat 64 nPairs →
          u.getReg .x23 = BitVec.ofNat 64 pair →
          ∃ v : MachineState,
            Steps image u 2 2 v ∧
            v.pc = base + BitVec.ofNat 64 (4 * (if pair + 1 < nPairs then 30 else 106)) ∧
            v.getReg .x23 = BitVec.ofNat 64 (pair + 1) ∧
            RegsPreserved [.x23] u v ∧
            (∀ a, v.getMem a = u.getMem a) := by
        intro u hupc hu22 hu23
        have hsubPN : CodeAt image (base + BitVec.ofNat 64 (4 * 104)) htlPairNext := by
          simpa [htlPairNext] using CodeAt.sub hcode 104 2 (by decide)
        have hstPN := symRun_reloc htlPairNextSym htlIndepPairNext hsubPN u hupc
          (by dsimp only [Result.obligs, htlPairNextSym.res, Oblig.all])
        set v := htlPairNextSym.res.st.toState u (htlPairNextSym.res.pc.eval u + ((base + BitVec.ofNat 64 (4 * 104)) - 0x1000#64)) with hv
        have hp1 : BitVec.ofNat 64 pair + 1#64 = BitVec.ofNat 64 (pair + 1) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
        refine ⟨v, Steps.of_eq hstPN rfl rfl, ?_, ?_, SymState.regsPreserved htlPresPairNext u _, SymState.memEq_of_nil htlMemPairNext u _⟩
        · rw [hv, SymState.toState_pc]; dsimp only [htlPairNextSym.res, E.eval, CmpOp.eval, BinOp.eval]
          simp only [hu23, hu22, hp1]
          by_cases hlt : pair + 1 < nPairs
          · have hult : (BitVec.ofNat 64 (pair + 1)).ult (BitVec.ofNat 64 nPairs) = true := by
              rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_true hlt]
            simp only [hlt, hult, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
          · have hult : (BitVec.ofNat 64 (pair + 1)).ult (BitVec.ofNat 64 nPairs) = false := by
              rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_false (by omega)]
            simp only [hlt, hult, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
        · rw [hv, SymState.toState_getReg]; dsimp only [htlPairNextSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hu23, hp1]
      -- Bind `c0` -> C1Chk -> (c1 if `2*pair+1 < L`) -> PairNext
      have hbindC0 := hrunC0.bind
        (ideal₂ := fun r0 => do
          let ends1 := r0.1 :: endsAcc
          let mids1 := match r0.2 with | some m => m :: midsAcc | none => midsAcc
          let (e1, m1) ←
            if 2 * pair + 1 < htL layer then htLeafOneChainM layer tree lf (2 * pair + 1) digs (seedNode (prf.extractLsb' 128 128))
            else pure (0, none)
          let ends2 := if 2 * pair + 1 < htL layer then e1 :: ends1 else ends1
          let mids2 := if 2 * pair + 1 < htL layer then (match m1 with | some m => m :: mids1 | none => mids1) else mids1
          pure (ends2, mids2))
        (m₂ := 122 + 19 * (htW layer - 1))
        (P₂ := fun _ _ _ t res c2b =>
          t.pc = base + BitVec.ofNat 64 (4 * (if pair + 1 < nPairs then 30 else 106)) ∧
          res.1.length = 2 * pair + nCh ∧
          t.getReg .x23 = BitVec.ofNat 64 (pair + 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf res.1.reverse) ∧
          WbufEndsInv t res.1.reverse ∧
          (∀ v, digs = some v → res.2.length = 2 * pair + nCh ∧ SgChainsInMem t res.2.reverse) ∧
          (digs = none → res.2 = []) ∧
          RegsPreserved htlPairClob s t ∧
          MemEqOutside (htlLoopRange sp digs.isSome) s t ∧
          c2b.steps ≤ 122 + 19 * (htW layer - 1) ∧
          c2b.cycles ≤ 122 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) ∧
          c2b.blocks = (nCh - 1) * (htW layer - 1) ∧
          c2b.calls = (nCh - 1) * (htW layer - 1))
        (fun u4 r0 c0c hP0 _ => by
          obtain ⟨c0', ⟨hu4pc, hu4_24, hu4_w0, hu4_w8, hu4_some, hu4_none, hregC0, hmemC0, _, _, _, _⟩, _, rfl⟩ := hP0
          have hreg_s_u4 : RegsPreserved htlPairClob s u4 := fun r hr => by
            have hrC : r ∉ htlChainClob := fun h => hr (by
              simp only [htlChainClob, htlPairClob, List.mem_cons] at h ⊢
              rcases h with rfl | h
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
            have hrP : r ∉ htlPostClob := fun h => hr (by
              simp only [htlPostClob, htlPairClob, List.mem_cons] at h ⊢
              exact Or.inr (Or.inr h))
            have hr0 : r ∉ callerClob := fun h => hr (by
              simp only [htlPairClob, List.mem_cons]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
            rw [hregC0 r hrC, hregPP r hrP, hreg_s_u2 r hr0]
          have hu4_23 : u4.getReg .x23 = BitVec.ofNat 64 pair := by
            rw [hregC0 .x23 (by decide), hregPP .x23 (by decide), hreg_s_u2 .x23 (by decide), hs7]
          have hmem_s_u4 : MemEqOutside (htlLoopRange sp digs.isSome) s u4 := fun a ha => by
            have h0 : ∀ r ∈ [(0x1000, 0x1060)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := fun r hr => by
              simp at hr; subst hr
              cases hds : digs.isSome <;> exact ha (0x1000, 0x1060) (by simp [htlLoopRange, hds])
            rw [hmemC0 a (hmemWeak (2 * pair) hc0_lt ha), hmemPP, hmem_s_u2 a h0]
          have hwbuf1 : WbufEndsInv u4 (r0.1 :: endsAcc).reverse := by
            rw [List.reverse_cons]
            apply wbufEndsInv_append hwbuf (by rw [List.length_reverse, hendsLen]; omega)
              (by rw [List.length_reverse, hendsLen]; exact hu4_w0)
              (by rw [List.length_reverse, hendsLen]; exact hu4_w8)
            intro a ha
            rw [List.length_reverse, hendsLen] at ha
            rw [hmemC0 (BitVec.ofNat 64 a) (fun r hr => by
              cases hds : digs.isSome <;> simp only [hds, Bool.false_eq_true, ↓reduceIte, htlChainRange,
                List.mem_cons, List.not_mem_nil, or_false] at hr
              · rcases hr with rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
              · rcases hr with rfl | rfl | rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
              hmemPP, hmem_s_u2 (BitVec.ofNat 64 a) (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          have hsg1 : ∀ v, digs = some v → ∃ mid0, r0.2 = some mid0 ∧
              SgChainsInMem u4 (mid0 :: midsAcc).reverse := by
            intro v hv
            obtain ⟨mid0, hm0, hnode0⟩ := hu4_some v hv
            refine ⟨mid0, hm0, ?_⟩
            rw [List.reverse_cons]
            obtain ⟨_, _, hsg0⟩ := hdigs v hv
            have hmLen : midsAcc.reverse.length = 2 * pair := by rw [List.length_reverse]; exact hmidsLen (by simp [hv])
            apply sgChains_append hsg0 (by omega) (by rw [hmLen]; exact hnode0)
            intro j hj
            have hja : ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j) = BitVec.ofNat 64 (0x5c800 + 32 * j) := by
              rw [show ADDR_SG_CHAINS = BitVec.ofNat 64 0x5c800 from rfl, bv_ofNat_add]
            have hja8 : BitVec.ofNat 64 (0x5c800 + 32 * j) + 8#64 = BitVec.ofNat 64 (0x5c800 + 32 * j + 8) := by
              rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
            have hja16 : BitVec.ofNat 64 (0x5c800 + 32 * j) + 16#64 = BitVec.ofNat 64 (0x5c800 + 32 * j + 16) := by
              rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
            have hj_out : ∀ off : Nat, off ≤ 16 →
                u4.getMem (BitVec.ofNat 64 (0x5c800 + 32 * j + off)) = s.getMem (BitVec.ofNat 64 (0x5c800 + 32 * j + off)) := by
              intro off hoff
              rw [hmemC0 _ (fun r hr => by
                simp only [hv, Option.isSome_some, ↓reduceIte, htlChainRange, List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
                hmemPP, hmem_s_u2 _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
            have h0 := hsg0 j hj
            refine ⟨?_, ?_, ?_⟩
            · rw [hja]; exact (hj_out 0 (by omega)).trans (by simpa [hja] using h0.1)
            · rw [hja, hja8]; exact (hj_out 8 (by omega)).trans (by simpa [hja, hja8] using h0.2.1)
            · rw [hja, hja16]; exact (hj_out 16 (by omega)).trans (by simpa [hja, hja16] using h0.2.2)
          -- C1Chk (`107..108`, 2 steps)
          have hsubC1C : CodeAt image (base + BitVec.ofNat 64 (4 * 97)) htlC1Chk := by
            simpa [htlC1Chk] using CodeAt.sub hcode 97 2 (by decide)
          have hstC1C := symRun_reloc htlC1ChkSym htlIndepC1Chk hsubC1C u4 hu4pc
            (by dsimp only [Result.obligs, htlC1ChkSym.res, Oblig.all])
          set u5 := htlC1ChkSym.res.st.toState u4 (htlC1ChkSym.res.pc.eval u4 + ((base + BitVec.ofNat 64 (4 * 97)) - 0x1000#64)) with hu5
          have hregC1C : RegsPreserved [.x27] u4 u5 := SymState.regsPreserved htlPresC1Chk u4 _
          have hmemC1C : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil htlMemC1Chk u4 _
          have hc1_add : BitVec.ofNat 64 (2 * pair) + 1#64 = BitVec.ofNat 64 (2 * pair + 1) := by
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
          have hu4_27 : u4.getReg .x27 = BitVec.ofNat 64 (2 * pair) := by
            rw [hregC0 .x27 (by decide), hu3_27]
          have hu5_27 : u5.getReg .x27 = BitVec.ofNat 64 (2 * pair + 1) := by
            rw [hu5, SymState.toState_getReg]; dsimp only [htlC1ChkSym.res, RegFile.get, E.eval, BinOp.eval]
            rw [hu4_27, hc1_add]
          by_cases hc1_lt : 2 * pair + 1 < htL layer
          · have hnCh2 : nCh = 2 := if_pos hc1_lt
            simp only [hc1_lt, ↓reduceIte]
            have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 99) := by
              rw [hu5, SymState.toState_pc]; dsimp only [htlC1ChkSym.res, E.eval, CmpOp.eval, BinOp.eval]
              simp only [hu4_27, hc1_add, hreg_s_u4 .x20 (by decide), hs4]
              have hge : (!((BitVec.ofNat 64 (2 * pair + 1)).ult (BitVec.ofNat 64 (htL layer)))) = false := by
                rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
                  decide_eq_true hc1_lt]; rfl
              simp only [hge, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
            -- C1Par (`104..105`): `s11 = 2*pair+1` is odd, so the `beq` falls through
            have hsubC1P : CodeAt image (base + BitVec.ofNat 64 (4 * 99)) htlC1Par := by
              simpa [htlC1Par] using CodeAt.sub hcode 99 2 (by decide)
            have hstC1P := symRun_reloc htlC1ParSym htlIndepC1Par hsubC1P u5 hu5pc
              (by dsimp only [Result.obligs, htlC1ParSym.res, Oblig.all])
            set u5p := htlC1ParSym.res.st.toState u5 (htlC1ParSym.res.pc.eval u5 + ((base + BitVec.ofNat 64 (4 * 99)) - 0x1000#64)) with hu5p
            have hodd : BitVec.ofNat 64 (2 * pair + 1) &&& 1#64 = 1#64 := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega)]
              show (2 * pair + 1) &&& 1 = 1
              rw [Nat.and_one_is_mod]; omega
            have hu5ppc : u5p.pc = base + BitVec.ofNat 64 (4 * 101) := by
              rw [hu5p, SymState.toState_pc]; dsimp only [htlC1ParSym.res, E.eval, CmpOp.eval, BinOp.eval]
              simp only [hu5_27, hodd, show (1#64 == 0#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_off base _ _ _ rfl
            have hregC1P : RegsPreserved callerClob u5 u5p := SymState.regsPreserved htlPresC1Par u5 _
            have hmemC1P : ∀ a, u5p.getMem a = u5.getMem a := SymState.memEq_of_nil htlMemC1Par u5 _
            -- C1Mv (`106..107`): `a0 = s9`, `a1 = s10`
            have hsubC1M : CodeAt image (base + BitVec.ofNat 64 (4 * 101)) htlC1Mv := by
              simpa [htlC1Mv] using CodeAt.sub hcode 101 2 (by decide)
            have hstC1M := symRun_reloc htlC1MvSym htlIndepC1Mv hsubC1M u5p hu5ppc
              (by dsimp only [Result.obligs, htlC1MvSym.res, Oblig.all])
            set u5m := htlC1MvSym.res.st.toState u5p (htlC1MvSym.res.pc.eval u5p + ((base + BitVec.ofNat 64 (4 * 101)) - 0x1000#64)) with hu5m
            have hu5mpc : u5m.pc = base + BitVec.ofNat 64 (4 * 103) := by
              rw [hu5m, SymState.toState_pc]; dsimp only [htlC1MvSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
            have hregC1M : RegsPreserved callerClob u5p u5m := SymState.regsPreserved htlPresC1Mv u5p _
            have hmemC1M : ∀ a, u5m.getMem a = u5p.getMem a := SymState.memEq_of_nil htlMemC1Mv u5p _
            -- `j` back to the shared chain header (`108` -> `58`)
            have hfJ : fetch image u5m = some (.base (.JAL .x0 0x1fff40#21)) := by
              rw [CodeAt.fetch_at hcode 103 0xf41ff06f#32 rfl u5m hu5mpc]; rfl
            have hstJ := Steps.of_j hfJ
            set u5j := u5m.setPC (u5m.pc + signExtend21 0x1fff40#21) with hu5j
            have hu5jpc : u5j.pc = base + BitVec.ofNat 64 (4 * 55) := by
              change u5m.pc + signExtend21 0x1fff40#21 = _
              rw [hu5mpc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
            -- Header (`58..64`): `a2 = 0`, `a3 = hdr(2*pair+1)`, branch on `s3`
            have hsubHdr : CodeAt image (base + BitVec.ofNat 64 (4 * 55)) htlHdr := by
              simpa [htlHdr] using CodeAt.sub hcode 55 5 (by decide)
            have hstHdr := symRun_reloc htlHdrSym htlIndepHdr hsubHdr u5j hu5jpc
              (by dsimp only [Result.obligs, htlHdrSym.res, Oblig.all])
            set u6 := htlHdrSym.res.st.toState u5j (htlHdrSym.res.pc.eval u5j + ((base + BitVec.ofNat 64 (4 * 55)) - 0x1000#64)) with hu6
            have hstC1S : Steps image u5 (2 + 2 + 1 + 5) (2 + 2 + 1 + 5) u6 :=
              Steps.of_eq (hstC1P.trans (hstC1M.trans (hstJ.trans hstHdr)))
                (by dsimp only [htlC1ParSym.res, htlC1MvSym.res, htlHdrSym.res]) (by dsimp only [htlC1ParSym.res, htlC1MvSym.res, htlHdrSym.res])
            have hregHdr : RegsPreserved callerClob u5j u6 := SymState.regsPreserved htlPresHdr u5j _
            have hregC1S : RegsPreserved callerClob u5 u6 := fun r hr => by
              rw [hregHdr r hr, hu5j, MachineState.getReg_setPC, hregC1M r hr, hregC1P r hr]
            have hregHdr2 : RegsPreserved [.x5, .x12, .x13] u5j u6 := SymState.regsPreserved htlPresHdr2 u5j _
            have hu5j_get : ∀ r, r ∉ callerClob → u5j.getReg r = u5.getReg r := fun r hr => by
              rw [hu5j, MachineState.getReg_setPC, hregC1M r hr, hregC1P r hr]
            have hmemC1S : ∀ a, u6.getMem a = u5.getMem a := fun a => by
              rw [SymState.memEq_of_nil htlMemHdr u5j _ a, hu5j, MachineState.getMem_setPC, hmemC1M, hmemC1P]
            have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * (if digs.isSome then 60 else 84)) := by
              rw [hu6, SymState.toState_pc]; dsimp only [htlHdrSym.res, E.eval, CmpOp.eval]
              simp only [hu5j_get .x19 (by decide), hregC1C .x19 (by decide), hreg_s_u4 .x19 (by decide), hs3]
              cases digs.isSome <;> simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
                show (1#64 == 0#64) = false from rfl] <;> exact bv_reloc_off base _ _ _ rfl
            have hu6_10 : u6.getReg .x10 = nodeLo0 (seedNode (prf.extractLsb' 128 128)) := by
              rw [hregHdr2 .x10 (by decide), hu5j, MachineState.getReg_setPC, hu5m, SymState.toState_getReg]
              dsimp only [htlC1MvSym.res, RegFile.get, E.eval]
              rw [hregC1P .x25 (by decide), hregC1C .x25 (by decide), hregC0 .x25 (by decide), hu3_25]
            have hu6_11 : u6.getReg .x11 = nodeLo1 (seedNode (prf.extractLsb' 128 128)) := by
              rw [hregHdr2 .x11 (by decide), hu5j, MachineState.getReg_setPC, hu5m, SymState.toState_getReg]
              dsimp only [htlC1MvSym.res, RegFile.get, E.eval]
              rw [hregC1P .x26 (by decide), hregC1C .x26 (by decide), hregC0 .x26 (by decide), hu3_26]
            have hu6_12 : u6.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (seedNode (prf.extractLsb' 128 128))) := by
              rw [hu6, SymState.toState_getReg, hs1p.2.2]; rfl
            have hu6_13 : u6.getReg .x13 = packHdr0 0 KIND_F_HT layer lf (2 * pair + 1) 0 0 := by
              rw [hu6, SymState.toState_getReg]; dsimp only [htlHdrSym.res, RegFile.get, E.eval, BinOp.eval]
              rw [hu5j_get .x8 (by decide), hu5j_get .x18 (by decide), hu5j_get .x27 (by decide), hregC1C .x8 (by decide), hreg_s_u4 .x8 (by decide), hs0,
                hregC1C .x18 (by decide), hreg_s_u4 .x18 (by decide), hs2, hu5_27,
                show (28#64 : Word).toNat % 64 = 28 from by decide]
              exact packHdr0_fHt layer lf (2 * pair + 1) (by omega) hlf (by omega)
            have hc1 := htlOneChain_spec hc 60 0xe31ff0ef#32 0xdf1ff0ef#32
              0x1ffe30#21 0x1ffdf0#21 rfl rfl rfl rfl rfl rfl rfl
              ⟨rfl, rfl, by decide⟩ ⟨rfl, rfl, by decide⟩ rfl (by decide)
              layer tree lf (2 * pair + 1) digs (seedNode (prf.extractLsb' 128 128)) (r0.1 :: endsAcc).reverse
              hly hlf hc1_lt (by rw [List.length_reverse, List.length_cons, hendsLen]) sp hsp8 hspLo hspHi u6
              (fun v hv => by
                obtain ⟨hd1, hd2, _⟩ := hdigs v hv
                refine ⟨hd1.of_memEqOutside (fun a ha => by rw [hmemC1S, hmemC1C]; exact hmem_s_u4 a ha) (fun c hcl r hr => by
                  simp only [hv, Option.isSome_some, ↓reduceIte, htlLoopRange, List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl | rfl | rfl <;>
                    (rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)),
                  hd2 (2 * pair + 1) hc1_lt⟩)
              hu6pc
              (by rw [hregC1S .x2 (by decide), hregC1C .x2 (by decide), hreg_s_u4 .x2 (by decide), hsp])
              (by rw [hregC1S .x9 (by decide), hregC1C .x9 (by decide), hreg_s_u4 .x9 (by decide), hs1])
              (by rw [hregC1S .x21 (by decide), hregC1C .x21 (by decide), hreg_s_u4 .x21 (by decide), hs5])
              (by rw [hregC1S .x24 (by decide), hregC1C .x24 (by decide), hu4_24, List.reverse_cons])
              (by rw [hregC1S .x27 (by decide), hu5_27]) hu6_10 hu6_11 hu6_12 hu6_13
            have hrunC1 := SimRun.steps_then (hstC1C.trans hstC1S) hc1
            have hfinC1 := SimRun.then_exists_steps hrunC1 (k := 6)
              (Q := fun v r1 c2 =>
                v.pc = base + BitVec.ofNat 64 (4 * (if pair + 1 < nPairs then 30 else 106)) ∧
                v.getReg .x23 = BitVec.ofNat 64 (pair + 1) ∧
                v.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (r1.1 :: r0.1 :: endsAcc).reverse) ∧
                WbufEndsInv v (r1.1 :: r0.1 :: endsAcc).reverse ∧
                (∀ v0, digs = some v0 → ∃ m0 m1, r0.2 = some m0 ∧ r1.2 = some m1 ∧
                  SgChainsInMem v (m1 :: m0 :: midsAcc).reverse) ∧
                (digs = none → r0.2 = none ∧ r1.2 = none) ∧
                RegsPreserved htlPairClob s v ∧
                MemEqOutside (htlLoopRange sp digs.isSome) s v ∧
                c2.steps ≤ 122 + 19 * (htW layer - 1) ∧
                c2.cycles ≤ 122 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) ∧
                c2.blocks = htW layer - 1 ∧
                c2.calls = htW layer - 1)
              (fun u7 r1 c1c hP1c _ => by
                obtain ⟨c1', ⟨hu7pc, hu7_24, hu7_w0, hu7_w8, hu7_some, hu7_none, hregC1, hmemC1, hstC1, hcycC1, hblkC1, hcalC1⟩, _, rfl⟩ := hP1c
                have hreg_s_u7 : RegsPreserved htlPairClob s u7 := fun r hr => by
                  have hrC : r ∉ htlChainClob := fun h => hr (by
                    simp only [htlChainClob, htlPairClob, List.mem_cons] at h ⊢
                    rcases h with rfl | h
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
                  have hr0 : r ∉ callerClob := fun h => hr (by
                    simp only [htlPairClob, List.mem_cons]
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
                  have hr27 : r ∉ [Reg.x27] := fun h => hr (by simp at h; subst h; decide)
                  rw [hregC1 r hrC, hregC1S r hr0, hregC1C r hr27, hreg_s_u4 r hr]
                have hu7_27 : u7.getReg .x27 = BitVec.ofNat 64 (2 * pair + 1) := by
                  rw [hregC1 .x27 (by decide), hregC1S .x27 (by decide), hu5_27]
                have hc2_add : BitVec.ofNat 64 (2 * pair + 1) + 1#64 = BitVec.ofNat 64 (2 * pair + 2) := by
                  rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
                have hu7_20 : u7.getReg .x20 = BitVec.ofNat 64 (htL layer) := by rw [hreg_s_u7 .x20 (by decide), hs4]
                -- C1Chk again (`s11 = 2*pair+2`), then C1Par (even: `beq` taken) -> PairNext
                obtain ⟨u8, n8, hst8, hn8, hu8pc, hreg8, hmem8⟩ : ∃ (u8 : MachineState) (n8 : Nat), Steps image u7 n8 n8 u8 ∧ n8 ≤ 4 ∧
                    u8.pc = base + BitVec.ofNat 64 (4 * 104) ∧ RegsPreserved [.x5, .x27] u7 u8 ∧
                    (∀ a, u8.getMem a = u7.getMem a) := by
                  have hstA := symRun_reloc htlC1ChkSym htlIndepC1Chk hsubC1C u7 hu7pc
                    (by dsimp only [Result.obligs, htlC1ChkSym.res, Oblig.all])
                  set w := htlC1ChkSym.res.st.toState u7 (htlC1ChkSym.res.pc.eval u7 + ((base + BitVec.ofNat 64 (4 * 97)) - 0x1000#64)) with hw
                  have hregA : RegsPreserved [.x27] u7 w := SymState.regsPreserved htlPresC1Chk u7 _
                  have hmemA : ∀ a, w.getMem a = u7.getMem a := SymState.memEq_of_nil htlMemC1Chk u7 _
                  have hw27 : w.getReg .x27 = BitVec.ofNat 64 (2 * pair + 2) := by
                    rw [hw, SymState.toState_getReg]; dsimp only [htlC1ChkSym.res, RegFile.get, E.eval, BinOp.eval]
                    rw [hu7_27, hc2_add]
                  by_cases hc2_lt : 2 * pair + 2 < htL layer
                  · have hwpc : w.pc = base + BitVec.ofNat 64 (4 * 99) := by
                      rw [hw, SymState.toState_pc]; dsimp only [htlC1ChkSym.res, E.eval, CmpOp.eval, BinOp.eval]
                      simp only [hu7_27, hc2_add, hu7_20]
                      have hge : (!((BitVec.ofNat 64 (2 * pair + 2)).ult (BitVec.ofNat 64 (htL layer)))) = false := by
                        rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
                          decide_eq_true hc2_lt]; rfl
                      simp only [hge, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
                    have hstB := symRun_reloc htlC1ParSym htlIndepC1Par hsubC1P w hwpc
                      (by dsimp only [Result.obligs, htlC1ParSym.res, Oblig.all])
                    set w2 := htlC1ParSym.res.st.toState w (htlC1ParSym.res.pc.eval w + ((base + BitVec.ofNat 64 (4 * 99)) - 0x1000#64)) with hw2
                    have hev : BitVec.ofNat 64 (2 * pair + 2) &&& 1#64 = 0#64 := by
                      apply BitVec.eq_of_toNat_eq
                      rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega)]
                      show (2 * pair + 2) &&& 1 = 0
                      rw [Nat.and_one_is_mod]; omega
                    have hw2pc : w2.pc = base + BitVec.ofNat 64 (4 * 104) := by
                      rw [hw2, SymState.toState_pc]; dsimp only [htlC1ParSym.res, E.eval, CmpOp.eval, BinOp.eval]
                      simp only [hw27, hev, show (0#64 == 0#64) = true from rfl, ↓reduceIte]
                      exact bv_reloc_off base _ _ _ rfl
                    have hregB : RegsPreserved [.x5] w w2 := SymState.regsPreserved htlPresC1Par5 w _
                    refine ⟨w2, 4, Steps.of_eq (hstA.trans hstB) (by dsimp only [htlC1ChkSym.res, htlC1ParSym.res])
                      (by dsimp only [htlC1ChkSym.res, htlC1ParSym.res]), le_rfl, hw2pc, fun r hr => ?_,
                      fun a => by rw [SymState.memEq_of_nil htlMemC1Par w _ a, hmemA]⟩
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                    rw [hregB r (by simp [hr.1]), hregA r (by simp [hr.2])]
                  · have hwpc : w.pc = base + BitVec.ofNat 64 (4 * 104) := by
                      rw [hw, SymState.toState_pc]; dsimp only [htlC1ChkSym.res, E.eval, CmpOp.eval, BinOp.eval]
                      simp only [hu7_27, hc2_add, hu7_20]
                      have hge : (!((BitVec.ofNat 64 (2 * pair + 2)).ult (BitVec.ofNat 64 (htL layer)))) = true := by
                        rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
                          decide_eq_false hc2_lt]; rfl
                      simp only [hge, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
                    refine ⟨w, 2, Steps.of_eq hstA (by dsimp only [htlC1ChkSym.res]) (by dsimp only [htlC1ChkSym.res]),
                      by omega, hwpc, fun r hr => ?_, hmemA⟩
                    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
                    rw [hregA r (by simp [hr.2])]
                obtain ⟨v, hstPN, hvpc, hv23, hregPN, hmemPN0⟩ := hPairNextTail u8 hu8pc
                  (by rw [hreg8 .x22 (by decide), hreg_s_u7 .x22 (by decide), hs6])
                  (by rw [hreg8 .x23 (by decide), hregC1 .x23 (by decide), hregC1S .x23 (by decide), hregC1C .x23 (by decide), hu4_23])
                have hmemPN : ∀ a, v.getMem a = u7.getMem a := fun a => (hmemPN0 a).trans (hmem8 a)
                refine ⟨v, n8 + 2, n8 + 2, by omega, hst8.trans hstPN, hvpc, hv23, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · rw [hregPN .x24 (by decide), hreg8 .x24 (by decide), hu7_24]; simp only [List.reverse_cons, List.append_assoc]
                · rw [List.reverse_cons]
                  apply wbufEndsInv_append hwbuf1 (by rw [List.length_reverse, List.length_cons, hendsLen]; omega)
                    (by rw [hmemPN, List.length_reverse, List.length_cons, hendsLen]; exact hu7_w0)
                    (by rw [hmemPN, List.length_reverse, List.length_cons, hendsLen]; exact hu7_w8)
                  intro a ha
                  rw [List.length_reverse, List.length_cons, hendsLen] at ha
                  rw [hmemPN, hmemC1 (BitVec.ofNat 64 a) (fun r hr => by
                    cases hds : digs.isSome <;> simp only [hds, Bool.false_eq_true, ↓reduceIte, htlChainRange,
                      List.mem_cons, List.not_mem_nil, or_false] at hr
                    · rcases hr with rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
                    · rcases hr with rfl | rfl | rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
                    hmemC1S, hmemC1C]
                · intro v0 hv0
                  obtain ⟨m0, hm0, hsg_m0⟩ := hsg1 v0 hv0
                  obtain ⟨m1, hm1, hnode1⟩ := hu7_some v0 hv0
                  refine ⟨m0, m1, hm0, hm1, ?_⟩
                  rw [List.reverse_cons]
                  have hmLen1 : (m0 :: midsAcc).reverse.length = 2 * pair + 1 := by
                    rw [List.length_reverse, List.length_cons, hmidsLen (by simp [hv0])]
                  apply sgChains_append hsg_m0 (by omega)
                    (by rw [hmLen1]; exact ⟨(hmemPN _).trans hnode1.1, (hmemPN _).trans hnode1.2.1, (hmemPN _).trans hnode1.2.2⟩)
                  intro j hj
                  have hja : ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j) = BitVec.ofNat 64 (0x5c800 + 32 * j) := by
                    rw [show ADDR_SG_CHAINS = BitVec.ofNat 64 0x5c800 from rfl, bv_ofNat_add]
                  have hja8 : BitVec.ofNat 64 (0x5c800 + 32 * j) + 8#64 = BitVec.ofNat 64 (0x5c800 + 32 * j + 8) := by
                    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
                  have hja16 : BitVec.ofNat 64 (0x5c800 + 32 * j) + 16#64 = BitVec.ofNat 64 (0x5c800 + 32 * j + 16) := by
                    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
                  have hj_out : ∀ off : Nat, off ≤ 16 →
                      v.getMem (BitVec.ofNat 64 (0x5c800 + 32 * j + off)) = u4.getMem (BitVec.ofNat 64 (0x5c800 + 32 * j + off)) := by
                    intro off hoff
                    rw [hmemPN, hmemC1 _ (fun r hr => by
                      simp only [hv0, Option.isSome_some, ↓reduceIte, htlChainRange, List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl | rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
                      hmemC1S, hmemC1C]
                  have h0 := hsg_m0 j hj
                  refine ⟨?_, ?_, ?_⟩
                  · rw [hja]; exact (hj_out 0 (by omega)).trans (by simpa [hja] using h0.1)
                  · rw [hja, hja8]; exact (hj_out 8 (by omega)).trans (by simpa [hja, hja8] using h0.2.1)
                  · rw [hja, hja16]; exact (hj_out 16 (by omega)).trans (by simpa [hja, hja16] using h0.2.2)
                · intro hn; exact ⟨hu4_none hn, hu7_none hn⟩
                · intro r hr
                  have hr23 : r ∉ [Reg.x23] := fun h => hr (by simp at h; subst h; decide)
                  have hr527 : r ∉ [Reg.x5, Reg.x27] := fun h => hr (by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl <;> decide)
                  rw [hregPN r hr23, hreg8 r hr527, hreg_s_u7 r hr]
                · intro a ha
                  rw [hmemPN, hmemC1 a (hmemWeak (2 * pair + 1) hc1_lt ha), hmemC1S, hmemC1C, hmem_s_u4 a ha]
                · dsimp only [ExecCost.add, htlC1ChkSym.res]; omega
                · dsimp only [ExecCost.add, htlC1ChkSym.res]; omega
                · dsimp only [ExecCost.add]; omega
                · dsimp only [ExecCost.add]; omega)
            have hbindC1 := hfinC1.bind
              (ideal₂ := fun r1 => pure (r1.1 :: r0.1 :: endsAcc,
                match r1.2 with
                | some m => m :: (match r0.2 with | some m0 => m0 :: midsAcc | none => midsAcc)
                | none => match r0.2 with | some m0 => m0 :: midsAcc | none => midsAcc))
              (m₂ := 0)
              (P₂ := fun u r1 _ t res c0 => t = u ∧
                res = (r1.1 :: r0.1 :: endsAcc,
                  match r1.2 with
                  | some m => m :: (match r0.2 with | some m0 => m0 :: midsAcc | none => midsAcc)
                  | none => match r0.2 with | some m0 => m0 :: midsAcc | none => midsAcc) ∧
                c0 = ExecCost.zero)
              (fun t r1 _ _ _ => SimRun.of_steps_val _ (Steps.refl t))
            refine hbindC1.conseq (by dsimp only [htlC1ChkSym.res]; omega) ?_
            rintro t res c2b ⟨u, r1, c2a, c0, ⟨hvpc, hv23, hv24, hwb, hsgv, hgn, hreg, hmem, hst, hcyc, hblk, hcal⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
            refine ⟨hvpc, by simp [hendsLen, hnCh2], hv23, hv24, hwb, ?_, ?_, hreg, hmem,
              (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
              (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
              (by dsimp only [ExecCost.add, ExecCost.zero]; rw [hnCh2]; omega),
              (by dsimp only [ExecCost.add, ExecCost.zero]; rw [hnCh2]; omega)⟩
            · intro v0 hv0
              obtain ⟨m0, m1, hm0, hm1, hsg2⟩ := hsgv v0 hv0
              rw [hm0, hm1]; exact ⟨by simp [hmidsLen (by simp [hv0]), hnCh2], hsg2⟩
            · intro hn
              obtain ⟨hm0, hm1⟩ := hgn hn
              rw [hm0, hm1]; exact hnoneMids hn
          · have hnCh1 : nCh = 1 := if_neg hc1_lt
            simp only [hc1_lt, ↓reduceIte]
            have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 104) := by
              rw [hu5, SymState.toState_pc]; dsimp only [htlC1ChkSym.res, E.eval, CmpOp.eval, BinOp.eval]
              simp only [hu4_27, hc1_add, hreg_s_u4 .x20 (by decide), hs4]
              have hge : (!((BitVec.ofNat 64 (2 * pair + 1)).ult (BitVec.ofNat 64 (htL layer)))) = true := by
                rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
                  decide_eq_false hc1_lt]; rfl
              simp only [hge, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
            obtain ⟨v, hstPN, hvpc, hv23, hregPN, hmemPN⟩ := hPairNextTail u5 hu5pc
              (by rw [hregC1C .x22 (by decide), hreg_s_u4 .x22 (by decide), hs6])
              (by rw [hregC1C .x23 (by decide), hu4_23])
            have hrunSkip := SimRun.of_steps_val (r0.1 :: endsAcc, match r0.2 with | some m => m :: midsAcc | none => midsAcc)
              (hstC1C.trans hstPN)
            simp only [pure_bind]
            refine hrunSkip.conseq (by dsimp only [htlC1ChkSym.res]; omega) ?_
            rintro t res c2b ⟨rfl, rfl, rfl⟩ _
            refine ⟨hvpc, by simp [hendsLen, hnCh1], hv23,
              (by rw [hregPN .x24 (by decide), hregC1C .x24 (by decide), hu4_24, List.reverse_cons]),
              ⟨fun j hj => by dsimp only; simp only [hmemPN, hmemC1C]; exact hwbuf1.1 j hj,
               fun a h1 h2 h8 => by rw [hmemPN, hmemC1C]; exact hwbuf1.2 a h1 h2 h8⟩,
              ?_, ?_, ?_, ?_,
              (by dsimp only [htlC1ChkSym.res]; omega),
              (by dsimp only [htlC1ChkSym.res]; omega),
              (by dsimp only; rw [hnCh1]; omega),
              (by dsimp only; rw [hnCh1]; omega)⟩
            · intro v0 hv0
              obtain ⟨m0, hm0, hsg_m0⟩ := hsg1 v0 hv0
              rw [hm0]
              refine ⟨by simp [hmidsLen (by simp [hv0]), hnCh1], fun j hj => ?_⟩
              have h0 := hsg_m0 j hj
              exact ⟨(hmemPN _).trans ((hmemC1C _).trans h0.1),
                (hmemPN _).trans ((hmemC1C _).trans h0.2.1),
                (hmemPN _).trans ((hmemC1C _).trans h0.2.2)⟩
            · intro hn; rw [hu4_none hn]; exact hnoneMids hn
            · intro r hr
              have hr23 : r ∉ [Reg.x23] := fun h => hr (by simp at h; subst h; decide)
              have hr27 : r ∉ [Reg.x27] := fun h => hr (by simp at h; subst h; decide)
              rw [hregPN r hr23, hregC1C r hr27, hreg_s_u4 r hr]
            · intro a ha; rw [hmemPN, hmemC1C, hmem_s_u4 a ha])
      refine hbindC0.conseq (by dsimp only [htlPostPrfSym.res]; omega) ?_
      rintro t res c2 ⟨u4, r0, c0a, c0b, ⟨c0', ⟨_, _, _, _, _, _, _, _, hst0, hcyc0, hblk0, hcal0⟩, _, rfl⟩, _,
        ⟨hvpc, hlen2, hv23, hv24, hwb, hsgv, hgn, hreg, hmem, hst1, hcyc1, hblk1, hcal1⟩, _, rfl⟩ _
      refine ⟨hvpc, hlen2, hv23, hv24, hwb, hsgv, hgn, hreg, hmem, ?_, ?_, ?_, ?_⟩
      · dsimp only [ExecCost.add, htlPostPrfSym.res]; omega
      · dsimp only [ExecCost.add, htlPostPrfSym.res]
        have h2 : (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) =
            (42 + 2 * ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) := by ring
        omega
      · dsimp only [ExecCost.add]
        have hch1 : 1 ≤ nCh := by dsimp only [nCh]; split <;> omega
        have hm : htW layer - 1 + (nCh - 1) * (htW layer - 1) = nCh * (htW layer - 1) := by
          rw [show htW layer - 1 + (nCh - 1) * (htW layer - 1) = (1 + (nCh - 1)) * (htW layer - 1) by ring,
            show 1 + (nCh - 1) = nCh by omega]
        omega
      · dsimp only [ExecCost.add]
        have hch1 : 1 ≤ nCh := by dsimp only [nCh]; split <;> omega
        have hm : htW layer - 1 + (nCh - 1) * (htW layer - 1) = nCh * (htW layer - 1) := by
          rw [show htW layer - 1 + (nCh - 1) * (htW layer - 1) = (1 + (nCh - 1)) * (htW layer - 1) by ring,
            show 1 + (nCh - 1) = nCh by omega]
        omega)
  refine hbindPrf.conseq (by dsimp only [htlPrfSym.res]; omega) ?_
  rintro t res c ⟨w1, prf, c1, c2, ⟨c1', ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨hvpc, hlen2, hv23, hv24, hwb, hsgv, hgn, hreg, hmem, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
  refine ⟨hvpc, hlen2, hv23, hv24, hwb, hsgv, hgn, hreg, hmem, ?_, ?_, ?_, ?_⟩
  · dsimp only [ExecCost.add, htlPrfSym.res]; omega
  · dsimp only [ExecCost.add, htlPrfSym.res]; simp only [blocks_wirePrfHt]; omega
  · dsimp only [ExecCost.add]; simp only [blocks_wirePrfHt]; omega
  · dsimp only [ExecCost.add]; omega

/-! ### Pair Loop Induction (`rem` from `nPairs` down to `0`) -/

theorem htlPairLoop_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits)
    (hly : layer < 4) (hlf : lf < 4096)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000) :
    ∀ (rem : Nat) (endsAcc midsAcc : List Node) (s : MachineState),
      let nPairs := (htL layer + 1) / 2
      rem + 1 ≤ nPairs →
      let pair := nPairs - (rem + 1)
      endsAcc.length = 2 * pair →
      (digs.isSome → midsAcc.length = 2 * pair) →
      (digs = none → midsAcc = []) →
      s.pc = baseHnm + 0x12c#64 + BitVec.ofNat 64 (4 * 30) →
      s.getReg .x2  = BitVec.ofNat 64 (sp.toNat - 128) →
      s.getReg .x8  = BitVec.ofNat 64 layer <<< 12 →
      s.getReg .x9  = BitVec.ofNat 64 tree →
      s.getReg .x18 = BitVec.ofNat 64 lf <<< 16 →
      s.getReg .x19 = (if digs.isSome then 1#64 else 0#64) →
      s.getReg .x20 = BitVec.ofNat 64 (htL layer) →
      s.getReg .x21 = BitVec.ofNat 64 (htW layer - 1) →
      s.getReg .x22 = BitVec.ofNat 64 nPairs →
      s.getReg .x23 = BitVec.ofNat 64 pair →
      s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf endsAcc.reverse) →
      SkSeedInMem s skSeed →
      WbufEndsInv s endsAcc.reverse →
      (∀ v, digs = some v → WotsDigsInMem s v (htL layer) ∧
        (∀ c < htL layer, wotsNat v c ≤ htW layer - 1) ∧ SgChainsInMem s midsAcc.reverse) →
      SimRun image s (htLeafPairsM skSeed layer tree lf nPairs digs (rem + 1) endsAcc midsAcc)
        ((rem + 1) * (260 + 38 * (htW layer - 1)))
        (fun t res c =>
          t.pc = baseHnm + 0x12c#64 + BitVec.ofNat 64 (4 * 106) ∧
          res.1.length = htL layer ∧
          t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          WbufEndsInv t res.1 ∧
          (∀ v, digs = some v → res.2.length = htL layer ∧ SgChainsInMem t res.2) ∧
          (digs = none → res.2 = []) ∧
          RegsPreserved htlPairClob s t ∧
          MemEqOutside (htlLoopRange sp digs.isSome) s t ∧
          c.steps ≤ (rem + 1) * (260 + 38 * (htW layer - 1)) ∧
          c.cycles ≤ (rem + 1) * (260 + (42 + 2 * ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) + ORACLE_QUERY_RISCV_CYCLES) ∧
          c.blocks = (rem + 1) + (htL layer - 2 * pair) * (htW layer - 1) ∧
          c.calls = (rem + 1) + (htL layer - 2 * pair) * (htW layer - 1)) := by
  have hL_vals : htL layer = 21 ∨ htL layer = 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> simp
  intro rem
  induction rem with
  | zero =>
    intro endsAcc midsAcc s nPairs hrem pair hendsLen hmidsLen hnoneMids
      hpc hsp hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hsk hwbuf hdigs
    have hstep := htlOnePair_spec hc skSeed layer tree lf pair digs endsAcc midsAcc hly hlf (by omega)
      hendsLen hmidsLen hnoneMids sp hsp8 hspLo hspHi s hpc hsp hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hsk hwbuf hdigs
    rw [htLeafPairsM_unfold]
    have hbind := hstep.bind
      (ideal₂ := fun r => htLeafPairsM skSeed layer tree lf nPairs digs 0 r.1 r.2) (m₂ := 0)
      (P₂ := fun u r _ t res c0 => t = u ∧ res = (r.1.reverse, r.2.reverse) ∧ c0 = ExecCost.zero)
      (fun u r _ _ _ => SimRun.of_steps_val (r.1.reverse, r.2.reverse) (Steps.refl u))
    have hnot_lt : ¬ (pair + 1 < (htL layer + 1) / 2) := by dsimp only [pair, nPairs]; omega
    have hremCh : (if 2 * pair + 1 < htL layer then 2 else 1) = htL layer - 2 * pair := by
      dsimp only [pair, nPairs]; split <;> omega
    refine hbind.conseq (by omega) ?_
    rintro t res c ⟨u, r, c1, c2, ⟨hupc, hlen, _, hu24, hwb, hsgv, hgn, hreg, hmem, hst, hcyc, hblk, hcal⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    rw [if_neg hnot_lt] at hupc
    refine ⟨hupc, by rw [List.length_reverse, hlen, hremCh]; omega, hu24, hwb, ?_, ?_, hreg, hmem,
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; rw [hblk, hremCh]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; rw [hcal, hremCh]; omega)⟩
    · intro v hv; obtain ⟨hl, hs⟩ := hsgv v hv; exact ⟨by rw [List.length_reverse, hl, hremCh]; omega, hs⟩
    · intro hn; rw [hgn hn]; rfl
  | succ rem' ih =>
    intro endsAcc midsAcc s nPairs hrem pair hendsLen hmidsLen hnoneMids
      hpc hsp hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hsk hwbuf hdigs
    have hlt_np : pair + 1 < (htL layer + 1) / 2 := by dsimp only [pair, nPairs]; omega
    have hc1_lt : 2 * pair + 1 < htL layer := by dsimp only [pair, nPairs]; omega
    have hstep := htlOnePair_spec hc skSeed layer tree lf pair digs endsAcc midsAcc hly hlf (by omega)
      hendsLen hmidsLen hnoneMids sp hsp8 hspLo hspHi s hpc hsp hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hsk hwbuf hdigs
    rw [htLeafPairsM_unfold]
    have hp_next : (htL layer + 1) / 2 - (rem' + 1) = pair + 1 := by dsimp only [pair, nPairs]; omega
    have hbind := hstep.bind
      (ideal₂ := fun r => htLeafPairsM skSeed layer tree lf nPairs digs (rem' + 1) r.1 r.2)
      (m₂ := (rem' + 1) * (260 + 38 * (htW layer - 1)))
      (P₂ := fun u _ _ t res c2 =>
        t.pc = baseHnm + 0x12c#64 + BitVec.ofNat 64 (4 * 106) ∧
        res.1.length = htL layer ∧
        t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
        WbufEndsInv t res.1 ∧
        (∀ v, digs = some v → res.2.length = htL layer ∧ SgChainsInMem t res.2) ∧
        (digs = none → res.2 = []) ∧
        RegsPreserved htlPairClob u t ∧
        MemEqOutside (htlLoopRange sp digs.isSome) u t ∧
        c2.steps ≤ (rem' + 1) * (260 + 38 * (htW layer - 1)) ∧
        c2.cycles ≤ (rem' + 1) * (260 + (42 + 2 * ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) + ORACLE_QUERY_RISCV_CYCLES) ∧
        c2.blocks = (rem' + 1) + (htL layer - 2 * (pair + 1)) * (htW layer - 1) ∧
        c2.calls = (rem' + 1) + (htL layer - 2 * (pair + 1)) * (htW layer - 1))
      (fun u r c1 hP1 _ => by
        obtain ⟨hupc, hlen, hu23, hu24, hwb, hsgv, hgn, hreg, hmem, _, _, _, _⟩ := hP1
        rw [if_pos hlt_np] at hupc
        rw [if_pos hc1_lt] at hlen
        have hrec := ih r.1 r.2 u (by omega)
          (by rw [hp_next, hlen]; omega)
          (fun hds => by
            cases digs with
            | none => simp at hds
            | some v => obtain ⟨hl, _⟩ := hsgv v rfl; rw [if_pos hc1_lt] at hl; rw [hp_next, hl]; omega)
          hgn hupc
          (by rw [hreg .x2 (by decide), hsp])
          (by rw [hreg .x8 (by decide), hs0])
          (by rw [hreg .x9 (by decide), hs1])
          (by rw [hreg .x18 (by decide), hs2])
          (by rw [hreg .x19 (by decide), hs3])
          (by rw [hreg .x20 (by decide), hs4])
          (by rw [hreg .x21 (by decide), hs5])
          (by rw [hreg .x22 (by decide), hs6])
          (by rw [hp_next, hu23])
          hu24
          (hsk.of_memEqOutside hmem
            (fun r0 hr0 => by cases hds : digs.isSome <;> simp only [hds, Bool.false_eq_true, ↓reduceIte, htlLoopRange, List.mem_cons, List.not_mem_nil, or_false] at hr0; (rcases hr0 with rfl | rfl <;> left <;> omega); (rcases hr0 with rfl | rfl | rfl | rfl <;> left <;> omega))
            (fun r0 hr0 => by cases hds : digs.isSome <;> simp only [hds, Bool.false_eq_true, ↓reduceIte, htlLoopRange, List.mem_cons, List.not_mem_nil, or_false] at hr0; (rcases hr0 with rfl | rfl <;> left <;> omega); (rcases hr0 with rfl | rfl | rfl | rfl <;> left <;> omega)))
          hwb
          (fun v hv => by
            obtain ⟨hd1, hd2, _⟩ := hdigs v hv
            obtain ⟨_, hsg2⟩ := hsgv v hv
            refine ⟨hd1.of_memEqOutside hmem (fun c hcl r0 hr0 => by
              simp only [hv, Option.isSome_some, ↓reduceIte, htlLoopRange, List.mem_cons, List.not_mem_nil, or_false] at hr0
              rcases hr0 with rfl | rfl | rfl | rfl <;>
                (rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)),
              hd2, hsg2⟩)
        exact hrec.conseq le_rfl (fun t res c2 hQ _ => by rwa [hp_next] at hQ))
    refine hbind.conseq (by simp only [Nat.add_mul, Nat.one_mul]; omega) ?_
    rintro t res c ⟨u, r, c1, c2, ⟨_, _, _, _, _, _, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _,
      ⟨htpc, hlen, ht24, hwb, hsgv, hgn, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    rw [if_pos hc1_lt] at hblk1 hcal1
    refine ⟨htpc, hlen, ht24, hwb, hsgv, hgn, fun reg hr => (hreg2 reg hr).trans (hreg1 reg hr),
      hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
    · dsimp only [ExecCost.add]; simp only [Nat.add_mul, Nat.one_mul] at hst2 ⊢; omega
    · dsimp only [ExecCost.add]; simp only [Nat.add_mul, Nat.one_mul] at hcyc1 hcyc2 ⊢; omega
    · dsimp only [ExecCost.add]
      have hd : 2 * (htW layer - 1) + (htL layer - 2 * (pair + 1)) * (htW layer - 1) =
          (htL layer - 2 * pair) * (htW layer - 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    · dsimp only [ExecCost.add]
      have hd : 2 * (htW layer - 1) + (htL layer - 2 * (pair + 1)) * (htW layer - 1) =
          (htL layer - 2 * pair) * (htW layer - 1) := by
        rw [← Nat.add_mul]; congr 1; omega
      omega

end ShrincsGolfCandidate.M167_2832.Machine.HtLeafPair
