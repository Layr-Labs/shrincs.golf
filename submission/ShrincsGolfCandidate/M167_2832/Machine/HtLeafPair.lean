import ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain

/-!
# `M167_2832` WOTS+C Chain Loop Shard (`HtLeafPair.lean`)

Proves `htlChainLoop_spec` (`htl_chain_loop`, idx `33..87` of `CODE_ht_leaf`): the PIS-2 chain
loop over `c = 0 .. L - 1`. Chain `c` starts from the 128-bit value stored in wbuf slot `c` by
`pis_starts` (`pisStartOf p0 p1 c`), runs the filed single-chain body (`htlOneChain_spec`,
`off = 46`), and its end overwrites slot `c`. Handles `htL = 22` and `htL 2 = 21`, and both
`digs = none` and `digs = some v`; matches `Scheme.htLeafChainsM`.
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

private def htlPre  : List (BitVec 32) := (CODE_ht_leaf.drop 33).take 13
private def htlNext : List (BitVec 32) := (CODE_ht_leaf.drop 86).take 2

shrincs_block htlPreSym  := symRun {} htlPre  0x1000#64 18
shrincs_block htlNextSym := symRun {} htlNext 0x1000#64 6

private theorem htlIndepPre  : allPcIndep htlPre  = true := rfl
private theorem htlIndepNext : allPcIndep htlNext = true := rfl

/-- Registers changed by the chain loop: `s8` (end hi-bit mask), `s11` (chain index) and the
    caller-saved registers (via `run_chain`). -/
def htlLoopClob : List Reg := .x24 :: .x27 :: callerClob

private theorem htlPresPre  : regFilePreserved callerClob htlPreSym.res.st.regs  = true := rfl
private theorem htlPresNext : regFilePreserved [.x27]     htlNextSym.res.st.regs = true := rfl
private theorem htlMemPre  : htlPreSym.res.st.mem  = [] := rfl
private theorem htlMemNext : htlNextSym.res.st.mem = [] := rfl

/-- Wbuf during the PIS-2 chain loop: ends of chains `j < ends.length`, the PIS-2 starts of chains
    `ends.length ≤ j < L`, and zero words from slot `L` up to `0x1780`. -/
def WbufPisInv (s : MachineState) (ends : List Node) (p0 p1 : BitVec 256) (L : Nat) : Prop :=
  (∀ j < ends.length,
    s.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (ends.getD j 0) ∧
    s.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (ends.getD j 0)) ∧
  (∀ j, ends.length ≤ j → j < L →
    s.getMem (BitVec.ofNat 64 (0x1610 + 16 * j)) = nodeLo0 (seedNode (pisStartOf p0 p1 j)) ∧
    s.getMem (BitVec.ofNat 64 (0x1618 + 16 * j)) = nodeLo1 (seedNode (pisStartOf p0 p1 j))) ∧
  (∀ a, 0x1610 + 16 * L ≤ a → a < 0x1780 → a % 8 = 0 → s.getMem (BitVec.ofNat 64 a) = 0#64)

theorem wbufPisInv_ends {s : MachineState} {ends : List Node} {p0 p1 : BitVec 256} {L : Nat}
    (h : WbufPisInv s ends p0 p1 L) (hlen : ends.length = L) : WbufEndsInv s ends :=
  ⟨h.1, fun a h1 h2 h8 => h.2.2 a (by omega) h2 h8⟩

private theorem htLeafChainsM_unfold (layer tree lf : Nat) (a0 a1 a2 a3 : BitVec 128)
    (digs : Option WotsDigits) (rem c : Nat) (endsAcc midsAcc : List Node) :
    htLeafChainsM layer tree lf a0 a1 a2 a3 digs (rem + 1) c endsAcc midsAcc =
      (do let r ← htLeafOneChainM layer tree lf c digs (seedNode (pisStart a0 a1 a2 a3 c))
          htLeafChainsM layer tree lf a0 a1 a2 a3 digs rem (c + 1) (r.1 :: endsAcc)
            (match r.2 with | some x => x :: midsAcc | none => midsAcc)) := by
  rfl

/-! ### One Chain Iteration (`33..87`) -/

private theorem htlOneIter_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (layer tree lf : Nat) (p0 p1 : BitVec 256) (digs : Option WotsDigits) (c : Nat)
    (endsAcc midsAcc : List Node)
    (hly : layer < 4) (hlf : lf < 4096) (hc_lt : c < htL layer)
    (hendsLen : endsAcc.length = c)
    (hmidsLen : digs.isSome → midsAcc.length = c)
    (_hnoneMids : digs = none → midsAcc = [])
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (s : MachineState)
    (hpc : s.pc = baseHnm + 0x138#64 + BitVec.ofNat 64 (4 * 33))
    (hsp : s.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 128))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 tree)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 lf)
    (hs3 : s.getReg .x19 = (if digs.isSome then 1#64 else 0#64))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 (htL layer))
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 (htW layer - 1))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf endsAcc.reverse))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 c)
    (hwbuf : WbufPisInv s endsAcc.reverse p0 p1 (htL layer))
    (hdigs : ∀ v, digs = some v → WotsDigsInMem s v (htL layer) ∧
      (∀ c < htL layer, wotsNat v c ≤ htW layer - 1) ∧ SgChainsInMem s midsAcc.reverse) :
    SimRun image s (htLeafOneChainM layer tree lf c digs (seedNode (pisStartOf p0 p1 c)))
      (115 + 19 * (htW layer - 1))
      (fun t r c' =>
        t.pc = baseHnm + 0x138#64 + BitVec.ofNat 64 (4 * (if c + 1 < htL layer then 33 else 88)) ∧
        t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (r.1 :: endsAcc).reverse) ∧
        t.getReg .x27 = BitVec.ofNat 64 (c + 1) ∧
        WbufPisInv t (r.1 :: endsAcc).reverse p0 p1 (htL layer) ∧
        (∀ v, digs = some v → ∃ m, r.2 = some m ∧ SgChainsInMem t (m :: midsAcc).reverse) ∧
        (digs = none → r.2 = none) ∧
        RegsPreserved htlLoopClob s t ∧
        MemEqOutside (htlLoopRange sp digs.isSome) s t ∧
        c'.steps ≤ 115 + 19 * (htW layer - 1) ∧
        c'.cycles ≤ 115 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) ∧
        c'.blocks = htW layer - 1 ∧
        c'.calls = htW layer - 1) := by
  set base := baseHnm + 0x138#64 with hbase
  have hcode : CodeAt image base (CODE_ht_leaf.take 104) := hc.hlPre
  have hsubPre' : ∀ (a b : Nat), a + b ≤ 104 →
      CodeAt image (base + BitVec.ofNat 64 (4 * a)) ((CODE_ht_leaf.drop a).take b) := fun a b hab => by
    have h := CodeAt.sub hcode a b (by change a + b ≤ (CODE_ht_leaf.take 104).length; simp [CODE_ht_leaf]; omega)
    have heq : ((CODE_ht_leaf.take 104).drop a).take b = (CODE_ht_leaf.drop a).take b := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rwa [heq] at h
  have hL_le : htL layer ≤ 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hW_lt : htW layer - 1 < 65 := by
    unfold htW; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hrevLen : endsAcc.reverse.length = c := by rw [List.length_reverse, hendsLen]
  -- 1. Pre block (`33..45`, 13 steps): start of chain `c` from wbuf slot `c`, header, mode branch
  have haddr0 : (BitVec.ofNat 64 c <<< ((4#64 : Word).toNat % 64)) + 5648#64 =
      BitVec.ofNat 64 (0x1610 + 16 * c) := by
    simpa [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
      show (5648#64 : Word) = BitVec.ofNat 64 5648 from rfl] using bv_shl_add c 4 5648 (by decide) (by omega)
  have haddr8 : (BitVec.ofNat 64 c <<< ((4#64 : Word).toNat % 64)) + 5656#64 =
      BitVec.ofNat 64 (0x1618 + 16 * c) := by
    simpa [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
      show (5656#64 : Word) = BitVec.ofNat 64 5656 from rfl] using bv_shl_add c 4 5656 (by decide) (by omega)
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 33)) htlPre := by
    simpa [htlPre] using hsubPre' 33 13 (by decide)
  have hoblPre : htlPreSym.res.obligs s := by
    dsimp only [Result.obligs, htlPreSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    rw [hs11, haddr0, haddr8]
    exact ⟨accessValid_of_nat _ 8
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      accessValid_of_nat _ 8
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)⟩
  have hstPre := symRun_reloc htlPreSym htlIndepPre hsubPre s hpc hoblPre
  set u1 := htlPreSym.res.st.toState s (htlPreSym.res.pc.eval s + ((base + BitVec.ofNat 64 (4 * 33)) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * (if digs.isSome then 46 else 73)) := by
    rw [hu1, SymState.toState_pc]; dsimp only [htlPreSym.res, E.eval, CmpOp.eval]
    simp only [hs3]
    cases digs.isSome <;> simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
      show (1#64 == 0#64) = false from rfl] <;> exact bv_reloc_off base _ _ _ rfl
  have hregPre : RegsPreserved callerClob s u1 := SymState.regsPreserved htlPresPre s _
  have hmemPre : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil htlMemPre s _
  have hstart := hwbuf.2.1 c (by rw [hrevLen]) hc_lt
  have hsdp := seedNode_parts (pisStartOf p0 p1 c)
  have hu1_10 : u1.getReg .x10 = nodeLo0 (seedNode (pisStartOf p0 p1 c)) := by
    rw [hu1, SymState.toState_getReg]; dsimp only [htlPreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hs11, haddr0]; exact hstart.1
  have hu1_11 : u1.getReg .x11 = nodeLo1 (seedNode (pisStartOf p0 p1 c)) := by
    rw [hu1, SymState.toState_getReg]; dsimp only [htlPreSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]
    rw [hs11, haddr8]; exact hstart.2
  have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (seedNode (pisStartOf p0 p1 c))) := by
    rw [hu1, SymState.toState_getReg, hsdp.2.2]; rfl
  have hu1_13 : u1.getReg .x13 = packHdr0 0 KIND_F_HT layer lf c 0 0 := by
    rw [hu1, SymState.toState_getReg]; dsimp only [htlPreSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [hs0, hs2, hs11,
      show (12#64 : Word).toNat % 64 = 12 from by decide,
      show (16#64 : Word).toNat % 64 = 16 from by decide,
      show (28#64 : Word).toNat % 64 = 28 from by decide]
    exact packHdr0_fHt layer lf c (by omega) hlf (by omega)
  -- 2. Chain `c` (`off = 46`)
  have hch := htlOneChain_spec hc 46 0xe65ff0ef#32 0xe31ff0ef#32 0xe19ff0ef#32
    0x1ffe64#21 0x1ffe30#21 0x1ffe18#21 rfl rfl rfl rfl rfl rfl
    ⟨rfl, rfl, by decide⟩ ⟨rfl, rfl, by decide⟩ ⟨rfl, rfl, by decide⟩ rfl (by decide)
    layer tree lf c digs (seedNode (pisStartOf p0 p1 c)) endsAcc.reverse
    hly hlf hc_lt hrevLen sp hsp8 hspLo hspHi u1
    (fun v hv => by
      obtain ⟨hd1, hd2, _⟩ := hdigs v hv
      exact ⟨WotsDigsInMem.of_memEqOutside (ranges := []) (fun a _ => hmemPre a) hd1
        (fun _ _ _ hr => by simp at hr), hd2 c hc_lt⟩)
    hu1pc
    (by rw [hregPre .x2 (by decide), hsp])
    (by rw [hregPre .x9 (by decide), hs1])
    (by rw [hregPre .x21 (by decide), hs5])
    (by rw [hregPre .x24 (by decide), hs8])
    (by rw [hregPre .x27 (by decide), hs11])
    hu1_10 hu1_11 hu1_12 hu1_13
  have hrunC := SimRun.steps_then hstPre hch
  -- 3. Next block (`86..87`, 2 steps) and the iteration postcondition
  refine (SimRun.then_exists_steps hrunC (k := 2)
    (Q := fun t r c' =>
      t.pc = base + BitVec.ofNat 64 (4 * (if c + 1 < htL layer then 33 else 88)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf (r.1 :: endsAcc).reverse) ∧
      t.getReg .x27 = BitVec.ofNat 64 (c + 1) ∧
      WbufPisInv t (r.1 :: endsAcc).reverse p0 p1 (htL layer) ∧
      (∀ v, digs = some v → ∃ m, r.2 = some m ∧ SgChainsInMem t (m :: midsAcc).reverse) ∧
      (digs = none → r.2 = none) ∧
      RegsPreserved htlLoopClob s t ∧
      MemEqOutside (htlLoopRange sp digs.isSome) s t ∧
      c'.steps ≤ 115 + 19 * (htW layer - 1) ∧
      c'.cycles ≤ 115 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) ∧
      c'.blocks = htW layer - 1 ∧
      c'.calls = htW layer - 1)
    (fun u2 r c1 hP _ => by
      obtain ⟨c1', ⟨hu2pc, hu2_24, hu2_w0, hu2_w8, hu2_some, hu2_none, hregC, hmemC, hstC, hcycC, hblkC, hcalC⟩, _, rfl⟩ := hP
      have hu2pc' : u2.pc = base + BitVec.ofNat 64 (4 * 86) := by rw [hu2pc]
      have hu2_27 : u2.getReg .x27 = BitVec.ofNat 64 c := by
        rw [hregC .x27 (by decide), hregPre .x27 (by decide), hs11]
      have hu2_20 : u2.getReg .x20 = BitVec.ofNat 64 (htL layer) := by
        rw [hregC .x20 (by decide), hregPre .x20 (by decide), hs4]
      have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 86)) htlNext := by
        simpa [htlNext] using hsubPre' 86 2 (by decide)
      have hstN := symRun_reloc htlNextSym htlIndepNext hsubN u2 hu2pc'
        (by dsimp only [Result.obligs, htlNextSym.res, Oblig.all])
      set v := htlNextSym.res.st.toState u2 (htlNextSym.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * 86)) - 0x1000#64)) with hv
      have hregN : RegsPreserved [.x27] u2 v := SymState.regsPreserved htlPresNext u2 _
      have hmemN : ∀ a, v.getMem a = u2.getMem a := SymState.memEq_of_nil htlMemNext u2 _
      have hc1 : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hmemS : ∀ a : Nat, ((0x1610 ≤ a ∧ a < 0x1610 + 16 * c) ∨ (0x1620 + 16 * c ≤ a ∧ a < 0x1780)) →
          v.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha => by
        rw [hmemN, hmemC (BitVec.ofNat 64 a) (fun r hr => by
          cases hds : digs.isSome <;> simp only [hds, Bool.false_eq_true, ↓reduceIte, htlChainRange,
            List.mem_cons, List.not_mem_nil, or_false] at hr
          · rcases hr with rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
          · rcases hr with rfl | rfl | rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
          hmemPre]
      refine ⟨v, 2, 2, le_rfl, Steps.of_eq hstN rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hv, SymState.toState_pc]; dsimp only [htlNextSym.res, E.eval, CmpOp.eval, BinOp.eval]
        simp only [hu2_27, hu2_20, hc1]
        by_cases hlt : c + 1 < htL layer
        · have hult : (BitVec.ofNat 64 (c + 1)).ult (BitVec.ofNat 64 (htL layer)) = true := by
            rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_true hlt]
          simp only [hlt, hult, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
        · have hult : (BitVec.ofNat 64 (c + 1)).ult (BitVec.ofNat 64 (htL layer)) = false := by
            rw [BitVec.ult, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), decide_eq_false (by omega)]
          simp only [hlt, hult, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · rw [hregN .x24 (by decide), hu2_24, List.reverse_cons]
      · rw [hv, SymState.toState_getReg]; dsimp only [htlNextSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hu2_27, hc1]
      · rw [List.reverse_cons]
        refine ⟨fun j hj => ?_, fun j hj1 hj2 => ?_, fun a h1 h2 h8 => ?_⟩
        · simp only [List.length_append, List.length_singleton, hrevLen] at hj
          by_cases hjc : j < c
          · have hget : (endsAcc.reverse ++ [r.1]).getD j 0 = endsAcc.reverse.getD j 0 := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hrevLen]; exact hjc)]
            rw [hget, hmemS (0x1610 + 16 * j) (Or.inl (by omega)), hmemS (0x1618 + 16 * j) (Or.inl (by omega))]
            exact hwbuf.1 j (by rw [hrevLen]; exact hjc)
          · have hjeq : j = c := by omega
            subst hjeq
            have hget : (endsAcc.reverse ++ [r.1]).getD j 0 = r.1 := by
              rw [← hrevLen]; simp [List.getD_eq_getElem?_getD]
            rw [hget, hmemN, hmemN]; exact ⟨hu2_w0, hu2_w8⟩
        · simp only [List.length_append, List.length_singleton, hrevLen] at hj1
          rw [hmemS (0x1610 + 16 * j) (Or.inr (by omega)), hmemS (0x1618 + 16 * j) (Or.inr (by omega))]
          exact hwbuf.2.1 j (by rw [hrevLen]; omega) hj2
        · rw [hmemS a (Or.inr (by omega))]; exact hwbuf.2.2 a h1 h2 h8
      · intro v0 hv0
        obtain ⟨m, hm, hnode⟩ := hu2_some v0 hv0
        refine ⟨m, hm, ?_⟩
        rw [List.reverse_cons]
        obtain ⟨_, _, hsg0⟩ := hdigs v0 hv0
        have hmLen : midsAcc.reverse.length = c := by rw [List.length_reverse]; exact hmidsLen (by simp [hv0])
        apply sgChains_append hsg0 (by omega)
          (by rw [hmLen]; exact ⟨(hmemN _).trans hnode.1, (hmemN _).trans hnode.2.1, (hmemN _).trans hnode.2.2⟩)
        intro j hj
        have hja : ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j) = BitVec.ofNat 64 (0x5c800 + 32 * j) := by
          rw [show ADDR_SG_CHAINS = BitVec.ofNat 64 0x5c800 from rfl, bv_ofNat_add]
        have hja8 : BitVec.ofNat 64 (0x5c800 + 32 * j) + 8#64 = BitVec.ofNat 64 (0x5c800 + 32 * j + 8) := by
          rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
        have hja16 : BitVec.ofNat 64 (0x5c800 + 32 * j) + 16#64 = BitVec.ofNat 64 (0x5c800 + 32 * j + 16) := by
          rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
        have hj_out : ∀ off : Nat, off ≤ 16 →
            v.getMem (BitVec.ofNat 64 (0x5c800 + 32 * j + off)) = s.getMem (BitVec.ofNat 64 (0x5c800 + 32 * j + off)) := by
          intro off hoff
          rw [hmemN, hmemC _ (fun r hr => by
            simp only [hv0, Option.isSome_some, ↓reduceIte, htlChainRange, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            hmemPre]
        have h0 := hsg0 j hj
        refine ⟨?_, ?_, ?_⟩
        · rw [hja]; exact (hj_out 0 (by omega)).trans (by simpa [hja] using h0.1)
        · rw [hja, hja8]; exact (hj_out 8 (by omega)).trans (by simpa [hja, hja8] using h0.2.1)
        · rw [hja, hja16]; exact (hj_out 16 (by omega)).trans (by simpa [hja, hja16] using h0.2.2)
      · exact hu2_none
      · intro r0 hr0
        have hr27 : r0 ∉ [Reg.x27] := fun h => hr0 (by simp at h; subst h; simp [htlLoopClob])
        have hrC : r0 ∉ htlChainClob := fun h => hr0 (by
          simp only [htlChainClob, htlLoopClob, List.mem_cons] at h ⊢
          rcases h with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h))
        have hr1 : r0 ∉ callerClob := fun h => hr0 (by simp only [htlLoopClob, List.mem_cons]; exact Or.inr (Or.inr h))
        rw [hregN r0 hr27, hregC r0 hrC, hregPre r0 hr1]
      · intro a ha
        rw [hmemN, hmemC a (fun r hr => by
          cases hds : digs.isSome <;> simp only [hds, Bool.false_eq_true, ↓reduceIte, htlLoopRange, htlChainRange,
              List.mem_cons, List.not_mem_nil, or_false] at ha hr
          · rcases hr with rfl | rfl
            · exact ha (0x1000, 0x1060) (by simp)
            · have h1 := ha (0x1610, 0x1780) (by simp); omega
          · rcases hr with rfl | rfl | rfl | rfl
            · exact ha (0x1000, 0x1060) (by simp)
            · have h1 := ha (0x1610, 0x1780) (by simp); omega
            · have h2 := ha (0x5c800, 0x5cac0) (by simp); omega
            · exact ha (sp.toNat - 24, sp.toNat) (by simp)), hmemPre]
      · dsimp only [ExecCost.add, htlPreSym.res]; omega
      · dsimp only [ExecCost.add, htlPreSym.res]; omega
      · dsimp only [ExecCost.add]; omega
      · dsimp only [ExecCost.add]; omega)).conseq (by dsimp only [htlPreSym.res]; omega) (fun t r c' hQ _ => hQ)

/-! ### Chain Loop Induction (`rem` from `L` down to `0`) -/

theorem htlChainLoop_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (layer tree lf : Nat) (p0 p1 : BitVec 256) (digs : Option WotsDigits)
    (hly : layer < 4) (hlf : lf < 4096)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000) :
    ∀ (rem : Nat) (endsAcc midsAcc : List Node) (s : MachineState),
      rem + 1 ≤ htL layer →
      endsAcc.length = htL layer - (rem + 1) →
      (digs.isSome → midsAcc.length = htL layer - (rem + 1)) →
      (digs = none → midsAcc = []) →
      s.pc = baseHnm + 0x138#64 + BitVec.ofNat 64 (4 * 33) →
      s.getReg .x2  = BitVec.ofNat 64 (sp.toNat - 128) →
      s.getReg .x8  = BitVec.ofNat 64 layer →
      s.getReg .x9  = BitVec.ofNat 64 tree →
      s.getReg .x18 = BitVec.ofNat 64 lf →
      s.getReg .x19 = (if digs.isSome then 1#64 else 0#64) →
      s.getReg .x20 = BitVec.ofNat 64 (htL layer) →
      s.getReg .x21 = BitVec.ofNat 64 (htW layer - 1) →
      s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf endsAcc.reverse) →
      s.getReg .x27 = BitVec.ofNat 64 (htL layer - (rem + 1)) →
      WbufPisInv s endsAcc.reverse p0 p1 (htL layer) →
      (∀ v, digs = some v → WotsDigsInMem s v (htL layer) ∧
        (∀ c < htL layer, wotsNat v c ≤ htW layer - 1) ∧ SgChainsInMem s midsAcc.reverse) →
      SimRun image s
        (htLeafChainsM layer tree lf (p0.extractLsb' 0 128) (p0.extractLsb' 128 128)
          (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) digs (rem + 1) (htL layer - (rem + 1)) endsAcc midsAcc)
        ((rem + 1) * (115 + 19 * (htW layer - 1)))
        (fun t res c =>
          t.pc = baseHnm + 0x138#64 + BitVec.ofNat 64 (4 * 88) ∧
          res.1.length = htL layer ∧
          t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          WbufEndsInv t res.1 ∧
          (∀ v, digs = some v → res.2.length = htL layer ∧ SgChainsInMem t res.2) ∧
          (digs = none → res.2 = []) ∧
          RegsPreserved htlLoopClob s t ∧
          MemEqOutside (htlLoopRange sp digs.isSome) s t ∧
          c.steps ≤ (rem + 1) * (115 + 19 * (htW layer - 1)) ∧
          c.cycles ≤ (rem + 1) * (115 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1)) ∧
          c.blocks = (rem + 1) * (htW layer - 1) ∧
          c.calls = (rem + 1) * (htW layer - 1)) := by
  have hL_le : htL layer ≤ 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  intro rem
  induction rem with
  | zero =>
    intro endsAcc midsAcc s hrem hendsLen hmidsLen hnoneMids
      hpc hsp hs0 hs1 hs2 hs3 hs4 hs5 hs8 hs11 hwbuf hdigs
    have hcEq : htL layer - (0 + 1) + 1 = htL layer := by omega
    have hstep := htlOneIter_spec hc layer tree lf p0 p1 digs (htL layer - (0 + 1)) endsAcc midsAcc
      hly hlf (by omega) hendsLen hmidsLen hnoneMids sp hsp8 hspLo hspHi s hpc hsp hs0 hs1 hs2 hs3 hs4 hs5 hs8 hs11
      hwbuf hdigs
    rw [htLeafChainsM_unfold]
    have hbind := hstep.bind
      (ideal₂ := fun r => htLeafChainsM layer tree lf (p0.extractLsb' 0 128) (p0.extractLsb' 128 128)
          (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) digs 0 (htL layer - (0 + 1) + 1) (r.1 :: endsAcc)
          (match r.2 with | some x => x :: midsAcc | none => midsAcc)) (m₂ := 0)
      (P₂ := fun u r _ t res c0 => t = u ∧
        res = ((r.1 :: endsAcc).reverse, (match r.2 with | some x => x :: midsAcc | none => midsAcc).reverse) ∧
        c0 = ExecCost.zero)
      (fun u r _ _ _ => by simp only [htLeafChainsM]; exact SimRun.of_steps_val _ (Steps.refl u))
    refine hbind.conseq (by omega) ?_
    rintro t res c ⟨u, r, c1, c2, ⟨hupc, hu24, _, hwb, hsgv, hgn, hreg, hmem, hst, hcyc, hblk, hcal⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
    have hnot_lt : ¬ (htL layer - (0 + 1) + 1 < htL layer) := by omega
    rw [if_neg hnot_lt] at hupc
    have hlenR : (r.1 :: endsAcc).reverse.length = htL layer := by
      rw [List.length_reverse, List.length_cons, hendsLen]; omega
    refine ⟨hupc, hlenR, hu24, wbufPisInv_ends hwb hlenR, ?_, ?_, hreg, hmem,
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
      (by dsimp only [ExecCost.add, ExecCost.zero]; omega)⟩
    · intro v hv
      obtain ⟨m, hm, hsg⟩ := hsgv v hv
      rw [hm]; dsimp only
      exact ⟨by rw [List.length_reverse, List.length_cons, hmidsLen (by simp [hv])]; omega, hsg⟩
    · intro hn; rw [hgn hn]; dsimp only; rw [hnoneMids hn]; rfl
  | succ rem' ih =>
    intro endsAcc midsAcc s hrem hendsLen hmidsLen hnoneMids
      hpc hsp hs0 hs1 hs2 hs3 hs4 hs5 hs8 hs11 hwbuf hdigs
    have hc_next : htL layer - (rem' + 1 + 1) + 1 = htL layer - (rem' + 1) := by omega
    have hlt : htL layer - (rem' + 1 + 1) + 1 < htL layer := by omega
    have hstep := htlOneIter_spec hc layer tree lf p0 p1 digs (htL layer - (rem' + 1 + 1)) endsAcc midsAcc
      hly hlf (by omega) hendsLen hmidsLen hnoneMids sp hsp8 hspLo hspHi s hpc hsp hs0 hs1 hs2 hs3 hs4 hs5 hs8 hs11
      hwbuf hdigs
    rw [htLeafChainsM_unfold]
    have hbind := hstep.bind
      (ideal₂ := fun r => htLeafChainsM layer tree lf (p0.extractLsb' 0 128) (p0.extractLsb' 128 128)
          (p1.extractLsb' 0 128) (p1.extractLsb' 128 128) digs (rem' + 1) (htL layer - (rem' + 1 + 1) + 1)
          (r.1 :: endsAcc) (match r.2 with | some x => x :: midsAcc | none => midsAcc))
      (m₂ := (rem' + 1) * (115 + 19 * (htW layer - 1)))
      (P₂ := fun u _ _ t res c2 =>
        t.pc = baseHnm + 0x138#64 + BitVec.ofNat 64 (4 * 88) ∧
        res.1.length = htL layer ∧
        t.getReg .x24 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
        WbufEndsInv t res.1 ∧
        (∀ v, digs = some v → res.2.length = htL layer ∧ SgChainsInMem t res.2) ∧
        (digs = none → res.2 = []) ∧
        RegsPreserved htlLoopClob u t ∧
        MemEqOutside (htlLoopRange sp digs.isSome) u t ∧
        c2.steps ≤ (rem' + 1) * (115 + 19 * (htW layer - 1)) ∧
        c2.cycles ≤ (rem' + 1) * (115 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1)) ∧
        c2.blocks = (rem' + 1) * (htW layer - 1) ∧
        c2.calls = (rem' + 1) * (htW layer - 1))
      (fun u r c1 hP1 _ => by
        obtain ⟨hupc, hu24, hu27, hwb, hsgv, hgn, hreg, hmem, _, _, _, _⟩ := hP1
        rw [if_pos hlt] at hupc
        have hrec := ih (r.1 :: endsAcc) (match r.2 with | some x => x :: midsAcc | none => midsAcc) u (by omega)
          (by rw [List.length_cons, hendsLen]; omega)
          (fun hds => by
            cases digs with
            | none => simp at hds
            | some v =>
              obtain ⟨m, hm, _⟩ := hsgv v rfl
              rw [hm]; dsimp only; rw [List.length_cons, hmidsLen (by simp)]; omega)
          (fun hn => by rw [hgn hn]; dsimp only; exact hnoneMids hn)
          hupc
          (by rw [hreg .x2 (by decide), hsp])
          (by rw [hreg .x8 (by decide), hs0])
          (by rw [hreg .x9 (by decide), hs1])
          (by rw [hreg .x18 (by decide), hs2])
          (by rw [hreg .x19 (by decide), hs3])
          (by rw [hreg .x20 (by decide), hs4])
          (by rw [hreg .x21 (by decide), hs5])
          hu24
          (by rw [hu27, hc_next])
          hwb
          (fun v hv => by
            obtain ⟨hd1, hd2, _⟩ := hdigs v hv
            obtain ⟨m, hm, hsg2⟩ := hsgv v hv
            refine ⟨hd1.of_memEqOutside hmem (fun c hcl r0 hr0 => by
              simp only [hv, Option.isSome_some, ↓reduceIte, htlLoopRange, List.mem_cons, List.not_mem_nil, or_false] at hr0
              rcases hr0 with rfl | rfl | rfl | rfl <;>
                (rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)),
              hd2, ?_⟩
            rw [hm]; exact hsg2)
        rw [hc_next]
        exact hrec.conseq le_rfl (fun t res c2 hQ _ => hQ))
    refine hbind.conseq (by simp only [Nat.add_mul, Nat.one_mul]; omega) ?_
    rintro t res c ⟨u, r, c1, c2, ⟨_, _, _, _, _, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _,
      ⟨htpc, hlen, ht24, hwb, hsgv, hgn, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
    refine ⟨htpc, hlen, ht24, hwb, hsgv, hgn, fun reg hr => (hreg2 reg hr).trans (hreg1 reg hr),
      hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
    · dsimp only [ExecCost.add]; simp only [Nat.add_mul, Nat.one_mul] at hst2 ⊢; omega
    · dsimp only [ExecCost.add]
      generalize 115 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) = X at hcyc1 hcyc2 ⊢
      simp only [Nat.add_mul, Nat.one_mul] at hcyc2 ⊢; omega
    · dsimp only [ExecCost.add]; simp only [Nat.add_mul, Nat.one_mul] at hblk2 ⊢; omega
    · dsimp only [ExecCost.add]; simp only [Nat.add_mul, Nat.one_mul] at hcal2 ⊢; omega

end ShrincsGolfCandidate.M167_2832.Machine.HtLeafPair
