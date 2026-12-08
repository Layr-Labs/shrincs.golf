import ShrincsGolfCandidate.M167_2832.Machine.HtLeafPair
import ShrincsGolfCandidate.M167_2832.Machine.PisStartsProof
import ShrincsGolfCandidate.M167_2832.Machine.HtPadLeafProof
import ShrincsGolfCandidate.M167_2832.Machine.SgMilli
import ShrincsGolfCandidate.M167_2832.Machine.SgMirror

/-!
# `M167_2832` WOTS+C Leaf Proof (`HtLeafProof.lean`)

Proves `htLeaf_spec` (`CODE_ht_leaf`, 76 insns + `nop` padding) once via `HtLeafCode`, matching
`Scheme.htLeafM skSeed layer tree lf digs` (PIS-2: two PRF calls in `pis_starts`, then the chain
loop over `c = 0 .. L - 1`, then the leaf hash) for both `digs = none` and `digs = some v`.
Layout:
- `0..1`: `addi sp, sp, -128 ; jal t0, SAVE` (shared millicode, all of `ra, s0 .. s11`);
- `2`: `jal t1, mirror3` (outlined `s0..s3 = a0..a3`, +2 steps); `3..8`: `s4, s5 = a4, a5`,
  `s8 = 0`, `t0 = 0x1600`, `t1 = 0x1780`; `9..11`: zero loop;
- `12..15`: `pis_starts` arguments and call; `16..25`: header base `s10`, slot pointers `s6, s7, s9`, `s11 = 0`;
- `26..61`: chain loop (`HtLeafPair`); `62..73`: leaf header, `ecall`, `jal rep_leaf`;
- `74..75`: `li t0, 128 ; j REST`.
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
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli
open ShrincsGolfCandidate.M167_2832.Machine.SgMirror

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def htlA    : List (BitVec 32) := (CODE_ht_leaf.drop 3).take 6
private def htlArgs : List (BitVec 32) := (CODE_ht_leaf.drop 12).take 3
private def htlPost : List (BitVec 32) := (CODE_ht_leaf.drop 16).take 10
private def htlFin  : List (BitVec 32) := (CODE_ht_leaf.drop 62).take 10

shrincs_block htlASym    := symRun {} htlA    0x1000#64 14
shrincs_block htlArgsSym := symRun {} htlArgs 0x1000#64 6
shrincs_block htlPostSym := symRun {} htlPost 0x1000#64 14
shrincs_block htlFinSym  := symRun {} htlFin  0x1000#64 14

private theorem htlIndepA    : allPcIndep htlA    = true := rfl
private theorem htlIndepArgs : allPcIndep htlArgs = true := rfl
private theorem htlIndepPost : allPcIndep htlPost = true := rfl
private theorem htlIndepFin  : allPcIndep htlFin  = true := rfl

private def htlARegs    : List Reg := [.x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x24]
private def htlPostRegs : List Reg := [.x5, .x22, .x23, .x25, .x26, .x27]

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

private theorem htlPresA    : regFilePreserved htlARegs htlASym.res.st.regs = true := rfl
private theorem htlPresArgs : regFilePreserved callerClob htlArgsSym.res.st.regs = true := rfl
private theorem htlPresPost : regFilePreserved htlPostRegs htlPostSym.res.st.regs = true := rfl
private theorem htlPresFin  : regFilePreserved callerClob htlFinSym.res.st.regs = true := rfl
private theorem htlMemA    : htlASym.res.st.mem = [] := rfl
private theorem htlMemArgs : htlArgsSym.res.st.mem = [] := rfl
private theorem htlMemPost : htlPostSym.res.st.mem = [] := rfl
private theorem htlZLoopEq : (CODE_ht_leaf.drop 9).take 3 = CODE_zeroLoop := by decide

private theorem htLeafPairsM_eq (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits) :
    htLeafPairsM skSeed layer tree lf digs =
      (pisPrfPairM skSeed layer tree lf >>= fun pp =>
        htLeafChainsM layer tree lf (pp.1.extractLsb' 0 128) (pp.1.extractLsb' 128 128)
          (pp.2.extractLsb' 0 128) (pp.2.extractLsb' 128 128) digs (htL layer) 0 [] []) := by
  simp only [htLeafPairsM, pisPrfPairM, bind_assoc, pure_bind]

theorem htLeaf_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (hm3 : CodeAt image (baseHnm + 0x1cc4#64) CODE_mirror3_x6k4)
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
      (279 + htL layer * (379 + 19 * (htW layer - 1)))
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) res.1) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) res.1) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) res.1)) ∧
        (∀ v, digs = some v → res.2.length = htL layer ∧ SgChainsInMem t res.2) ∧
        (digs = none → res.2 = []) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (htlRange sp digs.isSome) s t ∧
        c.steps ≤ 279 + htL layer * (379 + 19 * (htW layer - 1)) ∧
        c.cycles ≤ 278 + htL layer * (379 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1)) +
          (8 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 2 + htL layer * (htW layer - 1) + 6 + htLeafExtra layer ∧
        c.calls = 2 + htL layer * (htW layer - 1) + 1 + htLeafExtra layer) := by
  set base := baseHnm + 0x138#64 with hbase
  have hcode : CodeAt image base CODE_ht_leaf := hc.hl
  have hm : CodeAt image (baseHnm + 0x1bf8#64) CODE_milli := hc.milli
  have hL_vals : htL layer = 20 ∨ htL layer = 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> simp
  have hW_lt : htW layer - 1 < 65 := by
    unfold htW; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  have hsp128 : sp + signExtend12 0xf80#12 = BitVec.ofNat 64 (sp.toNat - 128) := by
    rw [show signExtend12 0xf80#12 = 0xffffffffffffff80#64 from by decide]
    exact bv_add_neg_const sp _ 128 hspHi (by omega) (by decide)
  have hsp128n : (BitVec.ofNat 64 (sp.toNat - 128)).toNat = sp.toNat - 128 := bv_ofNat_toNat_of_lt (by omega)
  have hsp128_back : BitVec.ofNat 64 (sp.toNat - 128) + signExtend12 0x080#12 = sp := by
    rw [show signExtend12 0x080#12 = 128#64 from by decide]; exact bv_sub128_back sp hspLo hspHi
  have hslotN : ∀ i, i < 13 →
      (BitVec.ofNat 64 (sp.toNat - 128) + BitVec.ofNat 64 (96 - 8 * i)).toNat = sp.toNat - 128 + (96 - 8 * i) :=
    fun i _ => by rw [milli_slot_toNat _ _ (by rw [hsp128n]; omega), hsp128n]
  -- 1. Prologue `0..1` (`addi sp, sp, -128 ; jal t0, SAVE`, 16 steps)
  obtain ⟨s1, hst1, hs1pc, hs1sp, _, hs1r, hs1slot, hs1m⟩ :=
    milli_pro hm hcode 0 (by decide) 0xf80#12 0x1abc#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
      (by rw [hbase, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (baseHnm + ·) (by decide))
      s hpc (by rw [hsp, hsp128, hsp128n]; omega) (by rw [hsp, hsp128, hsp128n]; rw [show MEMORY_BYTES = 0x1000000 from rfl]; omega)
  rw [hsp, hsp128] at hs1sp hs1slot hs1m
  have hmemPro : MemEqOutside [(sp.toNat - 128, sp.toNat - 24)] s s1 := fun a ha => by
    have h0 := ha (sp.toNat - 128, sp.toNat - 24) (by simp)
    exact hs1m a (fun i _ hi heq => by
      have h := congrArg BitVec.toNat heq; rw [hslotN i hi] at h; dsimp only at h0; omega)
  -- 2. Outlined arg shuffle (`jal x6, mirror3` at `2`, 6 steps) + block A (`3..8`, 6 steps)
  have hfM3 : fetch image s1 = some (.base (.JAL .x6 0x1b84#21)) := by
    rw [CodeAt.fetch_at hcode 2 0x3850136f#32 rfl s1 hs1pc]; rfl
  have hstM3 : Steps image s1 6 6
      ((mir3Sym.res.st.toState s1 (s1.pc + 4#64)).setReg .x6 (s1.pc + 4#64)) :=
    mir3_call hm3 s1 0x1b84#21
      (by rw [hs1pc, show base + BitVec.ofNat 64 (4 * 2) + 4#64 = base + BitVec.ofNat 64 (4 * 3) from by
          simp only [BitVec.add_assoc]; exact congrArg (base + ·) (by decide)]
        exact bv_ret_align hcode 3)
      hfM3
      (by rw [hs1pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
        exact congrArg (baseHnm + ·) (by decide))
      (by dsimp only [Result.obligs, mir3Sym.res, Oblig.all])
  set w3 := (mir3Sym.res.st.toState s1 (s1.pc + 4#64)).setReg .x6 (s1.pc + 4#64) with hw3
  have hw3pc : w3.pc = base + BitVec.ofNat 64 (4 * 3) := by
    rw [hw3, hs1pc]; rfl
  have hw3reg : ∀ r, r ≠ .x6 → w3.getReg r = E.eval s1 (mir3Sym.res.st.regs.get r) := by
    intro r hr
    rw [hw3, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr), SymState.toState_getReg]
  have hsubA : CodeAt image (base + BitVec.ofNat 64 (4 * 3)) htlA := by
    simpa [htlA] using CodeAt.sub hcode 3 6 (by decide)
  have hstCont := symRun_reloc htlASym htlIndepA hsubA w3 hw3pc
    (by dsimp only [Result.obligs, htlASym.res, Oblig.all])
  set u0 := htlASym.res.st.toState w3 (htlASym.res.pc.eval w3 + ((base + BitVec.ofNat 64 (4 * 3)) - 0x1000#64)) with hu0
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 9) := by
    rw [hu0, SymState.toState_pc]; dsimp only [htlASym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hstA : Steps image s1 12 12 u0 := hstM3.trans hstCont
  have hregA : RegsPreserved htlARegs s1 u0 := by
    intro r hr
    rw [hu0, SymState.regsPreserved htlPresA w3 _ r hr]
    exact mir3_pres s1 (s1.pc + 4#64) r (fun hm => hr (by revert hm; cases r <;> decide))
  have hmemA : ∀ a, u0.getMem a = s1.getMem a := fun a => by
    rw [hu0, SymState.memEq_of_nil htlMemA w3 _ a]
    exact mir3_mem s1 _ a
  -- 3. Zero loop (`9..11`, 48 iterations = 144 steps)
  have hsubZL : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) CODE_zeroLoop := by
    simpa [htlZLoopEq] using CodeAt.sub hcode 9 3 (by decide)
  obtain ⟨u1, hstZL, hu1pc, hregZL, hzero1, hmemZL⟩ :=
    zeroLoop_spec hsubZL 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide)
      47 0x1600 (by decide) le_rfl (by decide) u0 hu0pc
      (by rw [hu0, SymState.toState_getReg]; rfl)
      (by rw [hu0, SymState.toState_getReg]; rfl)
  have hu1pc' : u1.pc = base + BitVec.ofNat 64 (4 * 12) := by
    rw [hu1pc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
  have hmem_s_u1 : MemEqOutside [(0x1600, 0x1780), (sp.toNat - 128, sp.toNat - 24)] s u1 := fun a ha => by
    rw [hmemZL a (fun r hr => by simp at hr; subst hr; exact ha (0x1600, 0x1780) (by simp)), hmemA,
      hmemPro a (fun r hr => by simp at hr; subst hr; exact ha (sp.toNat - 128, sp.toNat - 24) (by simp))]
  have hreg_s_u1 : ∀ r, r ∉ htlARegs → r ≠ .x2 → r ≠ .x5 → u1.getReg r = s.getReg r := fun r hr h2 h5 => by
    rw [hregZL r (by simp [h5]), hregA r hr, hs1r r h2 h5]
  have hu1_A : ∀ r, r ≠ .x5 → u1.getReg r = u0.getReg r := fun r h5 => hregZL r (by simp [h5])
  have hu1_6  : u1.getReg .x6  = 0x1780#64 := by rw [hu1_A .x6 (by decide), hu0, SymState.toState_getReg]; rfl
  have hu1_8  : u1.getReg .x8  = BitVec.ofNat 64 layer := by
    rw [hu1_A .x8 (by decide), hu0, SymState.toState_getReg]
    dsimp only [htlASym.res, RegFile.get, E.eval]
    rw [hw3reg .x8 (by decide)]
    dsimp only [mir3Sym.res, RegFile.get, E.eval]
    exact (hs1r .x10 (by decide) (by decide)).trans ha0
  have hu1_9  : u1.getReg .x9  = BitVec.ofNat 64 tree := by
    rw [hu1_A .x9 (by decide), hu0, SymState.toState_getReg]
    dsimp only [htlASym.res, RegFile.get, E.eval]
    rw [hw3reg .x9 (by decide)]
    dsimp only [mir3Sym.res, RegFile.get, E.eval]
    exact (hs1r .x11 (by decide) (by decide)).trans ha1
  have hu1_18 : u1.getReg .x18 = BitVec.ofNat 64 lf := by
    rw [hu1_A .x18 (by decide), hu0, SymState.toState_getReg]
    dsimp only [htlASym.res, RegFile.get, E.eval]
    rw [hw3reg .x18 (by decide)]
    dsimp only [mir3Sym.res, RegFile.get, E.eval]
    exact (hs1r .x12 (by decide) (by decide)).trans ha2
  have hu1_19 : u1.getReg .x19 = (if digs.isSome then 1#64 else 0#64) := by
    rw [hu1_A .x19 (by decide), hu0, SymState.toState_getReg]
    dsimp only [htlASym.res, RegFile.get, E.eval]
    rw [hw3reg .x19 (by decide)]
    dsimp only [mir3Sym.res, RegFile.get, E.eval]
    exact (hs1r .x13 (by decide) (by decide)).trans ha3
  have hu1_20 : u1.getReg .x20 = BitVec.ofNat 64 (htL layer) := by
    rw [hu1_A .x20 (by decide), hu0, SymState.toState_getReg]
    dsimp only [htlASym.res, RegFile.get, E.eval]
    rw [hw3reg .x20 (by decide)]
    dsimp only [mir3Sym.res, RegFile.get, E.eval]
    exact (hs1r .x14 (by decide) (by decide)).trans ha4
  have hu1_21 : u1.getReg .x21 = BitVec.ofNat 64 (htW layer - 1) := by
    rw [hu1_A .x21 (by decide), hu0, SymState.toState_getReg]
    dsimp only [htlASym.res, RegFile.get, E.eval]
    rw [hw3reg .x21 (by decide)]
    dsimp only [mir3Sym.res, RegFile.get, E.eval]
    exact (hs1r .x15 (by decide) (by decide)).trans ha5
  have hu1_24 : u1.getReg .x24 = 0#64 := by
    rw [hu1_A .x24 (by decide), hu0, SymState.toState_getReg]; rfl
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 layer := by
    rw [hu1_A .x10 (by decide), hregA .x10 (by decide), hs1r .x10 (by decide) (by decide), ha0]
  have hu1_11 : u1.getReg .x11 = BitVec.ofNat 64 tree := by
    rw [hu1_A .x11 (by decide), hregA .x11 (by decide), hs1r .x11 (by decide) (by decide), ha1]
  have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 lf := by
    rw [hu1_A .x12 (by decide), hregA .x12 (by decide), hs1r .x12 (by decide) (by decide), ha2]
  have hu1_sp : u1.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 128) := by
    rw [hu1_A .x2 (by decide), hregA .x2 (by decide), hs1sp]
  -- 4. `pis_starts` argument block (`12..14`, 3 steps) + `jal pis_starts` (`15`)
  have hsubArgs : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) htlArgs := by
    simpa [htlArgs] using CodeAt.sub hcode 12 3 (by decide)
  have hstArgs := symRun_reloc htlArgsSym htlIndepArgs hsubArgs u1 hu1pc'
    (by dsimp only [Result.obligs, htlArgsSym.res, Oblig.all])
  set u2 := htlArgsSym.res.st.toState u1 (htlArgsSym.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 12)) - 0x1000#64)) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 15) := by
    rw [hu2, SymState.toState_pc]; dsimp only [htlArgsSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregArgs : RegsPreserved callerClob u1 u2 := SymState.regsPreserved htlPresArgs u1 _
  have hmemArgs : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil htlMemArgs u1 _
  have hf_ps : fetch image u2 = some (.base (.JAL .x1 0xf4#21)) := by
    rw [CodeAt.fetch_at hcode 15 0x0f4000ef#32 rfl u2 hu2pc]; rfl
  have hstCallPs := Steps.of_jal_ra hf_ps
  set u3 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 0xf4#21) with hu3
  have hu3pc : u3.pc = baseHnm + 0x268#64 := by
    change u2.pc + signExtend21 0xf4#21 = baseHnm + 0x268#64
    rw [hu2pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
    exact congrArg (baseHnm + ·) (by decide)
  have hu3_1 : u3.getReg .x1 = base + BitVec.ofNat 64 (4 * 16) := by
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
    dsimp only [htlArgsSym.res, RegFile.get, E.eval]; exact hu1_10
  have hu3_11 : u3.getReg .x11 = BitVec.ofNat 64 tree := by
    rw [hu3_reg .x11 (by decide), hu2, SymState.toState_getReg]
    dsimp only [htlArgsSym.res, RegFile.get, E.eval]; exact hu1_11
  have hu3_12 : u3.getReg .x12 = BitVec.ofNat 64 lf := by
    rw [hu3_reg .x12 (by decide), hu2, SymState.toState_getReg]
    dsimp only [htlArgsSym.res, RegFile.get, E.eval]; exact hu1_12
  have hu3_13 : u3.getReg .x13 = BitVec.ofNat 64 (htL layer) := by
    rw [hu3_reg .x13 (by decide), hu2, SymState.toState_getReg]
    dsimp only [htlArgsSym.res, RegFile.get, E.eval]; exact hu1_20
  have hu3_14 : u3.getReg .x14 = BitVec.ofNat 64 0x1610 := by
    rw [hu3_reg .x14 (by decide), hu2, SymState.toState_getReg]
    dsimp only [htlArgsSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu1_6]; rfl
  have hu3_15 : u3.getReg .x15 = BitVec.ofNat 64 4 := by
    rw [hu3_reg .x15 (by decide), hu2, SymState.toState_getReg]; rfl
  have hu3_sk : SkSeedInMem u3 skSeed :=
    hsk.of_memEqOutside hmem_s_u3
      (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> left <;> omega)
      (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> left <;> omega)
  have hps := pisStarts_spec hc.ps u3 hu3pc skSeed layer tree lf (htL layer) 0x1610 4 hly hlf
    (by omega) (by omega) (Or.inl rfl) (by decide) (by decide) (by omega) hu3_sk
    hu3_10 hu3_11 hu3_12 hu3_13 hu3_14 hu3_15
  have hrunPs := SimRun.steps_then (hst1.trans (hstA.trans (hstZL.trans (hstArgs.trans hstCallPs)))) hps
  -- registers carried from `u1` to `u3`
  have hcarry3 : ∀ r, r ∉ callerClob → u3.getReg r = u1.getReg r := fun r hr => by
    rw [hu3_reg r (fun h => hr (by subst h; decide)), hregArgs r hr]
  -- 5. Bind `(p0, p1)` -> post block -> chain loop -> leaf hash -> epilogue
  unfold htLeafM
  rw [htLeafPairsM_eq, bind_assoc]
  have hbindPs := hrunPs.bind
    (ideal₂ := fun pp => do
      let (ends, mids) ← htLeafChainsM layer tree lf (pp.1.extractLsb' 0 128) (pp.1.extractLsb' 128 128)
          (pp.2.extractLsb' 0 128) (pp.2.extractLsb' 128 128) digs (htL layer) 0 [] []
      let raw ← htLeafHashM layer tree lf ends
      pure (raw, mids))
    (m₂ := 10 + htL layer * (86 + 19 * (htW layer - 1)) + 65)
    (P₂ := fun _ _ _ t res c2 =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) res.1) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) res.1) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) res.1)) ∧
      (∀ v, digs = some v → res.2.length = htL layer ∧ SgChainsInMem t res.2) ∧
      (digs = none → res.2 = []) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside (htlRange sp digs.isSome) s t ∧
      c2.steps ≤ 10 + htL layer * (86 + 19 * (htW layer - 1)) + 65 ∧
      c2.cycles ≤ 10 + htL layer * (86 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1)) + 66 +
        (6 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
      c2.blocks = htL layer * (htW layer - 1) + 6 + htLeafExtra layer ∧
      c2.calls = htL layer * (htW layer - 1) + 1 + htLeafExtra layer)
    (fun u4 pp c1 hP1 _ => by
      obtain ⟨c1', ⟨hu4pc, hu4_starts, hregPs, hmemPs, _, _, _, _⟩, _, rfl⟩ := hP1
      have hu4pc' : u4.pc = base + BitVec.ofNat 64 (4 * 16) := by
        rw [hu4pc, hu3_1]; exact bv_ret_align hcode 16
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
      -- post block (`16..25`, 10 steps)
      have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) htlPost := by
        simpa [htlPost] using CodeAt.sub hcode 16 10 (by decide)
      have hstPost := symRun_reloc htlPostSym htlIndepPost hsubPost u4 hu4pc'
        (by dsimp only [Result.obligs, htlPostSym.res, Oblig.all])
      set u5 := htlPostSym.res.st.toState u4 (htlPostSym.res.pc.eval u4 + ((base + BitVec.ofNat 64 (4 * 16)) - 0x1000#64)) with hu5
      have hu5pc : u5.pc = baseHnm + 0x138#64 + BitVec.ofNat 64 (4 * 26) := by
        rw [hu5, SymState.toState_pc]; dsimp only [htlPostSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hregPost : RegsPreserved htlPostRegs u4 u5 := SymState.regsPreserved htlPresPost u4 _
      have hmemPost : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil htlMemPost u4 _
      -- registers carried from `u1` to `u5`
      have hcarry : ∀ r, r ∉ pisStartsClob → r ∉ callerClob → r ∉ htlPostRegs →
          u5.getReg r = u1.getReg r := fun r h1 h2 h3 => by
        rw [hregPost r h3, hreg_u3_u4 r h1, hcarry3 r h2]
      have hu4_8 : u4.getReg .x8 = BitVec.ofNat 64 layer := by
        rw [hreg_u3_u4 .x8 (by decide), hcarry3 .x8 (by decide), hu1_8]
      have hu4_18 : u4.getReg .x18 = BitVec.ofNat 64 lf := by
        rw [hreg_u3_u4 .x18 (by decide), hcarry3 .x18 (by decide), hu1_18]
      have hu5_26 : u5.getReg .x26 = (BitVec.ofNat 64 layer <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := by
        rw [hu5, SymState.toState_getReg]; dsimp only [htlPostSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [hu4_8, hu4_18, show (12#64 : Word).toNat % 64 = 12 from by decide,
          show (16#64 : Word).toNat % 64 = 16 from by decide]
      have hL0 : htL layer - (htL layer - 1 + 1) = 0 := by omega
      have hwb0 : WbufPisInv u5 ([] : List Node).reverse pp.1 pp.2 (htL layer) := by
        refine ⟨fun j hj => by simp at hj, fun j _ hj2 => ?_, fun a h1 h2 h8 => ?_⟩
        · obtain ⟨h0, h8⟩ := hu4_starts j hj2
          rw [hmemPost, hmemPost, show 0x1610 + 16 * j = 0x1610 + j * 2 ^ 4 by ring,
            show 0x1618 + 16 * j = 0x1610 + j * 2 ^ 4 + 8 by ring]
          exact ⟨h0, h8⟩
        · rw [hmemPost, hmemPs (BitVec.ofNat 64 a) (fun r hr => by
              simp at hr; rcases hr with rfl | rfl <;> (rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
            hu3_mem, hmemArgs]
          exact hzero1 a (by omega) h2 h8
      have hloop := htlChainLoop_spec hc layer tree lf pp.1 pp.2 digs hly hlf sp hsp8 hspLo hspHi
        (htL layer - 1) [] [] u5 (by omega) (by simp; omega) (fun _ => by simp; omega) (fun _ => rfl)
        hu5pc
        (by rw [hcarry .x2 (by decide) (by decide) (by decide), hu1_sp])
        (by rw [hcarry .x9 (by decide) (by decide) (by decide), hu1_9])
        (by rw [hcarry .x19 (by decide) (by decide) (by decide), hu1_19])
        (by rw [hcarry .x20 (by decide) (by decide) (by decide), hu1_20])
        (by rw [hcarry .x21 (by decide) (by decide) (by decide), hu1_21])
        (by rw [hL0, hu5, SymState.toState_getReg]; rfl)
        (by rw [hL0, hu5, SymState.toState_getReg]; rfl)
        (by rw [hcarry .x24 (by decide) (by decide) (by decide), hu1_24]; rfl)
        (by rw [hL0, hu5, SymState.toState_getReg]; rfl)
        hu5_26
        (by rw [hL0, hu5, SymState.toState_getReg]; rfl)
        hwb0
        (fun v hv => by
          obtain ⟨hd1, hd2⟩ := hdigs v hv
          refine ⟨hd1.of_memEqOutside (fun a ha => by rw [hmemPost]; exact hmem_s_u4 a ha) (fun c hcl r hr => by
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
      have hrunLoop := SimRun.steps_then hstPost hloop
      have hbind := hrunLoop.bind
        (ideal₂ := fun em => do
          let raw ← htLeafHashM layer tree lf em.1
          pure (raw, em.2))
        (m₂ := 65)
        (P₂ := fun _ em _ t res c2 =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) res.1) ∧
          t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) res.1) ∧
          t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) res.1)) ∧
          (∀ v, digs = some v → res.2.length = htL layer ∧ SgChainsInMem t res.2) ∧
          (digs = none → res.2 = []) ∧
          RegsPreserved callerClob s t ∧
          MemEqOutside (htlRange sp digs.isSome) s t ∧
          c2.steps ≤ 65 ∧
          c2.cycles ≤ 66 + (6 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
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
              hmemPost, hmem_s_u4 a (fun r hr => by
                simp at hr; rcases hr with rfl | rfl | rfl
                · cases hds : digs.isSome <;> exact ha (0x1000, 0x1060) (by simp [htlRange, hds])
                · cases hds : digs.isSome <;> exact ha (0x1600, 0x1780) (by simp [htlRange, hds])
                · have h3 : a.toNat < sp.toNat - 128 ∨ sp.toNat ≤ a.toNat := by
                    cases hds : digs.isSome <;> exact ha (sp.toNat - 128, sp.toNat) (by simp [htlRange, hds])
                  omega)]
          have hreg6 : ∀ r, r ∉ htlLoopClob → u6.getReg r = u5.getReg r := hregLoop
          have hu6_8  : u6.getReg .x8  = BitVec.ofNat 64 layer := by
            rw [hreg6 .x8 (by decide), hcarry .x8 (by decide) (by decide) (by decide), hu1_8]
          have hu6_9  : u6.getReg .x9  = BitVec.ofNat 64 tree := by
            rw [hreg6 .x9 (by decide), hcarry .x9 (by decide) (by decide) (by decide), hu1_9]
          have hu6_26 : u6.getReg .x26 = (BitVec.ofNat 64 layer <<< 12) ||| (BitVec.ofNat 64 lf <<< 16) := by
            rw [hreg6 .x26 (by decide), hu5_26]
          have hu6_sp : u6.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 128) := by
            rw [hreg6 .x2 (by decide), hcarry .x2 (by decide) (by decide) (by decide), hu1_sp]
          have hsubFin : CodeAt image (base + BitVec.ofNat 64 (4 * 62)) htlFin := by
            simpa [htlFin] using CodeAt.sub hcode 62 10 (by decide)
          have hstFin := symRun_reloc htlFinSym htlIndepFin hsubFin u6 hu6pc
            (by dsimp only [Result.obligs, htlFinSym.res, Oblig.all])
          set u7 := htlFinSym.res.st.toState u6 (htlFinSym.res.pc.eval u6 + ((base + BitVec.ofNat 64 (4 * 62)) - 0x1000#64)) with hu7
          have hu7pc : u7.pc = base + BitVec.ofNat 64 (4 * 72) := by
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
            rw [CodeAt.fetch_at hcode 72 0x00000073#32 rfl u7 hu7pc, decode_ecall]
          have hv_ec2 : hashArgumentsValid u7 = true :=
            hashArgumentsValid_of u7 ADDR_WBUF ADDR_HOUT 6 hu7_10 hu7_11 hu7_12 (by decide) (by decide) (by decide) (by decide) (by decide)
          have hhdr : u7.getMem 0x1600#64 = packHdr0 0 KIND_WOTS_LEAF layer lf 0 0 (hiMaskOf em.1) := by
            rw [hu7, SymState.toState_getMem]
            dsimp only [htlFinSym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte]
            dsimp only [E.eval, BinOp.eval]
            rw [hu6_26, hu6_24, show (40#64 : Word).toNat % 64 = 40 from by decide]
            have hhiLt : hiMaskOf em.1 < 2 ^ 24 := lt_trans (hiMaskOf_lt_pow em.1) (Nat.pow_lt_pow_right (by decide) (by omega))
            rw [BitVec.or_comm ((BitVec.ofNat 64 layer <<< 12) ||| (BitVec.ofNat 64 lf <<< 16)) 256#64, ← BitVec.or_assoc]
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
          have hto : u7.pc + 4#64 + signExtend21 0x1890#21 = baseHnm + 0x1aec#64 := by
            rw [hu7pc, hbase]; simp only [BitVec.add_assoc]; exact congrArg (baseHnm + ·) (by decide)
          have hcall := HtPadLeafProof.leafCall_spec hc layer tree lf hly em.1 u7 hf_ec2 hu7_5 hv_ec2 hq_ec2
            (off := 0x1890#21)
            (fun u hu => by
              rw [CodeAt.fetch_at hcode 73 0x091010ef#32 rfl u
                (by rw [hu, hu7pc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide))]; rfl)
            (Or.inl ⟨hto, (hregFin .x8 (by decide)).trans hu6_8⟩) (hiMaskOf em.1) hu7_10 hu7_12 hhdr hhdr8
          have hhash2 := SimRun.steps_then hstFin hcall
          have hfin := SimRun.then_exists_steps hhash2 (k := 17)
            (Q := fun t raw c2 =>
              t.pc = s.getReg .x1 &&& ~~~1#64 ∧
              t.getReg .x10 = nodeLo0 (merkleNodeOf (htLeafExtra layer) raw) ∧
              t.getReg .x11 = nodeLo1 (merkleNodeOf (htLeafExtra layer) raw) ∧
              t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (htLeafExtra layer) raw)) ∧
              (∀ v, digs = some v → em.2.length = htL layer ∧ SgChainsInMem t em.2) ∧
              (digs = none → em.2 = []) ∧
              RegsPreserved callerClob s t ∧
              MemEqOutside (htlRange sp digs.isSome) s t ∧
              c2.steps ≤ 65 ∧
              c2.cycles ≤ 66 + (6 + htLeafExtra layer) * ORACLE_QUERY_RISCV_CYCLES ∧
              c2.blocks = 6 + htLeafExtra layer ∧
              c2.calls = 1 + htLeafExtra layer)
            (fun u10 raw c2 hP2 _ => by
              obtain ⟨c2', ⟨hu10pc, hu10_10, hu10_11, hu10_12, hregC, hmemC, hcst, hccy, hcbl, hcca⟩, _, rfl⟩ := hP2
              have hu10pc' : u10.pc = base + BitVec.ofNat 64 (4 * 74) := by
                rw [hu10pc, hu7pc, show base + BitVec.ofNat 64 (4 * 72) + 4#64 + 4#64 = base + BitVec.ofNat 64 (4 * 74) from by
                  simp only [BitVec.add_assoc]; exact congrArg (base + ·) (by decide)]
                exact bv_ret_align hcode 74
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
              -- the millicode slots survive from `s1` to `u10`
              have hu10_slot : ∀ i, i < 13 →
                  u10.getMem (BitVec.ofNat 64 (sp.toNat - 128) + BitVec.ofNat 64 (96 - 8 * i)) = s.getReg (milliReg i) := by
                intro i hi
                have hN := hslotN i hi
                have hlo : sp.toNat - 128 ≤ sp.toNat - 128 + (96 - 8 * i) := by omega
                have hhi : sp.toNat - 128 + (96 - 8 * i) < sp.toNat - 24 := by omega
                rw [hmem_u6_to_u10 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; rw [hN]; omega)),
                  hmemLoop _ (fun r hr => by
                    cases hds : digs.isSome <;> simp only [hds, Bool.false_eq_true, ↓reduceIte, htlLoopRange, List.mem_cons, List.not_mem_nil, or_false] at hr
                    · rcases hr with rfl | rfl <;> (right; rw [hN]; omega)
                    · rcases hr with rfl | rfl | rfl | rfl
                      · right; rw [hN]; omega
                      · right; rw [hN]; omega
                      · right; rw [hN]; omega
                      · left; rw [hN]; omega),
                  hmemPost,
                  hmemPs _ (fun r hr => by
                    simp at hr; rcases hr with rfl | rfl <;> (right; rw [hN]; omega)),
                  hu3_mem, hmemArgs,
                  hmemZL _ (fun r hr => by simp at hr; subst hr; right; rw [hN]; omega),
                  hmemA]
                exact hs1slot i (Nat.zero_le i) hi
              -- registers untouched by the whole body
              have hthru : ∀ r ∈ ([Reg.x0, Reg.x3, Reg.x4] : List Reg), u10.getReg r = s.getReg r := fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;>
                  rw [hregC _ (by decide), hregFin _ (by decide), hreg6 _ (by decide),
                    hcarry _ (by decide) (by decide) (by decide), hreg_s_u1 _ (by decide) (by decide) (by decide)]
              obtain ⟨t, hstE, htpc, ht2, _, htld, htpres, htm⟩ :=
                milli_epi hm hcode 0 (by decide) 74 0x080#12 0x19cc#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
                  (by rw [hbase, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (baseHnm + ·) (by decide))
                  u10 hu10pc' (by rw [hu10_sp, hsp128n]; omega)
                  (by rw [hu10_sp, hsp128n]; rw [show MEMORY_BYTES = 0x1000000 from rfl]; omega)
              have hsl : ∀ i, i < 13 → t.getReg (milliReg i) = s.getReg (milliReg i) :=
                fun i hi => by rw [htld i (Nat.zero_le i) hi, hu10_sp]; exact hu10_slot i hi
              refine ⟨t, 17, 17, le_rfl, Steps.of_eq hstE rfl rfl, ?_, ?_, ?_, ?_, ?_, hgn6, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [htpc, hu10_sp]
                have h := hu10_slot 12 (by decide)
                rw [show (96 - 8 * 12 : Nat) = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
                  show milliReg 12 = .x1 from rfl] at h
                rw [h]
              · rw [htpres .x10 (by decide) (by decide) (fun i _ hi => by interval_cases i <;> decide), hu10_10]
              · rw [htpres .x11 (by decide) (by decide) (fun i _ hi => by interval_cases i <;> decide), hu10_11]
              · rw [htpres .x12 (by decide) (by decide) (fun i _ hi => by interval_cases i <;> decide), hu10_12]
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
                exact ⟨by rw [htm]; exact hnd_u10.1, by rw [htm]; exact hnd_u10.2.1, by rw [htm]; exact hnd_u10.2.2⟩
              · intro r hr
                have hnot : r = .x0 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨
                    r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 := by
                  revert hr; cases r <;> decide
                have hun : ∀ r ∈ ([Reg.x0, Reg.x3, Reg.x4] : List Reg), t.getReg r = s.getReg r := fun r hr' => by
                  rw [htpres r (by revert hr'; cases r <;> decide) (by revert hr'; cases r <;> decide)
                    (fun i _ hi => by revert hr'; interval_cases i <;> cases r <;> decide)]
                  exact hthru r hr'
                rcases hnot with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact hun _ (by simp)
                · rw [ht2, hu10_sp, hsp128_back, hsp]
                · exact hun _ (by simp)
                · exact hun _ (by simp)
                · exact hsl 11 (by decide)
                · exact hsl 10 (by decide)
                · exact hsl 9 (by decide)
                · exact hsl 8 (by decide)
                · exact hsl 7 (by decide)
                · exact hsl 6 (by decide)
                · exact hsl 5 (by decide)
                · exact hsl 4 (by decide)
                · exact hsl 3 (by decide)
                · exact hsl 2 (by decide)
                · exact hsl 1 (by decide)
                · exact hsl 0 (by decide)
              · intro a ha; rw [htm]; exact hmem_s_u10 a ha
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
      refine hbind.conseq (by dsimp only [htlPostSym.res]; rw [show htL layer - 1 + 1 = htL layer by omega]) ?_
      rintro t res c ⟨u6, em, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, hst1, hcyc1, hblk1, hcal1⟩, _, rfl⟩, _,
        ⟨htpc, h10, h11, h12, hsgv, hgn, hreg, hmem, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
      rw [show htL layer - 1 + 1 = htL layer by omega] at hst1 hcyc1 hblk1 hcal1
      refine ⟨htpc, h10, h11, h12, hsgv, hgn, hreg, hmem, ?_, ?_, ?_, ?_⟩
      · dsimp only [ExecCost.add, htlPostSym.res]; omega
      · dsimp only [ExecCost.add, htlPostSym.res]; omega
      · dsimp only [ExecCost.add]; omega
      · dsimp only [ExecCost.add]; omega)
  refine hbindPs.conseq ?_ ?_
  · dsimp only [htlASym.res, htlArgsSym.res, PIS_STEPS]
    have hmul : htL layer * (379 + 19 * (htW layer - 1)) = 293 * htL layer + htL layer * (86 + 19 * (htW layer - 1)) := by ring
    omega
  rintro t res c ⟨u4, pp, c1, c2, ⟨c1', ⟨_, _, _, _, hst1, hcyc1, hblk1, hcal1⟩, _, rfl⟩, _,
    ⟨htpc, h10, h11, h12, hsgv, hgn, hreg, hmem, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
  refine ⟨htpc, h10, h11, h12, hsgv, hgn, hreg, hmem, ?_, ?_, ?_, ?_⟩
  · dsimp only [ExecCost.add, htlASym.res, htlArgsSym.res]
    unfold PIS_STEPS at hst1
    have hmul : htL layer * (379 + 19 * (htW layer - 1)) = 293 * htL layer + htL layer * (86 + 19 * (htW layer - 1)) := by ring
    omega
  · dsimp only [ExecCost.add, htlASym.res, htlArgsSym.res]
    unfold PIS_CYCLES at hcyc1
    rw [Nat.add_mul 6] at hcyc2
    rw [Nat.add_mul 8]
    have hmul : htL layer * (379 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1)) =
        293 * htL layer + htL layer * (86 + (21 + ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1)) := by ring
    omega
  · dsimp only [ExecCost.add]; omega
  · dsimp only [ExecCost.add]; omega

end ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
