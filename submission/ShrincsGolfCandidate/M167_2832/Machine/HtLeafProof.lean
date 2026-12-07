import ShrincsGolfCandidate.M167_2832.Machine.HtLeafPair

/-!
# `M167_2832` WOTS+C Leaf Proof (`HtLeafProof.lean`)

Proves `htLeaf_spec` (`CODE_ht_leaf`, 192 insns) once via `HtLeafCode`, matching
`Scheme.htLeafM skSeed layer tree lf digs` for both `digs = none` (`save_sig = 0`)
and `digs = some v` (`save_sig = 1`), reused in both `keygenImage` and `signImage`.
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

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def htlPro : List (BitVec 32) := CODE_ht_leaf.take 27
private def htlFin : List (BitVec 32) := (CODE_ht_leaf.drop 106).take 11
private def htlEp  : List (BitVec 32) := (CODE_ht_leaf.drop 119).take 14

shrincs_block htlProSym := symRun {} htlPro 0x1000#64 36
shrincs_block htlFinSym := symRun {} htlFin 0x1000#64 20
shrincs_block htlEpSym  := symRun {} htlEp  0x1000#64 20

private theorem htlIndepPro : allPcIndep htlPro = true := rfl
private theorem htlIndepFin : allPcIndep htlFin = true := rfl
private theorem htlIndepEp  : allPcIndep htlEp  = true := rfl

private def htlProRegs : List Reg := [.x2, .x5, .x6, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]
private def htlEpRegs  : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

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

private theorem htlPresPro : regFilePreserved htlProRegs htlProSym.res.st.regs = true := rfl
private theorem htlPresFin : regFilePreserved callerClob htlFinSym.res.st.regs = true := rfl
private theorem htlPresEp  : regFilePreserved htlEpRegs  htlEpSym.res.st.regs  = true := rfl
private theorem htlMemEp   : htlEpSym.res.st.mem = [] := rfl
private theorem htlZLoopEq : (CODE_ht_leaf.drop 27).take 3 = CODE_zeroLoop := by decide

theorem htLeaf_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (skSeed : BitVec 128) (layer tree lf : Nat) (digs : Option WotsDigits)
    (hly : layer < 4) (hlf : lf < 4096)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 ≤ sp.toNat) (hspHi : sp.toNat ≤ 0x1000000)
    (s : MachineState)
    (hpc : s.pc = baseHnm + 0x12c#64)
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
      (220 + 11 * (260 + 38 * (htW layer - 1)))
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 (merkleNodeOf res.1) ∧
        t.getReg .x11 = nodeLo1 (merkleNodeOf res.1) ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
        t.getMem ADDR_HOUT = res.1.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = res.1.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = res.1.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = res.1.extractLsb' 192 64 ∧
        (∀ v, digs = some v → res.2.length = htL layer ∧ SgChainsInMem t res.2) ∧
        (digs = none → res.2 = []) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (htlRange sp digs.isSome) s t ∧
        c.steps ≤ 220 + 11 * (260 + 38 * (htW layer - 1)) ∧
        c.cycles ≤ 220 + 11 * (260 + (42 + 2 * ORACLE_QUERY_RISCV_CYCLES) * (htW layer - 1) + ORACLE_QUERY_RISCV_CYCLES) + 6 * ORACLE_QUERY_RISCV_CYCLES ∧
        c.blocks = 11 + htL layer * (htW layer - 1) + 6 ∧
        c.calls = 11 + htL layer * (htW layer - 1) + 1) := by
  set base := baseHnm + 0x12c#64 with hbase
  have hcode : CodeAt image base CODE_ht_leaf := hc.hl
  have hL_vals : htL layer = 21 ∨ htL layer = 22 := by
    unfold htL; rcases (show layer = 0 ∨ layer = 1 ∨ layer = 2 ∨ layer = 3 by omega) with rfl | rfl | rfl | rfl <;> simp
  have hnP_eq : (htL layer + 1) / 2 = 11 := by omega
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
  have hsp72  : sp + 0xffffffffffffffb8#64 = BitVec.ofNat 64 (sp.toNat - 72)  :=
    bv_add_neg_const sp _ 72  hspHi (by omega) (by decide)
  have hsp64  : sp + 0xffffffffffffffc0#64 = BitVec.ofNat 64 (sp.toNat - 64)  :=
    bv_add_neg_const sp _ 64  hspHi (by omega) (by decide)
  have hsp56  : sp + 0xffffffffffffffc8#64 = BitVec.ofNat 64 (sp.toNat - 56)  :=
    bv_add_neg_const sp _ 56  hspHi (by omega) (by decide)
  have hsp48  : sp + 0xffffffffffffffd0#64 = BitVec.ofNat 64 (sp.toNat - 48)  :=
    bv_add_neg_const sp _ 48  hspHi (by omega) (by decide)
  have hsp40  : sp + 0xffffffffffffffd8#64 = BitVec.ofNat 64 (sp.toNat - 40)  :=
    bv_add_neg_const sp _ 40  hspHi (by omega) (by decide)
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
  -- 1. Prologue (`0..27`, 28 steps)
  have hsubPro : CodeAt image base htlPro := by
    simpa [htlPro] using CodeAt.sub hcode 0 27 (by decide)
  have hoblPro : htlProSym.res.obligs s := by
    dsimp only [Result.obligs, htlProSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    rw [hsp, hsp32, hsp40, hsp48, hsp56, hsp64, hsp72, hsp80, hsp88, hsp96, hsp104, hsp112, hsp120, hsp128]
    exact ⟨hspValid 32 (by decide) (by omega) (by decide), hspValid 40 (by decide) (by omega) (by decide),
      hspValid 48 (by decide) (by omega) (by decide), hspValid 56 (by decide) (by omega) (by decide),
      hspValid 64 (by decide) (by omega) (by decide), hspValid 72 (by decide) (by omega) (by decide),
      hspValid 80 (by decide) (by omega) (by decide), hspValid 88 (by decide) (by omega) (by decide),
      hspValid 96 (by decide) (by omega) (by decide), hspValid 104 (by decide) (by omega) (by decide),
      hspValid 112 (by decide) (by omega) (by decide), hspValid 120 (by decide) (by omega) (by decide),
      hspValid 128 (by decide) (by omega) (by decide)⟩
  have hstPro := symRun_reloc htlProSym htlIndepPro hsubPro s hpc hoblPro
  set u0 := htlProSym.res.st.toState s (htlProSym.res.pc.eval s + (base - 0x1000#64)) with hu0
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 27) := by
    rw [hu0, SymState.toState_pc]; dsimp only [htlProSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregPro : RegsPreserved htlProRegs s u0 := SymState.regsPreserved htlPresPro s _
  have hmemPro : MemEqOutside [(sp.toNat - 128, sp.toNat - 24)] s u0 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (sp.toNat - 128, sp.toNat - 24) (by simp)
    dsimp only [htlProSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval, E.eval, BinOp.eval] at this
       rw [hsp] at this
       first | rw [hsp32] at this | rw [hsp40] at this | rw [hsp48] at this | rw [hsp56] at this
             | rw [hsp64] at this | rw [hsp72] at this | rw [hsp80] at this | rw [hsp88] at this
             | rw [hsp96] at this | rw [hsp104] at this | rw [hsp112] at this | rw [hsp120] at this
             | rw [hsp128] at this
       rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega)
  have hu0_slots_eq : htlProSym.res.st.mem.map (fun p => (p.1.eval s, p.2.eval s)) =
      ([(32, s.getReg .x27), (40, s.getReg .x26), (48, s.getReg .x25), (56, s.getReg .x24),
        (64, s.getReg .x23), (72, s.getReg .x22), (80, s.getReg .x21), (88, s.getReg .x20),
        (96, s.getReg .x19), (104, s.getReg .x18), (112, s.getReg .x9), (120, s.getReg .x8),
        (128, s.getReg .x1)] : List (Nat × Word)).map
        (fun q => (BitVec.ofNat 64 (sp.toNat - q.1), q.2)) := by
    dsimp only [htlProSym.res, List.map, Addr.eval, E.eval, BinOp.eval]
    rw [hsp, hsp32, hsp40, hsp48, hsp56, hsp64, hsp72, hsp80, hsp88, hsp96, hsp104, hsp112, hsp120, hsp128]
  have hu0_sv : ∀ k v, (k, v) ∈ ([(32, s.getReg .x27), (40, s.getReg .x26), (48, s.getReg .x25),
      (56, s.getReg .x24), (64, s.getReg .x23), (72, s.getReg .x22), (80, s.getReg .x21),
      (88, s.getReg .x20), (96, s.getReg .x19), (104, s.getReg .x18), (112, s.getReg .x9),
      (120, s.getReg .x8), (128, s.getReg .x1)] : List (Nat × Word)) →
      u0.getMem (BitVec.ofNat 64 (sp.toNat - k)) = v := fun k v hmem => by
    rw [hu0, SymState.toState_getMem]
    exact memEval_sp_slot hspLo hspHi hu0_slots_eq (by dsimp only [List.map]; decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; decide)) hmem
  have hu0_saved :
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 128)) = s.getReg .x1 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 120)) = s.getReg .x8 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 112)) = s.getReg .x9 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 104)) = s.getReg .x18 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 96))  = s.getReg .x19 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 88))  = s.getReg .x20 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 80))  = s.getReg .x21 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 72))  = s.getReg .x22 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 64))  = s.getReg .x23 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 56))  = s.getReg .x24 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 48))  = s.getReg .x25 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 40))  = s.getReg .x26 ∧
      u0.getMem (BitVec.ofNat 64 (sp.toNat - 32))  = s.getReg .x27 :=
    ⟨hu0_sv _ _ (by simp), hu0_sv _ _ (by simp), hu0_sv _ _ (by simp), hu0_sv _ _ (by simp),
     hu0_sv _ _ (by simp), hu0_sv _ _ (by simp), hu0_sv _ _ (by simp), hu0_sv _ _ (by simp),
     hu0_sv _ _ (by simp), hu0_sv _ _ (by simp), hu0_sv _ _ (by simp), hu0_sv _ _ (by simp),
     hu0_sv _ _ (by simp)⟩
  -- 2. Zero loop (`28..30`, 48 iterations = 144 steps)
  have hsubZL : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) CODE_zeroLoop := by
    simpa [htlZLoopEq] using CodeAt.sub hcode 27 3 (by decide)
  obtain ⟨u1, hstZL, hu1pc, hregZL, hzero1, hmemZL⟩ :=
    zeroLoop_spec hsubZL 0x1600 0x1780 (by decide) (by decide) (by decide) (by decide)
      47 0x1600 (by decide) le_rfl (by decide) u0 hu0pc
      (by rw [hu0, SymState.toState_getReg]; rfl)
      (by rw [hu0, SymState.toState_getReg]; rfl)
  have hu1pc' : u1.pc = base + BitVec.ofNat 64 (4 * 30) := by
    rw [hu1pc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
  have hmem_s_u1 : MemEqOutside [(0x1600, 0x1780), (sp.toNat - 128, sp.toNat - 24)] s u1 := fun a ha => by
    rw [hmemZL a (fun r hr => by simp at hr; subst hr; exact ha (0x1600, 0x1780) (by simp)),
      hmemPro a (fun r hr => by simp at hr; subst hr; exact ha (sp.toNat - 128, sp.toNat - 24) (by simp))]
  have hL_np : (BitVec.ofNat 64 (htL layer) + 1#64) >>> ((1#64 : Word).toNat % 64) = BitVec.ofNat 64 11 := by
    rcases hL_vals with hL | hL <;> (rw [hL]; decide)
  -- 3. Pair loop (`rem = 10`, `nPairs = 11`)
  have hloop := htlPairLoop_spec hc skSeed layer tree lf digs hly hlf sp hsp8 hspLo hspHi 10 [] [] u1
    (by omega) (by simp [hnP_eq]) (fun _ => by simp [hnP_eq]) (fun _ => rfl) hu1pc'
    (by rw [hregZL .x2 (by decide), hu0, SymState.toState_getReg]; dsimp only [htlProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp, hsp128])
    (by rw [hregZL .x8 (by decide), hu0, SymState.toState_getReg]; dsimp only [htlProSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [ha0, show (12#64 : Word).toNat % 64 = 12 from by decide])
    (by rw [hregZL .x9 (by decide), hu0, SymState.toState_getReg]; exact ha1)
    (by rw [hregZL .x18 (by decide), hu0, SymState.toState_getReg]; dsimp only [htlProSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [ha2, show (16#64 : Word).toNat % 64 = 16 from by decide])
    (by rw [hregZL .x19 (by decide), hu0, SymState.toState_getReg]; exact ha3)
    (by rw [hregZL .x20 (by decide), hu0, SymState.toState_getReg]; exact ha4)
    (by rw [hregZL .x21 (by decide), hu0, SymState.toState_getReg]; exact ha5)
    (by rw [hregZL .x22 (by decide), hu0, SymState.toState_getReg]; dsimp only [htlProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [ha4, hnP_eq, hL_np])
    (by rw [hregZL .x23 (by decide), hu0, SymState.toState_getReg]; dsimp only [htlProSym.res, RegFile.get, E.eval]; rw [hnP_eq])
    (by rw [hregZL .x24 (by decide), hu0, SymState.toState_getReg]; rfl)
    (hsk.of_memEqOutside hmem_s_u1
      (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> left <;> omega)
      (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> left <;> omega))
    ⟨fun j hj => by simp at hj, fun a h1 h2 h8 => hzero1 a (by omega) h2 h8⟩
    (fun v hv => by
      obtain ⟨hd1, hd2⟩ := hdigs v hv
      refine ⟨hd1.of_memEqOutside hmem_s_u1 (fun c hcl r hr => by
        simp at hr; rcases hr with rfl | rfl <;>
          (left; rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)),
        hd2, fun j hj => by simp at hj⟩)
  have hrunLoop := SimRun.steps_then (hstPro.trans hstZL) hloop
  -- 4. Bind `(ends, mids)` -> `htlFin` -> `ecall` -> `call hout_nodem` -> `htlEp` -> `ret`
  unfold htLeafM; dsimp only
  have h11 : htLeafPairsM skSeed layer tree lf ((htL layer + 1) / 2) digs ((htL layer + 1) / 2) [] [] =
      htLeafPairsM skSeed layer tree lf ((htL layer + 1) / 2) digs (10 + 1) [] [] := by
    rw [hnP_eq]
  rw [h11]
  have hbind := hrunLoop.bind
    (ideal₂ := fun em => do
      let raw ← hQuery (wireWotsLeaf layer tree lf em.1)
      pure (raw, em.2))
    (m₂ := 45)
    (P₂ := fun _ em _ t res c2 =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 (merkleNodeOf res.1) ∧
      t.getReg .x11 = nodeLo1 (merkleNodeOf res.1) ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.1)) ∧
      t.getMem ADDR_HOUT = res.1.extractLsb' 0 64 ∧
      t.getMem (ADDR_HOUT + 8#64) = res.1.extractLsb' 64 64 ∧
      t.getMem (ADDR_HOUT + 16#64) = res.1.extractLsb' 128 64 ∧
      t.getMem (ADDR_HOUT + 24#64) = res.1.extractLsb' 192 64 ∧
      (∀ v, digs = some v → res.2.length = htL layer ∧ SgChainsInMem t res.2) ∧
      (digs = none → res.2 = []) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside (htlRange sp digs.isSome) s t ∧
      c2.steps ≤ 45 ∧
      c2.cycles ≤ 48 + 6 * ORACLE_QUERY_RISCV_CYCLES ∧
      c2.blocks = 6 ∧
      c2.calls = 1)
    (fun u2 em c1 hP1 _ => by
      obtain ⟨c1', ⟨hu2pc, hendsLen, hu2_24, hwb2, hsgv2, hgn2, hregLoop, hmemLoop, _, _, _, _⟩, _, rfl⟩ := hP1
      have hmem_s_u2 : MemEqOutside (htlRange sp digs.isSome) s u2 := fun a ha => by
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
          hmem_s_u1 a (fun r hr => by
            simp at hr; rcases hr with rfl | rfl
            · cases hds : digs.isSome <;> exact ha (0x1600, 0x1780) (by simp [htlRange, hds])
            · have h3 : a.toNat < sp.toNat - 128 ∨ sp.toNat ≤ a.toNat := by
                cases hds : digs.isSome <;> exact ha (sp.toNat - 128, sp.toNat) (by simp [htlRange, hds])
              omega)]
      have hsubFin : CodeAt image (base + BitVec.ofNat 64 (4 * 106)) htlFin := by
        simpa [htlFin] using CodeAt.sub hcode 106 11 (by decide)
      have hstFin := symRun_reloc htlFinSym htlIndepFin hsubFin u2 hu2pc
        (by dsimp only [Result.obligs, htlFinSym.res, Oblig.all])
      set u3 := htlFinSym.res.st.toState u2 (htlFinSym.res.pc.eval u2 + ((base + BitVec.ofNat 64 (4 * 106)) - 0x1000#64)) with hu3
      have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 117) := by
        rw [hu3, SymState.toState_pc]; dsimp only [htlFinSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hregFin : RegsPreserved callerClob u2 u3 := SymState.regsPreserved htlPresFin u2 _
      have hmemFin : MemEqOutside [(0x1600, 0x1610)] u2 u3 := by
        apply SymState.memEqOutside u2 _
        intro kv hkv a ha
        have h0 := ha (0x1600, 0x1610) (by simp)
        dsimp only [htlFinSym.res] at hkv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;>
          (intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval] at this; simp at this; omega)
      have hu3_5  : u3.getReg .x5  = 0#64      := by rw [hu3, SymState.toState_getReg]; rfl
      have hu3_10 : u3.getReg .x10 = ADDR_WBUF := by rw [hu3, SymState.toState_getReg]; rfl
      have hu3_11 : u3.getReg .x11 = 384#64    := by rw [hu3, SymState.toState_getReg]; rfl
      have hu3_12 : u3.getReg .x12 = ADDR_HOUT := by rw [hu3, SymState.toState_getReg]; rfl
      have hf_ec2 : fetch image u3 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at hcode 117 0x00000073#32 rfl u3 hu3pc, decode_ecall]
      have hv_ec2 : hashArgumentsValid u3 = true :=
        hashArgumentsValid_of u3 ADDR_WBUF ADDR_HOUT 6 hu3_10 hu3_11 hu3_12 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hq_ec2 : hashInput u3 = wireWotsLeaf layer tree lf em.1 := by
        unfold wireWotsLeaf wireCircuit
        apply hashInput_eq_mkQuery u3 ADDR_WBUF 6 (by decide) _ hu3_10 hu3_11 (by decide) (by decide)
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0
          rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * 0) = 0x1600#64 from by decide, hu3, SymState.toState_getMem]
          dsimp only [htlFinSym.res, memEval, Addr.eval]; simp only [BitVec.reduceEq, ↓reduceIte]
          dsimp only [E.eval, BinOp.eval]
          rw [hregLoop .x8 (by decide), hregZL .x8 (by decide), hu0, SymState.toState_getReg]
          dsimp only [htlProSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [hregLoop .x18 (by decide), hregZL .x18 (by decide), hu0, SymState.toState_getReg]
          dsimp only [htlProSym.res, RegFile.get, E.eval, BinOp.eval]
          rw [ha0, ha2, hu2_24, show (12#64 : Word).toNat % 64 = 12 from by decide,
            show (16#64 : Word).toNat % 64 = 16 from by decide,
            show (40#64 : Word).toNat % 64 = 40 from by decide,
            BitVec.or_comm (BitVec.ofNat 64 layer <<< 12) 256#64]
          have hhiLt : hiMaskOf em.1 < 2 ^ 24 := lt_trans (hiMaskOf_lt_pow em.1) (Nat.pow_lt_pow_right (by decide) (by omega))
          exact packHdr0_wotsLeaf layer lf (hiMaskOf em.1) (by omega) hlf hhiLt
        · by_cases hj1 : j = 1
          · subst hj1
            rw [show ADDR_WBUF + BitVec.ofNat 64 (8 * 1) = 0x1608#64 from by decide, hu3, SymState.toState_getMem]
            dsimp only [htlFinSym.res, memEval, Addr.eval]
            simp only [BitVec.reduceEq, show (1 : Nat) ≠ 0 from by decide, ↓reduceIte]
            dsimp only [E.eval]
            rw [hregLoop .x9 (by decide), hregZL .x9 (by decide), hu0, SymState.toState_getReg]; exact ha1
          · simp only [hj0, hj1, ↓reduceIte]
            have hadd : ADDR_WBUF + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (0x1600 + 8 * j) := by
              rw [show ADDR_WBUF = BitVec.ofNat 64 0x1600 from rfl, bv_ofNat_add]
            rw [hadd, hmemFin _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
            by_cases hlt : (j - 2) / 2 < em.1.length
            · unfold nodesPayloadWord
              have hge : em.1[(j - 2) / 2]? = some (em.1.getD ((j - 2) / 2) 0) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
              rw [hge]; dsimp only
              have hslot := hwb2.1 ((j - 2) / 2) hlt
              by_cases hpar : (j - 2) % 2 = 0
              · rw [if_pos hpar, show 0x1600 + 8 * j = 0x1610 + 16 * ((j - 2) / 2) by omega]; exact hslot.1
              · rw [if_neg hpar, show 0x1600 + 8 * j = 0x1618 + 16 * ((j - 2) / 2) by omega]; exact hslot.2
            · unfold nodesPayloadWord
              have hnone : em.1[(j - 2) / 2]? = none := List.getElem?_eq_none (by omega)
              rw [hnone]; dsimp only
              exact hwb2.2 (0x1600 + 8 * j) (by omega) (by omega) (by omega)
      have hhash2 := SimRun.steps_then hstFin (SimRun.of_hash hf_ec2 hu3_5 hv_ec2 hq_ec2)
      have hfin := SimRun.then_exists_steps hhash2 (k := 29)
        (Q := fun t raw c2 =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x10 = nodeLo0 (merkleNodeOf raw) ∧
          t.getReg .x11 = nodeLo1 (merkleNodeOf raw) ∧
          t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf raw)) ∧
          t.getMem ADDR_HOUT = raw.extractLsb' 0 64 ∧
          t.getMem (ADDR_HOUT + 8#64) = raw.extractLsb' 64 64 ∧
          t.getMem (ADDR_HOUT + 16#64) = raw.extractLsb' 128 64 ∧
          t.getMem (ADDR_HOUT + 24#64) = raw.extractLsb' 192 64 ∧
          (∀ v, digs = some v → em.2.length = htL layer ∧ SgChainsInMem t em.2) ∧
          (digs = none → em.2 = []) ∧
          RegsPreserved callerClob s t ∧
          MemEqOutside (htlRange sp digs.isSome) s t ∧
          c2.steps ≤ 45 ∧
          c2.cycles ≤ 48 + 6 * ORACLE_QUERY_RISCV_CYCLES ∧
          c2.blocks = 6 ∧
          c2.calls = 1)
        (fun w2 raw c2 hP2 _ => by
          obtain ⟨c2', ⟨rfl, rfl⟩, _, rfl⟩ := hP2
          set u4 := writeHash u3 raw with hu4
          have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 118) := by
            rw [hu4, writeHash_pc, hu3pc, BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
          have hw2_out := writeHash_getMem_words u3 raw
          rw [hu3_12] at hw2_out
          have hf_call : fetch image u4 = some (.base (.JAL .x1 0x1ffcfc#21)) := by
            rw [CodeAt.fetch_at hcode 118 0xcfdff0ef#32 rfl u4 hu4pc]; rfl
          have hstCall := Steps.of_jal_ra hf_call
          set u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 0x1ffcfc#21) with hu5
          have hu5pc : u5.pc = baseHnm := by
            change u4.pc + signExtend21 0x1ffcfc#21 = baseHnm
            rw [hu4pc, hbase, BitVec.add_assoc, BitVec.add_assoc]
            have h0 : 0x12c#64 + (BitVec.ofNat 64 (4 * 118) + signExtend21 0x1ffcfc#21) = 0#64 := by decide
            rw [h0, BitVec.add_zero]
          have hu5_1 : u5.getReg .x1 = base + BitVec.ofNat 64 (4 * 119) := by
            rw [hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hu4pc, BitVec.add_assoc]
            exact congrArg (base + ·) (by decide)
          have hu5_mem : ∀ a, u5.getMem a = u4.getMem a := fun a => by
            rw [hu5, MachineState.getMem_setPC, MachineState.getMem_setReg]
          obtain ⟨u6, hstHnm, hu6pc, hu6_10, hu6_11, hu6_12, hregHnm, hmemHnm⟩ :=
            houtNodeM_spec hc.hnm u5 hu5pc raw
              (by rw [hu5_mem]; exact hw2_out.1)
              (by rw [hu5_mem]; exact hw2_out.2.1)
              (by rw [hu5_mem]; exact hw2_out.2.2.1)
          have hu6pc' : u6.pc = base + BitVec.ofNat 64 (4 * 119) := by
            rw [hu6pc, hu5_1]; exact bv_ret_align hcode 119
          have hmem_u2_to_u6 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1610)] u2 u6 := fun a ha => by
            have h0 := ha (0x1000, 0x1060) (by simp)
            have h1 := ha (0x1600, 0x1610) (by simp)
            rw [hmemHnm, hu5_mem, hu4, writeHash_getMem_ne u3 raw a]
            · exact hmemFin a (fun r hr => by simp at hr; subst hr; exact h1)
            all_goals (rw [hu3_12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
          have hmem_s_u6 : MemEqOutside (htlRange sp digs.isSome) s u6 := fun a ha => by
            rw [hmem_u2_to_u6 a (fun r hr => by
              simp at hr; rcases hr with rfl | rfl
              · cases hds : digs.isSome <;> exact ha (0x1000, 0x1060) (by simp [htlRange, hds])
              · have h1 : a.toNat < 0x1600 ∨ 0x1780 ≤ a.toNat := by
                  cases hds : digs.isSome <;> exact ha (0x1600, 0x1780) (by simp [htlRange, hds])
                omega), hmem_s_u2 a ha]
          have hu6_sp : u6.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 128) := by
            rw [hregHnm .x2 (by decide), hu5, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hu4, writeHash_getReg, hregFin .x2 (by decide), hregLoop .x2 (by decide), hregZL .x2 (by decide),
              hu0, SymState.toState_getReg]
            dsimp only [htlProSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp, hsp128]
          have hu6_slot_eq : ∀ k : Nat, k ≤ 12 →
              u6.getMem (BitVec.ofNat 64 (sp.toNat - 128 + 8 * k)) = u0.getMem (BitVec.ofNat 64 (sp.toNat - 128 + 8 * k)) := by
            intro k hk
            rw [hmem_u2_to_u6 _ (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)),
              hmemLoop _ (fun r hr => by
                cases hds : digs.isSome <;> simp only [hds, Bool.false_eq_true, ↓reduceIte, htlLoopRange, List.mem_cons, List.not_mem_nil, or_false] at hr
                · rcases hr with rfl | rfl <;> (right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
                · rcases hr with rfl | rfl | rfl | rfl
                  · right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
                  · right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
                  · right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
                  · left; rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
              hmemZL _ (fun r hr => by simp at hr; subst hr; right; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
          have hsubEp : CodeAt image (base + BitVec.ofNat 64 (4 * 119)) htlEp := by
            simpa [htlEp] using CodeAt.sub hcode 119 14 (by decide)
          have hoblEp : htlEpSym.res.obligs u6 := by
            dsimp only [Result.obligs, htlEpSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
            rw [hu6_sp]
            have hv : ∀ k : Nat, k ≤ 12 →
                accessValid (BitVec.ofNat 64 (sp.toNat - 128) + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk => by
              rw [hspOff k hk]
              exact accessValid_of_nat _ 8
                (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega)
                (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
            exact ⟨hv 12 (by decide), hv 11 (by decide), hv 10 (by decide), hv 9 (by decide),
              hv 8 (by decide), hv 7 (by decide), hv 6 (by decide), hv 5 (by decide),
              hv 4 (by decide), hv 3 (by decide), hv 2 (by decide), hv 1 (by decide),
              by simpa using hv 0 (by decide)⟩
          have hstEp := symRun_reloc htlEpSym htlIndepEp hsubEp u6 hu6pc' hoblEp
          set u7 := htlEpSym.res.st.toState u6 (htlEpSym.res.pc.eval u6 + ((base + BitVec.ofNat 64 (4 * 119)) - 0x1000#64)) with hu7
          have hu7pc : u7.pc = base + BitVec.ofNat 64 (4 * 133) := by
            rw [hu7, SymState.toState_pc]; dsimp only [htlEpSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
          have hret := Steps.of_ret hcode 133 rfl u7 hu7pc
          have hregEp : RegsPreserved htlEpRegs u6 u7 := SymState.regsPreserved htlPresEp u6 _
          have hmemEp : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil htlMemEp u6 _
          refine ⟨_, 29, 32, le_rfl, Steps.of_eq (hstCall.trans (hstHnm.trans (hstEp.trans hret))) rfl rfl,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgn2, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · change u7.getReg .x1 &&& ~~~1#64 = _
            rw [hu7, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval]
            rw [hu6_sp, show BitVec.ofNat 64 (sp.toNat - 128) = BitVec.ofNat 64 (sp.toNat - 128 + 8 * 0) from by simp,
              hu6_slot_eq 0 (by decide)]; simpa using congrArg (· &&& ~~~1#64) hu0_saved.1
          · rw [MachineState.getReg_setPC, hregEp .x10 (by decide), hu6_10]
          · rw [MachineState.getReg_setPC, hregEp .x11 (by decide), hu6_11]
          · rw [MachineState.getReg_setPC, hregEp .x12 (by decide), hu6_12]
          · rw [MachineState.getMem_setPC, hmemEp, hmemHnm, hu5_mem]; exact hw2_out.1
          · rw [MachineState.getMem_setPC, hmemEp, hmemHnm, hu5_mem]; exact hw2_out.2.1
          · rw [MachineState.getMem_setPC, hmemEp, hmemHnm, hu5_mem]; exact hw2_out.2.2.1
          · rw [MachineState.getMem_setPC, hmemEp, hmemHnm, hu5_mem]; exact hw2_out.2.2.2
          · intro v hv
            obtain ⟨hl2, hsg2⟩ := hsgv2 v hv
            refine ⟨hl2, fun j hj => ?_⟩
            have hj22 : j < 22 := by omega
            have hja : ADDR_SG_CHAINS + BitVec.ofNat 64 (32 * j) = BitVec.ofNat 64 (0x5c800 + 32 * j) := by
              rw [show ADDR_SG_CHAINS = BitVec.ofNat 64 0x5c800 from rfl, bv_ofNat_add]
            have hja8 : BitVec.ofNat 64 (0x5c800 + 32 * j) + 8#64 = BitVec.ofNat 64 (0x5c808 + 32 * j) := by
              rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
            have hja16 : BitVec.ofNat 64 (0x5c800 + 32 * j) + 16#64 = BitVec.ofNat 64 (0x5c810 + 32 * j) := by
              rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
            have hnd := hsg2 j hj
            have hnd_u6 := hnd.of_memEqOutside hmem_u2_to_u6
              (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; rw [hja, bv_ofNat_toNat_of_lt (by omega)]; omega))
              (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; rw [hja, hja8, bv_ofNat_toNat_of_lt (by omega)]; omega))
              (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; rw [hja, hja16, bv_ofNat_toNat_of_lt (by omega)]; omega))
            exact ⟨by rw [MachineState.getMem_setPC, hmemEp]; exact hnd_u6.1,
              by rw [MachineState.getMem_setPC, hmemEp]; exact hnd_u6.2.1,
              by rw [MachineState.getMem_setPC, hmemEp]; exact hnd_u6.2.2⟩
          · intro r hr
            rw [MachineState.getReg_setPC]
            have hrest : ∀ (r' : Reg) (k : Nat), k ≤ 12 →
                u7.getReg r' = u6.getMem (BitVec.ofNat 64 (sp.toNat - 128) + BitVec.ofNat 64 (8 * k)) →
                u0.getMem (BitVec.ofNat 64 (sp.toNat - 128 + 8 * k)) = s.getReg r' →
                u7.getReg r' = s.getReg r' := fun r' k hk h1 h2 => by
              rw [h1, hspOff k hk, hu6_slot_eq k hk, h2]
            cases r with
            | x0 | x3 | x4 =>
              rw [hregEp _ (by decide), hregHnm _ (by decide), hu5, MachineState.getReg_setPC,
                MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu4, writeHash_getReg,
                hregFin _ (by decide), hregLoop _ (by decide), hregZL _ (by decide), hregPro _ (by decide)]
            | x2 =>
              rw [hu7, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, BinOp.eval]
              rw [hu6_sp, hsp128_back, hsp]
            | x8  => exact hrest .x8  1  (by decide) (by rw [hu7, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu6_sp]) (by simpa [show sp.toNat - 128 + 8 * 1 = sp.toNat - 120 by omega] using hu0_saved.2.1)
            | x9  => exact hrest .x9  2  (by decide) (by rw [hu7, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu6_sp]) (by simpa [show sp.toNat - 128 + 8 * 2 = sp.toNat - 112 by omega] using hu0_saved.2.2.1)
            | x18 => exact hrest .x18 3  (by decide) (by rw [hu7, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu6_sp]) (by simpa [show sp.toNat - 128 + 8 * 3 = sp.toNat - 104 by omega] using hu0_saved.2.2.2.1)
            | x19 => exact hrest .x19 4  (by decide) (by rw [hu7, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu6_sp]) (by simpa [show sp.toNat - 128 + 8 * 4 = sp.toNat - 96 by omega] using hu0_saved.2.2.2.2.1)
            | x20 => exact hrest .x20 5  (by decide) (by rw [hu7, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu6_sp]) (by simpa [show sp.toNat - 128 + 8 * 5 = sp.toNat - 88 by omega] using hu0_saved.2.2.2.2.2.1)
            | x21 => exact hrest .x21 6  (by decide) (by rw [hu7, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu6_sp]) (by simpa [show sp.toNat - 128 + 8 * 6 = sp.toNat - 80 by omega] using hu0_saved.2.2.2.2.2.2.1)
            | x22 => exact hrest .x22 7  (by decide) (by rw [hu7, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu6_sp]) (by simpa [show sp.toNat - 128 + 8 * 7 = sp.toNat - 72 by omega] using hu0_saved.2.2.2.2.2.2.2.1)
            | x23 => exact hrest .x23 8  (by decide) (by rw [hu7, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu6_sp]) (by simpa [show sp.toNat - 128 + 8 * 8 = sp.toNat - 64 by omega] using hu0_saved.2.2.2.2.2.2.2.2.1)
            | x24 => exact hrest .x24 9  (by decide) (by rw [hu7, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu6_sp]) (by simpa [show sp.toNat - 128 + 8 * 9 = sp.toNat - 56 by omega] using hu0_saved.2.2.2.2.2.2.2.2.2.1)
            | x25 => exact hrest .x25 10 (by decide) (by rw [hu7, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu6_sp]) (by simpa [show sp.toNat - 128 + 8 * 10 = sp.toNat - 48 by omega] using hu0_saved.2.2.2.2.2.2.2.2.2.2.1)
            | x26 => exact hrest .x26 11 (by decide) (by rw [hu7, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu6_sp]) (by simpa [show sp.toNat - 128 + 8 * 11 = sp.toNat - 40 by omega] using hu0_saved.2.2.2.2.2.2.2.2.2.2.2.1)
            | x27 => exact hrest .x27 12 (by decide) (by rw [hu7, SymState.toState_getReg]; dsimp only [htlEpSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval]; rw [hu6_sp]) (by simpa [show sp.toNat - 128 + 8 * 12 = sp.toNat - 32 by omega] using hu0_saved.2.2.2.2.2.2.2.2.2.2.2.2)
            | _ => exact absurd (by decide) hr
          · intro a ha; rw [MachineState.getMem_setPC, hmemEp]; exact hmem_s_u6 a ha
          · dsimp only [ExecCost.add, htlFinSym.res]; omega
          · dsimp only [ExecCost.add, htlFinSym.res]; simp only [blocks_wireWotsLeaf, WOTS_LEAF_BLOCKS]; omega
          · dsimp only [ExecCost.add]; simp only [blocks_wireWotsLeaf, WOTS_LEAF_BLOCKS]
          · dsimp only [ExecCost.add])
      have hbind2 := hfin.bind (ideal₂ := fun raw => pure (raw, em.2)) (m₂ := 0)
        (P₂ := fun u raw _ t res c0 => t = u ∧ res = (raw, em.2) ∧ c0 = ExecCost.zero)
        (fun t raw _ _ _ => SimRun.of_steps_val (raw, em.2) (Steps.refl t))
      refine hbind2.conseq (by dsimp only [htlFinSym.res]; omega) ?_
      rintro t res c2 ⟨u, raw, c2a, c0, ⟨htpc, h10, h11, h12, ho0, ho8, ho16, ho24, hsgv, hgn, hreg, hmem, hst, hcyc, hblk, hcal⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
      exact ⟨htpc, h10, h11, h12, ho0, ho8, ho16, ho24, hsgv, hgn, hreg, hmem,
        (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
        (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
        (by dsimp only [ExecCost.add, ExecCost.zero]; omega),
        (by dsimp only [ExecCost.add, ExecCost.zero]; omega)⟩)
  refine hbind.conseq (by dsimp only [htlProSym.res]; omega) ?_
  rintro t res c ⟨u2, em, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, hst1, hcyc1, hblk1, hcal1⟩, _, rfl⟩, _,
    ⟨htpc, h10, h11, h12, ho0, ho8, ho16, ho24, hsgv, hgn, hreg, hmem, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
  refine ⟨htpc, h10, h11, h12, ho0, ho8, ho16, ho24, hsgv, hgn, hreg, hmem, ?_, ?_, ?_, ?_⟩
  · dsimp only [ExecCost.add, htlProSym.res]; omega
  · dsimp only [ExecCost.add, htlProSym.res]; omega
  · dsimp only [ExecCost.add]; simp only [hnP_eq, show 2 * (11 - (10 + 1)) = 0 by decide, Nat.sub_zero] at hblk1; omega
  · dsimp only [ExecCost.add]; simp only [hnP_eq, show 2 * (11 - (10 + 1)) = 0 by decide, Nat.sub_zero] at hcal1; omega

end ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
