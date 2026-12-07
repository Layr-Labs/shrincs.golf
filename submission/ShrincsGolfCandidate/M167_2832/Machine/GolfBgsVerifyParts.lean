import ShrincsGolfCandidate.M167_2832.Machine.GolfBgsVerifyHelpers

/-!
# Compact BGS Verification Subroutines & Owner-Tree Climb (`GolfBgsVerifyParts.lean`)

Proves lockstep `SimRun` refinements for the local subroutines and climb loop of
`CODE_golf_bgs_verify` (`140` insns = `560 B`):
1. `gbv_som_store_spec` (`[136..139]`): store 129-bit node to `48..64(sp')` and `jalr zero, 0(t6)`.
2. `gbv_sub_guard_chain_spec` (`[92..105]`) & `gbv_sub_guard_ed_spec` (`[86..105]`):
   cap lookup from `RO_BGS_META`, `start`/`steps` selection, header packing, and tail-call to
   `CODE_run_chain` (`base - 0xc58#64`).
3. `gbv_som_ord_spec` (`[121..139]`), `gbv_som_odd_spec` (`[115..139]`), and
   `gbv_sub_order_merge_spec` (`[106..139]`): unified sibling ordering, `hash_merge_m`
   (`base - 0xca8#64`), `hout_nodem` (`base - 0xcdc#64`) / `hout_node_c1` (`base - 0xd0c#64`),
   and early-return top-pair ordering (`t4 = 0`).
4. `gbv_climb_loop_spec` (`[38..54]`): owner-tree climb loop against `Scheme.bgsVerifyOwnerClimbM`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfBgsVerifyParts

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open scoped BigOperators
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.GolfBgsVerifyHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Prepend deterministic `Steps` onto a `SimRun`. -/
theorem SimRun.prepend {image : Image} {s u : MachineState} {k cyc m : Nat} {α : Type}
    {ideal : OracleComp HashSpec α} {P : MachineState → α → ExecCost → Prop}
    (hst : Steps image s k cyc u) (hsim : SimRun image u ideal m P) :
    SimRun image s ideal (k + m)
      (fun t a c => ∃ c', P t a c' ∧ c = (⟨k, cyc, 0, 0⟩ : ExecCost).add c') := by
  rw [← pure_bind () (fun _ => ideal)]
  refine SimRun.bind_to (SimRun.of_steps hst) m (fun t' _ c1 h1 _ => ?_) le_rfl
  rcases h1 with ⟨rfl, rfl⟩
  exact hsim.conseq le_rfl (fun _ _ c2 h2 _ => ⟨c2, h2, rfl⟩)

/-! ============================================================================
    SECTION 1: `som_store` (`[136..139]`)
    ============================================================================ -/

private def gbvSomStore : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 136 3
shrincs_block gbvSymSomStore := symRun {} gbvSomStore 0x1000#64 8
private theorem gbvIndepSomStore : allPcIndep gbvSomStore = true := rfl
private theorem gbvPresSomStore : regFilePreserved [] gbvSymSomStore.res.st.regs = true := rfl

/-- `som_store` (`[136..139]`): saves `(a0, a1, a2)` to `48..64(sp')` and returns via `t6`. -/
theorem gbv_som_store_spec {image : Image} {base sp' : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (nd : Node) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 136))
    (hx2 : s.getReg .x2 = sp')
    (ha0 : s.getReg .x10 = nodeLo0 nd)
    (ha1 : s.getReg .x11 = nodeLo1 nd)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ t : MachineState,
      Steps image s 4 4 t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      CurAt t sp' nd ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      MemEqOutside [(sp'.toNat + 48, sp'.toNat + 72)] s t := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 136)) gbvSomStore := by
    simpa [gbvSomStore, sliceCode] using CodeAt.sub hcode 136 3 (by decide)
  have hst1 := symRun_reloc gbvSymSomStore gbvIndepSomStore hsub s hpc
    (by simp only [Result.obligs, gbvSymSomStore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, hx2,
          sp_off_valid8 hsp'8 hsp'Hi (off := 48) (by decide) (by decide),
          sp_off_valid8 hsp'8 hsp'Hi (off := 56) (by decide) (by decide),
          sp_off_valid8 hsp'8 hsp'Hi (off := 64) (by decide) (by decide), and_self])
  set u := gbvSymSomStore.res.st.toState s _ with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 139) := by
    simp only [hu, SymState.toState_pc, gbvSymSomStore.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg1 : ∀ r, u.getReg r = s.getReg r := fun r => SymState.regsPreserved gbvPresSomStore s _ r (by simp)
  have hret := Steps.of_ret_t6 hcode 139 gbv_insn_139 u hupc
  have hne : ∀ a b : Nat, a < 72 → b < 72 → a ≠ b →
      sp' + BitVec.ofNat 64 a ≠ sp' + BitVec.ofNat 64 b := fun a b ha hb hab heq => by
    have := congrArg BitVec.toNat heq
    rw [sp_off_toNat hsp'Hi ha, sp_off_toNat hsp'Hi hb] at this; omega
  refine ⟨u.setPC (u.getReg .x31 &&& ~~~1#64),
    Steps.of_eq (hst1.trans hret) (by simp [gbvSymSomStore.res]) (by simp [gbvSymSomStore.res]),
    by change u.getReg .x31 &&& ~~~1#64 = _; rw [hreg1 .x31], ?_,
    fun r => by rw [MachineState.getReg_setPC, hreg1 r], ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · simp only [MachineState.getMem_setPC, hu, SymState.toState_getMem, gbvSymSomStore.res, memEval,
        Addr.eval, E.eval, BinOp.eval, hx2, ha0,
        hne 48 64 (by decide) (by decide) (by decide),
        hne 48 56 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [MachineState.getMem_setPC, hu, SymState.toState_getMem, gbvSymSomStore.res, memEval,
        Addr.eval, E.eval, BinOp.eval, hx2, ha1,
        hne 56 64 (by decide) (by decide) (by decide), ↓reduceIte]
    · simp only [MachineState.getMem_setPC, hu, SymState.toState_getMem, gbvSymSomStore.res, memEval,
        Addr.eval, E.eval, BinOp.eval, hx2, ha2, ↓reduceIte]
  · intro a ha; rw [MachineState.getMem_setPC]
    apply SymState.memEqOutside s _ (ranges := [(sp'.toNat + 48, sp'.toNat + 72)]) ?_ a ha
    intro kv hkv b hb; have h0 := hb _ List.mem_cons_self
    simp only [gbvSymSomStore.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, BinOp.eval, hx2] at this
       rw [sp_off_toNat hsp'Hi (by decide)] at this; omega)

/-! ============================================================================
    SECTION 2: `sub_guard_chain` (`[92..105]`) & `sub_guard_ed` (`[86..105]`)
    ============================================================================ -/

private def gbvSgePre : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 86 6
shrincs_block gbvSymSgePre := symRun {} gbvSgePre 0x1000#64 12
private theorem gbvIndepSgePre : allPcIndep gbvSgePre = true := rfl
private theorem gbvMemSgePre : gbvSymSgePre.res.st.mem = [] := rfl
private theorem gbvPresSgePre :
    regFilePreserved [.x5, .x10, .x11, .x12, .x16] gbvSymSgePre.res.st.regs = true := rfl

private def gbvSgcPre : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 92 2
shrincs_block gbvSymSgcPre := symRun {} gbvSgcPre 0x1000#64 6
private theorem gbvIndepSgcPre : allPcIndep gbvSgcPre = true := rfl
private theorem gbvMemSgcPre : gbvSymSgcPre.res.st.mem = [] := rfl
private theorem gbvPresSgcPre : regFilePreserved [.x5] gbvSymSgcPre.res.st.regs = true := rfl

private def gbvSgcBr : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 95 1
shrincs_block gbvSymSgcBr := symRun {} gbvSgcBr 0x1000#64 4
private theorem gbvIndepSgcBr : allPcIndep gbvSgcBr = true := rfl
private theorem gbvMemSgcBr : gbvSymSgcBr.res.st.mem = [] := rfl
private theorem gbvPresSgcBr : regFilePreserved [] gbvSymSgcBr.res.st.regs = true := rfl

private def gbvSgcMv : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 96 1
shrincs_block gbvSymSgcMv := symRun {} gbvSgcMv 0x1000#64 4
private theorem gbvIndepSgcMv : allPcIndep gbvSgcMv = true := rfl
private theorem gbvMemSgcMv : gbvSymSgcMv.res.st.mem = [] := rfl
private theorem gbvPresSgcMv : regFilePreserved [.x16] gbvSymSgcMv.res.st.regs = true := rfl

private def gbvSgcPack : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 97 8
shrincs_block gbvSymSgcPack := symRun {} gbvSgcPack 0x1000#64 14
private theorem gbvIndepSgcPack : allPcIndep gbvSgcPack = true := rfl
private theorem gbvMemSgcPack : gbvSymSgcPack.res.st.mem = [] := rfl
private theorem gbvPresSgcPack :
    regFilePreserved [.x5, .x13, .x14, .x15] gbvSymSgcPack.res.st.regs = true := rfl

def gbvGuardClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private theorem bgsShapeCap_le_21_sh :
    ∀ sh : Fin 3, ∀ d : Fin (bgsShapeOf sh.val).m, (bgsShapeOf sh.val).caps d ≤ 21 := by decide

private theorem bgsShapeCap_le_21 (ri d : Nat) (hd : d < (bgsShapeOf (bgsSh ri)).m) :
    (bgsShapeOf (bgsSh ri)).caps ⟨d, hd⟩ ≤ 21 :=
  bgsShapeCap_le_21_sh ⟨bgsSh ri, bgsSh_lt3 ri⟩ ⟨d, hd⟩

private theorem decode_jal_105 :
    decodeInstruction 0xa04ff06f#32 = some (.base (.JAL .x0 0x1ff204#21)) := rfl

/-- `sub_guard_chain` (`[92..105]`): looks up `cap = RO_BGS_META[sh][d]`, selects
`steps = cap` (`a6 = -1`, `stepsArg = none`) or `steps = ed` (`a6 = ed`, `stepsArg = some ed`),
packs `KIND_BGS_GUARD` header, and tail-calls `CODE_run_chain` (`base - 0xc58#64`). -/
theorem gbv_sub_guard_chain_spec {image : Image} {base sp' : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hrc : CodeAt image (base - 0xc58#64) CODE_run_chain)
    (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (ri d idx word1 : Nat) (useStep1 : Bool) (nd : Node)
    (hri : ri < 12) (hd_m : d < (bgsShapeOf (bgsSh ri)).m) (hidx : idx < 4096)
    (stepsArg : Option Nat)
    (hstepsLe : ∀ ed, stepsArg = some ed → ed ≤ (bgsShapeOf (bgsSh ri)).caps ⟨d, hd_m⟩)
    (s : MachineState) (hro : RodataAt s)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 92))
    (hx2 : s.getReg .x2 = sp')
    (hmeta : s.getMem (sp' + 40#64) = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ri)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 word1)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 d)
    (ha0 : s.getReg .x10 = nodeLo0 nd)
    (ha1 : s.getReg .x11 = nodeLo1 nd)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd))
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 idx)
    (ha6 : s.getReg .x16 = (stepsArg.map (BitVec.ofNat 64)).getD 0xffffffffffffffff#64)
    (ha7 : s.getReg .x17 = if useStep1 then 1#64 else 0#64) :
    let cap := (bgsShapeOf (bgsSh ri)).caps ⟨d, hd_m⟩
    let steps := stepsArg.getD cap
    let ov := if stepsArg.isNone then 40 else 39
    SimRun image s (chainIdeal KIND_BGS_GUARD ri idx d word1 useStep1 (cap - steps) steps nd)
      (ov + 19 * steps)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res ∧
        t.getReg .x11 = nodeLo1 res ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved gbvGuardClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ ov + 19 * steps ∧
        c.cycles ≤ ov + 151 * steps ∧
        c.blocks = steps ∧
        c.calls = steps) := by
  intro cap steps ov
  have hsh3 : bgsSh ri < 3 := bgsSh_lt3 ri
  have hcap21 : cap ≤ 21 := bgsShapeCap_le_21 ri d hd_m
  have hd4 : d < 4 := by
    have hm := bgsShapeOf_m_eq ri; split_ifs at hm <;> omega
  have hsteps_le_cap : steps ≤ cap := by
    cases stepsArg with
    | none => exact le_rfl
    | some ed => exact hstepsLe ed rfl
  -- `[92..93]`: ld t0, 40(sp); add t0, t0, s3
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 92)) gbvSgcPre := by
    simpa [gbvSgcPre, sliceCode] using CodeAt.sub hcode 92 2 (by decide)
  have hstPre := symRun_reloc gbvSymSgcPre gbvIndepSgcPre hsubPre s hpc
    (by simp only [Result.obligs, gbvSymSgcPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, hx2, sp_off_valid8 hsp'8 hsp'Hi (off := 40) (by decide) (by decide), and_self])
  set u1 := gbvSymSgcPre.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 94) := by
    simp only [hu1, SymState.toState_pc, gbvSymSgcPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg1 : RegsPreserved [.x5] s u1 := SymState.regsPreserved gbvPresSgcPre s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil gbvMemSgcPre s _
  have hu1_5 : u1.getReg .x5 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri + d) := by
    simp only [hu1, SymState.toState_getReg, gbvSymSgcPre.res, RegFile.get, E.eval, BinOp.eval,
      hx2, hmeta, hx19]
    rw [BitVec.add_assoc]; congr 1; exact bv_ofNat_add _ _
  -- `[94]`: lbu t0, 0(t0)
  have hf94 : fetch image u1 = some (.base (.LBU .x5 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 94 0x0002c283#32 gbv_insn_94 u1 hu1pc]; rfl
  have hu1_5_ro : u1.getReg .x5 + signExtend12 0#12 =
      DATA_BASE + BitVec.ofNat 64 (0x240 + 8 * bgsSh ri + d) := by
    rw [hu1_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc,
      show RO_BGS_META = BitVec.ofNat 64 0x240 from rfl, bv_ofNat_add]
    exact congrArg (DATA_BASE + BitVec.ofNat 64 ·) (by omega)
  have hst94 := Steps.of_lbu hf94 (by rw [hu1_5_ro]; exact accessValid_rodata _ (by omega))
  set u2 := (u1.setReg .x5 ((u1.getByte (u1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u1.pc + 4#64) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 95) := by
    rw [hu2]; change u1.pc + 4#64 = _; rw [hu1pc, BitVec.add_assoc]; rfl
  have hreg2 : RegsPreserved [.x5] u1 u2 := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; simp))]
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  have hu2_5 : u2.getReg .x5 = BitVec.ofNat 64 cap := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      show u1.getByte (u1.getReg .x5 + signExtend12 0#12) =
          s.getByte (DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri + d)) by
        simp only [MachineState.getByte, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hu1_5, hmem1],
      hro.bgsMeta_cap (bgsSh ri) hsh3 d hd_m]
    exact bv_ofNat_zext8 _ (by omega)
  -- `[95..96]`: bge a6, zero, -> 97; (if a6 < 0: mv a6, t0)
  have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 95)) gbvSgcBr := by
    simpa [gbvSgcBr, sliceCode] using CodeAt.sub hcode 95 1 (by decide)
  have hstBr := symRun_reloc gbvSymSgcBr gbvIndepSgcBr hsubBr u2 hu2pc
    (by simp [Result.obligs, gbvSymSgcBr.res, Oblig.all])
  set u3 := gbvSymSgcBr.res.st.toState u2 _ with hu3
  have hreg3 : ∀ r, u3.getReg r = u2.getReg r := fun r => SymState.regsPreserved gbvPresSgcBr u2 _ r (by simp)
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil gbvMemSgcBr u2 _ a).trans (hmem2 a)
  have hsel : ∃ (u4 : MachineState) (ksel : Nat),
      ksel = (match stepsArg with | none => 2 | some _ => 1) ∧
      Steps image u2 ksel ksel u4 ∧
      u4.pc = base + BitVec.ofNat 64 (4 * 97) ∧
      u4.getReg .x16 = BitVec.ofNat 64 steps ∧
      RegsPreserved [.x16] u2 u4 ∧
      (∀ a, u4.getMem a = s.getMem a) := by
    cases stepsArg with
    | none =>
      have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 96) := by
        simp only [hu3, SymState.toState_pc, gbvSymSgcBr.res, E.eval, CmpOp.eval,
          hreg2 .x16 (by decide), hreg1 .x16 (by decide), ha6, bv_neg1_slt_zero, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubMv : CodeAt image (base + BitVec.ofNat 64 (4 * 96)) gbvSgcMv := by
        simpa [gbvSgcMv, sliceCode] using CodeAt.sub hcode 96 1 (by decide)
      have hstMv := symRun_reloc gbvSymSgcMv gbvIndepSgcMv hsubMv u3 hu3pc
        (by simp [Result.obligs, gbvSymSgcMv.res, Oblig.all])
      set u4 := gbvSymSgcMv.res.st.toState u3 _ with hu4
      refine ⟨u4, 2, rfl,
        Steps.of_eq (hstBr.trans hstMv) (by simp [gbvSymSgcBr.res, gbvSymSgcMv.res])
          (by simp [gbvSymSgcBr.res, gbvSymSgcMv.res]),
        by simp only [hu4, SymState.toState_pc, gbvSymSgcMv.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [hu4, gbvSymSgcMv.res, RegFile.get, E.eval, BinOp.eval, hreg3 .x5, hu2_5, steps],
        fun r hr => by rw [SymState.regsPreserved gbvPresSgcMv u3 _ r hr, hreg3 r],
        fun a => (SymState.memEq_of_nil gbvMemSgcMv u3 _ a).trans (hmem3 a)⟩
    | some ed =>
      have hedLe := hstepsLe ed rfl
      have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 97) := by
        simp only [hu3, SymState.toState_pc, gbvSymSgcBr.res, E.eval, CmpOp.eval,
          hreg2 .x16 (by decide), hreg1 .x16 (by decide), ha6, Option.map_some, Option.getD_some,
          bv_lt_zero_of_nat ed (by omega), Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      refine ⟨u3, 1, rfl,
        Steps.of_eq hstBr (by simp [gbvSymSgcBr.res]) (by simp [gbvSymSgcBr.res]),
        hu3pc,
        by rw [hreg3 .x16, hreg2 .x16 (by decide), hreg1 .x16 (by decide), ha6]; rfl,
        fun r _ => hreg3 r, hmem3⟩
  obtain ⟨u4, ksel, hksel, hstSel, hu4pc, hu4_16, hreg4, hmem4⟩ := hsel
  -- `[97..104]`: sub a5, t0, a6; pack hdr in a3; mv a4, s2
  have hsubPk : CodeAt image (base + BitVec.ofNat 64 (4 * 97)) gbvSgcPack := by
    simpa [gbvSgcPack, sliceCode] using CodeAt.sub hcode 97 8 (by decide)
  have hstPk := symRun_reloc gbvSymSgcPack gbvIndepSgcPack hsubPk u4 hu4pc
    (by simp [Result.obligs, gbvSymSgcPack.res, Oblig.all])
  set u5 := gbvSymSgcPack.res.st.toState u4 _ with hu5
  have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 105) := by
    simp only [hu5, SymState.toState_pc, gbvSymSgcPack.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg5 : RegsPreserved [.x5, .x13, .x14, .x15] u4 u5 := SymState.regsPreserved gbvPresSgcPack u4 _
  have hmem5 : ∀ a, u5.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil gbvMemSgcPack u4 _ a).trans (hmem4 a)
  -- `[105]`: jal zero, run_chain (`base - 0xc58#64`)
  have hf105 : fetch image u5 = some (.base (.JAL .x0 0x1ff204#21)) := by
    rw [CodeAt.fetch_at hcode 105 0xa04ff06f#32 gbv_insn_105 u5 hu5pc, decode_jal_105]
  have hst105 := Steps.of_jal_reg hf105
  set u6 := (u5.setReg .x0 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 0x1ff204#21) with hu6
  have hu6eq : u6 = u5.setPC (base - 0xc58#64) := by
    rw [hu6, show u5.setReg .x0 (u5.pc + 4#64) = u5 from rfl, hu5pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 105) + signExtend21 0x1ff204#21 = -0xc58#64 from rfl, ← BitVec.sub_eq_add_neg]
  have hpre_st : Steps image s (ksel + 12) (ksel + 12) u6 :=
    Steps.of_eq (hstPre.trans (hst94.trans (hstSel.trans (hstPk.trans hst105))))
      (by simp [gbvSymSgcPre.res, gbvSymSgcPack.res]; omega)
      (by simp [gbvSymSgcPre.res, gbvSymSgcPack.res]; omega)
  have hregU4_s : RegsPreserved [.x5, .x16] s u4 :=
    ((hreg1.trans hreg2 (fun _ h => h) (fun _ h => h)).mono (by decide)).trans
      (hreg4.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hregPre : RegsPreserved [.x5, .x13, .x14, .x15, .x16] s u6 :=
    ((hregU4_s.mono (by decide)).trans (hreg5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (fun r _ => by rw [hu6eq, MachineState.getReg_setPC]) (fun _ h => h) (fun _ h => h)
  have hrc_run := runChain_spec hrc u6 (by rw [hu6eq]; rfl)
    KIND_BGS_GUARD ri idx d word1 (cap - steps) steps useStep1 nd (by omega)
    (by rw [hregPre .x10 (by decide), ha0])
    (by rw [hregPre .x11 (by decide), ha1])
    (by rw [hregPre .x12 (by decide), ha2])
    (by
      rw [hu6eq, MachineState.getReg_setPC]
      simp only [hu5, SymState.toState_getReg, gbvSymSgcPack.res, RegFile.get, E.eval, BinOp.eval,
        hregU4_s .x13 (by decide), hregU4_s .x19 (by decide), hregU4_s .x8 (by decide),
        ha3, hx19, hx8,
        show (12#64 : Word).toNat % 64 = 12 from rfl, show (4#64 : Word).toNat % 64 = 4 from rfl]
      exact packHdr0_bgs_golf_guard ri idx d (by omega) hidx (by omega))
    (by
      rw [hu6eq, MachineState.getReg_setPC]
      simp [hu5, gbvSymSgcPack.res, RegFile.get, E.eval, BinOp.eval, hregU4_s .x18 (by decide), hx18])
    (by
      rw [hu6eq, MachineState.getReg_setPC]
      simp only [hu5, SymState.toState_getReg, gbvSymSgcPack.res, RegFile.get, E.eval, BinOp.eval,
        hreg4 .x5 (by decide), hu2_5, hu4_16]
      exact bv_sub_ofNat hsteps_le_cap)
    (by rw [hu6eq, MachineState.getReg_setPC, hreg5 .x16 (by decide), hu4_16])
    (by rw [hregPre .x17 (by decide), ha7])
  refine (SimRun.prepend hpre_st hrc_run).conseq
    (by cases stepsArg <;> simp only [ov, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hksel ⊢ <;> omega) ?_
  rintro t res _ ⟨c, ⟨htpc, ht10, ht11, ht12, hregRC, hmemRC, hstRC, hcycRC, hblkRC, hcalRC⟩, rfl⟩ _
  refine ⟨by rw [htpc, hregPre .x1 (by decide)], ht10, ht11, ht12,
    (hregPre.mono (by decide)).trans (hregRC.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a ha => (hmemRC a ha).trans (by rw [hu6eq, MachineState.getMem_setPC, hmem5 a]),
    ?_, ?_, by simp only [ExecCost.add, Nat.zero_add, hblkRC], by simp only [ExecCost.add, Nat.zero_add, hcalRC]⟩
  · simp only [ExecCost.add]
    cases stepsArg <;> simp only [ov, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hksel ⊢ <;> omega
  · simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hcycRC ⊢
    cases stepsArg <;> simp only [ov, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hksel ⊢ <;> omega

/-- `sub_guard_ed` (`[86..105]`): loads 129-bit node from `0..16(t0)` and `ed` from
`ADDR_BGS_DIGS + 8 * d`, then falls into `sub_guard_chain` (`[92..105]`). -/
theorem gbv_sub_guard_ed_spec {image : Image} {base sp' nodePtr : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hrc : CodeAt image (base - 0xc58#64) CODE_run_chain)
    (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (hnd8 : nodePtr.toNat % 8 = 0) (hndHi : nodePtr.toNat + 24 ≤ MEMORY_BYTES)
    (ri d idx word1 ed : Nat) (useStep1 : Bool) (nd : Node)
    (hri : ri < 12) (hd_m : d < (bgsShapeOf (bgsSh ri)).m) (hidx : idx < 4096)
    (hedLe : ed ≤ (bgsShapeOf (bgsSh ri)).caps ⟨d, hd_m⟩)
    (s : MachineState) (hro : RodataAt s)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 86))
    (hx2 : s.getReg .x2 = sp')
    (hmeta : s.getMem (sp' + 40#64) = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri))
    (hx5 : s.getReg .x5 = nodePtr)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ri)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 word1)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 d)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 idx)
    (ha7 : s.getReg .x17 = if useStep1 then 1#64 else 0#64)
    (hnd0 : s.getMem nodePtr = nodeLo0 nd)
    (hnd8m : s.getMem (nodePtr + 8#64) = nodeLo1 nd)
    (hnd16m : s.getMem (nodePtr + 16#64) = BitVec.ofNat 64 (nodeHiBit nd))
    (hdig : s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)) = BitVec.ofNat 64 ed) :
    let cap := (bgsShapeOf (bgsSh ri)).caps ⟨d, hd_m⟩
    SimRun image s (chainIdeal KIND_BGS_GUARD ri idx d word1 useStep1 (cap - ed) ed nd)
      (45 + 19 * ed)
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 res ∧
        t.getReg .x11 = nodeLo1 res ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved gbvGuardClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c.steps ≤ 45 + 19 * ed ∧
        c.cycles ≤ 45 + 151 * ed ∧
        c.blocks = ed ∧
        c.calls = ed) := by
  intro cap
  have hd4 : d < 4 := by
    have hm := bgsShapeOf_m_eq ri; split_ifs at hm <;> omega
  have hval_nd : ∀ off : Nat, off ≤ 16 → off % 8 = 0 →
      accessValid (nodePtr + BitVec.ofNat 64 off) 8 = true := fun off hoff h8 => by
    have htn : (nodePtr + BitVec.ofNat 64 off).toNat = nodePtr.toNat + off := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by unfold MEMORY_BYTES at hndHi; omega)
    exact accessValid_of_nat _ 8 (by rw [htn]; omega) (by rw [htn]; omega)
  have hval_dig : accessValid (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)) 8 = true := by
    have htn : (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)).toNat = 0x1240 + 8 * d := by
      rw [BitVec.toNat_add, show ADDR_BGS_DIGS.toNat = 0x1240 from rfl,
        bv_ofNat_toNat_of_lt (by omega)]; omega
    exact accessValid_of_nat _ 8 (by rw [htn]; unfold MEMORY_BYTES; omega) (by rw [htn]; omega)
  have hsubPre : CodeAt image (base + BitVec.ofNat 64 (4 * 86)) gbvSgePre := by
    simpa [gbvSgePre, sliceCode] using CodeAt.sub hcode 86 6 (by decide)
  have hstPre := symRun_reloc gbvSymSgePre gbvIndepSgePre hsubPre s hpc
    (by
      simp only [Result.obligs, gbvSymSgePre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, hx5, hx19, BitVec.add_zero, show (3#64 : Word).toNat % 64 = 3 from rfl,
        addr_dig_golf d hd4,
        show accessValid nodePtr 8 = true by simpa using hval_nd 0 (by decide) (by decide),
        hval_nd 8 (by decide) (by decide), hval_nd 16 (by decide) (by decide), hval_dig, and_self])
  set u1 := gbvSymSgePre.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 92) := by
    simp only [hu1, SymState.toState_pc, gbvSymSgePre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg1 : RegsPreserved [.x5, .x10, .x11, .x12, .x16] s u1 := SymState.regsPreserved gbvPresSgePre s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil gbvMemSgePre s _
  have hro1 : RodataAt u1 := fun off hoff => by
    simp only [MachineState.getByte, hmem1]; exact hro off hoff
  have htail := gbv_sub_guard_chain_spec hcode hrc hsp'8 hsp'Hi ri d idx word1 useStep1 nd hri hd_m hidx
    (some ed) (fun ed' heq => by cases heq; exact hedLe) u1 hro1 hu1pc
    (by rw [hreg1 .x2 (by decide), hx2]) (by rw [hmem1, hmeta])
    (by rw [hreg1 .x8 (by decide), hx8]) (by rw [hreg1 .x18 (by decide), hx18])
    (by rw [hreg1 .x19 (by decide), hx19])
    (by simp [hu1, gbvSymSgePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx5, hnd0])
    (by simp [hu1, gbvSymSgePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx5, hnd8m])
    (by simp [hu1, gbvSymSgePre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx5, hnd16m])
    (by rw [hreg1 .x13 (by decide), ha3])
    (by
      simp only [hu1, SymState.toState_getReg, gbvSymSgePre.res, RegFile.get, E.eval, BinOp.eval,
        Addr.eval, hx19, BitVec.add_zero, show (3#64 : Word).toNat % 64 = 3 from rfl,
        addr_dig_golf d hd4, hdig, Option.map_some, Option.getD_some])
    (by rw [hreg1 .x17 (by decide), ha7])
  simp only [Option.getD_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at htail
  have hpre : Steps image s 6 6 u1 :=
    Steps.of_eq hstPre (by simp [gbvSymSgePre.res]) (by simp [gbvSymSgePre.res])
  refine (SimRun.prepend hpre htail).conseq (by omega) ?_
  rintro t res _ ⟨c, ⟨htpc, ht10, ht11, ht12, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, rfl⟩ _
  refine ⟨by rw [htpc, hreg1 .x1 (by decide)], ht10, ht11, ht12,
    (hreg1.mono (by decide)).trans hreg2 (fun _ h => h) (fun _ h => h),
    fun a ha => (hmem2 a ha).trans (hmem1 a),
    by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add, Nat.zero_add, hblk2], by simp only [ExecCost.add, Nat.zero_add, hcal2]⟩

/-! ============================================================================
    SECTION 3: `sub_order_merge` (`[106..139]`, `som_odd` `[115..139]`, `som_ord` `[121..139]`)
    ============================================================================ -/

private def gbvSomChk : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 106 2
shrincs_block gbvSymSomChk := symRun {} gbvSomChk 0x1000#64 6
private theorem gbvIndepSomChk : allPcIndep gbvSomChk = true := rfl
private theorem gbvMemSomChk : gbvSymSomChk.res.st.mem = [] := rfl
private theorem gbvPresSomChk : regFilePreserved [.x5] gbvSymSomChk.res.st.regs = true := rfl

private def gbvSomEven : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 108 7
shrincs_block gbvSymSomEven := symRun {} gbvSomEven 0x1000#64 12
private theorem gbvIndepSomEven : allPcIndep gbvSomEven = true := rfl
private theorem gbvMemSomEven : gbvSymSomEven.res.st.mem = [] := rfl
private theorem gbvPresSomEven :
    regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] gbvSymSomEven.res.st.regs = true := rfl

private def gbvSomOdd : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 115 6
shrincs_block gbvSymSomOdd := symRun {} gbvSomOdd 0x1000#64 12
private theorem gbvIndepSomOdd : allPcIndep gbvSomOdd = true := rfl
private theorem gbvMemSomOdd : gbvSymSomOdd.res.st.mem = [] := rfl
private theorem gbvPresSomOdd :
    regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] gbvSymSomOdd.res.st.regs = true := rfl

private def gbvSomOrdBr : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 121 1
shrincs_block gbvSymSomOrdBr := symRun {} gbvSomOrdBr 0x1000#64 4
private theorem gbvIndepSomOrdBr : allPcIndep gbvSomOrdBr = true := rfl
private theorem gbvMemSomOrdBr : gbvSymSomOrdBr.res.st.mem = [] := rfl
private theorem gbvPresSomOrdBr : regFilePreserved [] gbvSymSomOrdBr.res.st.regs = true := rfl

private def gbvSomHdr : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 122 8
shrincs_block gbvSymSomHdr := symRun {} gbvSomHdr 0x1000#64 14
private theorem gbvIndepSomHdr : allPcIndep gbvSomHdr = true := rfl
private theorem gbvMemSomHdr : gbvSymSomHdr.res.st.mem = [] := rfl
private theorem gbvPresSomHdr :
    regFilePreserved [.x9, .x10, .x11] gbvSymSomHdr.res.st.regs = true := rfl

private def gbvSomRedBr : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 131 1
shrincs_block gbvSymSomRedBr := symRun {} gbvSomRedBr 0x1000#64 4
private theorem gbvIndepSomRedBr : allPcIndep gbvSomRedBr = true := rfl
private theorem gbvMemSomRedBr : gbvSymSomRedBr.res.st.mem = [] := rfl
private theorem gbvPresSomRedBr : regFilePreserved [] gbvSymSomRedBr.res.st.regs = true := rfl

private def gbvSomSkip : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 133 1
shrincs_block gbvSymSomSkip := symRun {} gbvSomSkip 0x1000#64 4
private theorem gbvIndepSomSkip : allPcIndep gbvSomSkip = true := rfl
private theorem gbvMemSomSkip : gbvSymSomSkip.res.st.mem = [] := rfl
private theorem gbvPresSomSkip : regFilePreserved [] gbvSymSomSkip.res.st.regs = true := rfl

private def gbvSomSet136 : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 134 1
shrincs_block gbvSymSomSet136 := symRun {} gbvSomSet136 0x1000#64 4
private theorem gbvIndepSomSet136 : allPcIndep gbvSomSet136 = true := rfl
private theorem gbvMemSomSet136 : gbvSymSomSet136.res.st.mem = [] := rfl
private theorem gbvPresSomSet136 : regFilePreserved [.x13] gbvSymSomSet136.res.st.regs = true := rfl

def gbvSomClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

private theorem decode_jal_130 :
    decodeInstruction 0x950ff0ef#32 = some (.base (.JAL .x1 0x1ff150#21)) := rfl

private theorem decode_jal_132 :
    decodeInstruction 0x914ff0ef#32 = some (.base (.JAL .x1 0x1ff114#21)) := rfl

private theorem decode_jal_135 :
    decodeInstruction 0x8d8ff0ef#32 = some (.base (.JAL .x1 0x1ff0d8#21)) := rfl

/-- `som_ord` (`[121..139]`) when `t4 = kind * 256 ≠ 0`: shifts `s1 >>= 1`, packs header,
calls `hash_merge_m`, reduces via `hout_nodem` (`t5 = 0`) or `hout_node_c1` (`t5 ≠ 0`),
stores result at `48..64(sp')`, and returns via `t6`. Preserves `t4`, `t5`, `t6`, `s0`, `s2`, `s3`. -/
theorem gbv_som_ord_hash_spec {image : Image} {base sp' : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hhmm : CodeAt image (base - 0xca8#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xd0c#64) CODE_hout_node_c1)
    (hhnm : CodeAt image (base - 0xcdc#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (kind ri idx d word1 : Nat) (useC1 : Bool) (l r : Node)
    (hkind0 : kind ≠ 0) (hkind16 : kind < 16) (hri : ri < 16) (hidx : idx < 8192) (hd : d < 32)
    (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 121))
    (hx2 : s.getReg .x2 = sp')
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ri)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 idx)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 word1)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 d)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (kind * 256))
    (hx30 : (s.getReg .x30 == 0#64) = !useC1)
    (ha2 : s.getReg .x12 = nodeLo0 l)
    (ha3 : s.getReg .x13 = nodeLo1 l)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l))
    (ha5 : s.getReg .x15 = nodeLo0 r)
    (ha6 : s.getReg .x16 = nodeLo1 r)
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r)) :
    let q := wireCircuit 1 le_rfl kind ri word1 (idx / 2) d 0 [l, r]
    let ov := if useC1 then 30 else 31
    SimRun image s (do let ans ← hQuery q; pure (if useC1 then chainNodeOf ans else merkleNodeOf ans))
      (ov + 19)
      (fun t res c =>
        t.pc = s.getReg .x31 &&& ~~~1#64 ∧
        t.getReg .x9 = BitVec.ofNat 64 (idx / 2) ∧
        t.getReg .x10 = nodeLo0 res ∧
        t.getReg .x11 = nodeLo1 res ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
        CurAt t sp' res ∧
        RegsPreserved gbvSomClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (sp'.toNat + 48, sp'.toNat + 72)] s t ∧
        c.steps ≤ ov + 19 ∧
        c.cycles ≤ ov + 151 ∧
        c.blocks = 1 ∧ c.calls = 1) := by
  intro q ov
  -- `[121]`: beq t4, zero, -> 139 (not taken since kind ≠ 0)
  have ht4ne : (BitVec.ofNat 64 (kind * 256) == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro heq
    have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
  have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 121)) gbvSomOrdBr := by
    simpa [gbvSomOrdBr, sliceCode] using CodeAt.sub hcode 121 1 (by decide)
  have hstBr := symRun_reloc gbvSymSomOrdBr gbvIndepSomOrdBr hsubBr s hpc
    (by simp [Result.obligs, gbvSymSomOrdBr.res, Oblig.all])
  set u1 := gbvSymSomOrdBr.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 122) := by
    simp only [hu1, SymState.toState_pc, gbvSymSomOrdBr.res, E.eval, CmpOp.eval, hx29, ht4ne,
      Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_off base _ _ _ rfl
  have hreg1 : ∀ r, u1.getReg r = s.getReg r := fun r => SymState.regsPreserved gbvPresSomOrdBr s _ r (by simp)
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil gbvMemSomOrdBr s _
  -- `[122..129]`: srli s1, s1, 1; pack hdr in a0; mv a1, s2
  have hsubHdr : CodeAt image (base + BitVec.ofNat 64 (4 * 122)) gbvSomHdr := by
    simpa [gbvSomHdr, sliceCode] using CodeAt.sub hcode 122 8 (by decide)
  have hstHdr := symRun_reloc gbvSymSomHdr gbvIndepSomHdr hsubHdr u1 hu1pc
    (by simp [Result.obligs, gbvSymSomHdr.res, Oblig.all])
  set u2 := gbvSymSomHdr.res.st.toState u1 _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 130) := by
    simp only [hu2, SymState.toState_pc, gbvSymSomHdr.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg2 : RegsPreserved [.x9, .x10, .x11] s u2 := fun r hr =>
    (SymState.regsPreserved gbvPresSomHdr u1 _ r hr).trans (hreg1 r)
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil gbvMemSomHdr u1 _ a).trans (hmem1 a)
  have hu2_9 : u2.getReg .x9 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu2, SymState.toState_getReg, gbvSymSomHdr.res, RegFile.get, E.eval, BinOp.eval,
      hreg1 .x9, hx9, show (1#64 : Word).toNat % 64 = 1 from rfl]
    exact bv_shr_ofNat_eq idx 1 (by omega)
  have hu2_10 : u2.getReg .x10 = packHdr0 0 kind ri (idx / 2) d 0 0 := by
    simp only [hu2, SymState.toState_getReg, gbvSymSomHdr.res, RegFile.get, E.eval, BinOp.eval,
      hreg1 .x8, hreg1 .x9, hreg1 .x19, hreg1 .x29, hx8, hx9, hx19, hx29,
      show (1#64 : Word).toNat % 64 = 1 from rfl,
      show (12#64 : Word).toNat % 64 = 12 from rfl,
      show (4#64 : Word).toNat % 64 = 4 from rfl]
    rw [bv_shr_ofNat_eq idx 1 (by omega)]
    exact packHdr0_bgs_golf kind ri (idx / 2) d hkind16 hri (by omega) hd
  have hu2_11 : u2.getReg .x11 = BitVec.ofNat 64 word1 := by
    simp [hu2, gbvSymSomHdr.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x18, hx18]
  -- `[130]`: jal ra, hash_merge_m (`base - 0xca8#64`)
  have hf130 : fetch image u2 = some (.base (.JAL .x1 0x1ff150#21)) := by
    rw [CodeAt.fetch_at hcode 130 0x950ff0ef#32 gbv_insn_130 u2 hu2pc, decode_jal_130]
  have hst130 := Steps.of_jal_reg hf130
  set u3 := (u2.setReg .x1 (u2.pc + 4#64)).setPC (u2.pc + signExtend21 0x1ff150#21) with hu3
  have hu3pc : u3.pc = base - 0xca8#64 := by
    rw [hu3]; change u2.pc + signExtend21 0x1ff150#21 = _
    rw [hu2pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 130) + signExtend21 0x1ff150#21 = -0xca8#64 from rfl, ← BitVec.sub_eq_add_neg]
  have hu3ra : u3.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 131) := by
    rw [hu3, jal_reg_getReg_eq u2 (by decide), hu2pc,
      show base + BitVec.ofNat 64 (4 * 130) + 4#64 = base + BitVec.ofNat 64 (4 * 131) by
        rw [BitVec.add_assoc]; rfl]
    exact bv_and_not1_of_mod4 (by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide)]; omega)
  have hreg3 : RegsPreserved [.x1, .x9, .x10, .x11] s u3 :=
    (hreg2.mono (by decide)).trans
      ((show RegsPreserved [.x1] u2 u3 from fun r hr => by
        rw [hu3, jal_reg_getReg_ne u2 (fun h => hr (by subst h; simp))]).mono (by decide))
      (fun _ h => h) (fun _ h => h)
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by
    rw [hu3, jal_reg_getMem, hmem2]
  have hpre : Steps image s 10 10 u3 :=
    Steps.of_eq (hstBr.trans (hstHdr.trans hst130))
      (by simp [gbvSymSomOrdBr.res, gbvSymSomHdr.res])
      (by simp [gbvSymSomOrdBr.res, gbvSymSomHdr.res])
  have hhmm_run := hashMergeM_spec hhmm u3 hu3pc kind ri word1 (idx / 2) d l r
    (by rw [hu3, jal_reg_getReg_ne u2 (by decide), hu2_10])
    (by rw [hu3, jal_reg_getReg_ne u2 (by decide), hu2_11])
    (by rw [hreg3 .x12 (by decide), ha2]) (by rw [hreg3 .x13 (by decide), ha3])
    (by rw [hreg3 .x14 (by decide), ha4]) (by rw [hreg3 .x15 (by decide), ha5])
    (by rw [hreg3 .x16 (by decide), ha6]) (by rw [hreg3 .x17 (by decide), ha7])
  refine SimRun.bind_to (SimRun.prepend hpre hhmm_run) (k2 := if useC1 then 19 else 20)
    (fun u4 ans c1 hP1 _ => by
      obtain ⟨c1', ⟨hu4pc, hm0, hm8, hm16, _, hregH, hmemH, hc1'⟩, rfl⟩ := hP1
      rw [hu3ra] at hu4pc
      have hreg4_s : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12] s u4 :=
        (hreg3.mono (by decide)).trans (hregH.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hu4_9 : u4.getReg .x9 = BitVec.ofNat 64 (idx / 2) := by
        rw [hregH .x9 (by decide), hu3, jal_reg_getReg_ne u2 (by decide), hu2_9]
      have hu4_30 : (u4.getReg .x30 == 0#64) = !useC1 := by
        rw [hreg4_s .x30 (by decide), hx30]
      -- `[131]`: bne t5, zero, -> 134
      have hsubRed : CodeAt image (base + BitVec.ofNat 64 (4 * 131)) gbvSomRedBr := by
        simpa [gbvSomRedBr, sliceCode] using CodeAt.sub hcode 131 1 (by decide)
      have hstRed := symRun_reloc gbvSymSomRedBr gbvIndepSomRedBr hsubRed u4 hu4pc
        (by simp [Result.obligs, gbvSymSomRedBr.res, Oblig.all])
      set u5 := gbvSymSomRedBr.res.st.toState u4 _ with hu5
      have hreg5 : ∀ r, u5.getReg r = u4.getReg r := fun r => SymState.regsPreserved gbvPresSomRedBr u4 _ r (by simp)
      have hmem5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil gbvMemSomRedBr u4 _
      cases useC1 with
      | false =>
        -- `t5 == 0`: `132: jal ra, hout_nodem`; `133: j 136`; `som_store`
        have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 132) := by
          simp only [hu5, SymState.toState_pc, gbvSymSomRedBr.res, E.eval, CmpOp.eval,
            bne_eq_false_iff_eq.mpr (beq_iff_eq.mp hu4_30), Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hf132 : fetch image u5 = some (.base (.JAL .x1 0x1ff114#21)) := by
          rw [CodeAt.fetch_at hcode 132 0x914ff0ef#32 gbv_insn_132 u5 hu5pc, decode_jal_132]
        have hst132 := Steps.of_jal_reg hf132
        set u6 := (u5.setReg .x1 (u5.pc + 4#64)).setPC (u5.pc + signExtend21 0x1ff114#21) with hu6
        have hu6pc : u6.pc = base - 0xcdc#64 := by
          rw [hu6]; change u5.pc + signExtend21 0x1ff114#21 = _
          rw [hu5pc, BitVec.add_assoc,
            show BitVec.ofNat 64 (4 * 132) + signExtend21 0x1ff114#21 = -0xcdc#64 from rfl, ← BitVec.sub_eq_add_neg]
        have hu6ra : u6.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 133) := by
          rw [hu6, jal_reg_getReg_eq u5 (by decide), hu5pc,
            show base + BitVec.ofNat 64 (4 * 132) + 4#64 = base + BitVec.ofNat 64 (4 * 133) by
              rw [BitVec.add_assoc]; rfl]
          exact bv_and_not1_of_mod4 (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide)]; omega)
        obtain ⟨u7, hstNm, hu7pc, hu7_10, hu7_11, hu7_12, hregNm, hmemNm⟩ :=
          houtNodeM_spec hhnm u6 hu6pc ans
            (by rw [hu6, jal_reg_getMem, hmem5, hm0])
            (by rw [hu6, jal_reg_getMem, hmem5, hm8])
            (by rw [hu6, jal_reg_getMem, hmem5, hm16])
        rw [hu6ra] at hu7pc
        have hsubSk : CodeAt image (base + BitVec.ofNat 64 (4 * 133)) gbvSomSkip := by
          simpa [gbvSomSkip, sliceCode] using CodeAt.sub hcode 133 1 (by decide)
        have hstSk := symRun_reloc gbvSymSomSkip gbvIndepSomSkip hsubSk u7 hu7pc
          (by simp [Result.obligs, gbvSymSomSkip.res, Oblig.all])
        set u8 := gbvSymSomSkip.res.st.toState u7 _ with hu8
        have hu8pc : u8.pc = base + BitVec.ofNat 64 (4 * 136) := by
          simp only [hu8, SymState.toState_pc, gbvSymSomSkip.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hreg8 : ∀ r, u8.getReg r = u7.getReg r := fun r => SymState.regsPreserved gbvPresSomSkip u7 _ r (by simp)
        have hmem8 : ∀ a, u8.getMem a = u4.getMem a := fun a => by
          rw [SymState.memEq_of_nil gbvMemSomSkip u7 _ a, hmemNm, hu6, jal_reg_getMem, hmem5]
        have hreg8_4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12] u4 u8 :=
          ((show RegsPreserved [.x1] u4 u6 from fun r hr => by
            rw [hu6, jal_reg_getReg_ne u5 (fun h => hr (by subst h; simp)), hreg5 r]).mono (by decide)).trans
            ((hregNm.mono (by decide)).trans (fun r _ => hreg8 r) (fun _ h => h) (fun _ h => h))
            (fun _ h => h) (fun _ h => h)
        obtain ⟨t, hstSt, htpc, hcur, hregSt, hmemSt⟩ :=
          gbv_som_store_spec hcode hsp'8 hsp'Hi (merkleNodeOf ans) u8 hu8pc
            (by rw [hreg8_4 .x2 (by decide), hreg4_s .x2 (by decide), hx2])
            (by rw [hreg8 .x10, hu7_10]) (by rw [hreg8 .x11, hu7_11]) (by rw [hreg8 .x12, hu7_12])
        have hpost : Steps image u4 20 23 t :=
          Steps.of_eq (hstRed.trans (hst132.trans (hstNm.trans (hstSk.trans hstSt))))
            (by simp [gbvSymSomRedBr.res, gbvSymSomSkip.res])
            (by simp [gbvSymSomRedBr.res, gbvSymSomSkip.res])
        refine (SimRun.of_steps_val (merkleNodeOf ans) hpost).conseq le_rfl ?_
        rintro t' res' c2 ⟨rfl, rfl, rfl⟩ _
        refine ⟨by rw [htpc, hreg8_4 .x31 (by decide), hreg4_s .x31 (by decide)],
          by rw [hregSt .x9, hreg8_4 .x9 (by decide), hu4_9],
          by rw [hregSt .x10, hreg8 .x10, hu7_10],
          by rw [hregSt .x11, hreg8 .x11, hu7_11],
          by rw [hregSt .x12, hreg8 .x12, hu7_12], hcur,
          ((hreg4_s.mono (by decide)).trans (hreg8_4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
            (fun r _ => hregSt r) (fun _ h => h) (fun _ h => h),
          fun a ha => by
            have ha1 := ha _ (List.mem_cons_self)
            have ha2 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
            rw [hmemSt a (fun r hr => by simp at hr; subst hr; exact ha2), hmem8 a,
              hmemH a (fun r hr => by simp [hashBufRange] at hr; subst hr; exact ha1), hmem3 a],
          ?_, ?_, by simp [hc1', ExecCost.add], by simp [hc1', ExecCost.add]⟩
        · simp only [hc1', ExecCost.add, ov]; decide
        · simp only [hc1', ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, ov]; decide
      | true =>
        -- `t5 != 0`: `134: addi a3, 136`; `135: jal ra, hout_node_c1`; `som_store`
        have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 134) := by
          have hne0 : (u4.getReg .x30 != 0#64) = true := by
            simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at hu4_30; simp at hu4_30
          simp only [hu5, SymState.toState_pc, gbvSymSomRedBr.res, E.eval, CmpOp.eval, hne0, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsub136 : CodeAt image (base + BitVec.ofNat 64 (4 * 134)) gbvSomSet136 := by
          simpa [gbvSomSet136, sliceCode] using CodeAt.sub hcode 134 1 (by decide)
        have hst136 := symRun_reloc gbvSymSomSet136 gbvIndepSomSet136 hsub136 u5 hu5pc
          (by simp [Result.obligs, gbvSymSomSet136.res, Oblig.all])
        set u6 := gbvSymSomSet136.res.st.toState u5 _ with hu6
        have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 135) := by
          simp only [hu6, SymState.toState_pc, gbvSymSomSet136.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hreg6 : RegsPreserved [.x13] u5 u6 := SymState.regsPreserved gbvPresSomSet136 u5 _
        have hmem6 : ∀ a, u6.getMem a = u4.getMem a := fun a =>
          (SymState.memEq_of_nil gbvMemSomSet136 u5 _ a).trans (hmem5 a)
        have hf135 : fetch image u6 = some (.base (.JAL .x1 0x1ff0d8#21)) := by
          rw [CodeAt.fetch_at hcode 135 0x8d8ff0ef#32 gbv_insn_135 u6 hu6pc, decode_jal_135]
        have hst135 := Steps.of_jal_reg hf135
        set u7 := (u6.setReg .x1 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 0x1ff0d8#21) with hu7
        have hu7pc : u7.pc = base - 0xd0c#64 := by
          rw [hu7]; change u6.pc + signExtend21 0x1ff0d8#21 = _
          rw [hu6pc, BitVec.add_assoc,
            show BitVec.ofNat 64 (4 * 135) + signExtend21 0x1ff0d8#21 = -0xd0c#64 from rfl, ← BitVec.sub_eq_add_neg]
        have hu7ra : u7.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 136) := by
          rw [hu7, jal_reg_getReg_eq u6 (by decide), hu6pc,
            show base + BitVec.ofNat 64 (4 * 135) + 4#64 = base + BitVec.ofNat 64 (4 * 136) by
              rw [BitVec.add_assoc]; rfl]
          exact bv_and_not1_of_mod4 (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide)]; omega)
        obtain ⟨u8, hstC1, hu8pc, hu8_10, hu8_11, hu8_12, hregC1, hmemC1⟩ :=
          houtNodeChain_spec hhnc1 u7 hu7pc ans
            (by rw [hu7, jal_reg_getReg_ne u6 (by decide)]; simp [hu6, gbvSymSomSet136.res, RegFile.get, E.eval])
            (by rw [hu7, jal_reg_getMem, hmem6, hm0])
            (by rw [hu7, jal_reg_getMem, hmem6, hm8])
            (by rw [hu7, jal_reg_getMem, hmem6, hm16])
        rw [hu7ra] at hu8pc
        have hreg8_4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13] u4 u8 :=
          (((show RegsPreserved [.x13] u4 u6 from fun r hr => by rw [hreg6 r hr, hreg5 r]).mono (by decide)).trans
            ((show RegsPreserved [.x1] u6 u7 from fun r hr => by
              rw [hu7, jal_reg_getReg_ne u6 (fun h => hr (by subst h; simp))]).mono (by decide))
            (fun _ h => h) (fun _ h => h)).trans
            (hregC1.mono (by decide)) (fun _ h => h) (fun _ h => h)
        have hmem8 : ∀ a, u8.getMem a = u4.getMem a := fun a => by
          rw [hmemC1, hu7, jal_reg_getMem, hmem6]
        obtain ⟨t, hstSt, htpc, hcur, hregSt, hmemSt⟩ :=
          gbv_som_store_spec hcode hsp'8 hsp'Hi (chainNodeOf ans) u8 hu8pc
            (by rw [hreg8_4 .x2 (by decide), hreg4_s .x2 (by decide), hx2])
            hu8_10 hu8_11 hu8_12
        have hpost : Steps image u4 19 22 t :=
          Steps.of_eq (hstRed.trans (hst136.trans (hst135.trans (hstC1.trans hstSt))))
            (by simp [gbvSymSomRedBr.res, gbvSymSomSet136.res])
            (by simp [gbvSymSomRedBr.res, gbvSymSomSet136.res])
        refine (SimRun.of_steps_val (chainNodeOf ans) hpost).conseq le_rfl ?_
        rintro t' res' c2 ⟨rfl, rfl, rfl⟩ _
        refine ⟨by rw [htpc, hreg8_4 .x31 (by decide), hreg4_s .x31 (by decide)],
          by rw [hregSt .x9, hreg8_4 .x9 (by decide), hu4_9],
          by rw [hregSt .x10, hu8_10], by rw [hregSt .x11, hu8_11], by rw [hregSt .x12, hu8_12], hcur,
          ((hreg4_s.mono (by decide)).trans (hreg8_4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
            (fun r _ => hregSt r) (fun _ h => h) (fun _ h => h),
          fun a ha => by
            have ha1 := ha _ (List.mem_cons_self)
            have ha2 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
            rw [hmemSt a (fun r hr => by simp at hr; subst hr; exact ha2), hmem8 a,
              hmemH a (fun r hr => by simp [hashBufRange] at hr; subst hr; exact ha1), hmem3 a],
          ?_, ?_, by simp [hc1', ExecCost.add], by simp [hc1', ExecCost.add]⟩
        · simp only [hc1', ExecCost.add, ov]; decide
        · simp only [hc1', ExecCost.add, ORACLE_QUERY_RISCV_CYCLES, ov]; decide)
    (by cases useC1 <;> simp only [ov] <;> decide)

/-- `som_odd` (`[115..139]`): places `nd` (`a0..a2`) on the left and `cur` (`48..64(sp')`) on the
right, then runs `som_ord` (`[121..139]`). Used directly by `bv_leaf_gl`. -/
theorem gbv_som_odd_spec {image : Image} {base sp' : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hhmm : CodeAt image (base - 0xca8#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xd0c#64) CODE_hout_node_c1)
    (hhnm : CodeAt image (base - 0xcdc#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (kind ri idx d word1 : Nat) (useC1 : Bool) (nd cur : Node)
    (hkind0 : kind ≠ 0) (hkind16 : kind < 16) (hri : ri < 16) (hidx : idx < 8192) (hd : d < 32)
    (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 115))
    (hx2 : s.getReg .x2 = sp') (hcur : CurAt s sp' cur)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ri)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 idx)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 word1)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 d)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (kind * 256))
    (hx30 : (s.getReg .x30 == 0#64) = !useC1)
    (ha0 : s.getReg .x10 = nodeLo0 nd)
    (ha1 : s.getReg .x11 = nodeLo1 nd)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd)) :
    let q := wireCircuit 1 le_rfl kind ri word1 (idx / 2) d 0 [nd, cur]
    let ov := if useC1 then 36 else 37
    SimRun image s (do let ans ← hQuery q; pure (if useC1 then chainNodeOf ans else merkleNodeOf ans))
      (ov + 19)
      (fun t res c =>
        t.pc = s.getReg .x31 &&& ~~~1#64 ∧
        t.getReg .x9 = BitVec.ofNat 64 (idx / 2) ∧
        t.getReg .x10 = nodeLo0 res ∧
        t.getReg .x11 = nodeLo1 res ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
        CurAt t sp' res ∧
        RegsPreserved gbvSomClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (sp'.toNat + 48, sp'.toNat + 72)] s t ∧
        c.steps ≤ ov + 19 ∧
        c.cycles ≤ ov + 151 ∧
        c.blocks = 1 ∧ c.calls = 1) := by
  intro q ov
  have hsubOdd : CodeAt image (base + BitVec.ofNat 64 (4 * 115)) gbvSomOdd := by
    simpa [gbvSomOdd, sliceCode] using CodeAt.sub hcode 115 6 (by decide)
  have hstOdd := symRun_reloc gbvSymSomOdd gbvIndepSomOdd hsubOdd s hpc
    (by simp only [Result.obligs, gbvSymSomOdd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, hx2,
          sp_off_valid8 hsp'8 hsp'Hi (off := 48) (by decide) (by decide),
          sp_off_valid8 hsp'8 hsp'Hi (off := 56) (by decide) (by decide),
          sp_off_valid8 hsp'8 hsp'Hi (off := 64) (by decide) (by decide), and_self])
  set u1 := gbvSymSomOdd.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 121) := by
    simp only [hu1, SymState.toState_pc, gbvSymSomOdd.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg1 : RegsPreserved [.x12, .x13, .x14, .x15, .x16, .x17] s u1 :=
    SymState.regsPreserved gbvPresSomOdd s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil gbvMemSomOdd s _
  have hord := gbv_som_ord_hash_spec hcode hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Hi
    kind ri idx d word1 useC1 nd cur hkind0 hkind16 hri hidx hd u1 hu1pc
    (by rw [hreg1 .x2 (by decide), hx2]) (by rw [hreg1 .x8 (by decide), hx8])
    (by rw [hreg1 .x9 (by decide), hx9]) (by rw [hreg1 .x18 (by decide), hx18])
    (by rw [hreg1 .x19 (by decide), hx19]) (by rw [hreg1 .x29 (by decide), hx29])
    (by rw [hreg1 .x30 (by decide), hx30])
    (by simp [hu1, gbvSymSomOdd.res, RegFile.get, E.eval, BinOp.eval, ha0])
    (by simp [hu1, gbvSymSomOdd.res, RegFile.get, E.eval, BinOp.eval, ha1])
    (by simp [hu1, gbvSymSomOdd.res, RegFile.get, E.eval, BinOp.eval, ha2])
    (by simp [hu1, gbvSymSomOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx2, hcur.1])
    (by simp [hu1, gbvSymSomOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx2, hcur.2.1])
    (by simp [hu1, gbvSymSomOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hx2, hcur.2.2])
  have hpre : Steps image s 6 6 u1 :=
    Steps.of_eq hstOdd (by simp [gbvSymSomOdd.res]) (by simp [gbvSymSomOdd.res])
  refine (SimRun.prepend hpre hord).conseq (by cases useC1 <;> simp only [ov, Bool.false_eq_true, ↓reduceIte] <;> decide) ?_
  rintro t res _ ⟨c, ⟨htpc, ht9, ht10, ht11, ht12, hcurT, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, rfl⟩ _
  refine ⟨by rw [htpc, hreg1 .x31 (by decide)], ht9, ht10, ht11, ht12, hcurT,
    (hreg1.mono (by decide)).trans hreg2 (fun _ h => h) (fun _ h => h),
    fun a ha => (hmem2 a ha).trans (hmem1 a),
    by simp only [ExecCost.add, ov] at hst2 ⊢; cases useC1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hst2 ⊢ <;> omega,
    by simp only [ExecCost.add, ov] at hcyc2 ⊢; cases useC1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcyc2 ⊢ <;> omega,
    by simp only [ExecCost.add, Nat.zero_add, hblk2], by simp only [ExecCost.add, Nat.zero_add, hcal2]⟩

/-- Helper for `[106..121]`: parity-orders `(cur, nd)` into `(a2..a4, a5..a7)` in `≤ 9` steps/cyc. -/
private theorem gbv_som_pair_spec {image : Image} {base sp' : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (idx : Nat) (hidx : idx < 8192) (nd cur : Node) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 106))
    (hx2 : s.getReg .x2 = sp') (hcur : CurAt s sp' cur)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 idx)
    (ha0 : s.getReg .x10 = nodeLo0 nd)
    (ha1 : s.getReg .x11 = nodeLo1 nd)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd)) :
    let left  := if idx % 2 = 0 then cur else nd
    let right := if idx % 2 = 0 then nd else cur
    ∃ (u : MachineState) (k : Nat),
      k ≤ 9 ∧ Steps image s k k u ∧
      u.pc = base + BitVec.ofNat 64 (4 * 121) ∧
      u.getReg .x12 = nodeLo0 left ∧ u.getReg .x13 = nodeLo1 left ∧
      u.getReg .x14 = BitVec.ofNat 64 (nodeHiBit left) ∧
      u.getReg .x15 = nodeLo0 right ∧ u.getReg .x16 = nodeLo1 right ∧
      u.getReg .x17 = BitVec.ofNat 64 (nodeHiBit right) ∧
      RegsPreserved [.x5, .x12, .x13, .x14, .x15, .x16, .x17] s u ∧
      (∀ a, u.getMem a = s.getMem a) := by
  intro left right
  have hsubChk : CodeAt image (base + BitVec.ofNat 64 (4 * 106)) gbvSomChk := by
    simpa [gbvSomChk, sliceCode] using CodeAt.sub hcode 106 2 (by decide)
  have hstChk := symRun_reloc gbvSymSomChk gbvIndepSomChk hsubChk s hpc
    (by simp [Result.obligs, gbvSymSomChk.res, Oblig.all])
  set u1 := gbvSymSomChk.res.st.toState s _ with hu1
  have hreg1 : RegsPreserved [.x5] s u1 := SymState.regsPreserved gbvPresSomChk s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil gbvMemSomChk s _
  have hand1 : ((BitVec.ofNat 64 idx &&& 1#64) == 0#64) = decide (idx % 2 = 0) :=
    bv_ofNat_and1_eq0 idx (by omega)
  by_cases hev : idx % 2 = 0
  · have hne_false : ((BitVec.ofNat 64 idx &&& 1#64) != 0#64) = false := by
      simp [bne, hand1, hev]
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 108) := by
      simp only [hu1, SymState.toState_pc, gbvSymSomChk.res, E.eval, BinOp.eval, CmpOp.eval, hx9,
        hne_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubEv : CodeAt image (base + BitVec.ofNat 64 (4 * 108)) gbvSomEven := by
      simpa [gbvSomEven, sliceCode] using CodeAt.sub hcode 108 7 (by decide)
    have hstEv := symRun_reloc gbvSymSomEven gbvIndepSomEven hsubEv u1 hu1pc
      (by simp only [Result.obligs, gbvSymSomEven.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, hreg1 .x2 (by decide), hx2,
            sp_off_valid8 hsp'8 hsp'Hi (off := 48) (by decide) (by decide),
            sp_off_valid8 hsp'8 hsp'Hi (off := 56) (by decide) (by decide),
            sp_off_valid8 hsp'8 hsp'Hi (off := 64) (by decide) (by decide), and_self])
    set u2 := gbvSymSomEven.res.st.toState u1 _ with hu2
    refine ⟨u2, 9, le_rfl,
      Steps.of_eq (hstChk.trans hstEv) (by simp [gbvSymSomChk.res, gbvSymSomEven.res])
        (by simp [gbvSymSomChk.res, gbvSymSomEven.res]),
      by simp only [hu2, SymState.toState_pc, gbvSymSomEven.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      by simp [hu2, gbvSymSomEven.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hreg1 .x2 (by decide), hx2, hmem1, hcur.1, left, hev],
      by simp [hu2, gbvSymSomEven.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hreg1 .x2 (by decide), hx2, hmem1, hcur.2.1, left, hev],
      by simp [hu2, gbvSymSomEven.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hreg1 .x2 (by decide), hx2, hmem1, hcur.2.2, left, hev],
      by simp [hu2, gbvSymSomEven.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x10 (by decide), ha0, right, hev],
      by simp [hu2, gbvSymSomEven.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x11 (by decide), ha1, right, hev],
      by simp [hu2, gbvSymSomEven.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x12 (by decide), ha2, right, hev],
      (hreg1.mono (by decide)).trans ((SymState.regsPreserved gbvPresSomEven u1 _).mono (by decide))
        (fun _ h => h) (fun _ h => h),
      fun a => (SymState.memEq_of_nil gbvMemSomEven u1 _ a).trans (hmem1 a)⟩
  · have hne_true : ((BitVec.ofNat 64 idx &&& 1#64) != 0#64) = true := by
      simp [bne, hand1, hev]
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 115) := by
      simp only [hu1, SymState.toState_pc, gbvSymSomChk.res, E.eval, BinOp.eval, CmpOp.eval, hx9,
        hne_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hsubOdd : CodeAt image (base + BitVec.ofNat 64 (4 * 115)) gbvSomOdd := by
      simpa [gbvSomOdd, sliceCode] using CodeAt.sub hcode 115 6 (by decide)
    have hstOdd := symRun_reloc gbvSymSomOdd gbvIndepSomOdd hsubOdd u1 hu1pc
      (by simp only [Result.obligs, gbvSymSomOdd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, hreg1 .x2 (by decide), hx2,
            sp_off_valid8 hsp'8 hsp'Hi (off := 48) (by decide) (by decide),
            sp_off_valid8 hsp'8 hsp'Hi (off := 56) (by decide) (by decide),
            sp_off_valid8 hsp'8 hsp'Hi (off := 64) (by decide) (by decide), and_self])
    set u2 := gbvSymSomOdd.res.st.toState u1 _ with hu2
    refine ⟨u2, 8, by decide,
      Steps.of_eq (hstChk.trans hstOdd) (by simp [gbvSymSomChk.res, gbvSymSomOdd.res])
        (by simp [gbvSymSomChk.res, gbvSymSomOdd.res]),
      by simp only [hu2, SymState.toState_pc, gbvSymSomOdd.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      by simp [hu2, gbvSymSomOdd.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x10 (by decide), ha0, left, hev],
      by simp [hu2, gbvSymSomOdd.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x11 (by decide), ha1, left, hev],
      by simp [hu2, gbvSymSomOdd.res, RegFile.get, E.eval, BinOp.eval, hreg1 .x12 (by decide), ha2, left, hev],
      by simp [hu2, gbvSymSomOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hreg1 .x2 (by decide), hx2, hmem1, hcur.1, right, hev],
      by simp [hu2, gbvSymSomOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hreg1 .x2 (by decide), hx2, hmem1, hcur.2.1, right, hev],
      by simp [hu2, gbvSymSomOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hreg1 .x2 (by decide), hx2, hmem1, hcur.2.2, right, hev],
      (hreg1.mono (by decide)).trans ((SymState.regsPreserved gbvPresSomOdd u1 _).mono (by decide))
        (fun _ h => h) (fun _ h => h),
      fun a => (SymState.memEq_of_nil gbvMemSomOdd u1 _ a).trans (hmem1 a)⟩

/-- `sub_order_merge` (`[106..139]`) hash path (`t4 = kind * 256 ≠ 0`). -/
theorem gbv_sub_order_merge_spec {image : Image} {base sp' : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hhmm : CodeAt image (base - 0xca8#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xd0c#64) CODE_hout_node_c1)
    (hhnm : CodeAt image (base - 0xcdc#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (kind ri idx d word1 : Nat) (useC1 : Bool) (nd cur : Node)
    (hkind0 : kind ≠ 0) (hkind16 : kind < 16) (hri : ri < 16) (hidx : idx < 8192) (hd : d < 32)
    (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 106))
    (hx2 : s.getReg .x2 = sp') (hcur : CurAt s sp' cur)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ri)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 idx)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 word1)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 d)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (kind * 256))
    (hx30 : (s.getReg .x30 == 0#64) = !useC1)
    (ha0 : s.getReg .x10 = nodeLo0 nd)
    (ha1 : s.getReg .x11 = nodeLo1 nd)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd)) :
    let left  := if idx % 2 = 0 then cur else nd
    let right := if idx % 2 = 0 then nd else cur
    let q := wireCircuit 1 le_rfl kind ri word1 (idx / 2) d 0 [left, right]
    let ov := if useC1 then 39 else 40
    SimRun image s (do let ans ← hQuery q; pure (if useC1 then chainNodeOf ans else merkleNodeOf ans))
      (ov + 19)
      (fun t res c =>
        t.pc = s.getReg .x31 &&& ~~~1#64 ∧
        t.getReg .x9 = BitVec.ofNat 64 (idx / 2) ∧
        t.getReg .x10 = nodeLo0 res ∧
        t.getReg .x11 = nodeLo1 res ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
        CurAt t sp' res ∧
        RegsPreserved gbvSomClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (sp'.toNat + 48, sp'.toNat + 72)] s t ∧
        c.steps ≤ ov + 19 ∧
        c.cycles ≤ ov + 151 ∧
        c.blocks = 1 ∧ c.calls = 1) := by
  intro left right q ov
  obtain ⟨u1, k1, hk1, hst1, hu1pc, hu12, hu13, hu14, hu15, hu16, hu17, hreg1, hmem1⟩ :=
    gbv_som_pair_spec hcode hsp'8 hsp'Hi idx hidx nd cur s hpc hx2 hcur hx9 ha0 ha1 ha2
  have hord := gbv_som_ord_hash_spec hcode hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Hi
    kind ri idx d word1 useC1 left right hkind0 hkind16 hri hidx hd u1 hu1pc
    (by rw [hreg1 .x2 (by decide), hx2]) (by rw [hreg1 .x8 (by decide), hx8])
    (by rw [hreg1 .x9 (by decide), hx9]) (by rw [hreg1 .x18 (by decide), hx18])
    (by rw [hreg1 .x19 (by decide), hx19]) (by rw [hreg1 .x29 (by decide), hx29])
    (by rw [hreg1 .x30 (by decide), hx30])
    hu12 hu13 hu14 hu15 hu16 hu17
  refine (SimRun.prepend hst1 hord).conseq
    (by cases useC1 <;> simp only [ov, Bool.false_eq_true, ↓reduceIte] <;> omega) ?_
  rintro t res _ ⟨c, ⟨htpc, ht9, ht10, ht11, ht12, hcurT, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩, rfl⟩ _
  refine ⟨by rw [htpc, hreg1 .x31 (by decide)], ht9, ht10, ht11, ht12, hcurT,
    (hreg1.mono (by decide)).trans hreg2 (fun _ h => h) (fun _ h => h),
    fun a ha => (hmem2 a ha).trans (hmem1 a),
    by simp only [ExecCost.add, ov] at hst2 ⊢; cases useC1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hst2 ⊢ <;> omega,
    by simp only [ExecCost.add, ov] at hcyc2 ⊢; cases useC1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcyc2 ⊢ <;> omega,
    by simp only [ExecCost.add, Nat.zero_add, hblk2], by simp only [ExecCost.add, Nat.zero_add, hcal2]⟩

/-- `sub_order_merge` (`[106..121, 139]`) early-return path (`t4 = 0`): parity-orders
`(cur, nd)` into `(a2..a4, a5..a7)` and returns via `t6` in `≤ 11` steps/cyc with no writes. -/
theorem gbv_sub_order_pair_spec {image : Image} {base sp' : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hsp'8 : sp'.toNat % 8 = 0) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (idx : Nat) (hidx : idx < 8192) (nd cur : Node) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 106))
    (hx2 : s.getReg .x2 = sp') (hcur : CurAt s sp' cur)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 idx)
    (hx29 : s.getReg .x29 = 0#64)
    (ha0 : s.getReg .x10 = nodeLo0 nd)
    (ha1 : s.getReg .x11 = nodeLo1 nd)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd)) :
    let left  := if idx % 2 = 0 then cur else nd
    let right := if idx % 2 = 0 then nd else cur
    ∃ (t : MachineState) (k : Nat),
      k ≤ 11 ∧ Steps image s k k t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      t.getReg .x12 = nodeLo0 left ∧ t.getReg .x13 = nodeLo1 left ∧
      t.getReg .x14 = BitVec.ofNat 64 (nodeHiBit left) ∧
      t.getReg .x15 = nodeLo0 right ∧ t.getReg .x16 = nodeLo1 right ∧
      t.getReg .x17 = BitVec.ofNat 64 (nodeHiBit right) ∧
      RegsPreserved [.x5, .x12, .x13, .x14, .x15, .x16, .x17] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  intro left right
  obtain ⟨u1, k1, hk1, hst1, hu1pc, hu12, hu13, hu14, hu15, hu16, hu17, hreg1, hmem1⟩ :=
    gbv_som_pair_spec hcode hsp'8 hsp'Hi idx hidx nd cur s hpc hx2 hcur hx9 ha0 ha1 ha2
  have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 121)) gbvSomOrdBr := by
    simpa [gbvSomOrdBr, sliceCode] using CodeAt.sub hcode 121 1 (by decide)
  have hstBr := symRun_reloc gbvSymSomOrdBr gbvIndepSomOrdBr hsubBr u1 hu1pc
    (by simp [Result.obligs, gbvSymSomOrdBr.res, Oblig.all])
  set u2 := gbvSymSomOrdBr.res.st.toState u1 _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 139) := by
    simp only [hu2, SymState.toState_pc, gbvSymSomOrdBr.res, E.eval, CmpOp.eval,
      hreg1 .x29 (by decide), hx29, beq_self_eq_true, ↓reduceIte]
    exact bv_reloc_off base _ _ _ rfl
  have hreg2 : ∀ r, u2.getReg r = u1.getReg r := fun r => SymState.regsPreserved gbvPresSomOrdBr u1 _ r (by simp)
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil gbvMemSomOrdBr u1 _ a).trans (hmem1 a)
  have hret := Steps.of_ret_t6 hcode 139 gbv_insn_139 u2 hu2pc
  refine ⟨u2.setPC (u2.getReg .x31 &&& ~~~1#64), k1 + 2, by omega,
    Steps.of_eq (hst1.trans (hstBr.trans hret)) (by simp [gbvSymSomOrdBr.res])
      (by simp [gbvSymSomOrdBr.res]),
    by change u2.getReg .x31 &&& ~~~1#64 = _; rw [hreg2 .x31, hreg1 .x31 (by decide)],
    by rw [MachineState.getReg_setPC, hreg2 .x12, hu12],
    by rw [MachineState.getReg_setPC, hreg2 .x13, hu13],
    by rw [MachineState.getReg_setPC, hreg2 .x14, hu14],
    by rw [MachineState.getReg_setPC, hreg2 .x15, hu15],
    by rw [MachineState.getReg_setPC, hreg2 .x16, hu16],
    by rw [MachineState.getReg_setPC, hreg2 .x17, hu17],
    fun r hr => by rw [MachineState.getReg_setPC, hreg2 r, hreg1 r hr],
    fun a => by rw [MachineState.getMem_setPC, hmem2 a]⟩

/-! ============================================================================
    SECTION 4: `bv_climb_loop` (`[38..54]`) against `Scheme.bgsVerifyOwnerClimbM`
    ============================================================================ -/

private def gbvC1Pre : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 38 3
shrincs_block gbvSymC1Pre := symRun {} gbvC1Pre 0x1000#64 8
private theorem gbvIndepC1Pre : allPcIndep gbvC1Pre = true := rfl
private theorem gbvMemC1Pre : gbvSymC1Pre.res.st.mem = [] := rfl
private theorem gbvPresC1Pre : regFilePreserved [.x13, .x16, .x17] gbvSymC1Pre.res.st.regs = true := rfl

private def gbvC2Pre : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 43 6
shrincs_block gbvSymC2Pre := symRun {} gbvC2Pre 0x1000#64 12
private theorem gbvIndepC2Pre : allPcIndep gbvC2Pre = true := rfl
private theorem gbvMemC2Pre : gbvSymC2Pre.res.st.mem = [] := rfl
private theorem gbvPresC2Pre : regFilePreserved [.x5, .x13, .x17] gbvSymC2Pre.res.st.regs = true := rfl

private def gbvCMPre : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 50 2
shrincs_block gbvSymCMPre := symRun {} gbvCMPre 0x1000#64 6
private theorem gbvIndepCMPre : allPcIndep gbvCMPre = true := rfl
private theorem gbvMemCMPre : gbvSymCMPre.res.st.mem = [] := rfl
private theorem gbvPresCMPre : regFilePreserved [.x29, .x30] gbvSymCMPre.res.st.regs = true := rfl

private def gbvCDec : List (BitVec 32) := sliceCode CODE_golf_bgs_verify 53 2
shrincs_block gbvSymCDec := symRun {} gbvCDec 0x1000#64 6
private theorem gbvIndepCDec : allPcIndep gbvCDec = true := rfl
private theorem gbvMemCDec : gbvSymCDec.res.st.mem = [] := rfl
private theorem gbvPresCDec : regFilePreserved [.x19] gbvSymCDec.res.st.regs = true := rfl

def gbvClimbClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x28, .x29, .x30, .x31]

private theorem decode_jal_41 :
    decodeInstruction 0x0cc000ef#32 = some (.base (.JAL .x1 204#21)) := rfl
private theorem decode_jal_42 :
    decodeInstruction 0x17800fef#32 = some (.base (.JAL .x31 376#21)) := rfl
private theorem decode_jal_49 :
    decodeInstruction 0x094000ef#32 = some (.base (.JAL .x1 148#21)) := rfl
private theorem decode_jal_52 :
    decodeInstruction 0x0d800fef#32 = some (.base (.JAL .x31 216#21)) := rfl

private def gbvClimbStepM (gd : GoodDigest) (p : ParsedSig) (ri k idx : Nat) (cur : Node) :
    OracleComp HashSpec Node := do
  let L := bgsRoundL ri
  let d := L - 1 - k
  let cap := bgsRoundCap ri d
  let ed := (gd.roundDigits ri).getD d 0
  let sibIdx := idx ^^^ 1
  let eds := sliceChains p (bgsRoundEdgeOff ri) L
  let gCur ← bgsGuardChainM gd.posNat ri (gd.owner ri) d idx 0 cap cur
  let gSib ← bgsGuardChainM gd.posNat ri (gd.owner ri) d sibIdx (cap - ed) ed (eds.getD d 0)
  let pIdx := idx / 2
  let left := if idx % 2 = 0 then gCur else gSib
  let right := if idx % 2 = 0 then gSib else gCur
  let ans ← hQuery (wireBgsNode gd.posNat ri (gd.owner ri) d pIdx left right)
  pure (if ri = 0 ∧ d = 0 then merkleNodeOf ans else chainNodeOf ans)

private theorem bgsVerifyOwnerClimbM_step_eq (gd : GoodDigest) (p : ParsedSig)
    (ri k rem idx : Nat) (cur : Node) :
    bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
      (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri) (rem + 1) k idx cur =
    gbvClimbStepM gd p ri k idx cur >>= fun nxt =>
      bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
        (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri) rem (k + 1) (idx / 2) nxt := by
  simp only [bgsVerifyOwnerClimbM, gbvClimbStepM, bind_assoc, pure_bind]

/-- Single iteration of `bv_climb_loop` (`[38..54]`). -/
theorem gbv_climb_step_spec {image : Image} {base sp' : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hrc : CodeAt image (base - 0xc58#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0xca8#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xd0c#64) CODE_hout_node_c1)
    (hhnm : CodeAt image (base - 0xcdc#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (hsp'8 : sp'.toNat % 8 = 0) (hsp'Lo : 0x50000 - 72 ≤ sp'.toNat) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (gd : GoodDigest) (p : ParsedSig) (ri k idx : Nat) (cur : Node)
    (hri : ri < 12) (hk : k < bgsRoundL ri) (hidx : idx < 16)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p)
    (hdigs : ∀ i < bgsRoundL ri, s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) =
      BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 38))
    (hx2 : s.getReg .x2 = sp')
    (hmeta : s.getMem (sp' + 40#64) = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri))
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ri)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 idx)
    (hx18 : s.getReg .x18 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (bgsRoundL ri - 1 - k))
    (ha0 : s.getReg .x10 = nodeLo0 cur)
    (ha1 : s.getReg .x11 = nodeLo1 cur)
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit cur)) :
    let d := bgsRoundL ri - 1 - k
    let cap := bgsRoundCap ri d
    let ed := (gd.roundDigits ri).getD d 0
    let ov := if ri = 0 ∧ d = 0 then 146 else 145
    SimRun image s (gbvClimbStepM gd p ri k idx cur) (ov + 19 * (cap + ed + 1))
      (fun t nxt c =>
        t.pc = (if 0 < d then base + BitVec.ofNat 64 (4 * 38) else base + BitVec.ofNat 64 (4 * 55)) ∧
        t.getReg .x9 = BitVec.ofNat 64 (idx / 2) ∧
        (0 < d → t.getReg .x19 = BitVec.ofNat 64 (d - 1)) ∧
        (ri = 0 ∧ d = 0 → t.getReg .x30 = 0#64) ∧
        t.getReg .x10 = nodeLo0 nxt ∧
        t.getReg .x11 = nodeLo1 nxt ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
        CurAt t sp' nxt ∧
        RegsPreserved gbvClimbClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (sp'.toNat + 48, sp'.toNat + 72)] s t ∧
        c.steps ≤ ov + 19 * (cap + ed + 1) ∧
        c.cycles ≤ ov + 151 * (cap + ed + 1) ∧
        c.blocks = cap + ed + 1 ∧ c.calls = cap + ed + 1) := by
  intro d cap ed ov
  have hL4 : bgsRoundL ri ≤ 4 := by unfold bgsRoundL; split_ifs <;> decide
  have hd_lt : d < bgsRoundL ri := by omega
  have hd_m : d < (bgsShapeOf (bgsSh ri)).m := lt_of_lt_of_le hd_lt (bgsRoundL_le_shape_m ri)
  have hcap_eq : (bgsShapeOf (bgsSh ri)).caps ⟨d, hd_m⟩ = cap := bgsRoundCap_eq_shape ri d hd_lt
  have hne11_2 : ¬(ri = 11 ∧ d = 2) := by rintro ⟨rfl, hd2⟩; change d < 2 at hd_lt; omega
  have hedLe : ed ≤ cap := gd_roundDigits_le_cap gd ri d hri hd_lt
  -- Phase 1 (`[38..42]`): Call 1 (`sub_guard_chain` with `a6 = -1`) + `som_store`
  have hsubC1 : CodeAt image (base + BitVec.ofNat 64 (4 * 38)) gbvC1Pre := by
    simpa [gbvC1Pre, sliceCode] using CodeAt.sub hcode 38 3 (by decide)
  have hstC1 := symRun_reloc gbvSymC1Pre gbvIndepC1Pre hsubC1 s hpc
    (by simp [Result.obligs, gbvSymC1Pre.res, Oblig.all])
  set u1 := gbvSymC1Pre.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 41) := by
    simp only [hu1, SymState.toState_pc, gbvSymC1Pre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg1 : RegsPreserved [.x13, .x16, .x17] s u1 := SymState.regsPreserved gbvPresC1Pre s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil gbvMemC1Pre s _
  have hf41 : fetch image u1 = some (.base (.JAL .x1 204#21)) := by
    rw [CodeAt.fetch_at hcode 41 0x0cc000ef#32 gbv_insn_41 u1 hu1pc, decode_jal_41]
  have hst41 := Steps.of_jal_reg hf41
  set u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 204#21) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 92) := by
    rw [hu2]; change u1.pc + signExtend21 204#21 = _
    rw [hu1pc, BitVec.add_assoc]; rfl
  have hu2ra : u2.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 42) := by
    rw [hu2, jal_reg_getReg_eq u1 (by decide), hu1pc,
      show base + BitVec.ofNat 64 (4 * 41) + 4#64 = base + BitVec.ofNat 64 (4 * 42) by
        rw [BitVec.add_assoc]; rfl]
    exact bv_and_not1_of_mod4 (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide)]; omega)
  have hreg2 : RegsPreserved [.x1, .x13, .x16, .x17] s u2 :=
    (hreg1.mono (by decide)).trans
      ((show RegsPreserved [.x1] u1 u2 from fun r hr => by
        rw [hu2, jal_reg_getReg_ne u1 (fun h => hr (by subst h; simp))]).mono (by decide))
      (fun _ h => h) (fun _ h => h)
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [hu2, jal_reg_getMem, hmem1]
  have hro2 : RodataAt u2 := fun off hoff => by simp only [MachineState.getByte, hmem2]; exact hro off hoff
  have hgc1 := gbv_sub_guard_chain_spec hcode hrc hsp'8 hsp'Hi ri d idx (bgsWord1 gd.posNat 0 (gd.owner ri))
    false cur hri hd_m (by omega) none (fun _ h => by cases h) u2 hro2 hu2pc
    (by rw [hreg2 .x2 (by decide), hx2]) (by rw [hmem2, hmeta])
    (by rw [hreg2 .x8 (by decide), hx8]) (by rw [hreg2 .x18 (by decide), hx18])
    (by rw [hreg2 .x19 (by decide), hx19])
    (by rw [hreg2 .x10 (by decide), ha0]) (by rw [hreg2 .x11 (by decide), ha1])
    (by rw [hreg2 .x12 (by decide), ha2])
    (by rw [hu2, jal_reg_getReg_ne u1 (by decide)]; simp [hu1, gbvSymC1Pre.res, RegFile.get, E.eval, BinOp.eval, hx9])
    (by rw [hu2, jal_reg_getReg_ne u1 (by decide)]; simp [hu1, gbvSymC1Pre.res, RegFile.get, E.eval, BinOp.eval])
    (by rw [hu2, jal_reg_getReg_ne u1 (by decide)]; simp [hu1, gbvSymC1Pre.res, RegFile.get, E.eval, BinOp.eval])
  simp only [hcap_eq, Nat.sub_self, Option.getD_none, Option.isNone_none, ↓reduceIte] at hgc1
  rw [chainIdeal_eq_bgsGuardChainM_noStep1 gd.posNat ri (gd.owner ri) d idx hne11_2] at hgc1
  have hpre1 : Steps image s 4 4 u2 :=
    Steps.of_eq (hstC1.trans hst41) (by simp [gbvSymC1Pre.res]) (by simp [gbvSymC1Pre.res])
  unfold gbvClimbStepM
  refine SimRun.bind_to (SimRun.prepend hpre1 hgc1) (k2 := (ov - 44) + 19 * (ed + 1))
    (fun u3 gCur c1 hP1 _ => by
      obtain ⟨c1', ⟨hu3pc, hu3_10, hu3_11, hu3_12, hreg3_2, hmem3_2, hst1, hcyc1, hblk1, hcal1⟩, rfl⟩ := hP1
      rw [hu2ra] at hu3pc
      have hreg3 : RegsPreserved ([.x1] ++ gbvGuardClob) s u3 :=
        (hreg2.mono (by decide)).trans (hreg3_2.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hmem3 : MemEqOutside hashBufRange s u3 := fun a ha => (hmem3_2 a ha).trans (hmem2 a)
      -- `[42]`: jal t6, som_store (`136`)
      have hf42 : fetch image u3 = some (.base (.JAL .x31 376#21)) := by
        rw [CodeAt.fetch_at hcode 42 0x17800fef#32 gbv_insn_42 u3 hu3pc, decode_jal_42]
      have hst42 := Steps.of_jal_reg hf42
      set u4 := (u3.setReg .x31 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 376#21) with hu4
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 136) := by
        rw [hu4]; change u3.pc + signExtend21 376#21 = _
        rw [hu3pc, BitVec.add_assoc]; rfl
      have hu4t6 : u4.getReg .x31 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 43) := by
        rw [hu4, jal_reg_getReg_eq u3 (by decide), hu3pc,
          show base + BitVec.ofNat 64 (4 * 42) + 4#64 = base + BitVec.ofNat 64 (4 * 43) by
            rw [BitVec.add_assoc]; rfl]
        exact bv_and_not1_of_mod4 (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide)]; omega)
      obtain ⟨u5, hstSt, hu5pc, hcur5, hreg5_4, hmem5_4⟩ :=
        gbv_som_store_spec hcode hsp'8 hsp'Hi gCur u4 hu4pc
          (by rw [hu4, jal_reg_getReg_ne u3 (by decide), hreg3 .x2 (by decide), hx2])
          (by rw [hu4, jal_reg_getReg_ne u3 (by decide), hu3_10])
          (by rw [hu4, jal_reg_getReg_ne u3 (by decide), hu3_11])
          (by rw [hu4, jal_reg_getReg_ne u3 (by decide), hu3_12])
      rw [hu4t6] at hu5pc
      have hreg5 : RegsPreserved ([.x1] ++ gbvGuardClob) s u5 := fun r hr => by
        rw [hreg5_4 r, hu4, jal_reg_getReg_ne u3 (fun h => hr (by subst h; decide)), hreg3 r hr]
      have hmem5 : MemEqOutside [(0x1000, 0x1060), (sp'.toNat + 48, sp'.toNat + 72)] s u5 := fun a ha => by
        have ha1 := ha _ List.mem_cons_self
        have ha2 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hmem5_4 a (fun r hr => by simp at hr; subst hr; exact ha2), hu4, jal_reg_getMem,
          hmem3 a (fun r hr => by simp [hashBufRange] at hr; subst hr; exact ha1)]
      -- Phase 2 (`[43..49]`): Call 2 (`sub_guard_ed` on sibling chain)
      have hsubC2 : CodeAt image (base + BitVec.ofNat 64 (4 * 43)) gbvC2Pre := by
        simpa [gbvC2Pre, sliceCode] using CodeAt.sub hcode 43 6 (by decide)
      have hstC2 := symRun_reloc gbvSymC2Pre gbvIndepC2Pre hsubC2 u5 hu5pc
        (by simp [Result.obligs, gbvSymC2Pre.res, Oblig.all])
      set u6 := gbvSymC2Pre.res.st.toState u5 _ with hu6
      have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 49) := by
        simp only [hu6, SymState.toState_pc, gbvSymC2Pre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hreg6_5 : RegsPreserved [.x5, .x13, .x17] u5 u6 := SymState.regsPreserved gbvPresC2Pre u5 _
      have hmem6_5 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil gbvMemC2Pre u5 _
      have hf49 : fetch image u6 = some (.base (.JAL .x1 148#21)) := by
        rw [CodeAt.fetch_at hcode 49 0x094000ef#32 gbv_insn_49 u6 hu6pc, decode_jal_49]
      have hst49 := Steps.of_jal_reg hf49
      set u7 := (u6.setReg .x1 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 148#21) with hu7
      have hu7pc : u7.pc = base + BitVec.ofNat 64 (4 * 86) := by
        rw [hu7]; change u6.pc + signExtend21 148#21 = _
        rw [hu6pc, BitVec.add_assoc]; rfl
      have hu7ra : u7.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 50) := by
        rw [hu7, jal_reg_getReg_eq u6 (by decide), hu6pc,
          show base + BitVec.ofNat 64 (4 * 49) + 4#64 = base + BitVec.ofNat 64 (4 * 50) by
            rw [BitVec.add_assoc]; rfl]
        exact bv_and_not1_of_mod4 (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide)]; omega)
      have hreg7 : RegsPreserved ([.x1] ++ gbvGuardClob) s u7 :=
        (hreg5.trans (hreg6_5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          ((show RegsPreserved [.x1] u6 u7 from fun r hr => by
            rw [hu7, jal_reg_getReg_ne u6 (fun h => hr (by subst h; simp))]).mono (by decide))
          (fun _ h => h) (fun _ h => h)
      have hmem7 : MemEqOutside [(0x1000, 0x1060), (sp'.toNat + 48, sp'.toNat + 72)] s u7 := fun a ha => by
        rw [hu7, jal_reg_getMem, hmem6_5, hmem5 a ha]
      have hro7 : RodataAt u7 := hro.of_memEqOutside hmem7
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> unfold RODATA_LO at hsp'Hi ⊢ <;> omega)
      have hsig7 : SigInMem u7 p := hsig.of_memEqOutside hmem7
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
      have hch_lt : 4 * ri + d < N_CHAINS := by
        unfold bgsRoundL at hd_lt; unfold N_CHAINS; split_ifs at hd_lt <;> omega
      set sibNd := (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)).getD d 0 with hsibNd
      have hsibNd_eq : sibNd = p.chains ⟨4 * ri + d, hch_lt⟩ := sliceChains_bgs_getD p ri d hri hd_lt
      have hndPtr_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + (4 * ri + d)))).toNat =
          0x2000 + 32 * (5 + (4 * ri + d)) := by
        rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl,
          bv_ofNat_toNat_of_lt (by omega)]; omega
      have hmeta7 : u7.getMem (sp' + 40#64) = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri) := by
        rw [sp40_of_memEqOutside hsp'Hi hmem7 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega), hmeta]
      have hdig7 : u7.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)) = BitVec.ofNat 64 ed := by
        rw [hmem7 _ (by
          intro r hr
          have htn : (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)).toNat = 0x1240 + 8 * d := by
            rw [BitVec.toNat_add, show ADDR_BGS_DIGS.toNat = 0x1240 from rfl,
              bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [htn]; simp at hr; rcases hr with rfl | rfl <;> omega),
          hdigs d hd_lt]
      have hgc2 := gbv_sub_guard_ed_spec hcode hrc hsp'8 hsp'Hi
        (nodePtr := ADDR_NARR + BitVec.ofNat 64 (32 * (5 + (4 * ri + d))))
        (by rw [hndPtr_toNat]; omega) (by rw [hndPtr_toNat]; unfold MEMORY_BYTES; omega)
        ri d (idx ^^^ 1) (bgsWord1 gd.posNat 0 (gd.owner ri)) ed false sibNd hri hd_m
        (by have := Nat.xor_lt_two_pow (n := 4) hidx (show 1 < 2 ^ 4 by decide); omega)
        (by rw [hcap_eq]; exact hedLe) u7 hro7 hu7pc
        (by rw [hreg7 .x2 (by decide), hx2]) hmeta7
        (by
          rw [hu7, jal_reg_getReg_ne u6 (by decide)]
          simp only [hu6, SymState.toState_getReg, gbvSymC2Pre.res, RegFile.get, E.eval, BinOp.eval,
            hreg5 .x8 (by decide), hreg5 .x19 (by decide), hx8, hx19,
            show (2#64 : Word).toNat % 64 = 2 from rfl,
            show (5#64 : Word).toNat % 64 = 5 from rfl]
          exact addr_chain_golf ri d hri (by omega))
        (by rw [hreg7 .x8 (by decide), hx8]) (by rw [hreg7 .x18 (by decide), hx18])
        (by rw [hreg7 .x19 (by decide), hx19])
        (by
          rw [hu7, jal_reg_getReg_ne u6 (by decide)]
          simp only [hu6, SymState.toState_getReg, gbvSymC2Pre.res, RegFile.get, E.eval, BinOp.eval,
            hreg5 .x9 (by decide), hx9]
          exact bv_ofNat_xor1 idx (by omega))
        (by rw [hu7, jal_reg_getReg_ne u6 (by decide)]; simp [hu6, gbvSymC2Pre.res, RegFile.get, E.eval, BinOp.eval])
        (by rw [hsibNd_eq]; exact (hsig7.chains ⟨4 * ri + d, hch_lt⟩).1)
        (by rw [hsibNd_eq]; exact (hsig7.chains ⟨4 * ri + d, hch_lt⟩).2.1)
        (by rw [hsibNd_eq]; exact (hsig7.chains ⟨4 * ri + d, hch_lt⟩).2.2)
        hdig7
      simp only [hcap_eq] at hgc2
      rw [chainIdeal_eq_bgsGuardChainM_noStep1 gd.posNat ri (gd.owner ri) d (idx ^^^ 1) hne11_2] at hgc2
      have hpre2 : Steps image u3 12 12 u7 :=
        Steps.of_eq (hst42.trans (hstSt.trans (hstC2.trans hst49)))
          (by simp [gbvSymC2Pre.res]) (by simp [gbvSymC2Pre.res])
      refine SimRun.bind_to (SimRun.prepend hpre2 hgc2)
        (k2 := if ri = 0 ∧ d = 0 then 64 else 63)
        (fun u8 gSib c2 hP2 _ => by
          obtain ⟨c2', ⟨hu8pc, hu8_10, hu8_11, hu8_12, hreg8_7, hmem8_7, hst2, hcyc2, hblk2, hcal2⟩, rfl⟩ := hP2
          rw [hu7ra] at hu8pc
          have hreg8 : RegsPreserved ([.x1] ++ gbvGuardClob) s u8 :=
            hreg7.trans (hreg8_7.mono (by decide)) (fun _ h => h) (fun _ h => h)
          have hmem8 : MemEqOutside [(0x1000, 0x1060), (sp'.toNat + 48, sp'.toNat + 72)] s u8 :=
            hmem7.trans (fun a ha => hmem8_7 a (fun rng hr => by
              simp only [hashBufRange, List.mem_singleton] at hr; rw [hr]; exact ha _ List.mem_cons_self))
          have hcur7 : CurAt u7 sp' gCur :=
            ⟨by rw [hu7, jal_reg_getMem, hmem6_5]; exact hcur5.1,
             by rw [hu7, jal_reg_getMem, hmem6_5]; exact hcur5.2.1,
             by rw [hu7, jal_reg_getMem, hmem6_5]; exact hcur5.2.2⟩
          have hcur8 : CurAt u8 sp' gCur :=
            curAt_of_memEqOutside hsp'Hi hcur7 hmem8_7
              (by intro r hr; simp [hashBufRange] at hr; subst hr; omega)
          -- Phase 3 (`[50..54]`): merge prep + `sub_order_merge` + `bv_climb_dec`
          have hsubCM : CodeAt image (base + BitVec.ofNat 64 (4 * 50)) gbvCMPre := by
            simpa [gbvCMPre, sliceCode] using CodeAt.sub hcode 50 2 (by decide)
          have hstCM := symRun_reloc gbvSymCMPre gbvIndepCMPre hsubCM u8 hu8pc
            (by simp [Result.obligs, gbvSymCMPre.res, Oblig.all])
          set u9 := gbvSymCMPre.res.st.toState u8 _ with hu9
          have hu9pc : u9.pc = base + BitVec.ofNat 64 (4 * 52) := by
            simp only [hu9, SymState.toState_pc, gbvSymCMPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
          have hreg9_8 : RegsPreserved [.x29, .x30] u8 u9 := SymState.regsPreserved gbvPresCMPre u8 _
          have hmem9_8 : ∀ a, u9.getMem a = u8.getMem a := SymState.memEq_of_nil gbvMemCMPre u8 _
          have hf52 : fetch image u9 = some (.base (.JAL .x31 216#21)) := by
            rw [CodeAt.fetch_at hcode 52 0x0d800fef#32 gbv_insn_52 u9 hu9pc, decode_jal_52]
          have hst52 := Steps.of_jal_reg hf52
          set u10 := (u9.setReg .x31 (u9.pc + 4#64)).setPC (u9.pc + signExtend21 216#21) with hu10
          have hu10pc : u10.pc = base + BitVec.ofNat 64 (4 * 106) := by
            rw [hu10]; change u9.pc + signExtend21 216#21 = _
            rw [hu9pc, BitVec.add_assoc]; rfl
          have hu10t6 : u10.getReg .x31 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 53) := by
            rw [hu10, jal_reg_getReg_eq u9 (by decide), hu9pc,
              show base + BitVec.ofNat 64 (4 * 52) + 4#64 = base + BitVec.ofNat 64 (4 * 53) by
                rw [BitVec.add_assoc]; rfl]
            exact bv_and_not1_of_mod4 (by rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by decide)]; omega)
          have hreg10 : RegsPreserved ([.x1] ++ gbvGuardClob) s u10 :=
            (hreg8.trans (hreg9_8.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
              ((show RegsPreserved [.x31] u9 u10 from fun r hr => by
                rw [hu10, jal_reg_getReg_ne u9 (fun h => hr (by subst h; simp))]).mono (by decide))
              (fun _ h => h) (fun _ h => h)
          have hmem10_8 : ∀ a, u10.getMem a = u8.getMem a := fun a => by rw [hu10, jal_reg_getMem, hmem9_8]
          have hu10_30 : u10.getReg .x30 = (BitVec.ofNat 64 ri ||| BitVec.ofNat 64 d) := by
            rw [hu10, jal_reg_getReg_ne u9 (by decide)]
            simp [hu9, gbvSymCMPre.res, RegFile.get, E.eval, BinOp.eval,
              hreg8 .x8 (by decide), hreg8 .x19 (by decide), hx8, hx19]; rfl
          have hu10_30_eq : (u10.getReg .x30 == 0#64) = !(decide (¬(ri = 0 ∧ d = 0))) := by
            rw [hu10_30, bv_or_eq_zero_iff ri d (by omega) (by omega)]
            by_cases h00 : ri = 0 ∧ d = 0 <;> simp [h00]
          have hsom := gbv_sub_order_merge_spec hcode hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Hi
            KIND_BGS_NODE ri idx d (bgsWord1 gd.posNat 0 (gd.owner ri)) (decide (¬(ri = 0 ∧ d = 0)))
            gSib gCur (by decide) (by decide) (by omega) (by omega) (by omega) u10 hu10pc
            (by rw [hreg10 .x2 (by decide), hx2])
            (by exact ⟨(hmem10_8 _).trans hcur8.1, (hmem10_8 _).trans hcur8.2.1, (hmem10_8 _).trans hcur8.2.2⟩)
            (by rw [hreg10 .x8 (by decide), hx8]) (by rw [hreg10 .x9 (by decide), hx9])
            (by rw [hreg10 .x18 (by decide), hx18]) (by rw [hreg10 .x19 (by decide), hx19])
            (by rw [hu10, jal_reg_getReg_ne u9 (by decide)]; simp [hu9, gbvSymCMPre.res, RegFile.get, E.eval, KIND_BGS_NODE])
            hu10_30_eq
            (by rw [hu10, jal_reg_getReg_ne u9 (by decide), hreg9_8 .x10 (by decide), hu8_10])
            (by rw [hu10, jal_reg_getReg_ne u9 (by decide), hreg9_8 .x11 (by decide), hu8_11])
            (by rw [hu10, jal_reg_getReg_ne u9 (by decide), hreg9_8 .x12 (by decide), hu8_12])
          have hcompM : (do
              let ans ← hQuery (wireBgsNode gd.posNat ri (gd.owner ri) d (idx / 2)
                (if idx % 2 = 0 then gCur else gSib) (if idx % 2 = 0 then gSib else gCur))
              pure (if ri = 0 ∧ d = 0 then merkleNodeOf ans else chainNodeOf ans)) =
              ((do
              let ans ← hQuery (wireCircuit 1 le_rfl KIND_BGS_NODE ri (bgsWord1 gd.posNat 0 (gd.owner ri))
                (idx / 2) d 0 [if idx % 2 = 0 then gCur else gSib, if idx % 2 = 0 then gSib else gCur])
              pure (if decide (¬(ri = 0 ∧ d = 0)) then chainNodeOf ans else merkleNodeOf ans)) >>= pure) := by
            rw [bind_pure]; congr 1; funext ans; by_cases h00 : ri = 0 ∧ d = 0 <;> simp [h00]
          rw [hcompM]
          have hpre3 : Steps image u8 3 3 u10 :=
            Steps.of_eq (hstCM.trans hst52) (by simp [gbvSymCMPre.res]) (by simp [gbvSymCMPre.res])
          refine SimRun.bind_to (SimRun.prepend hpre3 hsom) (k2 := 2)
            (fun u11 nxt c3 hP3 _ => by
              obtain ⟨c3', ⟨hu11pc, hu11_9, hu11_10, hu11_11, hu11_12, hcur11, hreg11_10, hmem11_10,
                hst3, hcyc3, hblk3, hcal3⟩, rfl⟩ := hP3
              rw [hu10t6] at hu11pc
              -- `[53..54]`: addi s3, s3, -1; bge s3, zero, -> 38
              have hsubDec : CodeAt image (base + BitVec.ofNat 64 (4 * 53)) gbvCDec := by
                simpa [gbvCDec, sliceCode] using CodeAt.sub hcode 53 2 (by decide)
              have hstDec := symRun_reloc gbvSymCDec gbvIndepCDec hsubDec u11 hu11pc
                (by simp [Result.obligs, gbvSymCDec.res, Oblig.all])
              set t := gbvSymCDec.res.st.toState u11 _ with ht
              have hregT : RegsPreserved [.x19] u11 t := SymState.regsPreserved gbvPresCDec u11 _
              have hmemT : ∀ a, t.getMem a = u11.getMem a := SymState.memEq_of_nil gbvMemCDec u11 _
              have hx19d : s.getReg .x19 = BitVec.ofNat 64 d := hx19
              have ht19_val : t.getReg .x19 = BitVec.ofNat 64 d + 18446744073709551615#64 := by
                simp [ht, gbvSymCDec.res, RegFile.get, E.eval, BinOp.eval,
                  hreg11_10 .x19 (by decide), hreg10 .x19 (by decide), hx19d]
              have htpc : t.pc = if 0 < d then base + BitVec.ofNat 64 (4 * 38) else base + BitVec.ofNat 64 (4 * 55) := by
                by_cases hd0 : 0 < d
                · have hdm1 : BitVec.ofNat 64 d + 18446744073709551615#64 = BitVec.ofNat 64 (d - 1) := by
                    rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
                      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
                      bv_ofNat_toNat_of_lt (by omega)]
                  simp only [hd0, ↓reduceIte, ht, SymState.toState_pc, gbvSymCDec.res, E.eval, BinOp.eval,
                    CmpOp.eval, hreg11_10 .x19 (by decide), hreg10 .x19 (by decide), hx19d, hdm1,
                    bv_lt_zero_of_nat (d - 1) (by omega), Bool.not_false]
                  exact bv_reloc_off base _ _ _ rfl
                · have hdeq : d = 0 := by omega
                  simp only [hd0, ↓reduceIte, ht, SymState.toState_pc, gbvSymCDec.res, E.eval, BinOp.eval,
                    CmpOp.eval, hreg11_10 .x19 (by decide), hreg10 .x19 (by decide), hx19d, hdeq,
                    show (BitVec.ofNat 64 0 + 18446744073709551615#64 : Word) = 0xffffffffffffffff#64 by decide,
                    bv_neg1_slt_zero, Bool.not_true, Bool.false_eq_true]
                  exact bv_reloc_off base _ _ _ rfl
              have hstDec2 : Steps image u11 2 2 t :=
                Steps.of_eq hstDec (by simp [gbvSymCDec.res]) (by simp [gbvSymCDec.res])
              refine (SimRun.of_steps_val nxt hstDec2).conseq le_rfl ?_
              rintro t' nxt' c4 ⟨rfl, rfl, rfl⟩ _
              refine ⟨htpc, by rw [hregT .x9 (by decide), hu11_9],
                fun hd0 => by
                  rw [ht19_val, show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
                    bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
                    bv_ofNat_toNat_of_lt (by omega)],
                fun ⟨hri0, hd0⟩ => by
                  rw [hregT .x30 (by decide), hreg11_10 .x30 (by decide), hu10_30, hri0, hd0]; rfl,
                by rw [hregT .x10 (by decide), hu11_10],
                by rw [hregT .x11 (by decide), hu11_11],
                by rw [hregT .x12 (by decide), hu11_12],
                ⟨(hmemT _).trans hcur11.1, (hmemT _).trans hcur11.2.1, (hmemT _).trans hcur11.2.2⟩,
                ((hreg10.mono (by decide)).trans (hreg11_10.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
                  (hregT.mono (by decide)) (fun _ h => h) (fun _ h => h),
                hmem8.trans (fun a ha => by rw [hmemT a, hmem11_10 a ha, hmem10_8 a]),
                ?_, ?_, ?_, ?_⟩
              · simp only [ExecCost.add, ov] at hst1 hst2 hst3 ⊢
                by_cases h00 : ri = 0 ∧ d = 0 <;> simp only [h00, and_self, not_true_eq_false, not_false_eq_true,
                  decide_false, decide_true, Bool.false_eq_true, ↓reduceIte] at hst3 ⊢ <;> omega
              · simp only [ExecCost.add, ov] at hcyc1 hcyc2 hcyc3 ⊢
                by_cases h00 : ri = 0 ∧ d = 0 <;> simp only [h00, and_self, not_true_eq_false, not_false_eq_true,
                  decide_false, decide_true, Bool.false_eq_true, ↓reduceIte] at hcyc3 ⊢ <;> omega
              · simp only [ExecCost.add, hblk1, hblk2, hblk3]; omega
              · simp only [ExecCost.add, hcal1, hcal2, hcal3]; omega)
            (by by_cases h00 : ri = 0 ∧ d = 0 <;> simp [h00])
        ) (by by_cases h00 : ri = 0 ∧ d = 0 <;> simp only [ov, h00, and_self, ↓reduceIte] <;> omega)
    ) (by by_cases h00 : ri = 0 ∧ d = 0 <;> simp only [ov, h00, and_self, ↓reduceIte] <;> omega)

/-- Full `bv_climb_loop` (`[38..54]`) for `rem + 1` iterations (`d = rem` down to `0`). -/
theorem gbv_climb_loop_spec {image : Image} {base sp' : Word}
    (hcode : CodeAt image base CODE_golf_bgs_verify)
    (hrc : CodeAt image (base - 0xc58#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0xca8#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xd0c#64) CODE_hout_node_c1)
    (hhnm : CodeAt image (base - 0xcdc#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (hsp'8 : sp'.toNat % 8 = 0) (hsp'Lo : 0x50000 - 72 ≤ sp'.toNat) (hsp'Hi : sp'.toNat + 72 ≤ RODATA_LO)
    (gd : GoodDigest) (p : ParsedSig) (ri : Nat) (hri : ri < 12) :
    ∀ rem k idx (cur : Node), k + (rem + 1) = bgsRoundL ri → idx < 16 → ∀ (s : MachineState),
      RodataAt s → SigInMem s p →
      (∀ i < bgsRoundL ri, s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) =
        BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0)) →
      s.pc = base + BitVec.ofNat 64 (4 * 38) →
      s.getReg .x2 = sp' →
      s.getMem (sp' + 40#64) = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri) →
      s.getReg .x8 = BitVec.ofNat 64 ri →
      s.getReg .x9 = BitVec.ofNat 64 idx →
      s.getReg .x18 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)) →
      s.getReg .x19 = BitVec.ofNat 64 rem →
      s.getReg .x10 = nodeLo0 cur →
      s.getReg .x11 = nodeLo1 cur →
      s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit cur) →
      let blkSum := ∑ j ∈ Finset.range (rem + 1),
        (bgsRoundCap ri (bgsRoundL ri - 1 - (k + j)) +
          (gd.roundDigits ri).getD (bgsRoundL ri - 1 - (k + j)) 0 + 1)
      let ov := 145 * (rem + 1) + (if ri = 0 then 1 else 0)
      SimRun image s
        (bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
          (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri) (rem + 1) k idx cur)
        (ov + 19 * blkSum)
        (fun t res c =>
          t.pc = base + BitVec.ofNat 64 (4 * 55) ∧
          (ri = 0 → t.getReg .x30 = 0#64) ∧
          t.getReg .x10 = nodeLo0 res ∧
          t.getReg .x11 = nodeLo1 res ∧
          t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit res) ∧
          CurAt t sp' res ∧
          RegsPreserved gbvClimbClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (sp'.toNat + 48, sp'.toNat + 72)] s t ∧
          c.steps ≤ ov + 19 * blkSum ∧
          c.cycles ≤ ov + 151 * blkSum ∧
          c.blocks = blkSum ∧ c.calls = blkSum) := by
  intro rem; induction rem with
  | zero =>
    intro k idx cur hk hidx s hro hsig hdigs hpc hx2 hmeta hx8 hx9 hx18 hx19 ha0 ha1 ha2
    have hd0 : bgsRoundL ri - 1 - k = 0 := by omega
    have hstep := gbv_climb_step_spec hcode hrc hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Lo hsp'Hi
      gd p ri k idx cur hri (by omega) hidx s hro hsig hdigs hpc hx2 hmeta hx8 hx9 hx18
      (by rw [hd0]; exact hx19) ha0 ha1 ha2
    have hcomp : bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
        (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri) 1 k idx cur =
        gbvClimbStepM gd p ri k idx cur := by
      rw [bgsVerifyOwnerClimbM_step_eq gd p ri k 0 idx cur]
      simp [bgsVerifyOwnerClimbM]
    rw [hcomp]
    have hsum1 : ∑ j ∈ Finset.range 1,
        (bgsRoundCap ri (bgsRoundL ri - 1 - (k + j)) + (gd.roundDigits ri).getD (bgsRoundL ri - 1 - (k + j)) 0 + 1) =
        bgsRoundCap ri (bgsRoundL ri - 1 - k) + (gd.roundDigits ri).getD (bgsRoundL ri - 1 - k) 0 + 1 := by
      simp
    refine hstep.conseq (by
      rw [hsum1]; simp only [hd0, and_true]
      by_cases h0 : ri = 0 <;> simp [h0]) ?_
    rintro t res c ⟨htpc, _, _, ht30, ht10, ht11, ht12, hcurT, hreg, hmem, hst, hcyc, hblk, hcal⟩ _
    simp only [hd0, lt_irrefl, ↓reduceIte, and_true] at htpc ht30 hst hcyc hblk hcal
    refine ⟨htpc, ht30, ht10, ht11, ht12, hcurT, hreg, hmem, ?_, ?_, ?_, ?_⟩
    all_goals
      rw [hsum1]; simp only [hd0]
      by_cases h0 : ri = 0
      · subst h0; simp only [↓reduceIte] at hst hcyc ⊢; omega
      · simp only [h0, ↓reduceIte] at hst hcyc ⊢; omega
  | succ rem ih =>
    intro k idx cur hk hidx s hro hsig hdigs hpc hx2 hmeta hx8 hx9 hx18 hx19 ha0 ha1 ha2
    have hdeq : bgsRoundL ri - 1 - k = rem + 1 := by omega
    have hstep := gbv_climb_step_spec hcode hrc hhmm hhnc1 hhnm hbase4 hsp'8 hsp'Lo hsp'Hi
      gd p ri k idx cur hri (by omega) hidx s hro hsig hdigs hpc hx2 hmeta hx8 hx9 hx18
      (by rw [hdeq]; exact hx19) ha0 ha1 ha2
    rw [bgsVerifyOwnerClimbM_step_eq gd p ri k (rem + 1) idx cur]
    have hblkSum := bgs_climb_blocks_sum ri (gd.roundDigits ri) (bgsRoundL ri) (rem + 1) k
    set blk1 := bgsRoundCap ri (bgsRoundL ri - 1 - k) + (gd.roundDigits ri).getD (bgsRoundL ri - 1 - k) 0 + 1
    set blkRest := ∑ j ∈ Finset.range (rem + 1),
      (bgsRoundCap ri (bgsRoundL ri - 1 - ((k + 1) + j)) +
        (gd.roundDigits ri).getD (bgsRoundL ri - 1 - ((k + 1) + j)) 0 + 1)
    set ovRest := 145 * (rem + 1) + (if ri = 0 then 1 else 0)
    refine SimRun.bind_to hstep (k2 := ovRest + 19 * blkRest)
      (fun u nxt c1 hP1 _ => by
        obtain ⟨hupc, hu9, hu19, _, hu10, hu11, hu12, _, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩ := hP1
        have hpos : 0 < bgsRoundL ri - 1 - k := by omega
        rw [if_pos hpos] at hupc
        have hu19' : u.getReg .x19 = BitVec.ofNat 64 rem := by
          have := hu19 hpos; rwa [hdeq, Nat.add_sub_cancel] at this
        have hroU : RodataAt u := hro.of_memEqOutside hmem1
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> unfold RODATA_LO at hsp'Hi ⊢ <;> omega)
        have hsigU : SigInMem u p := hsig.of_memEqOutside hmem1
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
        have hdigsU : ∀ i < bgsRoundL ri, u.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) =
            BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0) := fun i hi => by
          have hL4 : bgsRoundL ri ≤ 4 := by unfold bgsRoundL; split_ifs <;> decide
          have htn : (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1240 + 8 * i := by
            rw [BitVec.toNat_add, show ADDR_BGS_DIGS.toNat = 0x1240 from rfl,
              bv_ofNat_toNat_of_lt (by omega)]; omega
          rw [hmem1 _ (by intro r hr; rw [htn]; simp at hr; rcases hr with rfl | rfl <;> omega)]
          exact hdigs i hi
        have hmetaU : u.getMem (sp' + 40#64) = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri) := by
          rw [sp40_of_memEqOutside hsp'Hi hmem1 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega), hmeta]
        have htail := ih (k + 1) (idx / 2) nxt (by omega) (by omega) u hroU hsigU hdigsU hupc
          (by rw [hreg1 .x2 (by decide), hx2]) hmetaU
          (by rw [hreg1 .x8 (by decide), hx8]) hu9
          (by rw [hreg1 .x18 (by decide), hx18]) hu19' hu10 hu11 hu12
        refine htail.conseq le_rfl ?_
        rintro t res c2 ⟨htpc, ht30, ht10, ht11, ht12, hcurT, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩ _
        have hnot0 : ¬(ri = 0 ∧ bgsRoundL ri - 1 - k = 0) := by omega
        simp only [hnot0, ↓reduceIte] at hst1 hcyc1
        refine ⟨htpc, ht30, ht10, ht11, ht12, hcurT,
          hreg1.trans hreg2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
        all_goals (simp only [ExecCost.add, hblkSum]; dsimp only [blk1, blkRest, ovRest] at *; omega))
      (by
        have hnot0 : ¬(ri = 0 ∧ bgsRoundL ri - 1 - k = 0) := by omega
        simp only [hnot0, ↓reduceIte, hblkSum]
        dsimp only [blk1, blkRest, ovRest]; omega)

end ShrincsGolfCandidate.M167_2832.Machine.GolfBgsVerifyParts
