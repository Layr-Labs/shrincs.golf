import ShrincsGolfCandidate.M167_2832.Machine.L3HeapLevels
import ShrincsGolfCandidate.M167_2832.Machine.SgMilli

/-!
# `M167_2832` Upfront L3 Merkle Heap Proof (`L3HeapProof.lean`)

`build_l3_heap` (57 words + `nop` padding) is only called by sign with `computeRoot = false`:
- `0..1`: `addi sp, sp, -64 ; jal t0, SAVE + 24` (shared millicode, `ra, s0 .. s5`);
- `2..6`: `s1 = 0, s2 = 512, s3 = 422, s4 = 0x50000, s5 = 0x54000`;
- `7..22`: leaf loop (`L3HeapLeaves`), `23..54`: level reduction (`L3HeapLevels`);
- `55..56`: `li t0, 64 ; j REST + 24`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.L3HeapProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtPadLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgMilli

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

open ShrincsGolfCandidate.M167_2832.Machine.L3HeapLeaves
open ShrincsGolfCandidate.M167_2832.Machine.L3HeapLevels
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv

private def bl3Init     : List (BitVec 32) := (CODE_build_l3_heap.drop 2).take 5
private def bl3LvlInit2 : List (BitVec 32) := (CODE_build_l3_heap.drop 23).take 2

shrincs_block bl3InitSym     := symRun {} bl3Init     0x1000#64 8
shrincs_block bl3LvlInit2Sym := symRun {} bl3LvlInit2 0x1000#64 5

private theorem bl3IndepInit     : allPcIndep bl3Init     = true := rfl
private theorem bl3IndepLvlInit2 : allPcIndep bl3LvlInit2 = true := rfl

private theorem bl3PresInit     : regFilePreserved [.x9, .x18, .x19, .x20, .x21] bl3InitSym.res.st.regs = true := rfl
private theorem bl3PresLvlInit2 : regFilePreserved [.x9, .x18] bl3LvlInit2Sym.res.st.regs = true := rfl

private theorem bl3MemInit     : bl3InitSym.res.st.mem     = [] := rfl
private theorem bl3MemLvlInit2 : bl3LvlInit2Sym.res.st.mem = [] := rfl

/-! ### Top-Level `buildL3Heap_spec` (`computeRoot = false`, the only call) -/

theorem buildL3Heap_spec {image : Image} {baseHnm : Word}
    (hc : HtLeafCode image baseHnm)
    (skSeed : BitVec 128)
    (sp : Word) (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100100 ≤ sp.toNat) (hspHi : sp.toNat + 40 ≤ 0x1000000)
    (s : MachineState)
    (hpc : s.pc = baseHnm + 0x464#64)
    (hsp : s.getReg .x2 = sp)
    (hsk : SkSeedInMem s skSeed) :
    SimRun image s (buildL3HeapM skSeed false) BL3_MAX_STEPS
      (fun t res c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        (L3HeapInMem t res.1 ∧ L3HeapInMerkle res.1) ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside (bl3Range sp) s t ∧
        c.steps ≤ BL3_MAX_STEPS ∧
        c.cycles ≤ BL3_MAX_CYCLES ∧
        c.blocks = 394954 ∧
        c.calls = 392394) := by
  have hspHi' : sp.toNat ≤ 0x1000000 := by omega
  set base := baseHnm + 0x464#64 with hbase
  have hcode : CodeAt image base CODE_build_l3_heap := hc.bl3
  have hm : CodeAt image (baseHnm + 0x1c48#64) CODE_milli := hc.milli
  have hsp64 : sp + signExtend12 0xfc0#12 = BitVec.ofNat 64 (sp.toNat - 64) := by
    rw [show signExtend12 0xfc0#12 = 0xffffffffffffffc0#64 from by decide]
    exact bv_add_neg_const sp _ 64 hspHi' (by omega) (by decide)
  have hsp64n : (BitVec.ofNat 64 (sp.toNat - 64)).toNat = sp.toNat - 64 := bv_ofNat_toNat_of_lt (by omega)
  have hsp64_back : BitVec.ofNat 64 (sp.toNat - 64) + signExtend12 0x040#12 = sp := by
    rw [show signExtend12 0x040#12 = BitVec.ofNat 64 64 from by decide, bv_ofNat_add,
      show sp.toNat - 64 + 64 = sp.toNat by omega]
    exact BitVec.eq_of_toNat_eq (bv_ofNat_toNat_of_lt sp.isLt)
  have hslotN : ∀ i, 6 ≤ i → i < 13 →
      (BitVec.ofNat 64 (sp.toNat - 64) + BitVec.ofNat 64 (96 - 8 * i)).toNat = sp.toNat - 64 + (96 - 8 * i) :=
    fun i _ _ => by rw [milli_slot_toNat _ _ (by rw [hsp64n]; omega), hsp64n]
  -- 1. Prologue `0..1` (`addi sp, sp, -64 ; jal t0, SAVE + 24`, 10 steps)
  obtain ⟨s1, hst1, hs1pc, hs1sp, _, hs1r, hs1slot, hs1m⟩ :=
    milli_pro hm hcode 6 (by decide) 0xfc0#12 0x17f8#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
      (by rw [hbase, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (baseHnm + ·) (by decide))
      s hpc (by rw [hsp, hsp64, hsp64n]; omega) (by rw [hsp, hsp64, hsp64n]; rw [show MEMORY_BYTES = 0x1000000 from rfl]; omega)
  rw [hsp, hsp64] at hs1sp hs1slot hs1m
  -- 2. Init `2..6` (5 steps)
  have hsubIn : CodeAt image (base + BitVec.ofNat 64 (4 * 2)) bl3Init := by
    simpa [bl3Init] using CodeAt.sub hcode 2 5 (by decide)
  have hstIn := symRun_reloc bl3InitSym bl3IndepInit hsubIn s1 hs1pc
    (by dsimp only [Result.obligs, bl3InitSym.res, Oblig.all])
  set u0 := bl3InitSym.res.st.toState s1 (bl3InitSym.res.pc.eval s1 + ((base + BitVec.ofNat 64 (4 * 2)) - 0x1000#64)) with hu0
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 7) := by
    rw [hu0, SymState.toState_pc]; dsimp only [bl3InitSym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregIn : RegsPreserved [.x9, .x18, .x19, .x20, .x21] s1 u0 := SymState.regsPreserved bl3PresInit s1 _
  have hmemIn : ∀ a, u0.getMem a = s1.getMem a := SymState.memEq_of_nil bl3MemInit s1 _
  have hu0_20 : u0.getReg .x20 = ADDR_L3_HEAP := by rw [hu0, SymState.toState_getReg]; rfl
  have hu0_sp : u0.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 64) := by rw [hregIn .x2 (by decide), hs1sp]
  have hsk0 : SkSeedInMem u0 skSeed := by
    have hnot : ∀ a : Word, a.toNat < 0x100 → ∀ i, 6 ≤ i → i < 13 →
        a ≠ BitVec.ofNat 64 (sp.toNat - 64) + BitVec.ofNat 64 (96 - 8 * i) :=
      fun a ha i hi hi' heq => by have h := congrArg BitVec.toNat heq; rw [hslotN i hi hi'] at h; omega
    exact ⟨by rw [hmemIn, hs1m _ (hnot 0x10#64 (by decide))]; exact hsk.1,
           by rw [hmemIn, hs1m _ (hnot 0x18#64 (by decide))]; exact hsk.2⟩
  -- 3. Leaf loop (`512` leaves)
  have hleaves := bl3LeafLoop_spec hc skSeed sp hsp8 hspLo hspHi' 511 [] u0 le_rfl rfl hu0pc hu0_sp
    (by rw [hu0, SymState.toState_getReg]; rfl)
    (by rw [hu0, SymState.toState_getReg]; rfl)
    (by rw [hu0, SymState.toState_getReg]; rfl)
    (by rw [hu0, SymState.toState_getReg]; rfl)
    hsk0
    (fun j hj => by omega)
  have hrun1 := SimRun.steps_then (hst1.trans hstIn) hleaves
  -- 4. Bind `lvl0` -> `23..24` -> `bl3LvlLoop` -> epilogue `55..56`
  unfold buildL3HeapM
  have hbind1 := hrun1.bind
    (ideal₂ := fun lvl0 => do
      let lvls ← buildL3LevelsM 8 0 lvl0 [lvl0]
      let hp : L3Heap := ⟨lvls⟩
      if false then do
        let pk ← htNodeHashM 3 0 0 8 hp.topLeft hp.topRight
        pure (hp, some pk)
      else pure (hp, none))
    (m₂ := 510 * 80 + 90)
    (P₂ := fun u1 _ _ t res c2 =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (L3HeapInMem t res.1 ∧ L3HeapInMerkle res.1) ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x50000, 0x50000 + 32 * 512)] u1 t ∧
      c2.steps ≤ 510 * 80 + 90 ∧
      c2.cycles ≤ 510 * (81 + 2 * ORACLE_QUERY_RISCV_CYCLES) + 90 + ORACLE_QUERY_RISCV_CYCLES ∧
      c2.blocks = 1020 ∧
      c2.calls = 1020)
    (fun u1 lvl0 _ hP1 _ => by
      obtain ⟨c1', ⟨hu1pc, hlvl0L, hlvl0M, hreg1, hmem1, _, _, _, _⟩, _, rfl⟩ := hP1
      -- `bl3LvlInit2` (`23..24`, lands at `25` = `bl3_lvl_loop`)
      have hsubLI2 : CodeAt image (base + BitVec.ofNat 64 (4 * 23)) bl3LvlInit2 := by
        simpa [bl3LvlInit2] using CodeAt.sub hcode 23 2 (by decide)
      have hstLI0 := symRun_reloc bl3LvlInit2Sym bl3IndepLvlInit2 hsubLI2 u1 hu1pc
        (by dsimp only [Result.obligs, bl3LvlInit2Sym.res, Oblig.all])
      set u2 := bl3LvlInit2Sym.res.st.toState u1 (bl3LvlInit2Sym.res.pc.eval u1 + ((base + BitVec.ofNat 64 (4 * 23)) - 0x1000#64)) with hu2
      have hstLI : Steps image u1 2 2 u2 := Steps.of_eq hstLI0 rfl rfl
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 25) := by
        rw [hu2, SymState.toState_pc]; dsimp only [bl3LvlInit2Sym.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hu2_9 : u2.getReg .x9 = 0#64 := by rw [hu2, SymState.toState_getReg]; rfl
      have hu2_18 : u2.getReg .x18 = 256#64 := by rw [hu2, SymState.toState_getReg]; rfl
      have hregLI : RegsPreserved [.x9, .x18] u1 u2 := SymState.regsPreserved bl3PresLvlInit2 u1 _
      have hmemLI : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil bl3MemLvlInit2 u1 _
      have hlvls := bl3LvlLoop_spec hc 7 0 lvl0 [lvl0] u2 rfl (by simpa using hlvl0L) rfl hu2pc
        hu2_9 hu2_18 (by rw [hregLI .x20 (by decide), hreg1 .x20 (by decide), hu0_20])
        (fun j hj => by
          have h0 := (hlvl0M j hj).1
          exact ⟨(hmemLI _).trans h0.1, (hmemLI _).trans h0.2.1, (hmemLI _).trans h0.2.2⟩)
        (fun k hk => by
          have hk0 : k = 0 := by omega
          subst hk0
          exact ⟨by simpa using hlvl0L, fun j hj => by
            have h0 := (hlvl0M j hj).1
            exact ⟨⟨(hmemLI _).trans h0.1, (hmemLI _).trans h0.2.1, (hmemLI _).trans h0.2.2⟩, (hlvl0M j hj).2⟩⟩)
      have hrun2 := SimRun.steps_then hstLI hlvls
      -- Bind `lvls` -> epilogue (`55..56` + shared restore)
      have hbind2 := hrun2.bind
        (ideal₂ := fun lvls =>
          let hp : L3Heap := ⟨lvls⟩
          if false then do
            let pk ← htNodeHashM 3 0 0 8 hp.topLeft hp.topRight
            pure (hp, some pk)
          else pure (hp, none))
        (m₂ := 11)
        (P₂ := fun u3 lvls _ t res c3 =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          (L3HeapInMem t res.1 ∧ L3HeapInMerkle res.1) ∧
          RegsPreserved callerClob s t ∧
          (∀ a, t.getMem a = u3.getMem a) ∧
          c3.steps ≤ 11 ∧ c3.cycles ≤ 11 ∧ c3.blocks = 0 ∧ c3.calls = 0)
        (fun u3 lvls _ hP2 _ => by
          obtain ⟨c2', ⟨hu3pc, ⟨hhp3, hhpM3⟩, hreg2, hmem2, _, _, _, _⟩, _, rfl⟩ := hP2
          have hu3_sp : u3.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 64) := by
            rw [hreg2 .x2 (by decide), hregLI .x2 (by decide), hreg1 .x2 (by decide), hu0_sp]
          have hu3_slot : ∀ i, 6 ≤ i → i < 13 →
              u3.getMem (BitVec.ofNat 64 (sp.toNat - 64) + BitVec.ofNat 64 (96 - 8 * i)) = s.getReg (milliReg i) :=
            fun i hi hi' => by
              have hN := hslotN i hi hi'
              rw [hmem2 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                          rcases hr with rfl | rfl <;> (right; rw [hN]; omega)),
                hmemLI,
                hmem1 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                        rcases hr with rfl | rfl | rfl | rfl <;> (right; rw [hN]; omega)),
                hmemIn]
              exact hs1slot i hi hi'
          have hu3_unt : ∀ r ∈ ([Reg.x0, Reg.x3, Reg.x4, Reg.x22, Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27] : List Reg),
              u3.getReg r = s.getReg r := fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              rw [hreg2 _ (by decide), hregLI _ (by decide), hreg1 _ (by decide), hregIn _ (by decide),
                hs1r _ (by decide) (by decide)]
          obtain ⟨t, hstE, htpc, ht2, _, htld, htpres, htm⟩ :=
            milli_epi hm hcode 6 (by decide) 50 0x040#12 0x1768#21 ⟨_, rfl, rfl⟩ ⟨_, rfl, rfl⟩
              (by rw [hbase, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; exact congrArg (baseHnm + ·) (by decide))
              u3 hu3pc (by rw [hu3_sp, hsp64n]; omega) (by rw [hu3_sp, hsp64n]; rw [show MEMORY_BYTES = 0x1000000 from rfl]; omega)
          have hsl : ∀ i, 6 ≤ i → i < 13 → t.getReg (milliReg i) = s.getReg (milliReg i) :=
            fun i hi hi' => by rw [htld i hi hi', hu3_sp]; exact hu3_slot i hi hi'
          have htpc' : t.pc = s.getReg .x1 &&& ~~~1#64 := by
            rw [htpc, hu3_sp]
            have h := hu3_slot 12 (by decide) (by decide)
            rw [show (96 - 8 * 12 : Nat) = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
              show milliReg 12 = .x1 from rfl] at h
            rw [h]
          have htreg : RegsPreserved callerClob s t := by
            intro r hr
            have hnot : r = .x0 ∨ r = .x2 ∨ r = .x3 ∨ r = .x4 ∨ r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨
                r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 := by
              revert hr; cases r <;> decide
            have hun : ∀ r ∈ ([Reg.x0, Reg.x3, Reg.x4, Reg.x22, Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27] : List Reg),
                t.getReg r = s.getReg r := fun r hr => by
              rw [htpres r (by revert hr; cases r <;> decide) (by revert hr; cases r <;> decide)
                (fun i hi hi' => by revert hr; interval_cases i <;> cases r <;> decide)]
              exact hu3_unt r hr
            rcases hnot with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hun _ (by simp)
            · rw [ht2, hu3_sp, hsp64_back, hsp]
            · exact hun _ (by simp)
            · exact hun _ (by simp)
            · exact hsl 11 (by decide) (by decide)
            · exact hsl 10 (by decide) (by decide)
            · exact hsl 9 (by decide) (by decide)
            · exact hsl 8 (by decide) (by decide)
            · exact hsl 7 (by decide) (by decide)
            · exact hsl 6 (by decide) (by decide)
            · exact hun _ (by simp)
            · exact hun _ (by simp)
            · exact hun _ (by simp)
            · exact hun _ (by simp)
            · exact hun _ (by simp)
            · exact hun _ (by simp)
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine (SimRun.of_steps_val ((⟨lvls⟩ : L3Heap), (none : Option (BitVec 256))) hstE).conseq (m₂ := 11)
            (by decide) ?_
          rintro t' res c3 ⟨rfl, rfl, rfl⟩ _
          exact ⟨htpc',
            ⟨⟨hhp3.1, fun k hk => ⟨(hhp3.2 k hk).1, fun j hj =>
              let h0 := (hhp3.2 k hk).2 j hj
              ⟨(htm _).trans h0.1, (htm _).trans h0.2.1, (htm _).trans h0.2.2⟩⟩⟩, hhpM3⟩,
            htreg, htm, by decide, by decide, rfl, rfl⟩)
      refine hbind2.conseq (by decide) ?_
      rintro t res c2 ⟨u3, lvls, c2a, c2b, ⟨c2', ⟨_, _, _, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩, _,
        ⟨htpc, hhp, hreg, hmem3, hst3, hcyc3, hblk3, hcal3⟩, _, rfl⟩ _
      refine ⟨htpc, hhp, hreg, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
      · rw [hmem3 a,
          hmem2 a (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                  rcases hr with rfl | rfl
                                  · exact ha (0x1000, 0x1060) (by simp)
                                  · exact ha (0x50000, 0x50000 + 32 * 512) (by simp)),
          hmemLI]
      · dsimp only [ExecCost.add]; omega
      · dsimp only [ExecCost.add]; omega
      · dsimp only [ExecCost.add]; omega
      · dsimp only [ExecCost.add]; omega)
  refine hbind1.conseq (by dsimp only [bl3InitSym.res, BL3_MAX_STEPS]; omega) ?_
  rintro t res c ⟨u1, lvl0, c1, c2, ⟨c1', ⟨_, _, _, _, hmem1, hst1, hcyc1, hblk1, hcal1⟩, _, rfl⟩, _,
    ⟨htpc, hhp, hreg, hmem2, hst2, hcyc2, hblk2, hcal2⟩, _, rfl⟩ _
  refine ⟨htpc, hhp, hreg, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · have hspR := ha (sp.toNat - 256, sp.toNat) (by simp [bl3Range])
    rw [hmem2 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ha (0x1000, 0x1060) (by simp [bl3Range])
          · have h := ha (0x50000, 0x58000) (by simp [bl3Range]); rcases h with h | h <;> [left; right] <;> omega),
      hmem1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact ha (0x1000, 0x1060) (by simp [bl3Range])
          · exact ha (0x1600, 0x1780) (by simp [bl3Range])
          · have h := ha (0x50000, 0x58000) (by simp [bl3Range]); rcases h with h | h <;> [left; right] <;> omega
          · rcases hspR with h | h <;> [left; right] <;> omega),
      hmemIn, hs1m a (fun i hi hi' heq => by
          have h := congrArg BitVec.toNat heq; rw [hslotN i hi hi'] at h
          rcases hspR with h' | h' <;> omega)]
  · dsimp only [ExecCost.add, bl3InitSym.res, BL3_MAX_STEPS]; omega
  · dsimp only [ExecCost.add, bl3InitSym.res, BL3_MAX_CYCLES]; omega
  · dsimp only [ExecCost.add]; rw [l3LeafBlocks_512] at hblk1; omega
  · dsimp only [ExecCost.add]; rw [l3LeafCalls_512] at hcal1; omega


end ShrincsGolfCandidate.M167_2832.Machine.L3HeapProof
