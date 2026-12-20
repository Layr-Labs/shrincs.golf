-- Modified 2026-12-18 by ty-perbole. Relink the compact keygen loader to PR 1042
-- (0ba8e4cd), keeping its K2/K3 schedule. Direct 864-byte book, short descriptors,
-- and no final generator increment. Key generation 1,688 words + 322 bytes = 7,074 bytes.
-- Modified 2026-12-18 by ty-perbole. Omit the unused final pointer increment in the
-- keygen table generator and relink its return. Keygen 7,234 bytes. Total 43,210 bytes.
-- Modified 2026-12-18 by ty-perbole. Relink the short keygen loader to RKursatV PR 1037
-- (92501051-1e1a-4078-9655-cf3670f065b4) with its 554-word schedule and PR 1029 setup.
-- Retain the PR 1037 signer and our 10,076-byte verifier. Keygen 7,238 bytes. Total 43,346 bytes.
-- Loader lineage includes YBHM056 PR 1024, iwantaname21 PR 1027, PR 1013,
-- RKursatV PR 998 and Sikloon-btc PR 983.
-- Modified by ty-perbole 2026-12-18. Link the shorter fold setup adapted from RKursatV PR 1029 (b9562a43).
-- Modified by ty-perbole 2026-12-18. Encode zero and 64-byte copies in one byte and relocate key generation.
-- Modified by ty-perbole 2026-12-18. Adapt iwantaname21 PR 1027 (733dc9e1-888e-40ba-9237-1d7a188d8806) inline generator to the shortened keygen.
-- Modified 2026-12-18 by ty-perbole. Adapt YBHM056 PR 1024 (4c9c375c-cb33-4a2b-8459-f0ff5a50298f) to the direct book of PR 1013, with a bounded write loop.
-- Import split adapted from public PR 1012, a058aedc.
-- Integrated direct book expansion by nakpolatpublic-creator, PR 1013, fa431878-b0b2-4c97-9e04-31ad896336bc.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; adapted for direct book expansion.
-- Modified 2026-12-16 by PiHiker. Link @prasincs PR 982 fold generation to the compressed NTT driver.
-- Modified 2026-12-16 (Yukon, packed data): the data segment is stored packed; the entry word jumps to an unpacking stage appended to the code, which rebuilds the old segment and continues at the generator.
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.FoldGen
import ShrincsGolfCandidate.Match.Machine.NttLink
import ShrincsGolfCandidate.Match.Machine.LzKg

-- Relocated keygen glue from FoldGen for the 26-word short decoder.
namespace ShrincsGolfCandidate.S2769.Machine.FoldGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable bytesLE wordsLE)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

-- Reuse the verifier's 26-word generator proof for this keygen-only entry.
-- Its extra x10 postcondition is unused after the table has been written.
def kgGlueCodeShort : List (BitVec 32) := [
  0xa1010513#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32]

/-- Fall through from the decoder at 0x29cc and return to the NTT driver at 0x2744. -/
def kgGenCodeShort : List (BitVec 32) := kgGlueCodeShort ++ (tabBody.take 26 ++ [0xca058113#32, 0xcf9ff06f#32])

theorem kgGenCode_lengthShort : kgGenCodeShort.length = 33 := rfl

abbrev kgG2CodeShort : List (BitVec 32) := kgGenCodeShort.take 5
shrincs_block kgG2BlockShort := symRun {} kgG2CodeShort 0x29cc#64 5

def resetCodeShort : List (BitVec 32) := (kgGenCodeShort.drop 31).take 2
shrincs_block resetBlockShort := symRun {} resetCodeShort 0x2a48#64 2

-- Place the 18 descriptor bytes immediately after the 304-byte padded stream.
-- The final word of the loaded image is zero extended.
def kgDescTrim : List Byte := descBytes descOdd ++ List.replicate 6 0
theorem kgDescTrim_length : kgDescTrim.length = 24 := rfl
theorem kgDescTrim_halves : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((kgDescTrim.drop (8 * (i / 4))).take 8)) (i % 4)).toNat = descOdd.getD i 0 := by
  decide

-- Key generation keeps the explicit padding store from PR 1042.
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable bytesLE wordsLE)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
def kgPadCoreSteps (w : Nat) : Nat := 1 + 9 * (10 + 14 * (w - 1)) + 1
def kgPadCoreCycles (w : Nat) : Nat := 1 + 9 * (10 + 20 * (w - 1)) + 1
theorem kgPadCoreRun {im : Image} {pc : Word} (hc : CodeAt im pc (tabBody.take 26)) {m w base dp : Nat} {ds : List Nat}
    (hm1 : 1 ≤ m) (hm : m < 16) (hw : 2 ≤ w) (hds : ds.length = 9)
    (hb : base % 4 = 0) (hz : base + 4 * (9 * w + 1) ≤ MEMORY_BYTES) (hdp : dp % 2 = 0)
    (hdz : dp + 18 ≤ MEMORY_BYTES) (hsep : base + 32 * w ≤ dp - dp % 4)
    (s : MachineState) (hpc : s.pc = pc)
    (hx2 : s.getReg .x2 = W dp) (hx10 : s.getReg .x10 = W base) (hx12 : s.getReg .x12 = W (w - 1))
    (hx13 : s.getReg .x13 = W m) (hx30 : s.getReg .x30 = W 32768) (hx31 : s.getReg .x31 = W 72)
    (hdesc : ∀ i < 9, (s.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0) :
    ∃ t, Steps im s (kgPadCoreSteps w) (kgPadCoreCycles w) t ∧ t.pc = pc + W 104 ∧
      Wrote s t base (tabCells m w ds) ∧ t.getReg .x10 = W (base + 4 * w * 9) ∧
      t.getReg .x2 = W (dp + 18) ∧ RegsPreserved [.x2, .x5, .x6, .x7, .x10, .x14, .x28, .x29] s t := by
  have hmem := mem24
  -- addi a4, zero, 9
  have hcP : CodeAt im (pc + W 0) proCode := CodeAt.sub hc 0 1 (by decide)
  let u1 := proBlock.res.st.toState s (proBlock.res.pc.eval s + ((pc + W 0) - 0x1000#64))
  have hrP : Steps im s 1 1 u1 := symRun_reloc proBlock (by decide) hcP s (by rw [hpc]; exact (BitVec.add_zero pc).symm) trivial
  have hu1_pc : u1.pc = pc + W 4 := by
    simp only [u1, SymState.toState_pc, proBlock.res, E.eval]; exact bv_reloc_off pc _ _ _ rfl
  have hu1_pres : RegsPreserved [.x14] s u1 := SymState.regsPreserved rfl s _
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_x14 : u1.getReg .x14 = W 9 := by
    simp only [u1, SymState.toState_getReg, proBlock.res, RegFile.get, E.eval]
  have r1 : RowRegs u1 m w dp base ds.length := by
    rw [hds]
    exact ⟨(hu1_pres .x2 (by decide)).trans hx2, (hu1_pres .x10 (by decide)).trans hx10,
      (hu1_pres .x12 (by decide)).trans hx12, (hu1_pres .x13 (by decide)).trans hx13, hu1_x14,
      (hu1_pres .x30 (by decide)).trans hx30, (hu1_pres .x31 (by decide)).trans hx31⟩
  have hdesc1 : ∀ i < ds.length, (u1.getHalfword (W (dp + 2 * i))).toNat = ds.getD i 0 := by
    intro i hi
    rw [hds] at hi
    unfold MachineState.getHalfword
    rw [hu1_mem]
    exact hdesc i hi
  have hc25 : CodeAt im pc (tabBody.take 25) := by
    have h := CodeAt.sub hc 0 25 (by decide)
    rw [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
    exact h
  obtain ⟨u2, hrR, hu2_pc, hw2, r2, hu2_pres⟩ :=
    rows_run hc25 hm1 hm hw ds u1 dp base (by omega) (by omega) hu1_pc r1 (by omega) (by omega) hdesc1 hb
      (by rw [hds]; nlinarith) (by rw [hds]; omega)
  rw [hds] at r2
  -- sw zero, 0(a0) (the pad cell)
  have hfZ : fetch im u2 = some (.base (.SW .x10 .x0 0#12)) := by
    rw [CodeAt.fetch_at hc 25 0x00052023#32 rfl u2 (by rw [hu2_pc])]; rfl
  have hrZ := step_sw hfZ (p := base + 4 * w * 9) (v := 0) (by rw [r2.x10]; exact BitVec.add_zero _) rfl
    (by omega) (by omega)
  let u3 := (u2.setWord32 (BitVec.ofNat 64 (base + 4 * w * 9)) (BitVec.ofNat 32 0)).setPC (u2.pc + 4)
  have hu3_pc : u3.pc = pc + W 104 := by show u2.pc + 4 = _; rw [hu2_pc, BitVec.add_assoc]; rfl
  have hw3 : Wrote u2 u3 (base + 4 * w * 9) [0] :=
    (Wrote.one u2 (by omega) (by omega) (show 0 < 2 ^ 32 by decide)).congr (fun _ => MachineState.getMem_setPC)
  have hu3_reg : ∀ x, u3.getReg x = u2.getReg x := fun _ => rfl
  refine ⟨u3, Steps.of_eq ((hrP.trans hrR).trans hrZ)
    (by unfold kgPadCoreSteps; rw [hds] <;> ring)
    (by unfold kgPadCoreCycles; rw [hds] <;> ring), hu3_pc, ?_, ?_, ?_, ?_⟩
  · have hw12 : Wrote s u2 base (ds.flatMap (rowCells m w)) := by
      have h := hw2
      exact ⟨h.cells, fun a ha hz ho => (h.out a ha hz ho).trans (w32_congr hu1_mem a),
        fun k hk => (h.keys k hk).trans (hu1_mem k)⟩
    have hlen : (ds.flatMap (rowCells m w)).length = 9 * w := by
      rw [List.length_flatMap]
      simp only [rowCells_length m w _ (by omega), List.map_const', List.sum_replicate, smul_eq_mul, hds]
    have h := hw12.append (by rw [hlen, show base + 4 * (9 * w) = base + 4 * w * 9 by ring]; exact hw3) hb
      (by rw [hlen]; simp; omega)
    simpa [tabCells] using h
  · rw [hu3_reg, r2.x10]
  · rw [hu3_reg, r2.x2]
  · intro x hx
    rw [hu3_reg, hu2_pres x hx, hu1_pres x (not_mem_of hx (by simp))]

end

theorem kg_gen_runShort {im : Image} (hc : CodeAt im 0x29cc#64 kgGenCodeShort) (s : MachineState)
    (hpc : s.pc = 0x29cc#64) (hx2 : s.getReg .x2 = W 0xffffe0)
    (hx11 : s.getReg .x11 = W 0xfff9f0) (hD : DataAt kgDescTrim 0xffffe0 s) :
    ∃ t, Steps im s 5391 7659 t ∧ t.pc = 0x2744#64 ∧ t.getReg .x2 = W 0xfff690 ∧
      (∀ j < 108, t.getMem (W (0xfff690 + 8 * j)) = s.getMem (W (0xfff690 + 8 * j))) ∧
      DataAt (paddedFoldTable (row91 3)) 0xfff9f0 t ∧
      (∀ k : Word, k.toNat < 0xfff690 ∨ 0x1000000 ≤ k.toNat → t.getMem k = s.getMem k) := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hcT : CodeAt im 0x29e0#64 (tabBody.take 26) := CodeAt.sub hc 5 26 (by decide)
  have hc3 : CodeAt im 0x29cc#64 kgG2CodeShort := CodeAt.sub hc 0 5 (by decide)
  let u3 := kgG2BlockShort.res.toState s
  have hr3 : Steps im s 5 5 u3 := symRun_sound kgG2BlockShort hc3 s hpc trivial
  have hu3_pc : u3.pc = 0x29e0#64 := rfl
  have hu3_2 : u3.getReg .x2 = W 0xffffe0 := hx2
  have hu3_mem : ∀ a, u3.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu3_10 : u3.getReg .x10 = W 0xfff9f0 := by
    change s.getReg .x2 + 0xfffffffffffffa10#64 = _
    rw [hx2]; decide
  have hu3_12 : u3.getReg .x12 = W 42 := rfl
  have hu3_13 : u3.getReg .x13 = W 7 := rfl
  have hu3_30 : u3.getReg .x30 = W 32768 := rfl
  have hu3_31 : u3.getReg .x31 = W 72 := rfl
  have hdesc : ∀ i < 9, (u3.getHalfword (W (0xffffe0 + 2 * i))).toNat = descOdd.getD i 0 := by
    intro i hi
    have e0 : u3.getHalfword (W (0xffffe0 + 2 * i)) = s.getHalfword (W (0xffffe0 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [hu3_mem]
    rw [e0,
      half_of_dataAt hD (by decide) (by rw [kgDescTrim_length]; decide) i (by rw [kgDescTrim_length]; omega),
      kgDescTrim_halves i hi]
  obtain ⟨u5, hr5, hu5_pc, hw5, -, -, pres5⟩ :=
    kgPadCoreRun hcT (m := 7) (w := 43) (base := 0xfff9f0) (dp := 0xffffe0) (ds := descOdd) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u3 hu3_pc
      hu3_2 hu3_10 hu3_12 hu3_13 hu3_30 hu3_31 hdesc
  have hu5_pc' : u5.pc = 0x2a48#64 := by rw [hu5_pc]; rfl
  -- Restore the logical data base required by the compressed NTT entry.
  have hdr : CodeAt im 0x2a48#64 resetCodeShort := CodeAt.sub hc 31 2 (by decide)
  have hj2 := symRun_sound resetBlockShort hdr u5 hu5_pc' trivial
  let v := resetBlockShort.res.toState u5
  have u5_11 : u5.getReg .x11 = W 0xfff9f0 :=
    (pres5 .x11 (by decide)).trans hx11
  have reset_sp : v.getReg .x2 = W 0xfff690 := by
    change u5.getReg .x11 + 0xfffffffffffffca0#64 = _
    rw [u5_11]; decide
  have hmem6 : ∀ q, v.getMem q = u5.getMem q := SymState.memEq_of_nil rfl u5 _
  have hmem5 : ∀ k : Word, k.toNat < 0xfff9f0 → u5.getMem k = s.getMem k := fun k hk =>
    (hw5.keys k (Or.inl (by omega))).trans (hu3_mem k)
  refine ⟨v, Steps.of_eq ((hr3.trans hr5).trans hj2)
    (by rw [show resetBlockShort.res.steps = 2 from rfl]; unfold kgPadCoreSteps; norm_num)
    (by rw [show resetBlockShort.res.cycles = 2 from rfl]; unfold kgPadCoreCycles; norm_num), rfl, reset_sp,
    ?_, ?_, ?_⟩
  · intro j hj
    rw [hmem6, hmem5 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
  · intro i hi
    rw [hmem6, ← tabWords_odd3]
    rw [← tabWords_odd3] at hi
    exact dataAt_of_cells (t := u5) hw5.cells (by decide)
      (by rw [tabCells_length _ _ _ (by decide)]; decide) i hi
  · intro k hk
    have hk5 : u5.getMem k = s.getMem k := by
      refine (hw5.keys k ?_).trans (hu3_mem k)
      rw [tabCells_length _ _ _ (by decide)]
      change k.toNat < 0xfff9f0 ∨ 0x1000000 ≤ k.toNat
      omega
    rw [hmem6, hk5]

end ShrincsGolfCandidate.S2769.Machine.FoldGen

namespace ShrincsGolfCandidate.S2769.Machine.KgLoad

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive
open Survive.Fold91 (row91)
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

def entry := 0x1650106f#32
def rear := 0xbb1fe06f#32

/-- Replace the entry word and preserve the PC of the NTT code.  The data segment is the
packed book followed by the raw descriptors. The decoder falls through to the generator. -/
def program (im : Image) (_pre : List Byte) : Image :=
  ⟨entry :: (im.code.drop 1 ++ driver rear ++ (LzKg.stage ++ FoldGen.kgGenCodeShort)),LzKg.data⟩

variable {im : Image} {pre : List Byte}

theorem code_at {p : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im p ws) (lo : 0x1004 ≤ p.toNat) : CodeAt (program im pre) p ws := by
  have h := packed_code (entry:=entry) (back:=rear) (suffix:=pre) hc lo
  obtain ⟨l,a,e,f⟩ := h
  refine ⟨l,a,e,?_⟩
  change ws <+: ((entry :: (im.code.drop 1 ++ driver rear)) ++ (LzKg.stage ++ FoldGen.kgGenCodeShort)).drop _
  rw [List.drop_append]
  exact f.trans (List.prefix_append _ _)

theorem program_length (len : im.code.length = 1489) :
    (program im pre).code.length = 1684 := by
  simp only [program,List.length_cons,List.length_append,List.length_drop,
    len,driver_length,FoldGen.kgGenCode_lengthShort,LzKg.stage_length]

theorem program_at (len : im.code.length = 1489) :
    CodeAt (program im pre) 0x1000 [entry] ∧
    CodeAt (program im pre) 0x2744 (driver rear) ∧ CodeAt (program im pre) 0x2964 LzKg.stage ∧
    CodeAt (program im pre) 0x29cc FoldGen.kgGenCodeShort := by
  have body : (entry :: im.code.drop 1).length = 1489 := by
    rw [List.length_cons,List.length_drop,len]
  refine ⟨?_,?_,?_,?_⟩
  · apply CodeAt.of_append (pre:=[])
      (post:=im.code.drop 1 ++ driver rear ++ (LzKg.stage ++ FoldGen.kgGenCodeShort))
    · rfl
    · rfl
    · decide
  · apply CodeAt.of_append (pre:=entry :: im.code.drop 1) (post:=LzKg.stage ++ FoldGen.kgGenCodeShort)
    · simp only [program,List.cons_append,List.append_assoc]
    · rw [body];rfl
    · rw [body,driver_length];decide
  · apply CodeAt.of_append (pre:=(entry :: im.code.drop 1) ++ driver rear) (post:=FoldGen.kgGenCodeShort)
    · simp only [program,List.cons_append,List.append_assoc]
    · rw [List.length_append,body,driver_length];rfl
    · rw [List.length_append,body,driver_length,LzKg.stage_length];decide
  · apply CodeAt.of_append (pre:=(entry :: im.code.drop 1) ++ driver rear ++ LzKg.stage)
      (post:=[])
    · simp only [program,List.append_nil,List.cons_append,List.append_assoc]
    · rw [List.length_append,List.length_append,body,driver_length,LzKg.stage_length];rfl
    · rw [List.length_append,List.length_append,body,driver_length,LzKg.stage_length,
        FoldGen.kgGenCode_lengthShort];decide

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)


abbrev steps := NttBoot.bootSteps + 5936 + LzKg.stageSteps
abbrev cycles := NttBoot.bootCycles + 8204 + LzKg.stageSteps

theorem startup {s : MachineState} (len : im.code.length = 1489)
    (np : pre.length = 864) (hp : s.pc = 0x1000) (hr0 : s.getReg .x2 = W 0xfffeb0)
    (pad : s.getMem (W (0xfed310+74616)) = 0#64)
    (ld0 : DataAt LzKg.data 0xfffeb0 s)
    (hz : ∀ a : Word, 0xfff690 ≤ a.toNat → (a.toNat < 0xfffeb0 ∨ 0xfffff2 ≤ a.toNat) →
      s.getMem a = 0#64)
    (hm : Lz.bytesMatch pre Lz.kgLzOut 0 = true) :
    ∃ t m y, Steps (program im pre) s m y t ∧ m ≤ steps ∧ y ≤ cycles ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W 0xfed310 ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ (pre ++ paddedFoldTable (row91 3))) 0xfed310 t ∧
      DataAt pre 0xfff690 t ∧ MemEqOutside [(0xfed310,0x1000000)] s t := by
  obtain ⟨hf,hc,hs,h⟩ := program_at (pre:=pre) len
  let u0 := s.setPC 0x2964
  have dec : decodeInstruction entry = some (.base (.JAL .x0 6500#21)) := rfl
  have su0 : Steps (program im pre) s 1 1 u0 :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp];rfl)
  obtain ⟨u,k,hk,uk,up,hr,ld,endPtr,desc,um⟩ :=
    LzKg.run hs (target:=pre) (desc:=FoldGen.kgDescTrim) np hm FoldGen.kgDescTrim_length
      (by decide +kernel) u0 rfl
      (MachineState.getReg_setPC.trans hr0)
      (fun i hi => MachineState.getMem_setPC.trans (ld0 i hi))
      (fun a lo hi => MachineState.getMem_setPC.trans (hz a lo hi))
  have hk' : k ≤ 8454 := hk
  have su : Steps (program im pre) s (1+k) (1+k) u := su0.trans uk
  have um' (q : Word) (hq : q.toNat < 0xfff690 ∨ 0x1000000 ≤ q.toNat) : u.getMem q = s.getMem q :=
    (um q (by simp;omega)).trans MachineState.getMem_setPC
  obtain ⟨v,uv,vp,vr,read,tab,vm⟩ := FoldGen.kg_gen_runShort h u up hr endPtr desc
  have preV : DataAt pre 0xfff690 v := by
    intro i hi
    exact (read i (by omega)).trans (ld i hi)
  have vd := joinData preV tab (by rw [np]) (by rw [np])
  have vz : v.getMem (W (0xfed310 + 74616)) = 0#64 :=
    (vm _ (Or.inl (by decide))).trans ((um' _ (Or.inl (by decide))).trans pad)
  obtain ⟨x,i,c,vx,hi,hy,xp,xr,xd,xm⟩ :=
    install (s:=v) (a:=0xfed310) (suffix:=pre ++ paddedFoldTable (row91 3)) hc ⟨2091952#21,rfl,rfl⟩ vp vr
      (by decide) (by rw [List.length_append,np,Keygen.table_size];decide) vz vd
  refine ⟨x,_,_,(su.trans uv).trans vx,?_,?_,xp,xr,xd,?_,?_⟩
  · unfold steps bootSteps LzKg.stageSteps;omega
  · unfold cycles bootCycles LzKg.stageSteps;omega
  · intro j hj
    refine (xm _ ?_).trans (preV j hj)
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro q hq
    have out : q.toNat < 0xfed310 ∨ 0x1000000 ≤ q.toNat := hq _ (List.mem_cons_self ..)
    exact (xm q (by simp;omega)).trans ((vm q (by omega)).trans (um' q (by omega)))

end ShrincsGolfCandidate.S2769.Machine.KgLoad
