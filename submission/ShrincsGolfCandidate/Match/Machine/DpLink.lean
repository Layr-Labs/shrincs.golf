-- Modified 2026-12-18 (Yukon, signer tail9): the packer's words 296..305 (`t9Words`, 10 words at 0x25e4) are written over dead runtime words (eighth `put`, `t9_at`; hole [0x24e0, 0x260c)); the runtime and the signer image are 6,325 words.
-- Modified 2026-12-18 (Yukon, signer h0): the two Horner groups of the packer (`g2Words` 13 words at 0x25b0, `g1Words` 17 words at 0x1c04) are written over dead runtime words (sixth and seventh `put`, `g2_at`, `g1_at`; holes [0x24e0, 0x25e4) and [0x1afc, 0x1c48)); the runtime and the signer image are 6,334 words.
-- Modified 2026-12-18 (Yukon, signer seg5): the packer's stage 5 (`seg5Words`, 25 words) is written over dead runtime words at 0x1ba0 (fifth `put`, `seg5_at`; the third hole is [0x1afc, 0x1c04)); the runtime and the signer image are 6,362 words.
-- Modified 2026-12-18 (Yukon, signer chain): the packer's helper chain (`chainWords`, 41 words) is written over dead runtime words at 0x1afc (fourth `put`, `chain_at`, hole [0x1afc, 0x1ba0)); the runtime and the signer image are 6,386 words.
-- Modified 2026-12-18 (Yukon, signer quad): the quad routine of the packer (`quadWords`, 24 words) is written over dead runtime words at 0x2550 (third `put`, `quad_at`); the second hole is [0x24e0, 0x25b0); the runtime and the signer image are 6,427 words.
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) on ty-perbole's PR 1016 (1faf5c68)): the rank generator loop with its jump back (`loopCode`, 72 words) and RKursatV's `FoldGen.tabCode` (28 words) are written over dead runtime words at 0x1f90 and 0x24e0 (`put`, `holes`, `clear`) instead of being appended at 0x74cc/0x75ec; the runtime keeps PR 1016's 6,451 words, so the signer image is 6,451 words (28,204 bytes).
-- Modified 2026-12-17. Relink signer startup for the 6,451-word runtime after integrating the PR 1007 header with PR 1008.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): the entry jump reaches the fold glue at 0x52a0 first; `FoldGen.sg_fold_run` (new): the glue and two runs of RKursatV's fold table generator (FoldGen.tabCode, public PR 998, submission 61aa268a), appended at 0x7930 (`genCode`, 100 words), write the two fold tables (3,504 bytes at 0xff3c90, `sg_fold_bytes`) from the descriptors at the start of the data, then the unpacking stage runs as before; the signer image is 6,760 words and the stored segment 2,400 bytes at 0xfff6a0; set-up +12,169 steps and +17,299 cycles for the tables.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the 71 loop words of PR 996's rank generator and a jump back (`genCode`, 72 words) are appended after the last runtime word at 0x7810 (`gen_at`); the signer image is 6,732 words; the stored segment is 3,024 bytes at 0xfff430.
-- Modified 2026-12-16 by ty-perbole. Link the quad packer from Sikloon-btc PR 994 at 0x7174.
-- Modified 2026-12-16. Move the transform driver into the space recovered by sharing the conversion loop.
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16. Combine Sikloon-btc PR 991 packed startup and verifier with zereraz PR 989 and prasincs PR 986 signer layout on PiHiker PR 984.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 (Yukon, packed data): the data segment is stored packed; the entry word jumps to an unpacking stage appended to the code, which rebuilds the old segment and continues at the first initializer.
-- Modified 2026-12-16 (Yukon, two unpack passes): the stage unpacks the 1050 table words and the rank stream separately and continues after the prefix step's slot.
import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.LzSgTab
import ShrincsGolfCandidate.Match.Machine.FoldGen

/-! # The signer's fold tables from RKursatV's table generator (Yukon, PR 1006 signer)

The glue at `0x52a0` (`DpBoot.glueCode`, reached by the entry jump) runs `FoldGen.tabCode`
(RKursatV, public PR 998, submission 61aa268a), placed in dead runtime words at `0x24e0`, twice: the odd table
(43 cells a row, modulus 7, descriptors `descOdd`) at `0xff3c90` and the even table (54 cells,
modulus 6, `descEven`) after it.  The 18 descriptor halfwords are the first 36 bytes of the
signer's data segment at `0xfff6a0`, read through `sp`; `sp` ends at the packed stream. -/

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

/-- The two tables are the window bytes after the first 4,896. -/
theorem sg_fold_bytes :
    Lz.natBytes 3504 Lz.sgFoldNat = paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0) := by
  decide +kernel

theorem sg_desc_odd : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((LzSg.data.drop (8 * (i / 4))).take 8)) (i % 4)).toNat =
      descOdd.getD i 0 := by
  decide +kernel

theorem sg_desc_even : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((LzSg.data.drop (8 * ((9 + i) / 4))).take 8)) ((9 + i) % 4)).toNat =
      descEven.getD i 0 := by
  decide +kernel

abbrev sgG1Code : List (BitVec 32) := (DpBoot.glueCode.drop 0).take 6
abbrev sgG2Code : List (BitVec 32) := (DpBoot.glueCode.drop 7).take 2
shrincs_block sgG1Block := symRun {} sgG1Code 0x52a0#64 6
shrincs_block sgG2Block := symRun {} sgG2Code 0x52bc#64 2

private theorem sgJump {im : Image} {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d))) (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, hp]
  exact Steps.step hf hs (Steps.refl _)

/-- The glue and both tables: from `0x52a0` with `sp` at the data segment to `0x5368` with `sp`
after the descriptors; only `[0xff3c90, 0xff4a40)` is written. -/
theorem sg_fold_run {im : Image} (hg : CodeAt im 0x52a0#64 DpBoot.glueCode)
    (hT : CodeAt im 0x24e0#64 tabCode)
    (s : MachineState) (hpc : s.pc = 0x52a0#64) (hx2 : s.getReg .x2 = W 0xfff6a0)
    (hD : DataAt LzSg.data 0xfff6a0 s)
    (hz : ∀ k : Word, 0xff3c90 ≤ k.toNat → k.toNat < 0xff4a40 → s.getMem k = 0#64) :
    ∃ t, Steps im s 12169 17299 t ∧ t.pc = 0x5368#64 ∧ t.getReg .x2 = W 0xfff6c4 ∧
      DataAt (paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0)) 0xff3c90 t ∧
      (∀ k : Word, (k.toNat < 0xff3c90 ∨ 0xff4a40 ≤ k.toNat) → t.getMem k = s.getMem k) := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlen : LzSg.data.length = 2400 := LzSg.data_length
  have lenO : (tabCells 7 43 descOdd).length = 388 := by rw [tabCells_length _ _ _ (by decide)]; rfl
  have lenE : (tabCells 6 54 descEven).length = 487 := by rw [tabCells_length _ _ _ (by decide)]; rfl
  -- t5, t6, a2, a3, a0
  have hc1 : CodeAt im 0x52a0#64 sgG1Code := CodeAt.sub hg 0 6 (by decide)
  have st1 := symRun_sound sgG1Block hc1 s hpc (by simp only [sgG1Block.res, Result.obligs, Oblig.all])
  let u1 := sgG1Block.res.toState s
  have hu1_pc : u1.pc = 0x52b8#64 := rfl
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil (st := sgG1Block.res.st) rfl s _
  have hu1_2 : u1.getReg .x2 = W 0xfff6a0 := hx2
  have hu1_10 : u1.getReg .x10 = W 0xff3c90 := rfl
  have hu1_12 : u1.getReg .x12 = W 42 := rfl
  have hu1_13 : u1.getReg .x13 = W 7 := rfl
  have hu1_30 : u1.getReg .x30 = W 32768 := rfl
  have hu1_31 : u1.getReg .x31 = W 72 := rfl
  -- jal ra, tab (odd table)
  have hf1 : fetch im u1 = some (.base (.JAL .x1 2085416#21)) := by
    rw [CodeAt.fetch_at hg 6 0xa28fd0ef#32 rfl u1 (by rw [hu1_pc]; rfl)]; rfl
  have hj1 := BootNtt.Steps.of_jal_reg hf1
  let u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 2085416#21)
  have hu2_pc : u2.pc = 0x24e0#64 := by show u1.pc + signExtend21 2085416#21 = _; rw [hu1_pc]; rfl
  have hu2_reg : ∀ x, x ≠ .x1 → u2.getReg x = u1.getReg x := fun x hx => by
    simp only [u2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu2_ra : u2.getReg .x1 = 0x52bc#64 := by
    simp only [u2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu1_pc]; rfl
  have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => hu1_mem a
  have hdescO : ∀ i < 9, (u2.getHalfword (W (0xfff6a0 + 2 * i))).toNat = descOdd.getD i 0 := by
    intro i hi
    have e0 : u2.getHalfword (W (0xfff6a0 + 2 * i)) = s.getHalfword (W (0xfff6a0 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [hu2_mem]
    rw [e0, half_of_dataAt hD (by decide) (by rw [hlen]; decide) i (by rw [hlen]; omega), sg_desc_odd i hi]
  obtain ⟨u3, hr3, hu3_pc, hw3, hu3_10, hu3_2, hu3_pres⟩ :=
    tab_run hT (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfff6a0) (ds := descOdd) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u2 hu2_pc
      ((hu2_reg .x2 (by decide)).trans hu1_2) ((hu2_reg .x10 (by decide)).trans hu1_10)
      ((hu2_reg .x12 (by decide)).trans hu1_12) ((hu2_reg .x13 (by decide)).trans hu1_13)
      ((hu2_reg .x30 (by decide)).trans hu1_30) ((hu2_reg .x31 (by decide)).trans hu1_31) hdescO
  have hu3_pc' : u3.pc = 0x52bc#64 := by rw [hu3_pc, hu2_ra]; rfl
  -- a2, a3 for the even table
  have hc2 : CodeAt im 0x52bc#64 sgG2Code := CodeAt.sub hg 7 2 (by decide)
  have st2 := symRun_sound sgG2Block hc2 u3 hu3_pc' (by simp only [sgG2Block.res, Result.obligs, Oblig.all])
  let u4 := sgG2Block.res.toState u3
  have hu4_pc : u4.pc = 0x52c4#64 := rfl
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil (st := sgG2Block.res.st) rfl u3 _
  have hu4_2 : u4.getReg .x2 = W 0xfff6b2 := hu3_2
  have hu4_10 : u4.getReg .x10 = W 0xff42a0 := hu3_10
  have hu4_12 : u4.getReg .x12 = W 53 := rfl
  have hu4_13 : u4.getReg .x13 = W 6 := rfl
  have hu4_30 : u4.getReg .x30 = W 32768 :=
    (hu3_pres .x30 (by decide)).trans ((hu2_reg .x30 (by decide)).trans hu1_30)
  have hu4_31 : u4.getReg .x31 = W 72 :=
    (hu3_pres .x31 (by decide)).trans ((hu2_reg .x31 (by decide)).trans hu1_31)
  -- jal ra, tab (even table)
  have hf2 : fetch im u4 = some (.base (.JAL .x1 2085404#21)) := by
    rw [CodeAt.fetch_at hg 9 0xa1cfd0ef#32 rfl u4 (by rw [hu4_pc]; rfl)]; rfl
  have hj2 := BootNtt.Steps.of_jal_reg hf2
  let u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 2085404#21)
  have hu5_pc : u5.pc = 0x24e0#64 := by show u4.pc + signExtend21 2085404#21 = _; rw [hu4_pc]; rfl
  have hu5_reg : ∀ x, x ≠ .x1 → u5.getReg x = u4.getReg x := fun x hx => by
    simp only [u5, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu5_ra : u5.getReg .x1 = 0x52c8#64 := by
    simp only [u5, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu4_pc]; rfl
  have hu5_mem : ∀ a, u5.getMem a = u3.getMem a := fun a => hu4_mem a
  have hdescE : ∀ i < 9, (u5.getHalfword (W (0xfff6b2 + 2 * i))).toNat = descEven.getD i 0 := by
    intro i hi
    have e0 : u5.getHalfword (W (0xfff6b2 + 2 * i)) = s.getHalfword (W (0xfff6a0 + 2 * (9 + i))) := by
      rw [show 0xfff6b2 + 2 * i = 0xfff6a0 + 2 * (9 + i) by omega]
      have e1 : u5.getHalfword (W (0xfff6a0 + 2 * (9 + i))) = u3.getHalfword (W (0xfff6a0 + 2 * (9 + i))) := by
        unfold MachineState.getHalfword; rw [hu5_mem]
      rw [e1, hw3.half (by omega) (by omega) (Or.inr (by rw [lenO] <;> omega))]
      unfold MachineState.getHalfword; rw [hu2_mem]
    rw [e0, half_of_dataAt hD (by decide) (by rw [hlen]; decide) (9 + i) (by rw [hlen]; omega), sg_desc_even i hi]
  obtain ⟨u6, hr6, hu6_pc, hw6, -, hu6_2, -⟩ :=
    tab_run hT (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfff6b2) (ds := descEven) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u5 hu5_pc
      ((hu5_reg .x2 (by decide)).trans hu4_2) ((hu5_reg .x10 (by decide)).trans hu4_10)
      ((hu5_reg .x12 (by decide)).trans hu4_12) ((hu5_reg .x13 (by decide)).trans hu4_13)
      ((hu5_reg .x30 (by decide)).trans hu4_30) ((hu5_reg .x31 (by decide)).trans hu4_31) hdescE
  have hu6_pc' : u6.pc = 0x52c8#64 := by rw [hu6_pc, hu5_ra]; rfl
  -- j 0x5368
  have hf3 : fetch im u6 = some (.base (.JAL .x0 160#21)) := by
    rw [CodeAt.fetch_at hg 10 0x0a00006f#32 rfl u6 (by rw [hu6_pc']; rfl)]; rfl
  have hj3 : Steps im u6 1 1 (u6.setPC 0x5368#64) := sgJump hf3 (by rw [hu6_pc']; rfl)
  -- memory of the end state
  have hm6 : ∀ k, (u6.setPC 0x5368#64).getMem k = u6.getMem k := fun _ => MachineState.getMem_setPC
  -- the odd table survives the even one
  have cellsO : ∀ g < (tabCells 7 43 descOdd).length,
      w32 (u6.setPC 0x5368#64) (0xff3c90 + 4 * g) = (tabCells 7 43 descOdd).getD g 0 := by
    intro g hg
    rw [lenO] at hg
    rw [w32_congr hm6, hw6.out (0xff3c90 + 4 * g) (by omega) (by omega) (Or.inl (by omega)),
      w32_congr hu5_mem, hw3.cells g (by rw [lenO]; exact hg)]
  -- the even table and the zero cell after it
  have cellsE : ∀ g < (tabCells 6 54 descEven ++ [0]).length,
      w32 (u6.setPC 0x5368#64) (0xff42a0 + 4 * g) = (tabCells 6 54 descEven ++ [0]).getD g 0 := by
    intro g hg
    rw [List.length_append, lenE] at hg
    rw [w32_congr hm6, List.getD_eq_getElem?_getD]
    by_cases hg' : g < 487
    · rw [List.getElem?_append_left (by rw [lenE]; exact hg'), ← List.getD_eq_getElem?_getD]
      exact hw6.cells g (by rw [lenE]; exact hg')
    · have h7 : g = 487 := by simp at hg; omega
      subst h7
      rw [List.getElem?_append_right (by rw [lenE] <;> omega), lenE]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hw6.out (0xff42a0 + 4 * 487) (by omega) (by omega) (Or.inr (by rw [lenE] <;> omega)),
        w32_congr hu5_mem,
        hw3.out (0xff42a0 + 4 * 487) (by omega) (by omega) (Or.inr (by rw [lenO] <;> omega)),
        w32_congr hu2_mem, w32_def s (by omega) (by omega),
        hz (W (0xff42a0 + 4 * 487 - (0xff42a0 + 4 * 487) % 8)) (by decide) (by decide)]
      all_goals rfl
  have dO : DataAt (paddedFoldTable (row91 1)) 0xff3c90 (u6.setPC 0x5368#64) := by
    rw [← tabWords_odd1]
    exact dataAt_of_cells cellsO (by decide) (by rw [lenO]; decide)
  have dE : DataAt (paddedFoldTable (row91 0)) 0xff42a0 (u6.setPC 0x5368#64) := by
    rw [← tabWords_even]
    exact dataAt_of_cells cellsE (by decide) (by rw [List.length_append, lenE]; decide)
  have lpO : (paddedFoldTable (row91 1)).length = 1552 := by
    rw [← tabWords_odd1, wordsLE_length', pairWords_length, lenO] <;> rfl
  refine ⟨u6.setPC 0x5368#64, Steps.of_eq ((((((st1.trans hj1).trans hr3).trans st2).trans hj2).trans hr6).trans hj3)
    (by decide) (by decide), rfl, MachineState.getReg_setPC.trans hu6_2,
    NttBoot.joinData dO dE (by rw [lpO]) (by rw [lpO]), ?_⟩
  intro k hk
  rw [hm6, hw6.keys k (by rw [lenE]; omega), hu5_mem, hw3.keys k (by rw [lenO]; omega), hu2_mem]

end ShrincsGolfCandidate.S2769.Machine.FoldGen

/-! # Chain the two signer initializers and reenter the unchanged program -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


def entry := 0x2a00406f#32
def rear := 0xcf1ff06f#32

def embedded := synthCode ++ LzSg.stage
theorem embedded_length : embedded.length = 173 := by
  rw [embedded,List.length_append,synth_length,LzSg.stage_length]

/-- Overwrite the words of `l` from index `i` with `vs`; the length is kept when they fit. -/
def put {α : Type} (l : List α) (i : Nat) (vs : List α) : List α := l.take i ++ (vs ++ l.drop (i + vs.length))

theorem put_get {α : Type} {l vs : List α} {i k : Nat} (hd : k < i ∨ i + vs.length ≤ k) (hk : k < l.length) :
    (put l i vs)[k]? = l[k]? := by
  unfold put
  rcases hd with hd | hd
  · rw [List.getElem?_append_left (by simp <;> omega)]
    simp [hd]
  · rw [List.getElem?_append_right (by simp <;> omega), List.getElem?_append_right (by simp <;> omega)]
    simp [List.getElem?_drop]
    congr 1; omega

/-- A block outside the overwritten words survives. -/
theorem put_prefix {α : Type} {l ws vs : List α} {i j : Nat} (h : ws <+: l.drop j)
    (hd : j + ws.length ≤ i ∨ i + vs.length ≤ j) : ws <+: (put l i vs).drop j := by
  rw [List.prefix_iff_eq_take] at h ⊢
  have hl : ws.length ≤ l.length - j := by
    have := congrArg List.length h; simp at this; omega
  rw [h]
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_take, List.getElem?_drop, List.length_take, List.length_drop]
  by_cases hk : k < min ws.length (l.length - j)
  · have hk' : k < ws.length := by omega
    simp only [hk, hk', if_true]
    rw [put_get (by omega) (by omega)]
  · simp only [hk, if_false]
    rw [if_neg (by omega)]

theorem put_at {α : Type} {l vs : List α} {i : Nat} (hi : i ≤ l.length) : vs <+: (put l i vs).drop i := by
  unfold put
  rw [List.drop_append_of_le_length (by simp <;> omega), List.drop_eq_nil_of_le (by simp <;> omega), List.nil_append]
  exact List.prefix_append _ _

theorem put_length {α : Type} {l vs : List α} {i : Nat} (hi : i + vs.length ≤ l.length) :
    (put l i vs).length = l.length := by
  unfold put; simp; omega

/-- The jump from the loop exit (at 0x20ac) back to the generator's final word at 0x52d8. -/
def backJump := 0x22c0306f#32

/-- The 71 loop words of PR 996's rank generator and the jump back to its final word at 0x52d8,
written over dead runtime words at 0x1f90 (`holes`); RKursatV's table generator sits at 0x24e0. -/
def loopCode : List (BitVec 32) := RankBoot.CwGen.sl 13 71 ++ [backJump]

theorem loop_len : (RankBoot.CwGen.sl 13 71).length = 71 := rfl

theorem loopCode_len : loopCode.length = 72 := rfl

/-- Dead runtime words reused for the generators: `[0x1f90, 0x20b0)` (part of the unreachable
batch lookup/fresh code of `Sr.UO.signPost`) takes `loopCode`, `[0x24e0, 0x2550)` (part of the
unreachable `Left.driver`/`Left.markCode`) takes RKursatV's `FoldGen.tabCode`. -/
def holes : List (Nat × Nat) := [(0x1f90, 0x20b0), (0x24e0, 0x260c), (0x1afc, 0x1c48)]

/-- A block of `n` words at `a` lies after the entry word and outside both holes. -/
def clear (a n : Nat) : Bool :=
  decide (0x1004 ≤ a) && holes.all fun h => decide (a + 4 * n ≤ h.1) || decide (h.2 ≤ a)

/-- The packer's 24-word quad routine (`RvsPackP.quadCode`: `quadBody` and the jump into muladd at 0x651c),
written over the dead runtime words at 0x2550 (after `FoldGen.tabCode`, still inside the dead
`Left.driver`/`Left.markCode` words). -/
def quadWords : List (BitVec 32) := [0x01863583#32, 0x07f57393#32, 0x00139393#32, 0x00138393#32, 0x027585b3#32, 0x01063303#32,
  0x006585b3#32, 0x00755513#32, 0x07f57293#32, 0x00828293#32, 0x025585b3#32, 0x00863303#32,
  0x006585b3#32, 0x025383b3#32, 0x00755513#32, 0x0ff57293#32, 0x025585b3#32, 0x00063303#32,
  0x006585b3#32, 0x025383b3#32, 0x00855513#32, 0x02750533#32, 0xfe060613#32, 0x7710306f#32]

theorem quadWords_len : quadWords.length = 24 := rfl

/-- The packer's 41-word helper chain (`RvsPackP.seg6`: unpack, pack_path, emit_pair and the jump to emit_var
at 0x1e94), written over dead runtime words at 0x1afc (never-executed fallback-offer code). -/
def chainWords : List (BitVec 32) := [0x01655593#32, 0x00f5f593#32, 0x02e58593#32, 0x01755613#32, 0x1f867613#32, 0x47860613#32,
  0x00c55513#32, 0x3ff57513#32, 0x0006b303#32, 0x0086b383#32, 0x02068693#32, 0x02a3de33#32,
  0x02a3feb3#32, 0x020e9e93#32, 0x02035293#32, 0x005eeeb3#32, 0x02aed3b3#32, 0x02aefeb3#32,
  0x020e9e93#32, 0x02031293#32, 0x0202d293#32, 0x005eeeb3#32, 0x02aed2b3#32, 0x02039393#32,
  0x0053e533#32, 0x00be52b3#32, 0x00c70333#32, 0x00533023#32, 0x00058613#32, 0x04000293#32,
  0x40c282b3#32, 0x005e15b3#32, 0x0055d5b3#32, 0x011512b3#32, 0x005862b3#32, 0x0057b023#32,
  0x00878793#32, 0x00155813#32, 0xfff8c293#32, 0x00585833#32, 0x2f80006f#32]

theorem chainWords_len : chainWords.length = 41 := rfl

/-- The packer's 25-word stage 5 (`RvsPackP.seg5` with its emit_var call as `callAt 355 522`), written over
dead runtime words at 0x1ba0, right after the helper chain. -/
def seg5Words : List (BitVec 32) := [0x00002637#32, 0x80060613#32, 0x000026b7#32, 0x92068693#32, 0x00063503#32, 0x00863303#32,
  0x02031313#32, 0x00656533#32, 0x011512b3#32, 0x005862b3#32, 0x0057b023#32, 0x00878793#32,
  0x00155813#32, 0xfff8c293#32, 0x00585833#32, 0x01060613#32, 0xfcd668e3#32, 0x00063583#32,
  0x00863303#32, 0x02031313#32, 0x0065e5b3#32, 0x03300613#32, 0x29c00fef#32, 0x0107b023#32,
  0x00008067#32]

theorem seg5Words_len : seg5Words.length = 25 := rfl

/-- The packer's high Horner group (digits 4..6, `RvsPackP.g2Code`: 12 words and a jump to the low group),
written over dead runtime words at 0x25b0, right after the quad routine. -/
def g2Words : List (BitVec 32) := [0x03073583#32, 0x1fe00293#32, 0x025585b3#32, 0x02873283#32, 0x005585b3#32, 0x00300293#32,
  0x025585b3#32, 0x02073283#32, 0x005585b3#32, 0x00023537#32, 0x1cc50513#32, 0x74103fef#32,
  0xe24ff06f#32]

theorem g2Words_len : g2Words.length = 13 := rfl

/-- The packer's low Horner group (digits 0..3, `RvsPackP.g1Code`: 16 words and a jump to stage 5 at 0x1ba0),
written over dead runtime words at 0x1c04, right after stage 5. -/
def g1Words : List (BitVec 32) := [0x01873583#32, 0x00800293#32, 0x025585b3#32, 0x01073283#32, 0x005585b3#32, 0x00300293#32,
  0x025585b3#32, 0x00873283#32, 0x005585b3#32, 0x00800293#32, 0x025585b3#32, 0x00073283#32,
  0x005585b3#32, 0x00000537#32, 0x3c050513#32, 0x0dd04fef#32, 0xf5dff06f#32]

theorem g1Words_len : g1Words.length = 17 := rfl

/-- The packer's words 296..305 (`RvsPackP.t9Code`: chain-loop init, the 33-pass chain quad loop, the quad of
digits 7..10 and the jump to the high Horner group), written over dead runtime words at 0x25e4, right after
the high Horner group. -/
def t9Words : List (BitVec 32) := [0x02100f13#32, 0x21e20537#32, 0xfc350513#32, 0xf61fffef#32, 0xffff0f13#32, 0xfe0f18e3#32,
  0x23d3b537#32, 0xb2850513#32, 0xf4dfffef#32, 0xfa9ff06f#32]

theorem t9Words_len : t9Words.length = 10 := rfl

/-- The runtime with its entry word replaced and the two generators, the quad routine, the helper chain, stage 5, the last two Horner groups and the words 296..305 of the packer written over dead words. -/
def program (im : Image) (_pre : List Byte) : Image :=
  ⟨entry :: put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words) 1387 g2Words) 1400 t9Words,LzSg.data⟩

variable {im : Image} {pre : List Byte}

theorem code_at {p : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im p ws) (lo : clear p.toNat ws.length = true) : CodeAt (program im pre) p ws := by
  obtain ⟨l,al,last,pref⟩ := hc
  refine ⟨l,al,last,?_⟩
  simp [clear,holes] at lo
  let j := (p.toNat-0x1000)/4
  have e : (p.toNat-0x1000)/4 = (j-1)+1 := by unfold j; omega
  change ws <+: (entry :: put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words) 1387 g2Words) 1400 t9Words).drop _
  rw [e,List.drop_succ_cons]
  have pref' : ws <+: (im.code.drop 1).drop (j-1) := by
    rw [List.drop_drop,show 1+(j-1) = (p.toNat-0x1000)/4 by unfold j; omega]; exact pref
  refine put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix pref' ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [loopCode_len]; unfold j; omega
  · rw [FoldGen.tabCode_length]; unfold j; omega
  · rw [quadWords_len]; unfold j; omega
  · rw [chainWords_len]; unfold j; omega
  · rw [seg5Words_len]; unfold j; omega
  · rw [g1Words_len]; unfold j; omega
  · rw [g2Words_len]; unfold j; omega
  · rw [t9Words_len]; unfold j; omega

/-- Every block from 0x25b0 on lies above both holes. -/
theorem clear_of_ge {a : Nat} (n : Nat) (h : 0x260c ≤ a) : clear a n = true := by
  simp [clear,holes]; omega

theorem program_length (len : im.code.length = 6325) :
    (program im pre).code.length = 6325 := by
  have l0 : (im.code.drop 1).length = 6324 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 995 loopCode).length = 6324 := by
    rw [put_length (by rw [l0,loopCode_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode).length = 6324 := by
    rw [put_length (by rw [l1,FoldGen.tabCode_length]; decide),l1]
  have l3 : (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords).length = 6324 := by
    rw [put_length (by rw [l2,quadWords_len]; decide),l2]
  have l4 : (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords).length = 6324 := by
    rw [put_length (by rw [l3,chainWords_len]; decide),l3]
  have l5 : (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words).length = 6324 := by
    rw [put_length (by rw [l4,seg5Words_len]; decide),l4]
  have l6 : (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words).length = 6324 := by
    rw [put_length (by rw [l5,g1Words_len]; decide),l5]
  have l7 : (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words) 1387 g2Words).length = 6324 := by
    rw [put_length (by rw [l6,g2Words_len]; decide),l6]
  show (entry :: put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words) 1387 g2Words) 1400 t9Words).length = 6325
  rw [List.length_cons,put_length (by rw [l7,t9Words_len]; decide),l7]

theorem loop_at (len : im.code.length = 6325) : CodeAt (program im pre) 0x1f90 loopCode := by
  have l0 : (im.code.drop 1).length = 6324 := by rw [List.length_drop,len]
  refine ⟨by decide,by decide,by rw [loopCode_len]; decide,?_⟩
  change loopCode <+: (entry :: put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words) 1387 g2Words) 1400 t9Words).drop (995+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [l0]; decide)) (by rw [loopCode_len]; decide))
    (by rw [loopCode_len]; decide)) (by rw [loopCode_len]; decide)) (by rw [loopCode_len]; decide))
    (by rw [loopCode_len]; decide)) (by rw [loopCode_len]; decide))
    (by rw [loopCode_len]; decide)

theorem tab_at (len : im.code.length = 6325) : CodeAt (program im pre) 0x24e0 FoldGen.tabCode := by
  have l0 : (im.code.drop 1).length = 6324 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 995 loopCode).length = 6324 := by
    rw [put_length (by rw [l0,loopCode_len]; decide),l0]
  refine ⟨by decide,by decide,by rw [FoldGen.tabCode_length]; decide,?_⟩
  change FoldGen.tabCode <+: (entry :: put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words) 1387 g2Words) 1400 t9Words).drop (1335+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [l1]; decide)) (by rw [FoldGen.tabCode_length]; decide))
    (by rw [FoldGen.tabCode_length]; decide)) (by rw [FoldGen.tabCode_length]; decide))
    (by rw [FoldGen.tabCode_length]; decide)) (by rw [FoldGen.tabCode_length]; decide))
    (by rw [FoldGen.tabCode_length]; decide)

theorem quad_at (len : im.code.length = 6325) : CodeAt (program im pre) 0x2550 quadWords := by
  have l0 : (im.code.drop 1).length = 6324 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 995 loopCode).length = 6324 := by
    rw [put_length (by rw [l0,loopCode_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode).length = 6324 := by
    rw [put_length (by rw [l1,FoldGen.tabCode_length]; decide),l1]
  refine ⟨by decide,by decide,by rw [quadWords_len]; decide,?_⟩
  change quadWords <+: (entry :: put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words) 1387 g2Words) 1400 t9Words).drop (1363+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [l2]; decide)) (by rw [quadWords_len]; decide)) (by rw [quadWords_len]; decide))
    (by rw [quadWords_len]; decide)) (by rw [quadWords_len]; decide))
    (by rw [quadWords_len]; decide)

theorem chain_at (len : im.code.length = 6325) : CodeAt (program im pre) 0x1afc chainWords := by
  have l0 : (im.code.drop 1).length = 6324 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 995 loopCode).length = 6324 := by
    rw [put_length (by rw [l0,loopCode_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode).length = 6324 := by
    rw [put_length (by rw [l1,FoldGen.tabCode_length]; decide),l1]
  have l3 : (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords).length = 6324 := by
    rw [put_length (by rw [l2,quadWords_len]; decide),l2]
  refine ⟨by decide,by decide,by rw [chainWords_len]; decide,?_⟩
  change chainWords <+: (entry :: put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words) 1387 g2Words) 1400 t9Words).drop (702+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [l3]; decide)) (by rw [chainWords_len]; decide))
    (by rw [chainWords_len]; decide)) (by rw [chainWords_len]; decide))
    (by rw [chainWords_len]; decide)

theorem seg5_at (len : im.code.length = 6325) : CodeAt (program im pre) 0x1ba0 seg5Words := by
  have l0 : (im.code.drop 1).length = 6324 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 995 loopCode).length = 6324 := by
    rw [put_length (by rw [l0,loopCode_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode).length = 6324 := by
    rw [put_length (by rw [l1,FoldGen.tabCode_length]; decide),l1]
  have l3 : (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords).length = 6324 := by
    rw [put_length (by rw [l2,quadWords_len]; decide),l2]
  have l4 : (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords).length = 6324 := by
    rw [put_length (by rw [l3,chainWords_len]; decide),l3]
  refine ⟨by decide,by decide,by rw [seg5Words_len]; decide,?_⟩
  change seg5Words <+: (entry :: put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words) 1387 g2Words) 1400 t9Words).drop (743+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_at (by rw [l4]; decide))
    (by rw [seg5Words_len]; decide)) (by rw [seg5Words_len]; decide))
    (by rw [seg5Words_len]; decide)

theorem g1_at (len : im.code.length = 6325) : CodeAt (program im pre) 0x1c04 g1Words := by
  have l0 : (im.code.drop 1).length = 6324 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 995 loopCode).length = 6324 := by
    rw [put_length (by rw [l0,loopCode_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode).length = 6324 := by
    rw [put_length (by rw [l1,FoldGen.tabCode_length]; decide),l1]
  have l3 : (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords).length = 6324 := by
    rw [put_length (by rw [l2,quadWords_len]; decide),l2]
  have l4 : (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords).length = 6324 := by
    rw [put_length (by rw [l3,chainWords_len]; decide),l3]
  have l5 : (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words).length = 6324 := by
    rw [put_length (by rw [l4,seg5Words_len]; decide),l4]
  refine ⟨by decide,by decide,by rw [g1Words_len]; decide,?_⟩
  change g1Words <+: (entry :: put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words) 1387 g2Words) 1400 t9Words).drop (768+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_at (by rw [l5]; decide)) (by rw [g1Words_len]; decide))
    (by rw [g1Words_len]; decide)

theorem g2_at (len : im.code.length = 6325) : CodeAt (program im pre) 0x25b0 g2Words := by
  have l0 : (im.code.drop 1).length = 6324 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 995 loopCode).length = 6324 := by
    rw [put_length (by rw [l0,loopCode_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode).length = 6324 := by
    rw [put_length (by rw [l1,FoldGen.tabCode_length]; decide),l1]
  have l3 : (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords).length = 6324 := by
    rw [put_length (by rw [l2,quadWords_len]; decide),l2]
  have l4 : (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords).length = 6324 := by
    rw [put_length (by rw [l3,chainWords_len]; decide),l3]
  have l5 : (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words).length = 6324 := by
    rw [put_length (by rw [l4,seg5Words_len]; decide),l4]
  have l6 : (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words).length = 6324 := by
    rw [put_length (by rw [l5,g1Words_len]; decide),l5]
  refine ⟨by decide,by decide,by rw [g2Words_len]; decide,?_⟩
  change g2Words <+: (entry :: put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words) 1387 g2Words) 1400 t9Words).drop (1387+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_at (by rw [l6]; decide))
    (by rw [g2Words_len]; decide)

theorem t9_at (len : im.code.length = 6325) : CodeAt (program im pre) 0x25e4 t9Words := by
  have l0 : (im.code.drop 1).length = 6324 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 995 loopCode).length = 6324 := by
    rw [put_length (by rw [l0,loopCode_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode).length = 6324 := by
    rw [put_length (by rw [l1,FoldGen.tabCode_length]; decide),l1]
  have l3 : (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords).length = 6324 := by
    rw [put_length (by rw [l2,quadWords_len]; decide),l2]
  have l4 : (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords).length = 6324 := by
    rw [put_length (by rw [l3,chainWords_len]; decide),l3]
  have l5 : (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words).length = 6324 := by
    rw [put_length (by rw [l4,seg5Words_len]; decide),l4]
  have l6 : (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words).length = 6324 := by
    rw [put_length (by rw [l5,g1Words_len]; decide),l5]
  have l7 : (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words) 1387 g2Words).length = 6324 := by
    rw [put_length (by rw [l6,g2Words_len]; decide),l6]
  refine ⟨by decide,by decide,by rw [t9Words_len]; decide,?_⟩
  change t9Words <+: (entry :: put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words) 1387 g2Words) 1400 t9Words).drop (1400+1)
  rw [List.drop_succ_cons]
  exact put_at (by rw [l7]; decide)

theorem program_at (len : im.code.length = 6325)
    (boot : CodeAt (program im pre) 0x5144 embedded) :
    CodeAt (program im pre) 0x1000 [entry] ∧
    Schedule (program im pre) ∧
    CodeAt (program im pre) 0x5368 LzSg.stage := by
  obtain ⟨synth,stage⟩ := Fold91.split_code (a:=synthCode) (b:=LzSg.stage) boot
  rw [Fold91.next,synth_length] at stage
  refine ⟨?_,schedule synth,stage⟩
  apply CodeAt.of_append (pre:=[]) (post:=put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1335 FoldGen.tabCode) 1363 quadWords) 702 chainWords) 743 seg5Words) 768 g1Words) 1387 g2Words) 1400 t9Words)
  · rfl
  · rfl
  · decide

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)

abbrev setupSteps := NttBoot.bootSteps + synthSteps + LzSg.stageSteps + 12169
abbrev setupCycles := NttBoot.bootCycles + synthSteps + LzSg.stageSteps + 17299

theorem startup {s : MachineState} (len : im.code.length = 6325)
    (boot : CodeAt (program im pre) 0x5144 embedded)
    (driverAt : CodeAt (program im pre) 0x1604 (NttBoot.driver rear))
    (np : pre.length = 4896) (full : pre ++ FoldStream.dst = SigWindow.dst)
    (hp : s.pc = 0x1000) (hr0 : s.getReg .x2 = W 0xfff6a0)
    (empty0 : Blank s) (ld0 : DataAt LzSg.data 0xfff6a0 s)
    (hz : ∀ a : Word, 0xff2970 ≤ a.toNat → (a.toNat < 0xfff6a0 ∨ 0x1000000 ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t steps cost, Steps (program im pre) s steps cost t ∧
      steps ≤ setupSteps ∧ cost ≤ setupCycles ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W 0xfe05f0 ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ (pre ++ FoldStream.dst ++ tables ++ fixedTail)) 0xfe05f0 t ∧
      MemEqOutside [(0xfe05f0,0x1000000)] s t := by
  obtain ⟨hf,h,hs⟩ := program_at (pre:=pre) len boot
  let u0 := s.setPC 0x52a0
  have dec : decodeInstruction entry = some (.base (.JAL .x0 17056#21)) := rfl
  have su0 : Steps (program im pre) s 1 1 u0 :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp];rfl)
  have hg := loop_at (pre:=pre) len
  have hT : CodeAt (program im pre) 0x24e0 FoldGen.tabCode := tab_at len
  obtain ⟨f,sf,fp,f2,fd,fm⟩ := FoldGen.sg_fold_run h.foldGlue hT u0 rfl
    (MachineState.getReg_setPC.trans hr0)
    (fun i hi => MachineState.getMem_setPC.trans (ld0 i hi))
    (fun a lo hi => MachineState.getMem_setPC.trans (hz a (by omega) (.inl (by omega))))
  rw [← FoldGen.sg_fold_bytes] at fd
  have fm' (q : Word) (hq : q.toNat < 0xff3c90 ∨ 0xff4a40 ≤ q.toNat) : f.getMem q = s.getMem q :=
    (fm q hq).trans MachineState.getMem_setPC
  obtain ⟨u,k,hk,uk,up,ld,lc,um⟩ :=
    LzSg.run hs (CodeAt.sub h.prepare 0 3 (by decide))
      SigWindow.dst_len dst_match RankBoot.sgCompact_len comp_match f fp f2
      (fun i hi => (fm' _ (.inr (by
        rw [LzSg.data_length] at hi; rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (ld0 i hi))
      fd
      (fun a lo hor => (fm' a (by omega)).trans (hz a lo (by omega)))
  have hk' : k ≤ 61982 := hk
  have su : Steps (program im pre) s (1+12169+k) (1+17299+k) u := (su0.trans sf).trans uk
  have um' (q : Word) (hq : q.toNat < 0xff2970 ∨ 0x1000000 ≤ q.toNat) :
      u.getMem q = s.getMem q :=
    (um q (by simp;omega)).trans (fm' q (by omega))
  have empty : Blank u := by
    intro q lq uq
    exact (um' (W q) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)];omega))).trans (empty0 q lq uq)
  have hloop : CodeAt (program im pre) 0x1f90 (RankBoot.CwGen.sl 13 71) := CodeAt.sub hg 0 71 (by decide)
  have hback : CodeAt (program im pre) 0x20ac [0x22c0306f#32] := CodeAt.sub hg 71 1 (by decide)
  obtain ⟨v,uv,vp,vr,vz,vd,vm⟩ := restore (s:=u) h up empty ld lc np hloop hback full
  obtain ⟨x,i,c,vx,hi,hc',xp,xr,xd,xm⟩ :=
    install (s:=v) (a:=0xfe05f0) (suffix:=pre ++ FoldStream.dst ++ tables ++ fixedTail) driverAt ⟨2096368#21,rfl,rfl⟩ vp vr (by decide)
      (by rw [List.length_append,List.length_append,List.length_append,np,FoldStream.dst_len,table_bytes,tail_len];decide) vz vd
  refine ⟨x,_,_,(su.trans uv).trans vx,?_,?_,xp,xr,xd,?_⟩
  · unfold setupSteps synthSteps bootSteps LzSg.stageSteps;omega
  · unfold setupCycles synthSteps bootCycles LzSg.stageSteps;omega
  · intro q hq
    have out : q.toNat < 0xfe05f0 ∨ 0x1000000 ≤ q.toNat := hq _ (List.mem_cons_self ..)
    exact (xm q (by simp at hq ⊢;omega)).trans ((vm q hq).trans (um' q (by omega)))

end ShrincsGolfCandidate.S2769.Machine.DpBoot
