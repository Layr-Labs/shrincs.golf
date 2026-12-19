-- Modified 2026-12-18 (Yukon, V-t: the verifier's fold tables from 36 descriptor bytes (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a)): sections 1-10 (the generator, its model and `tab_run`, the table identities) moved to the end of `VdpInstall` so that the verifier start-up can use them; this file keeps the keygen part.
-- Modified 2026-12-18 (Yukon, K6: the keygen book is unpacked straight to 0xfff690 from a stream above it, no book move; idea: kasimir47, submission 6439128f): the keygen glue is `mv a0,a1` and the table arguments, the tail `addi sp,a1,-864; j 0x27f4` (34 words; the book move and its loop proof are gone); `kg_gen_run` starts with sp at the descriptors.
-- Modified 2026-12-18 (Yukon, K5b: keygen schedule glue branches, ascent without x18 reloads or the defaults jump, order subroutine after the ascent; keygen schedule cuts: RKursatV, submission b9562a43): the keygen glue is at 0x2a70 (24 bytes lower).
-- Modified 2026-12-18 (Yukon, K5a: keygen fold set-up from registers already set, keygen code from 0x15ac moves -8; keygen fold set-up: RKursatV, submission b9562a43): the keygen glue is at 0x2a88 (8 bytes lower).
-- Modified 2026-12-18 (Yukon, X8: keygen stage falls through into the glue, table body inline; keygen fall-through: iwantaname21, submission 733dc9e1): the keygen glue (at 0x2a90 after the falling-through stage) runs the table generator's body (`tabBody`, 27 words) inline and ends with `j 0x2814`; `tab_body_run` is `tab_run` without the return; kg_gen_run takes 5,934 steps.
-- Modified 2026-12-16. Relocate keygen startup after sharing the fallback sorter.
-- Modified 2026-12-17 (Yukon): key generation replaced by RKursatV's PR 998 version (61aa268a); PR 998 already shares the sorter, so the sorter change above is superseded.
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Modified 2026-12-17 (Yukon, keygen v7): one keygen chain loop serves both chain kinds; bit 2 of x8 skips the absorbing words of each turn.
-- Modified 2026-12-17 (Yukon, keygen v6): the two keygen chain headers share one head; bit 2 of the call base x8 picks the plain or the absorbing loop.
-- Modified 2026-12-17 (Yukon, keygen v5): the keygen leaf runs its plain and absorbing pairs in one loop; calls go through x8 and the loops stop at an end pointer in x15.
-- Modified 2026-12-17 (Yukon, keygen v4): keygen chain calls run in three counted loops; x14, x15 and x9 walk the pairs, the passes and the roots.
-- Modified 2026-12-17 (Yukon, keygen v3): keygen chains call two shared headers with jal x4; x21, x24 and x17 carry from chain to chain.
-- Modified 2026-12-17 (Yukon, keygen d72): the keygen schedule calls the selector's sorter; its duplicate copy is gone.
-- Modified 2026-12-17 (Yukon, keygen v1h): keygen chains call two shared loop bodies with jal x4.
-- Adapted 2026-12-16 by PiHiker from @prasincs PR 982, 2b6adb629ad. Reuse the proven table generator with a relocated keygen prologue and stack reset.
-- Modified 2026-12-16 (Yukon, link A2): fold tables generated at boot; base hashsmasher420 PR 979 (4553fa5f), itself from matejbester PR 974.
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.WotsDpRows

/-! # Fold table generator (`FoldGen`, link A2)

`tabCode` (28 words, position independent, used here in key generation) writes one
padded fold table: 9 rows of `W` four-byte cells and one zero cell. Row `i` reads one descriptor
halfword `e`; cell 0 is zero and cell `d ≥ 1` follows
`q ← (q % m + 1 + e % 16) % 16`, `e ← e / 16`, `M ← M ||| 0x8000 * 2^q`, cell = `(72 q + M) % 2^32`,
from `q = 0`, `M = 0x35c0`. `tab_run` proves the cells written (`Wrote`), the frame and the cost;
`tabWords_odd/even` identify the cells with `paddedFoldTable`. Kernel-checked: no kernel-skip option in this file. -/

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

private theorem mem24 : MEMORY_BYTES = 2 ^ 24 := rfl

/-! ### 11. Keygen: one table at `0xfff9f0` (Yukon K6: the book is unpacked in place) -/

/-- Yukon K6 (idea: kasimir47, submission 6439128f): `mv a0,a1` (the table base, from the decoder's
cursor), then the table arguments. -/
def kgGlueCode : List (BitVec 32) := [
  0x00058513#32, 0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32]

/-- After the inlined table body: `addi sp,a1,-864; j 0x27f4` (`sp` = the book, from the decoder's cursor). -/
def kgTailCode : List (BitVec 32) := [0xca058113#32, 0xd01ff06f#32]

/-- At `0x2a70`, right after the keygen unpacking stage that falls through into it (Yukon X8; keygen fall-through: iwantaname21, submission 733dc9e1):
the table arguments, the table generator's body inline, and `j 0x27f4` (the transform generator).
Yukon K6: the book is already at `0xfff690` (no move). -/
def kgGenCode : List (BitVec 32) := kgGlueCode ++ (tabBody ++ kgTailCode)

theorem kgGenCode_length : kgGenCode.length = 34 := rfl

/-- Keygen data suffix: 9 descriptor halfwords and 14 zero bytes. -/
def kgDesc : List Byte := descBytes descOdd ++ List.replicate 14 0

theorem kgDesc_length : kgDesc.length = 32 := rfl

theorem kgDesc_halves : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((kgDesc.drop (8 * (i / 4))).take 8)) (i % 4)).toNat = descOdd.getD i 0 := by
  decide


abbrev kgG2Code : List (BitVec 32) := (kgGenCode.drop 0).take 5
shrincs_block kgG2Block := symRun {} kgG2Code 0x1000#64 5

theorem dataAt_drop {xs ys : List Byte} {base : Nat} {s : MachineState} (h : DataAt (xs ++ ys) base s)
    (hx : xs.length % 8 = 0) : DataAt ys (base + xs.length) s := by
  intro i hi
  have := h (xs.length / 8 + i) (by rw [List.length_append]; omega)
  rw [show base + 8 * (xs.length / 8 + i) = base + xs.length + 8 * i by omega,
    show 8 * (xs.length / 8 + i) = xs.length + 8 * i by omega, ← List.drop_drop, List.drop_left] at this
  exact this


def resetCode : List (BitVec 32) := (kgGenCode.drop 32).take 2
shrincs_block resetBlock := symRun {} resetCode 0x2a88#64 2

theorem kg_gen_run {im : Image} (hc : CodeAt im 0x2a08#64 kgGenCode) (s : MachineState)
    (hpc : s.pc = 0x2a08#64) (hx2 : s.getReg .x2 = W 0xffffe0) (hx11 : s.getReg .x11 = W 0xfff9f0)
    (hD : DataAt kgDesc 0xffffe0 s) :
    ∃ t, Steps im s 5392 7660 t ∧ t.pc = 0x278c#64 ∧ t.getReg .x2 = W 0xfff690 ∧
      DataAt (paddedFoldTable (row91 3)) 0xfff9f0 t ∧
      (∀ k : Word, k.toNat < 0xfff9f0 ∨ 0x1000000 ≤ k.toNat → t.getMem k = s.getMem k) := by
  have hmem := mem24
  have hcT : CodeAt im 0x2a1c#64 tabBody := CodeAt.sub hc 5 27 (by decide)
  -- a0 = table (the decoder's cursor), t5, t6, a2, a3
  have hc3 : CodeAt im (0x2a08#64 + W 0) kgG2Code := CodeAt.sub hc 0 5 (by decide)
  let u3 := kgG2Block.res.st.toState s (kgG2Block.res.pc.eval s + ((0x2a08#64 + W 0) - 0x1000#64))
  have hr3 : Steps im s 5 5 u3 := symRun_reloc kgG2Block (by decide) hc3 s (by rw [hpc]; rfl) trivial
  have hu3_pc : u3.pc = 0x2a1c#64 := by simp only [u3, SymState.toState_pc, kgG2Block.res, E.eval]; rfl
  have hu3_pres : RegsPreserved [.x10, .x12, .x13, .x30, .x31] s u3 := SymState.regsPreserved rfl s _
  have hu3_mem : ∀ a, u3.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu3_10 : u3.getReg .x10 = W 0xfff9f0 := by
    simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval, hx11]
  have hu3_12 : u3.getReg .x12 = W 42 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_13 : u3.getReg .x13 = W 7 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_30 : u3.getReg .x30 = W 32768 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_31 : u3.getReg .x31 = W 72 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_2 : u3.getReg .x2 = W 0xffffe0 := (hu3_pres .x2 (by decide)).trans hx2
  have hu3_11 : u3.getReg .x11 = W 0xfff9f0 := (hu3_pres .x11 (by decide)).trans hx11
  have hdesc : ∀ i < 9, (u3.getHalfword (W (0xffffe0 + 2 * i))).toNat = descOdd.getD i 0 := by
    intro i hi
    have e0 : u3.getHalfword (W (0xffffe0 + 2 * i)) = s.getHalfword (W (0xffffe0 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [hu3_mem]
    rw [e0, half_of_dataAt hD (by decide) (by rw [kgDesc_length]; decide) i (by rw [kgDesc_length]; omega),
      kgDesc_halves i hi]
  obtain ⟨u5, hr5, hu5_pc, hw5, -, -, hu5_pres⟩ :=
    tab_body_run hcT (m := 7) (w := 43) (base := 0xfff9f0) (dp := 0xffffe0) (ds := descOdd) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u3 hu3_pc
      hu3_2 hu3_10 hu3_12 hu3_13 hu3_30 hu3_31 hdesc
  have hu5_pc' : u5.pc = 0x2a88#64 := by rw [hu5_pc]; rfl
  have hu5_11 : u5.getReg .x11 = W 0xfff9f0 := (hu5_pres .x11 (by decide)).trans hu3_11
  -- sp = the book, from the decoder's cursor; on to the transform generator
  have hdr : CodeAt im 0x2a88#64 resetCode := CodeAt.sub hc 32 2 (by decide)
  have hj2 := symRun_sound resetBlock hdr u5 hu5_pc' trivial
  let v := resetBlock.res.toState u5
  have hmem6 : ∀ q, v.getMem q = u5.getMem q := SymState.memEq_of_nil rfl u5 _
  have hv2 : v.getReg .x2 = W 0xfff690 := by
    simp only [v, Result.toState_getReg, resetBlock.res, RegFile.get, E.eval, BinOp.eval, hu5_11] ; decide
  refine ⟨v, Steps.of_eq ((hr3.trans hr5).trans hj2)
    (by rw [show resetBlock.res.steps = 2 from rfl]; unfold tabBodySteps; norm_num)
    (by rw [show resetBlock.res.cycles = 2 from rfl]; unfold tabBodyCycles; norm_num), rfl, hv2,
    ?_, ?_⟩
  · intro i hi
    rw [hmem6, ← tabWords_odd3]
    rw [← tabWords_odd3] at hi
    exact dataAt_of_cells (t := u5) hw5.cells (by decide)
      (by rw [tabCells_length _ _ _ (by decide)]; decide) i hi
  · intro k hk
    have hk5 : u5.getMem k = u3.getMem k := by
      refine hw5.keys k ?_
      rw [tabCells_length _ _ _ (by decide)]
      change k.toNat < 0xfff9f0 ∨ 0x1000000 ≤ k.toNat
      omega
    rw [hmem6, hk5, hu3_mem]

end ShrincsGolfCandidate.S2769.Machine.FoldGen
