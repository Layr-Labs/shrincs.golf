-- Modified 2026-12-19 (Yukon, keygen K3): the keygen fallback's left entry load, `addi x4,x15,0` and full-width reduction (row loop 0x250c, bucket build 0x230c on the K2 image) become calls (`jal x1`) of one 23-word body `leftBodyK` after the row loop's `rowBodyK`, in keygen-only copies (`batchBuildCodeK`, `batchHeadUseCodeK`, `rowsCodeK`); the signer keeps the shared definitions; keygen 7,217 -> 7,145 bytes (-72).
-- Modified 2026-12-19 (Yukon, verify T2): sections 1..9 (RKursatV's fold table generator `tabCode` from public PR 998, submission 61aa268a, its proof `tab_run` and the table identities) move unchanged to VdpStart.lean, which the verifier's start-up now uses and which this file imports; the key generation part stays.
-- Modified 2026-12-19 (Yukon, keygen K2): the keygen schedule's two `rowMarks` copies (0x2498, 0x2594) become calls (mode word + `jal x1`) of one body after the row loop's exit jump, in keygen-only copies of the row loop (section RowsLoopK); the signer's copy of the schedule keeps the shared definitions; keygen PCs from 0x25fc on move down by 88 bytes; keygen 7,305 -> 7,217 bytes (-88).
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43); RKursatV's keygen u18 cut from PR 1029 (b9562a43); RKursatV's keygen sch cut from PR 1029 (b9562a43); RKursatV's keygen ord cut from PR 1029 (b9562a43); RKursatV's keygen dfr cut from PR 1029 (b9562a43)): M7's 41-word glue moves from 0x2a90 to 0x2a70 and returns to the NTT driver at 0x27f4 (was 0x2814); its words are unchanged.
-- Modified 2026-12-18 (Yukon, short keygen decoder in the fall-through stage): YBHM056's 19-word one-byte-distance decoder and packed stream (PR 1024, 4c9c375c; shared limit setup after mdvillagra fb3613be) replace the 26-word loop of the stage at 0x2a34, which keeps its four setup words and still falls through into the glue, now at 0x2a90; keygen 7,337 bytes, total 45,001 bytes.
-- Modified 2026-12-18 (Yukon, keygen inline): the unpacking stage now sits at 0x2a34 and falls through into the glue; the glue runs the table generator body inline and resets sp itself (no jal/ret); keygen 7,365 bytes, total 47,901 bytes.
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
import ShrincsGolfCandidate.Match.Machine.VdpStart

/-! # Fold table generator, key generation part (sections 1..9, the generator `tabCode` and its proof, are in
`VdpStart.lean` since Yukon T2, where the verifier uses them too). -/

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

/-! ### 11. Keygen: move the book down, then one table at `0xfff9f0` (body inline) -/

def kgGlueCode : List (BitVec 32) := [
  0xd7010513#32, 0xa1010393#32, 0x00013283#32, 0x0053b023#32, 0x00810113#32, 0x00838393#32, 0xfea398e3#32,
  0x00008f37#32, 0x04800f93#32, 0x02a00613#32, 0x00700693#32]

/-- After the generator body: `sp` = `0xfff690`, then `j 0x2814` (the transform generator). -/
-- Merge M8: with RKursatV's keygen cuts (PR 1029) the transform generator is at 0x27f4; the jump word is unchanged (it moved down by 32 bytes with its target).
def kgResetCode : List (BitVec 32) := [0x00fff137#32, 0x69010113#32, 0xce5ff06f#32]

/-- Placed in the keygen image at `0x2a90`, right after the unpacking stage; the generator body
runs inline (no call or return) and the code ends with `j 0x2814`. -/
-- Merge M8: at 0x2a70, ending with `j 0x27f4`.
def kgGenCode : List (BitVec 32) := kgGlueCode ++ (tabBody ++ kgResetCode)

theorem kgGenCode_length : kgGenCode.length = 41 := rfl

/-- Keygen data suffix: 9 descriptor halfwords and 14 zero bytes. -/
def kgDesc : List Byte := descBytes descOdd ++ List.replicate 14 0

theorem kgDesc_length : kgDesc.length = 32 := rfl

theorem kgDesc_halves : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((kgDesc.drop (8 * (i / 4))).take 8)) (i % 4)).toNat = descOdd.getD i 0 := by
  decide

abbrev kgG1Code : List (BitVec 32) := (kgGenCode.drop 0).take 2
abbrev kgCopyCode : List (BitVec 32) := (kgGenCode.drop 2).take 5
abbrev kgG2Code : List (BitVec 32) := (kgGenCode.drop 7).take 4
shrincs_block kgG1Block := symRun {} kgG1Code 0x1000#64 2
shrincs_block kgCopyBlock := symRun {} kgCopyCode 0x1000#64 5
shrincs_block kgG2Block := symRun {} kgG2Code 0x1000#64 4

theorem copy_loop_run {im : Image} {loopPc : Word} (hcode : CodeAt im loopPc kgCopyCode)
    (src0 dst0 count : Nat) (hs8 : src0 % 8 = 0) (hd8 : dst0 % 8 = 0)
    (hshi : src0 + 8 * count ≤ MEMORY_BYTES) (hdlo : dst0 + 8 * count ≤ src0) :
    ∀ (rem i : Nat) (s : MachineState), 1 ≤ rem → i + rem = count → s.pc = loopPc →
      s.getReg .x2 = W (src0 + 8 * i) → s.getReg .x7 = W (dst0 + 8 * i) → s.getReg .x10 = W (dst0 + 8 * count) →
      ∃ t, Steps im s (5 * rem) (5 * rem) t ∧ t.pc = loopPc + W 20 ∧
        (∀ j, i ≤ j → j < count → t.getMem (W (dst0 + 8 * j)) = s.getMem (W (src0 + 8 * j))) ∧
        (∀ k : Word, (k.toNat < dst0 + 8 * i ∨ dst0 + 8 * count ≤ k.toNat) → t.getMem k = s.getMem k) ∧
        t.getReg .x2 = W (src0 + 8 * count) ∧ RegsPreserved [.x2, .x5, .x7] s t := by
  have hmem := mem24
  intro rem
  induction rem with
  | zero => intro i s h1; omega
  | succ rem' ih =>
    intro i s _ hsum hp h2 h7 h10
    have hoblig : kgCopyBlock.res.obligs s := by
      simp only [Result.obligs, kgCopyBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero, h2, h7]
      have ha1 : accessValid (W (src0 + 8 * i)) 8 = true := accessValid_of_align8 (by omega) (by omega)
      have ha2 : accessValid (W (dst0 + 8 * i)) 8 = true := accessValid_of_align8 (by omega) (by omega)
      simp [ha1, ha2]
    let u := kgCopyBlock.res.st.toState s (kgCopyBlock.res.pc.eval s + (loopPc - 0x1000#64))
    have hrun : Steps im s 5 5 u := symRun_reloc kgCopyBlock (by decide) hcode s hp hoblig
    have hu_dst : u.getMem (W (dst0 + 8 * i)) = s.getMem (W (src0 + 8 * i)) := by
      simp only [u, SymState.toState_getMem, kgCopyBlock.res, memEval_cons, memEval_nil, Addr.eval, E.eval,
        BitVec.add_zero, h2, h7, if_pos rfl, if_true]
    have hu_out : ∀ k : Word, k ≠ W (dst0 + 8 * i) → u.getMem k = s.getMem k := by
      intro k hk
      simp only [u, SymState.toState_getMem, kgCopyBlock.res, memEval_cons, memEval_nil, Addr.eval, E.eval,
        BitVec.add_zero, h7, if_neg hk]
    have hu_pres : RegsPreserved [.x2, .x5, .x7] s u := SymState.regsPreserved rfl s _
    have hu2 : u.getReg .x2 = W (src0 + 8 * (i + 1)) := by
      simp only [u, SymState.toState_getReg, kgCopyBlock.res, RegFile.get, E.eval, BinOp.eval, h2]
      rw [bv_ofNat_add, show src0 + 8 * i + 8 = src0 + 8 * (i + 1) by ring]
    have hu7 : u.getReg .x7 = W (dst0 + 8 * (i + 1)) := by
      simp only [u, SymState.toState_getReg, kgCopyBlock.res, RegFile.get, E.eval, BinOp.eval, h7]
      rw [bv_ofNat_add, show dst0 + 8 * i + 8 = dst0 + 8 * (i + 1) by ring]
    have hev : kgCopyBlock.res.pc.eval s =
        if (W (dst0 + 8 * (i + 1)) != W (dst0 + 8 * count)) = true then 0x1000#64 + 4 * 0 else 0x1000#64 + 4 * 5 := by
      simp only [kgCopyBlock.res, E.eval, CmpOp.eval, BinOp.eval, h7, h10]
      rw [bv_ofNat_add, show dst0 + 8 * i + 8 = dst0 + 8 * (i + 1) by ring]; rfl
    have hkey : ∀ k : Word, (k.toNat < dst0 + 8 * i ∨ dst0 + 8 * (i + 1) ≤ k.toNat) → k ≠ W (dst0 + 8 * i) := by
      intro k hk e; rw [e, bv_ofNat_toNat_of_lt (by omega)] at hk; omega
    cases rem' with
    | zero =>
      have hupc : u.pc = loopPc + W 20 := by
        dsimp only [u]
        rw [SymState.toState_pc, hev, show i + 1 = count by omega, bne_self_eq_false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_eq loopPc _ _ rfl
      refine ⟨u, by simpa using hrun, hupc, ?_, ?_, by rw [hu2, show i + 1 = count by omega], hu_pres⟩
      · intro j hj1 hj2; obtain rfl : j = i := by omega
        exact hu_dst
      · intro k hk; exact hu_out k (hkey k (by omega))
    | succ rem'' =>
      have hne : (W (dst0 + 8 * (i + 1)) != W (dst0 + 8 * count)) = true := by
        rw [bne_iff_ne]
        intro e; have := congrArg BitVec.toNat e
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      have hupc : u.pc = loopPc := by
        dsimp only [u]
        rw [SymState.toState_pc, hev, hne]
        simp only [↓reduceIte]
        exact (bv_reloc_eq loopPc _ _ rfl).trans (BitVec.add_zero _)
      obtain ⟨t, hrt, htpc, htdst, htout, ht2, htpres⟩ :=
        ih (i + 1) u (by omega) (by omega) hupc hu2 hu7 ((hu_pres .x10 (by decide)).trans h10)
      refine ⟨t, Steps.of_eq (hrun.trans hrt) (by omega) (by omega), htpc, ?_, ?_, ht2,
        hu_pres.trans htpres (fun _ h => h) (fun _ h => h)⟩
      · intro j hj1 hj2
        by_cases hji : j = i
        · subst hji
          rw [htout _ (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)), hu_dst]
        · have hs : u.getMem (W (src0 + 8 * j)) = s.getMem (W (src0 + 8 * j)) :=
            hu_out _ (hkey _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))
          rw [htdst j (by omega) hj2, hs]
      · intro k hk
        rw [htout k (by omega), hu_out k (hkey k (by omega))]

theorem dataAt_drop {xs ys : List Byte} {base : Nat} {s : MachineState} (h : DataAt (xs ++ ys) base s)
    (hx : xs.length % 8 = 0) : DataAt ys (base + xs.length) s := by
  intro i hi
  have := h (xs.length / 8 + i) (by rw [List.length_append]; omega)
  rw [show base + 8 * (xs.length / 8 + i) = base + xs.length + 8 * i by omega,
    show 8 * (xs.length / 8 + i) = xs.length + 8 * i by omega, ← List.drop_drop, List.drop_left] at this
  exact this

def resetCode : List (BitVec 32) := (kgGenCode.drop 38).take 3
shrincs_block resetBlock := symRun {} resetCode 0x2a68#64 3

theorem kg_gen_run {im : Image} (hc : CodeAt im 0x29d0#64 kgGenCode) (s : MachineState)
    (hpc : s.pc = 0x29d0#64) (hx2 : s.getReg .x2 = W 0xfffc80) (hD : DataAt kgDesc 0xffffe0 s) :
    ∃ t, Steps im s 5934 8202 t ∧ t.pc = 0x2754#64 ∧ t.getReg .x2 = W 0xfff690 ∧
      (∀ j < 108, t.getMem (W (0xfff690 + 8 * j)) = s.getMem (W (0xfffc80 + 8 * j))) ∧
      DataAt (paddedFoldTable (row91 3)) 0xfff9f0 t ∧
      (∀ k : Word, k.toNat < 0xfff690 ∨ 0x1000000 ≤ k.toNat → t.getMem k = s.getMem k) := by
  have hmem := mem24
  have hcT : CodeAt im 0x29fc#64 tabBody := CodeAt.sub hc 11 27 (by decide)
  -- a0 = table, t2 = book destination
  have hc1 : CodeAt im (0x29d0#64 + W 0) kgG1Code := CodeAt.sub hc 0 2 (by decide)
  let u1 := kgG1Block.res.st.toState s (kgG1Block.res.pc.eval s + ((0x29d0#64 + W 0) - 0x1000#64))
  have hr1 : Steps im s 2 2 u1 := symRun_reloc kgG1Block (by decide) hc1 s (by rw [hpc]; rfl) trivial
  have hu1_pc : u1.pc = 0x29d8#64 := by simp only [u1, SymState.toState_pc, kgG1Block.res, E.eval]; rfl
  have hu1_pres : RegsPreserved [.x7, .x10] s u1 := SymState.regsPreserved rfl s _
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hu1_10 : u1.getReg .x10 = W (0xfff690 + 8 * 108) := by
    simp only [u1, SymState.toState_getReg, kgG1Block.res, RegFile.get, E.eval, BinOp.eval, hx2]; rfl
  have hu1_7 : u1.getReg .x7 = W (0xfff690 + 8 * 0) := by
    simp only [u1, SymState.toState_getReg, kgG1Block.res, RegFile.get, E.eval, BinOp.eval, hx2]; rfl
  have hu1_2 : u1.getReg .x2 = W (0xfffc80 + 8 * 0) := (hu1_pres .x2 (by decide)).trans hx2
  -- copy loop
  have hcC : CodeAt im 0x29d8#64 kgCopyCode := CodeAt.sub hc 2 5 (by decide)
  obtain ⟨u2, hr2, hu2_pc, hu2_dst, hu2_out, hu2_2, hu2_pres⟩ :=
    copy_loop_run hcC 0xfffc80 0xfff690 108 (by decide) (by decide) (by decide) (by decide) 108 0 u1
      (by decide) rfl hu1_pc hu1_2 hu1_7 hu1_10
  -- t5, t6, a2, a3
  have hc3 : CodeAt im (0x29d0#64 + W 28) kgG2Code := CodeAt.sub hc 7 4 (by decide)
  let u3 := kgG2Block.res.st.toState u2 (kgG2Block.res.pc.eval u2 + ((0x29d0#64 + W 28) - 0x1000#64))
  have hr3 : Steps im u2 4 4 u3 := symRun_reloc kgG2Block (by decide) hc3 u2 (by rw [hu2_pc]; rfl) trivial
  have hu3_pc : u3.pc = 0x29fc#64 := by simp only [u3, SymState.toState_pc, kgG2Block.res, E.eval]; rfl
  have hu3_pres : RegsPreserved [.x12, .x13, .x30, .x31] u2 u3 := SymState.regsPreserved rfl u2 _
  have hu3_mem : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil rfl u2 _
  have hu3_12 : u3.getReg .x12 = W 42 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_13 : u3.getReg .x13 = W 7 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_30 : u3.getReg .x30 = W 32768 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hu3_31 : u3.getReg .x31 = W 72 := by simp only [u3, SymState.toState_getReg, kgG2Block.res, RegFile.get, E.eval]
  have hdesc : ∀ i < 9, (u3.getHalfword (W (0xffffe0 + 2 * i))).toNat = descOdd.getD i 0 := by
    intro i hi
    have e0 : u3.getHalfword (W (0xffffe0 + 2 * i)) = s.getHalfword (W (0xffffe0 + 2 * i)) := by
      unfold MachineState.getHalfword
      rw [hu3_mem, hu2_out _ (Or.inr (by rw [align_toNat (by omega)]; omega)), hu1_mem]
    rw [e0, half_of_dataAt hD (by decide) (by rw [kgDesc_length]; decide) i (by rw [kgDesc_length]; omega),
      kgDesc_halves i hi]
  obtain ⟨u5, hr5, hu5_pc, hw5, -, -, -⟩ :=
    tab_body_run hcT (m := 7) (w := 43) (base := 0xfff9f0) (dp := 0xffffe0) (ds := descOdd) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u3 hu3_pc
      (by rw [hu3_pres .x2 (by decide), hu2_2])
      (by rw [hu3_pres .x10 (by decide), hu2_pres .x10 (by decide), hu1_10])
      hu3_12 hu3_13 hu3_30 hu3_31 hdesc
  have hu5_pc' : u5.pc = 0x2a68#64 := by rw [hu5_pc]; rfl
  -- Restore the logical data base required by the compressed NTT entry.
  have hdr : CodeAt im 0x2a68#64 resetCode := CodeAt.sub hc 38 3 (by decide)
  have hj2 := symRun_sound resetBlock hdr u5 hu5_pc' trivial
  let v := resetBlock.res.toState u5
  have hmem6 : ∀ q, v.getMem q = u5.getMem q := SymState.memEq_of_nil rfl u5 _
  have hmem5 : ∀ k : Word, k.toNat < 0xfff9f0 → u5.getMem k = u2.getMem k := fun k hk =>
    (hw5.keys k (Or.inl (by omega))).trans (hu3_mem k)
  refine ⟨v, Steps.of_eq (((((hr1.trans hr2).trans hr3).trans hr5).trans hj2))
    (by rw [show resetBlock.res.steps = 3 from rfl]; unfold tabBodySteps; norm_num)
    (by rw [show resetBlock.res.cycles = 3 from rfl]; unfold tabBodyCycles; norm_num), rfl, rfl,
    ?_, ?_, ?_⟩
  · intro j hj
    rw [hmem6, hmem5 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega),
      hu2_dst j (by omega) hj, hu1_mem]
  · intro i hi
    rw [hmem6, ← tabWords_odd3]
    rw [← tabWords_odd3] at hi
    exact dataAt_of_cells (t := u5) hw5.cells (by decide)
      (by rw [tabCells_length _ _ _ (by decide)]; decide) i hi
  · intro k hk
    have hk5 : u5.getMem k = u2.getMem k := by
      refine (hw5.keys k ?_).trans (hu3_mem k)
      rw [tabCells_length _ _ _ (by decide)]
      change k.toNat < 0xfff9f0 ∨ 0x1000000 ≤ k.toNat
      omega
    rw [hmem6, hk5, hu2_out k (by omega), hu1_mem]

end ShrincsGolfCandidate.S2769.Machine.FoldGen
