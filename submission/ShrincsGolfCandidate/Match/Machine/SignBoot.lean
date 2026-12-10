import ShrincsGolfCandidate.Match.Machine.SgGen
import ShrincsGolfCandidate.Match.Machine.MtExpandV
import ShrincsGolfCandidate.Match.Machine.RodecNib

namespace ShrincsGolfCandidate.S2769.Machine.SignBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! The sign start-up: `j sg_gen`, the search-table generator, `addi sp, sp, 14; j`, the four weighted tables
(`MtExpandV`, the verifier's copy, same data at the same addresses; it leaves `t1 = 0xfffa70`), `lui t3; ld t6, -208(sp); j`
(`3 << 56` from the padding of the data, `a7 = 1` from the generator), the loop of `RodecNib` (split between `sg_ro_pad` and `open_pad`),
then `addi sp, s11, -768; j 0x1004`. -/

private def entryCode := CODE_sg_start.take 1
private def prepareCode := (CODE_open_pad.drop 16).take 2
private def init1Code := (CODE_SG_mt_boot.drop 26).take 3
private def endCode := (CODE_open_pad.drop 32).take 2

shrincs_block sgEntry := symRun {} entryCode 0x1000#64 2
shrincs_block sgPrepare := symRun {} prepareCode 0x2f58#64 3
shrincs_block sgInit1 := symRun {} init1Code 0x3ae4#64 4
shrincs_block sgEnd := symRun {} endCode 0x2f98#64 3

private theorem codeAt_mt : CodeAt signImage SG_PC_sg_mt_boot MtExpandV.words := by
  have h := CodeAt.sub codeAt_SG_mt_boot 0 26 (by decide)
  have e : CODE_SG_mt_boot.take 26 = MtExpandV.words := by decide +kernel
  rw [List.drop_zero, e] at h
  exact h

private theorem sg_split : RodecNib.SplitCodeG signImage 0x223c#64 0x2244#64 0x2f74#64 0x2f94#64 true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (signImage.code.drop 1172).take 8 = (RodecNib.rodecNibCode.take 13).drop 5 := by decide +kernel
    exact h ▸ List.take_prefix 8 (signImage.code.drop 1172)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (signImage.code.drop 1180).take 3 = RodecNib.rnBlkOffSg := by decide +kernel
    exact h ▸ List.take_prefix 3 (signImage.code.drop 1180)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (signImage.code.drop 1183).take 8 = (RodecNib.rodecNibCode.drop 16).take 8 := by decide +kernel
    exact h ▸ List.take_prefix 8 (signImage.code.drop 1183)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (signImage.code.drop 1169).take 3 = RodecNib.rnBlkNegSg ++ RodecNib.rnBlkRepSg := by decide +kernel
    exact h ▸ List.take_prefix 3 (signImage.code.drop 1169)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (signImage.code.drop 2012).take 1 = (RodecNib.rodecNibCode.drop 28).take 1 := by decide +kernel
    exact h ▸ List.take_prefix 1 (signImage.code.drop 2012)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (signImage.code.drop 2013).take 8 = RodecNib.rnBlkNibLoop := by decide +kernel
    exact h ▸ List.take_prefix 8 (signImage.code.drop 2013)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (signImage.code.drop 2021).take 1 = RodecNib.rnBlkNibEndSg := by decide +kernel
    exact h ▸ List.take_prefix 1 (signImage.code.drop 2021)

private theorem wordOfBytes (s : MachineState) (a : Nat) (hal : a % 8 = 0)
    (hra : a + 8 < 2 ^ 64) (w : Word)
    (h : ∀ b < 8, s.getByte (BitVec.ofNat 64 (a + b)) = extractByte w b) :
    s.getMem (BitVec.ofNat 64 a) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  let addr := BitVec.ofNat 64 a
  have ha : addr.toNat = a := bv_ofNat_toNat_of_lt (by omega)
  have he := getByte_aligned_eq s addr (by rw [ha]; exact hal) 0 (k / 8) (by omega) (by rw [ha]; omega)
  rw [ha, Nat.mul_zero, Nat.zero_add, show (BitVec.ofNat 64 (8 * 0)) = 0#64 from rfl, BitVec.add_zero] at he
  have hh : extractByte (s.getMem addr) (k / 8) = extractByte w (k / 8) := he.symm.trans (h _ (by omega))
  have eq := congrArg (fun b : BitVec 8 => b.getLsbD (k % 8)) hh
  change (extractByte (s.getMem addr) (k / 8)).getLsbD (k % 8) = (extractByte w (k / 8)).getLsbD (k % 8) at eq
  rw [extractByte_getLsbD, extractByte_getLsbD, show (k / 8) * 8 + k % 8 = k by omega,
      decide_eq_true (show k % 8 < 8 by omega)] at eq
  simpa using eq

private theorem data_t6 : ∀ b < 8, sgData.getD (144 + b) 0#8 = extractByte 0x0300000000000000#64 b := by decide +kernel

private theorem data_boot : ∀ i < 600, sgData.getD (152 + i) 0#8 = vfBootTail.getD i 0#8 := by decide +kernel
private theorem steps_rn : RodecNib.opStepsFrom true 0 104 = 3934 := by decide +kernel

theorem run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffd10#64)
    (hs0 : s.getReg .x8 = 0#64) (hleb : SgGen.LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 19100 ∧ cyc ≤ 19100 ∧ Steps signImage s k cyc t ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ t.getReg .x6 = 0x1000000#64 ∧ t.getReg .x27 = BitVec.ofNat 64 RO_MS ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWords.getD k 0) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * k)) = bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * k)) = bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * k)) = bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8 * k)) = bytesToWordLE ((mtBytes.drop (8 * k)).take 8)) ∧
      RodataAt t ∧ (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) := by
  have stE := symRun_sound sgEntry (CodeAt.sub codeAt_SG_sg_start 0 1 (by decide)) s hpc trivial
  let u := sgEntry.res.toState s
  obtain ⟨a, k, cyc, hk, hc, stA, pa, a2, a6, a17, a27, aMs, aMem⟩ :=
    SgGen.generate u rfl hsp hs0 (hleb.of_getMem_eq fun _ _ => rfl) hzero
  have stP := symRun_sound sgPrepare (CodeAt.sub codeAt_SG_open_pad 16 2 (by decide)) a pa trivial
  let p := sgPrepare.res.toState a
  have p2 : p.getReg .x2 = 0xfffda8#64 := by change a.getReg .x2 + 14#64 = _; rw [a2]; decide
  have pIn : BootAtV p := by
    intro i hi
    have hkeep : p.getByte (BitVec.ofNat 64 (0xfffda8 + i)) = s.getByte (BitVec.ofNat 64 (0xfffda8 + i)) := by
      change a.getByte (BitVec.ofNat 64 (0xfffda8 + i)) = s.getByte (BitVec.ofNat 64 (0xfffda8 + i))
      unfold MachineState.getByte
      rw [aMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffda8 + i) (by omega)]; omega))]
      rfl
    rw [hkeep, show 0xfffda8 + i = 0xfffd10 + (152 + i) by omega, hleb (152 + i) (by omega), data_boot i hi]
  obtain ⟨g, stG, pg, g2, gLeb, gR0, gR1, gR14, gMt, gMem, gRegs, g6⟩ := MtExpandV.runX codeAt_mt p rfl p2 pIn
  have o1 : sgInit1.res.obligs g := by
    simp only [Result.obligs, sgInit1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    rw [g2]; decide
  have st1 := symRun_sound sgInit1 (CodeAt.sub codeAt_SG_mt_boot 26 3 (by decide)) g (pg.trans (by decide)) o1
  let w := sgInit1.res.toState g
  have wr : RegsPreserved [.x28, .x31] g w := SymState.regsPreserved (by decide) g _
  have w28 : w.getReg .x28 = 0x1000000#64 := rfl
  have sT6 : s.getMem 0xfffda0#64 = 0x0300000000000000#64 :=
    wordOfBytes s 0xfffda0 (by decide) (by decide) _ fun b hb => by
      rw [show 0xfffda0 + b = 0xfffd10 + (144 + b) by omega, hleb (144 + b) (by omega), data_t6 b hb]
  have w31 : w.getReg .x31 = 0x0300000000000000#64 := by
    change g.getMem (g.getReg .x2 + _) = _
    rw [g2]; simp only [E.eval]
    rw [show ((0xfffe70#64 : Word) + 0xffffffffffffff30#64) = 0xfffda0#64 from by decide]
    rw [gMem _ (.inr (.inr (by decide)))]
    change a.getMem 0xfffda0#64 = _
    rw [aMem _ (.inr (by decide))]
    exact sT6
  have w17 : w.getReg .x17 = BitVec.ofNat 64 1 :=
    (wr .x17 (by decide)).trans ((gRegs .x17 (by decide)).trans a17)
  have wIn : LebAtN w := fun i hi => gLeb i hi
  obtain ⟨r, stR, pr, r2, r6, rRo, rMem, rRegs⟩ := RodecNib.rodecNib_loop sg_split w rfl
    ((wr .x2 (by decide)).trans g2) ((wr .x6 (by decide)).trans g6) 1 (by decide) w17 w28 w31 wIn
  have stF := symRun_sound sgEnd (CodeAt.sub codeAt_SG_open_pad 32 2 (by decide)) r (pr.trans (by decide)) trivial
  let t := sgEnd.res.toState r
  have tr : RegsPreserved [.x2] r t := SymState.regsPreserved (by decide) r _
  have r27 : r.getReg .x27 = 0xffe7f0#64 :=
    (rRegs .x27 (by decide)).trans ((wr .x27 (by decide)).trans ((gRegs .x27 (by decide)).trans a27))
  have t2 : t.getReg .x2 = BitVec.ofNat 64 RO_R0 := by
    change r.getReg .x27 + 0xfffffffffffffd00#64 = BitVec.ofNat 64 RO_R0
    rw [r27]; decide
  have memMid (x : Word) (hx : x.toNat < 0xfffa70) : t.getMem x = g.getMem x := rMem x hx
  rw [steps_rn] at stR
  refine ⟨t, _, _, by simp [sgEntry.res, sgPrepare.res, sgInit1.res, sgEnd.res]; omega,
    by simp [sgEntry.res, sgPrepare.res, sgInit1.res, sgEnd.res]; omega,
    ((((((stE.trans stA).trans stP).trans stG).trans st1).trans stR).trans stF),
    rfl, t2, (tr .x6 (by decide)).trans r6, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => rRo i hi, ?_⟩
  · exact (tr .x27 (by decide)).trans r27
  · intro i hi
    have hlt : (BitVec.ofNat 64 (0xffe7f0 + 8 * i)).toNat = 0xffe7f0 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [memMid _ (by omega), gMem _ (.inr (.inl ⟨by omega, by omega⟩))]
    exact aMs i hi
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gR0 i hi)
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gR1 i hi)
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gR14 i hi)
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gMt i hi)
  · intro x hx
    have h0 : RO_R0 = 0xffe4f0 := rfl
    rw [memMid x (by omega), gMem x (.inl (by omega))]
    exact aMem x (.inl (by omega))

end ShrincsGolfCandidate.S2769.Machine.SignBoot
