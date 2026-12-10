import ShrincsGolfCandidate.Match.Machine.RestoreSign
import ShrincsGolfCandidate.Match.Machine.MtExpand
import ShrincsGolfCandidate.Match.Machine.RodecNib

namespace ShrincsGolfCandidate.S2769.Machine.SignBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

private def entryCode := CODE_sg_start.take 1
private def prepareCode := (CODE_open_pad.drop 16).take 1
private def mtJumpCode := (CODE_sg_mt_pad.drop 15).take 1
private def endCode := (CODE_open_pad.drop 33).take 3

shrincs_block sgEntry := symRun {} entryCode 0x1000#64 2
shrincs_block sgPrepare := symRun {} prepareCode 0x3090#64 2
shrincs_block mtJump := symRun {} mtJumpCode 0x1edc#64 2
shrincs_block sgEnd := symRun {} endCode 0x30d4#64 4

private theorem codeAt_mt : CodeAt signImage SG_PC_rep_nodem MtExpand.words := by
  have h := CodeAt.sub codeAt_SG_rep_nodem 0 15 (by decide)
  have e : CODE_sg_mt_pad.take 15 = MtExpand.words := by decide +kernel
  rw [List.drop_zero, e] at h; exact h

private theorem sg_split : RodecNib.SplitCode signImage 0x23dc#64 0x1ee0#64 0x30b0#64 0x30d0#64 true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · have h := CodeAt.sub codeAt_SG_sg_ro_pad 0 13 (by decide)
    have e : CODE_sg_ro_pad.take 13 = RodecNib.rodecNibCode.take 13 := by decide +kernel
    rw [List.drop_zero, e] at h; exact h
  · have h := CodeAt.sub codeAt_SG_sg_ro_pad 13 3 (by decide)
    have e : (CODE_sg_ro_pad.drop 13).take 3 = RodecNib.rnBlkOffSg := by decide +kernel
    rwa [e] at h
  · have h := CodeAt.sub codeAt_SG_sg_ro_pad 16 8 (by decide)
    have e : (CODE_sg_ro_pad.drop 16).take 8 = (RodecNib.rodecNibCode.drop 16).take 8 := by decide +kernel
    rwa [e] at h
  · have h := CodeAt.sub codeAt_SG_rep_nodem 16 5 (by decide)
    have e : (CODE_sg_mt_pad.drop 16).take 5 = RodecNib.rnBlkNegSg ++ RodecNib.rnBlkNegSgJ ++ RodecNib.rnBlkRepSg := by decide +kernel
    rwa [e] at h
  · have h := CodeAt.sub codeAt_SG_open_pad 23 1 (by decide)
    have e : (CODE_open_pad.drop 23).take 1 = (RodecNib.rodecNibCode.drop 28).take 1 := by decide +kernel
    rwa [e] at h
  · have h := CodeAt.sub codeAt_SG_open_pad 24 8 (by decide)
    have e : (CODE_open_pad.drop 24).take 8 = RodecNib.rnBlkNibLoop := by decide +kernel
    rwa [e] at h
  · have h := CodeAt.sub codeAt_SG_open_pad 32 1 (by decide)
    have e : (CODE_open_pad.drop 32).take 1 = RodecNib.rnBlkNibEndSg := by decide +kernel
    rwa [e] at h

private theorem data_boot : ∀ i < 424, sgData.getD (138 + i) 0#8 = (mtPacked ++ vfData).getD i 0#8 := by decide +kernel

theorem run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffe00#64)
    (hs0 : s.getReg .x8 = 0#64) (hfile : RestoreSign.FileAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 10000 ∧ cyc ≤ 10000 ∧ Steps signImage s k cyc t ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = 0xffe7f0#64 ∧ t.getReg .x15 = 0x1000000#64 ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe7f0 + 8*k)) = msWords.getD k 0) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8*k)) = bytesToWordLE ((mtBytes.drop (8*k)).take 8)) ∧
      RodataAt t ∧ (∀ a : Word, a.toNat < 0xffe7f0 → t.getMem a = s.getMem a) := by
  have stE := symRun_sound sgEntry (CodeAt.sub codeAt_SG_sg_start 0 1 (by decide)) s hpc trivial
  let v := sgEntry.res.toState s
  obtain ⟨u, stU, pu, u2, u8, uLeb, uMem⟩ :=
    RestoreSign.restore v rfl hsp (hfile.of_getMem_eq fun _ _ => rfl)
  obtain ⟨a, k, cyc, hk, hc, stA, pa, a2, a6, a27, aMs, aMem⟩ :=
    SgGen.generate u pu u2 (u8.trans hs0) uLeb
      (fun x hlo hhi => (uMem x (by omega)).trans (hzero x hlo hhi))
  have stP := symRun_sound sgPrepare (CodeAt.sub codeAt_SG_open_pad 16 1 (by decide)) a pa trivial
  let p := sgPrepare.res.toState a
  have pIn : MtBootAt p := by
    intro i hi
    have hkeep : p.getByte (BitVec.ofNat 64 (0xfffe58 + i)) = u.getByte (BitVec.ofNat 64 (0xfffe58 + i)) := by
      change a.getByte (BitVec.ofNat 64 (0xfffe58 + i)) = u.getByte (BitVec.ofNat 64 (0xfffe58 + i))
      unfold MachineState.getByte; rw [aMem]; right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffe58 + i) (by omega)]; omega
    rw [hkeep, show 0xfffe58 + i = 0xfffdce + (138 + i) by omega, uLeb (138 + i) (by omega), data_boot i hi]
  obtain ⟨g, stG, pg, g2, gIn, gMt, gMem, gRegs⟩ := MtExpand.run codeAt_mt p rfl a2 pIn
  have stJ := symRun_sound mtJump (CodeAt.sub codeAt_SG_rep_nodem 15 1 (by decide)) g (pg.trans (by decide)) trivial
  let j := mtJump.res.toState g
  obtain ⟨r, stR, pr, r2, r6, rRo, rMem, rRegs⟩ := RodecNib.rodecNib_split sg_split j rfl g2 gIn
  have stFinal := symRun_sound sgEnd (CodeAt.sub codeAt_SG_open_pad 33 3 (by decide)) r (pr.trans (by decide)) trivial
  let t := sgEnd.res.toState r
  have r27 : r.getReg .x27 = 0xffe7f0#64 :=
    (rRegs .x27 (by decide)).trans ((gRegs .x27 (by decide)).trans a27)
  have memMid (x : Word) (hx : x.toNat < 0xfffa70) : t.getMem x = g.getMem x := rMem x hx
  have memLo (x : Word) (hx : x.toNat < 0xfff970) : t.getMem x = a.getMem x :=
    (memMid x (by omega)).trans (gMem x (.inl hx))
  refine ⟨t, _, _, by simp [sgEntry.res, sgPrepare.res, mtJump.res, sgEnd.res]; omega,
    by simp [sgEntry.res, sgPrepare.res, mtJump.res, sgEnd.res]; omega,
    ((((((stE.trans stU).trans stA).trans stP).trans stG).trans stJ).trans stR).trans stFinal,
    rfl, r27, rfl, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (memLo (BitVec.ofNat 64 (0xffe7f0 + 8*i))
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (aMs i hi)
  · intro i hi
    exact (memMid (BitVec.ofNat 64 (0xfff970 + 8*i))
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gMt i hi)
  · exact rRo
  · intro x hx
    exact (memLo x (by omega)).trans ((aMem x (.inl hx)).trans (uMem x (by omega)))

end ShrincsGolfCandidate.S2769.Machine.SignBoot
