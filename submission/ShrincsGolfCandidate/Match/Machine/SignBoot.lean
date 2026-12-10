import ShrincsGolfCandidate.Match.Machine.SgGen
import ShrincsGolfCandidate.Match.Machine.R3Expand
import ShrincsGolfCandidate.Match.Machine.MtExpand
import ShrincsGolfCandidate.Match.Machine.RodecNib

namespace ShrincsGolfCandidate.S2769.Machine.SignBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

theorem file_length : sgFile.length = 736 := by decide +kernel

/-- The 736-byte `sgFile` loaded at `SG_DB = 0xfffd20..0x1000000`. -/
def FileAt (s : MachineState) : Prop :=
  ∀ i < 736, s.getByte (BitVec.ofNat 64 (0xfffd20 + i)) = sgFile.getD i 0#8

theorem FileAt.of_getMem_eq {s t : MachineState} (h : FileAt s)
    (heq : ∀ a : Word, 0xfffd20 ≤ a.toNat → t.getMem a = s.getMem a) : FileAt t := by
  intro i hi
  rw [← h i hi]; unfold MachineState.getByte; rw [heq]
  rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega

private theorem file_data : ∀ i < 722, sgFile.getD (14 + i) 0#8 = sgData.getD i 0#8 := by decide +kernel
private theorem data_boot : ∀ i < 584, sgData.getD (138 + i) 0#8 = (r3Packed ++ mtPacked ++ vfData).getD i 0#8 := by decide +kernel

private def entryCode := CODE_sg_start.take 1
private def bump6Code := (CODE_ht_sign.drop 143).take 2
private def toR3Code := (CODE_open_pad.drop 16).take 1
private def r3JumpCode := (CODE_ht_sign.drop 166).take 1
private def mtJumpCode := (CODE_sg_mt_pad.drop 15).take 1
private def endCode := (CODE_open_pad.drop 33).take 3

shrincs_block sgEntry := symRun {} entryCode 0x1000#64 2
shrincs_block sgBump6 := symRun {} bump6Code 0x331c#64 3
shrincs_block sgToR3 := symRun {} toR3Code 0x3090#64 2
shrincs_block r3Jump := symRun {} r3JumpCode 0x3378#64 2
shrincs_block mtJump := symRun {} mtJumpCode 0x1edc#64 2
shrincs_block sgEnd := symRun {} endCode 0x30d4#64 4

private theorem codeAt_r3 : CodeAt signImage 0x3324#64 R3Expand.words := by
  have h := CodeAt.sub codeAt_SG_ht_sign 145 21 (by decide)
  have e : (CODE_ht_sign.drop 145).take 21 = R3Expand.words := by decide +kernel
  rw [e] at h
  exact h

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

theorem run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffd20#64)
    (hs0 : s.getReg .x8 = 0#64) (hfile : FileAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 25000 ∧ cyc ≤ 25000 ∧ Steps signImage s k cyc t ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = 0xffe4f0#64 ∧ t.getReg .x15 = 0x1000000#64 ∧ t.getReg .x27 = 0xffe7f0#64 ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWords.getD k 0) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * k)) = bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * k)) = bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * k)) = bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8 * k)) = bytesToWordLE ((mtBytes.drop (8 * k)).take 8)) ∧
      RodataAt t ∧ (∀ a : Word, a.toNat < 0xffe4f0 → t.getMem a = s.getMem a) := by
  have stE := symRun_sound sgEntry (CodeAt.sub codeAt_SG_sg_start 0 1 (by decide)) s hpc trivial
  let v := sgEntry.res.toState s
  have stB := symRun_sound sgBump6 (CodeAt.sub codeAt_SG_ht_sign 143 2 (by decide)) v rfl trivial
  let u := sgBump6.res.toState v
  have u2 : u.getReg .x2 = 0xfffd2e#64 := by change s.getReg .x2 + 14#64 = _; rw [hsp]; decide
  have u8 : u.getReg .x8 = 0#64 := hs0
  have uLeb : SgGen.LebAt u := by
    intro i hi
    have h1 := hfile (14 + i) (by omega)
    rw [show 0xfffd20 + (14 + i) = 0xfffd2e + i by omega] at h1
    exact h1.trans (file_data i hi)
  obtain ⟨a, k, cyc, hk, hc, stA, pa, a2, a6, a27, aMs, aMem⟩ :=
    SgGen.generate u rfl u2 u8 uLeb hzero
  have stP := symRun_sound sgToR3 (CodeAt.sub codeAt_SG_open_pad 16 1 (by decide)) a pa trivial
  let p := sgToR3.res.toState a
  have pIn : R3BootAt p := by
    intro i hi
    have hkeep : p.getByte (BitVec.ofNat 64 (0xfffdb8 + i)) = u.getByte (BitVec.ofNat 64 (0xfffdb8 + i)) := by
      change a.getByte (BitVec.ofNat 64 (0xfffdb8 + i)) = u.getByte (BitVec.ofNat 64 (0xfffdb8 + i))
      unfold MachineState.getByte; rw [aMem]; right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffdb8 + i) (by omega)]; omega
    rw [hkeep, show 0xfffdb8 + i = 0xfffd2e + (138 + i) by omega, uLeb (138 + i) (by omega), data_boot i hi]
  obtain ⟨q, stQ, pq, q2, qMtIn, qR0, qR1, qR14, qMem, qRegs⟩ := R3Expand.run codeAt_r3 p rfl a2 pIn
  have stQ' := symRun_sound r3Jump (CodeAt.sub codeAt_SG_ht_sign 166 1 (by decide)) q (pq.trans (by decide)) trivial
  let q' := r3Jump.res.toState q
  obtain ⟨g, stG, pg, g2, gIn, gMt, gMem, gRegs⟩ := MtExpand.run codeAt_mt q' rfl q2 qMtIn
  have stJ := symRun_sound mtJump (CodeAt.sub codeAt_SG_rep_nodem 15 1 (by decide)) g (pg.trans (by decide)) trivial
  let j := mtJump.res.toState g
  obtain ⟨r, stR, pr, r2, r6, rRo, rMem, rRegs⟩ := RodecNib.rodecNib_split sg_split j rfl g2 gIn
  have stFinal := symRun_sound sgEnd (CodeAt.sub codeAt_SG_open_pad 33 3 (by decide)) r (pr.trans (by decide)) trivial
  let t := sgEnd.res.toState r
  have r27 : r.getReg .x27 = 0xffe7f0#64 :=
    (rRegs .x27 (by decide)).trans ((gRegs .x27 (by decide)).trans ((qRegs .x27 (by decide)).trans a27))
  have t2 : t.getReg .x2 = 0xffe4f0#64 := by
    change r.getReg .x27 + 0xfffffffffffffd00#64 = _; rw [r27]; decide
  have memLoRo (x : Word) (hx : x.toNat < 0xfffa70) : t.getMem x = g.getMem x := rMem x hx
  have memLoMt (x : Word) (hx : x.toNat < 0xfff970) : t.getMem x = q.getMem x :=
    (memLoRo x (by omega)).trans (gMem x (.inl hx))
  have memMs (x : Word) (h1 : 0xffe7f0 ≤ x.toNat) (h2 : x.toNat < 0xfff970) : t.getMem x = a.getMem x :=
    (memLoMt x h2).trans (qMem x (.inr h1))
  have memLoR0 (x : Word) (hx : x.toNat < 0xffe4f0) : t.getMem x = s.getMem x :=
    (memLoMt x (by omega)).trans ((qMem x (.inl hx)).trans (aMem x (.inl (by omega))))
  refine ⟨t, _, _, by simp [sgEntry.res, sgBump6.res, sgToR3.res, r3Jump.res, mtJump.res, sgEnd.res]; omega,
    by simp [sgEntry.res, sgBump6.res, sgToR3.res, r3Jump.res, mtJump.res, sgEnd.res]; omega,
    ((((((((stE.trans stB).trans stA).trans stP).trans stQ).trans stQ').trans stG).trans stJ).trans stR).trans stFinal,
    rfl, t2, rfl, r27, ?_, ?_, ?_, ?_, ?_, rRo, memLoR0⟩
  · intro i hi
    exact (memMs (BitVec.ofNat 64 (0xffe7f0 + 8 * i))
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (aMs i hi)
  · intro i hi
    exact (memLoMt (BitVec.ofNat 64 (0xffe4f0 + 8 * i))
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (qR0 i hi)
  · intro i hi
    exact (memLoMt (BitVec.ofNat 64 (0xffe5f0 + 8 * i))
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (qR1 i hi)
  · intro i hi
    exact (memLoMt (BitVec.ofNat 64 (0xffe6f0 + 8 * i))
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (qR14 i hi)
  · intro i hi
    exact (memLoRo (BitVec.ofNat 64 (0xfff970 + 8 * i))
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gMt i hi)

end ShrincsGolfCandidate.S2769.Machine.SignBoot
