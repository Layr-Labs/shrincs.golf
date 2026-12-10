import ShrincsGolfCandidate.Match.Machine.SgGen
import ShrincsGolfCandidate.Match.Machine.MtExpand
import ShrincsGolfCandidate.Match.Machine.Rodec

namespace ShrincsGolfCandidate.S2769.Machine.SignBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

private def entryCode := CODE_sg_start.take 1
private def jPrepCode := (CODE_open_pad.drop 16).take 1
private def mtPrepCode := (CODE_sg_mt_pad.drop 13).take 6
private def mtJumpCode := (CODE_SG_mt_boot.drop 33).take 1
private def roJumpCode := (CODE_sg_ro_pad.drop 20).take 1
private def endCode := (CODE_open_pad.drop 17).take 2

shrincs_block sgEntry := symRun {} entryCode 0x1000#64 2
shrincs_block sgJPrep := symRun {} jPrepCode 0x31d4#64 2
shrincs_block sgMtPrep := symRun {} mtPrepCode 0x1ef0#64 8
shrincs_block mtJump := symRun {} mtJumpCode 0x40e0#64 2
shrincs_block roJump := symRun {} roJumpCode 0x24e8#64 2
shrincs_block sgEnd := symRun {} endCode 0x31d8#64 3

private theorem codeAt_mtPrep : CodeAt signImage 0x1ef0#64 mtPrepCode := by
  have h := CodeAt.sub codeAt_SG_rep_nodem 13 6 (by decide)
  exact h

private theorem codeAt_mt : CodeAt signImage SG_PC_sg_mt_boot MtExpand.bodyWords := by
  have h := CodeAt.sub codeAt_SG_mt_boot 0 33 (by decide)
  have e : CODE_SG_mt_boot.take 33 = MtExpand.bodyWords := by decide +kernel
  rw [List.drop_zero, e] at h; exact h

private theorem codeAt_ro : CodeAt signImage 0x2498#64 Rodec.rodecCode := by
  have h := CodeAt.sub codeAt_SG_sg_ro_pad 0 20 (by decide)
  have e : CODE_sg_ro_pad.take 20 = Rodec.rodecCode := by decide +kernel
  rw [List.drop_zero, e] at h; exact h

private theorem codeAt_lzBody : CodeAt signImage 0x31f0#64 NibbleTail.sgBodyWords := by
  have h := CodeAt.sub codeAt_SG_open_pad 23 13 (by decide)
  have e : (CODE_open_pad.drop 23).take 13 = NibbleTail.sgBodyWords := by decide +kernel
  rwa [e] at h

private theorem codeAt_lzTail : CodeAt signImage 0x24ec#64 NibbleTail.sgTailWords := by
  have h := CodeAt.sub codeAt_SG_sg_ro_pad 21 4 (by decide)
  have e : (CODE_sg_ro_pad.drop 21).take 4 = NibbleTail.sgTailWords := by decide +kernel
  rwa [e] at h

private theorem sg_mt_slice : ∀ i < 138, sgData.getD (138 + i) 0#8 = mtPacked.getD i 0#8 := by
  have h1 : msParams.length = 138 := by decide +kernel
  have h2 : mtPacked.length = 138 := by decide +kernel
  intro i hi
  unfold sgData bootData
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : msParams.length ≤ 138 + i), h1,
    show 138 + i - 138 = i by omega, List.getElem?_append_left (by omega : i < mtPacked.length)]

private theorem sg_vf_slice : ∀ i < 376, sgData.getD (276 + i) 0#8 = vfData.getD i 0#8 := by
  have h1 : msParams.length = 138 := by decide +kernel
  have h2 : mtPacked.length = 138 := by decide +kernel
  intro i hi
  unfold sgData bootData
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : msParams.length ≤ 276 + i), h1,
    show 276 + i - 138 = 138 + i by omega, List.getElem?_append_right (by omega : mtPacked.length ≤ 138 + i), h2,
    show 138 + i - 138 = i by omega]

theorem run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffd70#64)
    (hs0 : s.getReg .x8 = 0#64) (hleb : SgGen.LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 20000 ∧ cyc ≤ 20000 ∧ Steps signImage s k cyc t ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ t.getReg .x15 = 0x1000000#64 ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWords.getD k 0) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * k)) = bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * k)) = bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * k)) = bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8 * k)) = bytesToWordLE ((mtBytes.drop (8 * k)).take 8)) ∧
      RodataAt t ∧ (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) := by
  have stE := symRun_sound sgEntry (CodeAt.sub codeAt_SG_sg_start 0 1 (by decide)) s hpc trivial
  let u := sgEntry.res.toState s
  obtain ⟨a, k, cyc, hk, hc, stA, pa, a2, a6, a27, aMs, aMem⟩ :=
    SgGen.generate u rfl hsp hs0 (hleb.of_getMem_eq fun _ _ => rfl) hzero
  have stJP := symRun_sound sgJPrep (CodeAt.sub codeAt_SG_open_pad 16 1 (by decide)) a pa trivial
  let p0 := sgJPrep.res.toState a
  have stMP := symRun_sound sgMtPrep codeAt_mtPrep p0 rfl trivial
  let p := sgMtPrep.res.toState p0
  have p2 : p.getReg .x2 = BitVec.ofNat 64 0xfffdfa := by
    have : p.getReg .x2 = a.getReg .x2 := rfl
    rw [this, a2]
  have p27 : p.getReg .x27 = 0xffe7f0#64 := a27
  have pSrc : ∀ i < 138, p.getByte (BitVec.ofNat 64 (0xfffdfa + i)) = mtPacked.getD i 0#8 := by
    intro i hi
    have hkeep : p.getByte (BitVec.ofNat 64 (0xfffdfa + i)) = s.getByte (BitVec.ofNat 64 (0xfffdfa + i)) := by
      change a.getByte (BitVec.ofNat 64 (0xfffdfa + i)) = s.getByte (BitVec.ofNat 64 (0xfffdfa + i))
      unfold MachineState.getByte
      rw [aMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffdfa + i) (by omega)]; omega))]
      rfl
    rw [hkeep, show 0xfffdfa + i = 0xfffd70 + (138 + i) by omega, hleb (138 + i) (by omega), sg_mt_slice i hi]
  obtain ⟨g, stG, pg, g2, g6, g15, gR0, gR1, gR14, gMt, gMem, gRegs⟩ :=
    MtExpand.run_body codeAt_mt 0xfffdfa (by decide) (by decide) p rfl p2 rfl rfl rfl rfl pSrc
  have stJ := symRun_sound mtJump (CodeAt.sub codeAt_SG_mt_boot 33 1 (by decide)) g (pg.trans (by decide)) trivial
  let j := mtJump.res.toState g
  have jVf : ∀ i < 376, j.getByte (BitVec.ofNat 64 (0xfffe84 + i)) = vfData.getD i 0#8 := by
    intro i hi
    have hkeep : j.getByte (BitVec.ofNat 64 (0xfffe84 + i)) = s.getByte (BitVec.ofNat 64 (0xfffe84 + i)) := by
      change g.getByte (BitVec.ofNat 64 (0xfffe84 + i)) = s.getByte (BitVec.ofNat 64 (0xfffe84 + i))
      unfold MachineState.getByte
      have hhi : 0xfffa70 ≤ (alignToDword (BitVec.ofNat 64 (0xfffe84 + i))).toNat := by
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffe84 + i) (by omega)]; omega
      rw [gMem _ (.inr (.inr hhi))]
      congr 1
      exact aMem _ (.inr (by omega))
    rw [hkeep, show 0xfffe84 + i = 0xfffd70 + (276 + i) by omega, hleb (276 + i) (by omega), sg_vf_slice i hi]
  obtain ⟨r, stR, pr, r2, r6, rRo, rMem, rRegs⟩ :=
    Rodec.rd_run codeAt_ro 0xfffe84 (by decide) (by decide) j rfl g2 g6 g15 (fun i hi => jVf i (by omega))
  have stK := symRun_sound roJump (CodeAt.sub codeAt_SG_sg_ro_pad 20 1 (by decide)) r (pr.trans (by decide)) trivial
  let q := roJump.res.toState r
  have qSrc : ∀ i < 120, q.getByte (BitVec.ofNat 64 (0xffff84 + i)) = NibbleTail.lzData i := by
    intro i hi
    have hkeep : q.getByte (BitVec.ofNat 64 (0xffff84 + i)) = j.getByte (BitVec.ofNat 64 (0xffff84 + i)) := by
      change r.getByte (BitVec.ofNat 64 (0xffff84 + i)) = j.getByte (BitVec.ofNat 64 (0xffff84 + i))
      unfold MachineState.getByte
      rw [rMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xffff84 + i) (by omega)]; omega))]
    rw [hkeep, show 0xffff84 + i = 0xfffe84 + (256 + i) by omega, jVf (256 + i) (by omega)]; rfl
  have qPre : ∀ m < 824, q.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = NibbleTail.roByte m := by
    intro m hm
    have hdw := rRo (m / 8) (by omega)
    change r.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = _
    unfold MachineState.getByte NibbleTail.roByte
    have hal : alignToDword (BitVec.ofNat 64 (0xfffa70 + m)) = BitVec.ofNat 64 (0xfffa70 + 8 * (m / 8)) := by
      apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hbo : byteOffset (BitVec.ofNat 64 (0xfffa70 + m)) = m % 8 := by
      unfold byteOffset; rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hal, hbo, hdw]
  have q15 : q.getReg .x15 = 0x1000000#64 := (rRegs .x15 (by decide)).trans g15
  obtain ⟨w, stW, pw, wRegs, wRo, wMem⟩ :=
    NibbleTail.run_sg codeAt_lzBody codeAt_lzTail 0xffff84 (by decide) (by decide) q rfl r2 r6 q15 qSrc qPre
  have stFinal := symRun_sound sgEnd (CodeAt.sub codeAt_SG_open_pad 17 2 (by decide)) w pw trivial
  let t := sgEnd.res.toState w
  have w27 : w.getReg .x27 = 0xffe7f0#64 :=
    (wRegs .x27 (by decide)).trans ((rRegs .x27 (by decide)).trans ((gRegs .x27 (by decide)).trans p27))
  have t2 : t.getReg .x2 = BitVec.ofNat 64 RO_R0 := by
    change w.getReg .x27 + 0xfffffffffffffd00#64 = BitVec.ofNat 64 RO_R0
    rw [w27]; decide
  have t15 : t.getReg .x15 = 0x1000000#64 := (wRegs .x15 (by decide)).trans q15
  have memFinal (x : Word) (hx : x.toNat < 0xfffda8) : t.getMem x = r.getMem x := wMem x hx
  have memMid (x : Word) (hx : x.toNat < 0xfffa70) : t.getMem x = g.getMem x :=
    (memFinal x (by omega)).trans (rMem x (.inl hx))
  refine ⟨t, _, _, by simp [sgEntry.res, sgJPrep.res, sgMtPrep.res, mtJump.res, roJump.res, sgEnd.res]; omega,
    by simp [sgEntry.res, sgJPrep.res, sgMtPrep.res, mtJump.res, roJump.res, sgEnd.res]; omega,
    ((((((((stE.trans stA).trans stJP).trans stMP).trans stG).trans stJ).trans stR).trans stK).trans stW).trans stFinal,
    rfl, t2, t15, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hlt : (BitVec.ofNat 64 (0xffe7f0 + 8 * i)).toNat = 0xffe7f0 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [memMid _ (by omega), gMem _ (.inr (.inl (by omega)))]
    exact aMs i hi
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gR0 i hi)
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gR1 i hi)
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gR14 i hi)
  · intro i hi
    exact (memMid _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gMt i hi)
  · intro i hi; exact wRo i hi
  · intro x hx
    have h0 : RO_R0 = 0xffe4f0 := rfl
    rw [memMid x (by omega), gMem x (.inl (by omega))]
    exact aMem x (.inl (by omega))

end ShrincsGolfCandidate.S2769.Machine.SignBoot
