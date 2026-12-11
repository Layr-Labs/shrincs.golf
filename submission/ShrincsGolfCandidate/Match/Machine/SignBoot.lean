import ShrincsGolfCandidate.Match.Machine.RestoreSign
import ShrincsGolfCandidate.Match.Machine.MtExpand
import ShrincsGolfCandidate.Match.Machine.RodecQ
import ShrincsGolfCandidate.Match.Machine.TailLZ

namespace ShrincsGolfCandidate.S2769.Machine.SignBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

private def entryCode := CODE_sg_start.take 1
private def prepareCode := (CODE_open_pad.drop 16).take 1
private def mtJumpCode := (CODE_SG_mt_boot.drop 26).take 3
private def roJumpCode := (CODE_sg_ro_pad.drop 21).take 1
private def endCode := (CODE_sg_mt_pad.drop 17).take 2

shrincs_block sgEntry := symRun {} entryCode 0x1000#64 2
shrincs_block sgPrepare := symRun {} prepareCode (SG_PC_open_pad + 64#64) 2
shrincs_block mtJump := symRun {} mtJumpCode (SG_PC_mt_boot + 104#64) 4
shrincs_block roJump := symRun {} roJumpCode (SG_PC_sg_ro_pad + 84#64) 2
shrincs_block sgEnd := symRun {} endCode (SG_PC_rep_nodem + 68#64) 4

private theorem codeAt_mt : CodeAt signImage SG_PC_mt_boot MtExpand.words := by
  have h := CodeAt.sub codeAt_SG_mt_boot 0 26 (by decide)
  have e : CODE_SG_mt_boot.take 26 = MtExpand.words := by decide +kernel
  rw [List.drop_zero, e] at h; exact h

private theorem codeAt_rq : CodeAt signImage SG_PC_sg_ro_pad RodecQ.rodecCode := by
  have h := CodeAt.sub codeAt_SG_sg_ro_pad 0 21 (by decide)
  have e : CODE_sg_ro_pad.take 21 = RodecQ.rodecCode := by decide +kernel
  rw [List.drop_zero, e] at h; exact h

private theorem codeAt_lz : CodeAt signImage SG_PC_rep_nodem CODE_tail_lz := by
  have h := CodeAt.sub codeAt_SG_rep_nodem 0 17 (by decide)
  have e : CODE_sg_mt_pad.take 17 = CODE_tail_lz := by decide +kernel
  rw [List.drop_zero, e] at h; exact h

private theorem data_boot : ∀ i < 568, sgData.getD (138 + i) 0#8 = (mtPacked ++ vfDataQ).getD i 0#8 := by decide +kernel

theorem run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffd30#64)
    (hs0 : s.getReg .x8 = 0#64) (hfile : RestoreSign.FileAt s)
    (hzero : ∀ a : Word, 0xffe4f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 22500 ∧ cyc ≤ 22500 ∧ Steps signImage s k cyc t ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ t.getReg .x31 = 0x1000000#64 ∧
      t.getReg .x27 = 0xffe7f0#64 ∧ t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x5c000#64 ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe7f0 + 8*k)) = msWords.getD k 0) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8*k)) = bytesToWordLE ((r0Bytes.drop (8*k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8*k)) = bytesToWordLE ((r1Bytes.drop (8*k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8*k)) = bytesToWordLE ((r14Bytes.drop (8*k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8*k)) = bytesToWordLE ((mtBytes.drop (8*k)).take 8)) ∧
      RodataAt t ∧ (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) := by
  have stE := symRun_sound sgEntry (by have h := CodeAt.sub codeAt_SG_sg_start 0 1 (by decide); rw [List.drop_zero] at h; exact h) s hpc trivial
  let v := sgEntry.res.toState s
  obtain ⟨u, stU, pu, u2, u8, uLeb, uMem⟩ :=
    RestoreSign.restore v rfl hsp (hfile.of_getMem_eq fun _ _ => rfl)
  obtain ⟨a, k, cyc, hk, hc, stA, pa, a2, a6, a27, aMs, aMem⟩ :=
    SgGen.generate u pu u2 (u8.trans hs0) uLeb
      (fun x hlo hhi => (uMem x).trans (hzero x (by omega) hhi))
  have stP := symRun_sound sgPrepare (CodeAt.sub codeAt_SG_open_pad 16 1 (by decide)) a pa trivial
  let p := sgPrepare.res.toState a
  have pIn : MtBootAt p := by
    intro i hi
    have hkeep : p.getByte (BitVec.ofNat 64 (0xfffdc0 + i)) = u.getByte (BitVec.ofNat 64 (0xfffdc0 + i)) := by
      change a.getByte (BitVec.ofNat 64 (0xfffdc0 + i)) = u.getByte (BitVec.ofNat 64 (0xfffdc0 + i))
      unfold MachineState.getByte; rw [aMem]; right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffdc0 + i) (by omega)]; omega
    rw [hkeep, show 0xfffdc0 + i = 0xfffd36 + (138 + i) by omega, uLeb (138 + i) (by omega), data_boot i hi]
  obtain ⟨g, stG, pg, g2, gIn, gr0, gr1, gr14, gMt, gMem, gRegs⟩ := MtExpand.run codeAt_mt p rfl a2 pIn
  have stJ := symRun_sound mtJump (CodeAt.sub codeAt_SG_mt_boot 26 3 (by decide)) g (pg.trans (by decide)) trivial
  let j := mtJump.res.toState g
  obtain ⟨q, stQ, pq, q2, q6, qW, qMem, qRegs⟩ := RodecQ.rd_run codeAt_rq j rfl g2 gIn
  have stRJ := symRun_sound roJump (CodeAt.sub codeAt_SG_sg_ro_pad 21 1 (by decide)) q (pq.trans (by decide)) trivial
  let rj := roJump.res.toState q
  have rjTail : TailLZ.TailAt 0xffff78 rj := by
    intro i hi
    have heq : rj.getByte (BitVec.ofNat 64 (0xffff78 + i)) = g.getByte (BitVec.ofNat 64 (0xffff78 + i)) := by
      change q.getByte (BitVec.ofNat 64 (0xffff78 + i)) = g.getByte (BitVec.ofNat 64 (0xffff78 + i))
      unfold MachineState.getByte
      rw [qMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))]; rfl
    rw [heq, show 0xffff78 + i = 0xfffe58 + (288 + i) by omega, gIn (288 + i) (by omega), ← TailLZ.tailPl_get i hi]
  obtain ⟨r, stR, pr, r31, rTail, rMem, rRegs⟩ := TailLZ.run codeAt_lz 0xffff78 (by decide) (by decide) rj rfl q2 q6 rjTail
  have stFinal := symRun_sound sgEnd (CodeAt.sub codeAt_SG_rep_nodem 17 2 (by decide)) r (pr.trans (by decide)) trivial
  let t := sgEnd.res.toState r
  have r27 : r.getReg .x27 = 0xffe7f0#64 :=
    (rRegs .x27 (by decide)).trans ((qRegs .x27 (by decide)).trans ((gRegs .x27 (by decide)).trans a27))
  have t2 : t.getReg .x2 = BitVec.ofNat 64 RO_R0 := by
    change r.getReg .x27 + 0xfffffffffffffd00#64 = BitVec.ofNat 64 RO_R0
    rw [r27]; decide
  have t31 : t.getReg .x31 = 0x1000000#64 := r31
  have t27 : t.getReg .x27 = 0xffe7f0#64 := r27
  have t3 : t.getReg .x3 = 0x1000#64 := (rRegs .x3 (by decide)).trans (qRegs .x3 (by decide))
  have t4 : t.getReg .x4 = 0x5c000#64 := (rRegs .x4 (by decide)).trans (qRegs .x4 (by decide))
  have memMid (x : Word) (hx : x.toNat < 0xfffa70) : t.getMem x = g.getMem x :=
    (rMem x (by omega)).trans (qMem x (.inl hx))
  refine ⟨t, _, _, by simp [sgEntry.res, sgPrepare.res, mtJump.res, roJump.res, sgEnd.res]; omega,
    by simp [sgEntry.res, sgPrepare.res, mtJump.res, roJump.res, sgEnd.res]; omega,
    ((((((((stE.trans stU).trans stA).trans stP).trans stG).trans stJ).trans stQ).trans stRJ).trans stR).trans stFinal,
    rfl, t2, t31, t27, t3, t4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hlt : (BitVec.ofNat 64 (0xffe7f0 + 8*i)).toNat < 0xfffa70 := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [memMid _ hlt, gMem _ (.inr (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)))]
    exact aMs i hi
  · intro i hi
    have hlt : (BitVec.ofNat 64 (0xffe4f0 + 8*i)).toNat < 0xfffa70 := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [memMid _ hlt]; exact gr0 i hi
  · intro i hi
    have hlt : (BitVec.ofNat 64 (0xffe5f0 + 8*i)).toNat < 0xfffa70 := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [memMid _ hlt]; exact gr1 i hi
  · intro i hi
    have hlt : (BitVec.ofNat 64 (0xffe6f0 + 8*i)).toNat < 0xfffa70 := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [memMid _ hlt]; exact gr14 i hi
  · intro i hi
    have hlt : (BitVec.ofNat 64 (0xfff970 + 8*i)).toNat < 0xfffa70 := by rw [bv_ofNat_toNat_of_lt (by omega)]; omega
    rw [memMid _ hlt]; exact gMt i hi
  · intro k hk
    change r.getMem (BitVec.ofNat 64 (RODATA_LO + 8*k)) = roWords.getD k 0
    by_cases hlt : k < 103
    · have he : (BitVec.ofNat 64 (RODATA_LO + 8*k)).toNat = 0xfffa70 + 8*k := by
        change (BitVec.ofNat 64 (0xfffa70 + 8*k)).toNat = _; exact bv_ofNat_toNat_of_lt (by omega)
      rw [rMem _ (by omega)]
      exact qW k hlt
    · have ha : BitVec.ofNat 64 (RODATA_LO + 8*k) = BitVec.ofNat 64 (0xfffda8 + 8*(k - 103)) := by
        congr 1; unfold RODATA_LO; omega
      rw [ha]
      have h75 := rTail (k - 103) (by omega)
      rwa [show 103 + (k - 103) = k by omega] at h75
  · intro x hx
    have h0 : RO_R0 = 0xffe4f0 := rfl
    rw [h0] at hx
    rw [memMid x (by omega), gMem x (.inl hx)]
    change a.getMem x = s.getMem x
    rw [aMem x (.inl (by omega)), uMem x]; rfl

end ShrincsGolfCandidate.S2769.Machine.SignBoot
