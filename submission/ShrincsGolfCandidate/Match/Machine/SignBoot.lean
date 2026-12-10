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
private def endCode := (CODE_SG_boot.drop 142).take 2

shrincs_block sgEntry := symRun {} entryCode 0x1000#64 2
shrincs_block sgEnd := symRun {} endCode (SG_PC_sg_boot + 568#64) 4

private theorem codeAt_mt : CodeAt signImage (SG_PC_sg_boot + 312#64) MtExpand.words := by
  have h := CodeAt.sub codeAt_SG_sg_boot 78 26 (by decide)
  have e : (CODE_SG_boot.drop 78).take 26 = MtExpand.words := by decide +kernel
  rwa [e] at h

private theorem codeAt_rq : CodeAt signImage (SG_PC_sg_boot + 416#64) RodecQ.rodecCode := by
  have h := CodeAt.sub codeAt_SG_sg_boot 104 21 (by decide)
  have e : (CODE_SG_boot.drop 104).take 21 = RodecQ.rodecCode := by decide +kernel
  rwa [e] at h

private theorem codeAt_lz : CodeAt signImage (SG_PC_sg_boot + 500#64) CODE_tail_lz := by
  have h := CodeAt.sub codeAt_SG_sg_boot 125 17 (by decide)
  have e : (CODE_SG_boot.drop 125).take 17 = CODE_tail_lz := by decide +kernel
  rwa [e] at h

private theorem data_boot : ∀ i < 527, sgData.getD (138 + i) 0#8 = (mtPacked ++ vfDataQ).getD i 0#8 := by decide +kernel

theorem run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffd60#64)
    (hs0 : s.getReg .x8 = 0#64) (hfile : RestoreSign.FileAt s)
    (hzero : ∀ a : Word, 0xffe4f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 21500 ∧ cyc ≤ 21500 ∧ Steps signImage s k cyc t ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ t.getReg .x31 = 0x1000000#64 ∧
      t.getReg .x27 = 0xffe7f0#64 ∧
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
  have aIn : MtBootAt a := by
    intro i hi
    have hkeep : a.getByte (BitVec.ofNat 64 (0xfffdf0 + i)) = u.getByte (BitVec.ofNat 64 (0xfffdf0 + i)) := by
      unfold MachineState.getByte; rw [aMem]; right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffdf0 + i) (by omega)]; omega
    rw [hkeep, show 0xfffdf0 + i = 0xfffd66 + (138 + i) by omega, uLeb (138 + i) (by omega), data_boot i hi]
  obtain ⟨g, stG, pg, g2, gIn, gr0, gr1, gr14, gMt, gMem, gRegs⟩ := MtExpand.run codeAt_mt a (pa.trans (by decide)) a2 aIn
  obtain ⟨q, stQ, pq, q2, q6, qW, qMem, qRegs⟩ := RodecQ.rd_run codeAt_rq g (pg.trans (by decide)) g2 gIn
  have qTail : TailLZ.TailAt 0xffff86 q := by
    intro i hi
    have heq : q.getByte (BitVec.ofNat 64 (0xffff86 + i)) = g.getByte (BitVec.ofNat 64 (0xffff86 + i)) := by
      unfold MachineState.getByte
      rw [qMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))]
    rw [heq, show 0xffff86 + i = 0xfffe88 + (254 + i) by omega, gIn (254 + i) (by omega), ← TailLZ.tailPl_get i hi]
  obtain ⟨r, stR, pr, r31, rTail, rMem, rRegs⟩ := TailLZ.run codeAt_lz 0xffff86 (by decide) (by decide) q (pq.trans (by decide)) q2 q6 qTail
  have stFinal := symRun_sound sgEnd (CodeAt.sub codeAt_SG_sg_boot 142 2 (by decide)) r (pr.trans (by decide)) trivial
  let t := sgEnd.res.toState r
  have r27 : r.getReg .x27 = 0xffe7f0#64 :=
    (rRegs .x27 (by decide)).trans ((qRegs .x27 (by decide)).trans ((gRegs .x27 (by decide)).trans a27))
  have t2 : t.getReg .x2 = BitVec.ofNat 64 RO_R0 := by
    change r.getReg .x27 + 0xfffffffffffffd00#64 = BitVec.ofNat 64 RO_R0
    rw [r27]; decide
  have t31 : t.getReg .x31 = 0x1000000#64 := r31
  have t27 : t.getReg .x27 = 0xffe7f0#64 := r27
  have memMid (x : Word) (hx : x.toNat < 0xfffa70) : t.getMem x = g.getMem x :=
    (rMem x (by omega)).trans (qMem x (.inl hx))
  refine ⟨t, _, _, by simp [sgEntry.res, sgEnd.res]; omega,
    by simp [sgEntry.res, sgEnd.res]; omega,
    (((((stE.trans stU).trans stA).trans stG).trans stQ).trans stR).trans stFinal,
    rfl, t2, t31, t27, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
