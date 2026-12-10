import ShrincsGolfCandidate.Match.Machine.RestoreSign
import ShrincsGolfCandidate.Match.Machine.MtExpandQ
import ShrincsGolfCandidate.Match.Machine.RodecQ
import ShrincsGolfCandidate.Match.Machine.TailLZ

namespace ShrincsGolfCandidate.S2769.Machine.SignBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

/-! The start-up of the signer: the first 48 bytes of `sgData` and the search tables, then the verifier's start-up data
(`bootDataQ`, the same bytes as in the verification image) through `MtExpandQ`, `RodecQ` and stepsii's `TailLZ`. The byte
decoder sits in `open_pad` words 17 to 33, where the nibble loop and the first row reader were; the row reader is in
`sg_mt_pad` words 16 to 19, and the two words before the expander (`addi sp, sp, 6` and the jump) in `sg_ro_pad` words 22
and 23, reached by a jump from `open_pad` word 16. -/

private def entryCode := CODE_sg_start.take 1
private def toPrepCode := (CODE_open_pad.drop 16).take 1
private def prepareCode := (CODE_sg_ro_pad.drop 22).take 2
private def mtJumpCode := (CODE_sg_mt_pad.drop 15).take 1
private def roJumpCode := (CODE_sg_ro_pad.drop 21).take 1
private def endCode := (CODE_open_pad.drop 34).take 2

shrincs_block sgEntry := symRun {} entryCode 0x1000#64 2
shrincs_block sgToPrep := symRun {} toPrepCode 0x3090#64 2
shrincs_block sgPrepare := symRun {} prepareCode 0x2434#64 3
shrincs_block mtJump := symRun {} mtJumpCode 0x1edc#64 2
shrincs_block roJump := symRun {} roJumpCode 0x2430#64 2
shrincs_block sgEnd := symRun {} endCode 0x30d8#64 3

private theorem codeAt_mt : CodeAt signImage SG_PC_rep_nodem MtExpandQ.words := by
  have h := CodeAt.sub codeAt_SG_rep_nodem 0 15 (by decide)
  have e : CODE_sg_mt_pad.take 15 = MtExpandQ.words := by decide +kernel
  rw [List.drop_zero, e] at h
  exact h

private theorem codeAt_ro : CodeAt signImage 0x23dc#64 RodecQ.rodecCode := by
  have h := CodeAt.sub codeAt_SG_sg_ro_pad 0 21 (by decide)
  have e : CODE_sg_ro_pad.take 21 = RodecQ.rodecCode := by decide +kernel
  rw [List.drop_zero, e] at h
  exact h

private theorem codeAt_lz : CodeAt signImage 0x3094#64 CODE_tail_lz := by
  have h := CodeAt.sub codeAt_SG_open_pad 17 17 (by decide)
  have e : (CODE_open_pad.drop 17).take 17 = CODE_tail_lz := by decide +kernel
  rwa [e] at h

private theorem data_boot : ∀ i < 400, sgData.getD (144+i) 0#8 = bootDataQ.getD i 0#8 := by decide +kernel

theorem run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffe10#64)
    (hs0 : s.getReg .x8 = 0#64) (hfile : RestoreSign.FileAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 12000 ∧ cyc ≤ 12000 ∧ Steps signImage s k cyc t ∧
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
  have stT := symRun_sound sgToPrep (CodeAt.sub codeAt_SG_open_pad 16 1 (by decide)) a pa trivial
  let a' := sgToPrep.res.toState a
  have a'R : RegsPreserved [] a a' := SymState.regsPreserved rfl a _
  have a'M : ∀ x, a'.getMem x = a.getMem x := SymState.memEq_of_nil rfl a _
  have stP := symRun_sound sgPrepare (CodeAt.sub codeAt_SG_sg_ro_pad 22 2 (by decide)) a' rfl trivial
  let p := sgPrepare.res.toState a'
  have p2 : p.getReg .x2 = 0xfffe70#64 := by
    change a'.getReg .x2 + 6#64 = _; rw [a'R .x2 (by decide), a2]; decide
  have pIn : BootAtQ p := by
    intro i hi
    have hkeep : p.getByte (BitVec.ofNat 64 (0xfffe70+i)) = u.getByte (BitVec.ofNat 64 (0xfffe70+i)) := by
      change a'.getByte (BitVec.ofNat 64 (0xfffe70+i)) = u.getByte (BitVec.ofNat 64 (0xfffe70+i))
      unfold MachineState.getByte
      rw [a'M, aMem]
      right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffe70+i) (by omega)]
      omega
    rw [hkeep, show 0xfffe70 + i = 0xfffde0 + (144+i) by omega, uLeb (144+i) (by omega), data_boot i hi]
  obtain ⟨g, stG, pg, g2, gIn, gMt, gMem, gRegs⟩ := MtExpandQ.run codeAt_mt p rfl p2 pIn
  have stJ := symRun_sound mtJump (CodeAt.sub codeAt_SG_rep_nodem 15 1 (by decide)) g (pg.trans (by decide)) trivial
  let j := mtJump.res.toState g
  obtain ⟨r, stR, pr, r2, r6, rRo, rMem, rRegs⟩ := RodecQ.rd_run codeAt_ro j rfl g2
    (fun i hi => gIn i hi)
  have stK := symRun_sound roJump (CodeAt.sub codeAt_SG_sg_ro_pad 21 1 (by decide)) r (pr.trans (by decide)) trivial
  let q := roJump.res.toState r
  have htail : TailLZ.TailAt 0xffff88 q := by
    intro i hi
    let x := BitVec.ofNat 64 (0xffff88+i)
    have hkeep : q.getByte x = g.getByte x := by
      change r.getByte x = j.getByte x
      unfold MachineState.getByte
      rw [rMem]
      right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
      omega
    have load := gIn (256+i) (by omega)
    have hx : BitVec.ofNat 64 (0xfffe88 + (256+i)) = x := by unfold x; congr 1; omega
    rw [hx] at load
    exact hkeep.trans (load.trans (TailLZ.tailPl_get i hi).symm)
  obtain ⟨w, stW, pw, w15, wOut, wMem, wRegs⟩ := TailLZ.run codeAt_lz 0xffff88 (by decide) (by decide) q
    rfl r2 r6 htail
  have stFinal := symRun_sound sgEnd (CodeAt.sub codeAt_SG_open_pad 34 2 (by decide)) w (pw.trans (by decide)) trivial
  let t := sgEnd.res.toState w
  have tr : RegsPreserved [.x2] w t := SymState.regsPreserved rfl w _
  have w27 : w.getReg .x27 = 0xffe7f0#64 :=
    (wRegs .x27 (by decide)).trans ((rRegs .x27 (by decide)).trans ((gRegs .x27 (by decide)).trans
      ((a'R .x27 (by decide)).trans a27)))
  have memFinal (x : Word) (hx : x.toNat < 0xfffda8) : t.getMem x = r.getMem x := wMem x hx
  have memMid (x : Word) (hx : x.toNat < 0xfffa70) : t.getMem x = g.getMem x :=
    (memFinal x (by omega)).trans (rMem x (.inl hx))
  have memLo (x : Word) (hx : x.toNat < 0xfff970) : t.getMem x = a.getMem x :=
    (memMid x (by omega)).trans ((gMem x (.inl hx)).trans (a'M x))
  refine ⟨t, _, _, by simp [sgEntry.res, sgToPrep.res, sgPrepare.res, mtJump.res, roJump.res, sgEnd.res]; omega,
    by simp [sgEntry.res, sgToPrep.res, sgPrepare.res, mtJump.res, roJump.res, sgEnd.res]; omega,
    ((((((((((stE.trans stU).trans stA).trans stT).trans stP).trans stG).trans stJ).trans stR).trans stK).trans stW).trans stFinal),
    rfl, w27, (tr .x15 (by decide)).trans w15, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (memLo (BitVec.ofNat 64 (0xffe7f0+8*i))
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (aMs i hi)
  · intro i hi
    exact (memMid (BitVec.ofNat 64 (0xfff970+8*i))
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (gMt i hi)
  · intro i hi
    by_cases hlo : i < 103
    · exact (memFinal (BitVec.ofNat 64 (0xfffa70+8*i))
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (rRo i hlo)
    · have eq : RODATA_LO + 8*i = 0xfffda8 + 8*(i-103) := by
        change 0xfffa70 + 8*i = _
        omega
      change w.getMem _ = _
      rw [eq, wOut (i-103) (by omega)]
      rw [show 103+(i-103)=i by omega]
  · intro x hx
    exact (memLo x (by omega)).trans ((aMem x (.inl hx)).trans (uMem x (by omega)))

end ShrincsGolfCandidate.S2769.Machine.SignBoot
