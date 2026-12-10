import ShrincsGolfCandidate.Match.Machine.SgGen
import ShrincsGolfCandidate.Match.Machine.MtExpand
import ShrincsGolfCandidate.Match.Machine.Rodec

namespace ShrincsGolfCandidate.S2769.Machine.SignBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

private def entryCode := CODE_sg_start.take 1
private def prepareCode := (CODE_open_pad.drop 16).take 2
private def mtJumpCode := (CODE_SG_mt_boot.drop 28).take 1
private def roJumpCode := (CODE_sg_ro_pad.drop 21).take 1
private def nibPreCode := (CODE_open_pad.drop 22).take 1
private def endCode := (CODE_open_pad.drop 31).take 3

shrincs_block sgEntry := symRun {} entryCode 0x1000#64 2
shrincs_block sgPrepare := symRun {} prepareCode 0x30b8#64 3
shrincs_block mtJump := symRun {} mtJumpCode 0x3bd0#64 2
shrincs_block roJump := symRun {} roJumpCode 0x23f8#64 2
shrincs_block nibPre := symRun {} nibPreCode 0x30d0#64 2
shrincs_block sgEnd := symRun {} endCode 0x30f4#64 4

private theorem codeAt_mt : CodeAt signImage SG_PC_sg_mt_boot MtExpand.words := by
  have h := CodeAt.sub codeAt_SG_mt_boot 0 28 (by decide)
  have e : CODE_SG_mt_boot.take 28 = MtExpand.words := by decide +kernel
  rw [List.drop_zero, e] at h
  exact h

private theorem codeAt_ro : CodeAt signImage 0x23a4#64 Rodec.rodecCode := by
  have h := CodeAt.sub codeAt_SG_sg_ro_pad 0 21 (by decide)
  have e : CODE_sg_ro_pad.take 21 = Rodec.rodecCode := by decide +kernel
  rw [List.drop_zero, e] at h
  exact h

private theorem codeAt_nib : CodeAt signImage 0x30d4#64 NibbleTail.loopWords := by
  have h := CodeAt.sub codeAt_SG_open_pad 23 8 (by decide)
  have e : (CODE_open_pad.drop 23).take 8 = NibbleTail.loopWords := by decide +kernel
  rwa [e] at h

private theorem data_boot : ∀ i < 672, sgData.getD (144 + i) 0#8 = bootData.getD i 0#8 := by decide +kernel
private abbrev nibbleData (i : Nat) : BitVec 8 := vfData.getD (400 + i) 0#8
private abbrev tailWord (i : Nat) : Word := S2769.Machine.roWords.getD (160 + i) 0
private theorem nibble_words : ∀ k < 18, ∀ b < 4,
    NibbleTail.low (nibbleData (4 * k + b)) = extractByte (tailWord k) (2 * b) ∧
    NibbleTail.high (nibbleData (4 * k + b)) = extractByte (tailWord k) (2 * b + 1) := by decide +kernel

theorem run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffcd0#64)
    (hs0 : s.getReg .x8 = 0#64) (hleb : SgGen.LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 19000 ∧ cyc ≤ 19000 ∧ Steps signImage s k cyc t ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ t.getReg .x15 = 0x1000000#64 ∧ t.getReg .x27 = BitVec.ofNat 64 RO_MS ∧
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
  have stP := symRun_sound sgPrepare (CodeAt.sub codeAt_SG_open_pad 16 2 (by decide)) a pa trivial
  let p := sgPrepare.res.toState a
  have p2 : p.getReg .x2 = 0xfffd60#64 := by change a.getReg .x2 + 6#64 = _; rw [a2]; decide
  have pIn : BootAt p := by
    intro i hi
    have hkeep : p.getByte (BitVec.ofNat 64 (0xfffd60 + i)) = s.getByte (BitVec.ofNat 64 (0xfffd60 + i)) := by
      change a.getByte (BitVec.ofNat 64 (0xfffd60 + i)) = s.getByte (BitVec.ofNat 64 (0xfffd60 + i))
      unfold MachineState.getByte
      rw [aMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffd60 + i) (by omega)]; omega))]
      rfl
    rw [hkeep, show 0xfffd60 + i = 0xfffcd0 + (144 + i) by omega, hleb (144 + i) (by omega), data_boot i hi]
  obtain ⟨g, stG, pg, g2, gIn, gR0, gR1, gR14, gMt, gMem, gRegs⟩ := MtExpand.run codeAt_mt p rfl p2 pIn
  have stJ := symRun_sound mtJump (CodeAt.sub codeAt_SG_mt_boot 28 1 (by decide)) g (pg.trans (by decide)) trivial
  let j := mtJump.res.toState g
  obtain ⟨r, stR, pr, r2, r6, rRo, rMem, rRegs⟩ := Rodec.rd_run codeAt_ro j rfl g2
    (fun i hi => gIn i hi)
  have stK := symRun_sound roJump (CodeAt.sub codeAt_SG_sg_ro_pad 21 1 (by decide)) r (pr.trans (by decide)) trivial
  let q := roJump.res.toState r
  have stN := symRun_sound nibPre (CodeAt.sub codeAt_SG_open_pad 22 1 (by decide)) q rfl trivial
  let v' := nibPre.res.toState q
  have vIn : ∀ i < 72, v'.getByte (BitVec.ofNat 64 (0xffffb8 + i)) = nibbleData i := by
    intro i hi
    have rkeep : v'.getByte (BitVec.ofNat 64 (0xffffb8 + i)) = g.getByte (BitVec.ofNat 64 (0xffffb8 + i)) := by
      change r.getByte (BitVec.ofNat 64 (0xffffb8 + i)) = j.getByte (BitVec.ofNat 64 (0xffffb8 + i))
      unfold MachineState.getByte
      rw [rMem]
      right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xffffb8 + i) (by omega)]
      omega
    rw [rkeep, show 0xffffb8 + i = 0xfffe28 + (400 + i) by omega, gIn (400 + i) (by omega)]
  obtain ⟨w, stW, pw, wRegs, wTab, wMem, _⟩ := NibbleTail.run codeAt_nib nibbleData v' rfl r2 r6 rfl vIn
  have stFinal := symRun_sound sgEnd (CodeAt.sub codeAt_SG_open_pad 31 3 (by decide)) w (pw.trans (by decide)) trivial
  let t := sgEnd.res.toState w
  have w27 : w.getReg .x27 = 0xffe7f0#64 :=
    (wRegs .x27 (by decide)).trans ((rRegs .x27 (by decide)).trans ((gRegs .x27 (by decide)).trans a27))
  have t2 : t.getReg .x2 = BitVec.ofNat 64 RO_R0 := by
    change w.getReg .x27 + 0xfffffffffffffd00#64 = BitVec.ofNat 64 RO_R0
    rw [w27]; decide
  have memFinal (x : Word) (hx : x.toNat < 0xffff70) : t.getMem x = r.getMem x := wMem x hx
  have memMid (x : Word) (hx : x.toNat < 0xfffa70) : t.getMem x = g.getMem x :=
    (memFinal x (by omega)).trans (rMem x (.inl hx))
  refine ⟨t, _, _, by simp [sgEntry.res, sgPrepare.res, mtJump.res, roJump.res, nibPre.res, sgEnd.res]; omega,
    by simp [sgEntry.res, sgPrepare.res, mtJump.res, roJump.res, nibPre.res, sgEnd.res]; omega,
    (((((((stE.trans stA).trans stP).trans stG).trans stJ).trans stR).trans stK).trans stN).trans (stW.trans stFinal),
    rfl, t2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change w.getReg .x27 = _
    rw [w27]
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
  · intro i hi
    by_cases hlo : i < 160
    · exact (memFinal (BitVec.ofNat 64 (0xfffa70 + 8 * i))
        (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (rRo i hlo)
    · have eq : RODATA_LO + 8 * i = 0xffff70 + 8 * (i - 160) := by
        change 0xfffa70 + 8 * i = _
        omega
      change w.getMem _ = _
      rw [eq, NibbleTail.words wTab tailWord nibble_words (i - 160) (by omega)]
      unfold tailWord
      rw [show 160 + (i - 160) = i by omega]
  · intro x hx
    have h0 : RO_R0 = 0xffe4f0 := rfl
    rw [memMid x (by omega), gMem x (.inl (by omega))]
    exact aMem x (.inl (by omega))

end ShrincsGolfCandidate.S2769.Machine.SignBoot
