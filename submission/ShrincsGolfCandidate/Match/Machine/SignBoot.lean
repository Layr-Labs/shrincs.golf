import ShrincsGolfCandidate.Match.Machine.SgGen
import ShrincsGolfCandidate.Match.Machine.MtExpandS
import ShrincsGolfCandidate.Match.Machine.Rodec

namespace ShrincsGolfCandidate.S2769.Machine.SignBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

private def entryCode := CODE_sg_start.take 1
private def prepareCode := (CODE_open_pad.drop 16).take 2
private def mtJumpCode := (CODE_SG_mt_boot.drop 38).take 1
private def fixCode := CODE_SG_mt_boot.take 10
private def roJumpCode := (CODE_sg_ro_pad.drop 21).take 1
private def nibPreCode := (CODE_open_pad.drop 23).take 1
private def endCode := (CODE_open_pad.drop 32).take 3

shrincs_block sgEntry := symRun {} entryCode 0x1000#64 2
shrincs_block sgFix := symRun {} fixCode 0x40c8#64 12
shrincs_block sgPrepare := symRun {} prepareCode 0x31d4#64 3
shrincs_block mtJump := symRun {} mtJumpCode 0x4160#64 2
shrincs_block roJump := symRun {} roJumpCode 0x24ec#64 2
shrincs_block nibPre := symRun {} nibPreCode 0x31f0#64 2
shrincs_block sgEnd := symRun {} endCode 0x3214#64 4

private theorem codeAt_mt : CodeAt signImage 0x40f0#64 MtExpandS.words := by
  have h := CodeAt.sub codeAt_SG_mt_boot 10 28 (by decide)
  have e : (CODE_SG_mt_boot.drop 10).take 28 = MtExpandS.words := by decide +kernel
  have ha : SG_PC_sg_mt_boot + BitVec.ofNat 64 (4 * 10) = 0x40f0#64 := by decide
  rw [e, ha] at h
  exact h

private theorem codeAt_ro : CodeAt signImage 0x2498#64 Rodec.rodecCode := by
  have h := CodeAt.sub codeAt_SG_sg_ro_pad 0 21 (by decide)
  have e : CODE_sg_ro_pad.take 21 = Rodec.rodecCode := by decide +kernel
  rw [List.drop_zero, e] at h
  exact h

private theorem codeAt_nib : CodeAt signImage 0x31f4#64 NibbleTail.loopWords := by
  have h := CodeAt.sub codeAt_SG_open_pad 24 8 (by decide)
  have e : (CODE_open_pad.drop 24).take 8 = NibbleTail.loopWords := by decide +kernel
  rwa [e] at h

private theorem data_boot : ∀ i < 704, sgData.getD (144 + i) 0#8 = sgBootData.getD i 0#8 := by decide +kernel
private abbrev nibbleData (i : Nat) : BitVec 8 := sgVfData.getD (432 + i) 0#8
private abbrev tailWord (i : Nat) : Word := S2769.Machine.roWords.getD (160 + i) 0
private theorem nibble_words : ∀ k < 18, ∀ b < 4,
    NibbleTail.low (nibbleData (4 * k + b)) = extractByte (tailWord k) (2 * b) ∧
    NibbleTail.high (nibbleData (4 * k + b)) = extractByte (tailWord k) (2 * b + 1) := by decide +kernel

theorem run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffcb0#64)
    (hs0 : s.getReg .x8 = 0#64) (hleb : SgGen.LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 19500 ∧ cyc ≤ 19500 ∧ Steps signImage s k cyc t ∧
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
  have stP := symRun_sound sgPrepare (CodeAt.sub codeAt_SG_open_pad 16 2 (by decide)) a pa trivial
  let p := sgPrepare.res.toState a
  have p2 : p.getReg .x2 = 0xfffd40#64 := by change a.getReg .x2 + 6#64 = _; rw [a2]; decide
  have pIn : BootAt p := by
    intro i hi
    have hkeep : p.getByte (BitVec.ofNat 64 (0xfffd40 + i)) = s.getByte (BitVec.ofNat 64 (0xfffd40 + i)) := by
      change a.getByte (BitVec.ofNat 64 (0xfffd40 + i)) = s.getByte (BitVec.ofNat 64 (0xfffd40 + i))
      unfold MachineState.getByte
      rw [aMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffd40 + i) (by omega)]; omega))]
      rfl
    rw [hkeep, show 0xfffd40 + i = 0xfffcb0 + (144 + i) by omega, hleb (144 + i) (by omega), data_boot i hi]
  have p6 : p.getReg .x6 = 0xfff970#64 := a6
  have p27 : p.getReg .x27 = 0xffe7f0#64 := a27
  have stF := symRun_sound sgFix (CodeAt.sub codeAt_SG_mt_boot 0 10 (by decide)) p rfl (by
    simp only [Result.obligs, sgFix.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, p6, p27]
    decide)
  let f := sgFix.res.toState p
  have fm : ∀ a, f.getMem a = if a = 0xfff1a8#64 then 0xdd1ce0#64 else if a = 0xffece8#64 then 0x5fc300#64 else
      if a = 0xfff700#64 then 7#64 else if a = 0xfff480#64 then 7#64 else if a = 0xfff200#64 then 7#64 else p.getMem a := fun a => by
    simp only [f, Result.toState, SymState.toState_getMem, sgFix.res, memEval, Addr.eval, E.eval, BinOp.eval, p6, p27]; rfl
  have fr : RegsPreserved [.x31] p f := SymState.regsPreserved (by decide) p _
  have f2 : f.getReg .x2 = 0xfffd40#64 := (fr .x2 (by decide)).trans p2
  have fIn : BootAt f := pIn.of_getMem_eq fun a ha => by
    rw [fm a, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide),
      if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide)]
  obtain ⟨g, stG, pg, g2, gIn, gR0, gR1, gR14, gMt, gMem, gRegs⟩ := MtExpandS.run codeAt_mt f rfl f2 fIn
  have stJ := symRun_sound mtJump (CodeAt.sub codeAt_SG_mt_boot 38 1 (by decide)) g (pg.trans (by decide)) trivial
  let j := mtJump.res.toState g
  obtain ⟨r, stR, pr, r2, r6, rRo, rMem, rRegs⟩ := Rodec.rd_run codeAt_ro j rfl g2
    (fun i hi => gIn i hi)
  have stK := symRun_sound roJump (CodeAt.sub codeAt_SG_sg_ro_pad 21 1 (by decide)) r (pr.trans (by decide)) trivial
  let q := roJump.res.toState r
  have stN := symRun_sound nibPre (CodeAt.sub codeAt_SG_open_pad 23 1 (by decide)) q rfl trivial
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
    rw [rkeep, show 0xffffb8 + i = 0xfffe08 + (432 + i) by omega, gIn (432 + i) (by omega)]
  obtain ⟨w, stW, pw, wRegs, wTab, wMem, _⟩ := NibbleTail.run codeAt_nib nibbleData v' rfl r2 r6 rfl vIn
  have stFinal := symRun_sound sgEnd (CodeAt.sub codeAt_SG_open_pad 32 3 (by decide)) w (pw.trans (by decide)) trivial
  let t := sgEnd.res.toState w
  have w27 : w.getReg .x27 = 0xffe7f0#64 :=
    (wRegs .x27 (by decide)).trans ((rRegs .x27 (by decide)).trans ((gRegs .x27 (by decide)).trans ((fr .x27 (by decide)).trans a27)))
  have t2 : t.getReg .x2 = BitVec.ofNat 64 RO_R0 := by
    change w.getReg .x27 + 0xfffffffffffffd00#64 = BitVec.ofNat 64 RO_R0
    rw [w27]; decide
  have memFinal (x : Word) (hx : x.toNat < 0xffff70) : t.getMem x = r.getMem x := wMem x hx
  have memMid (x : Word) (hx : x.toNat < 0xfffa70) : t.getMem x = g.getMem x :=
    (memFinal x (by omega)).trans (rMem x (.inl hx))
  refine ⟨t, _, _, by simp [sgEntry.res, sgPrepare.res, sgFix.res, mtJump.res, roJump.res, nibPre.res, sgEnd.res]; omega,
    by simp [sgEntry.res, sgPrepare.res, sgFix.res, mtJump.res, roJump.res, nibPre.res, sgEnd.res]; omega,
    ((((((((stE.trans stA).trans stP).trans stF).trans stG).trans stJ).trans stR).trans stK).trans stN).trans (stW.trans stFinal),
    rfl, t2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hlt : (BitVec.ofNat 64 (0xffe7f0 + 8 * i)).toNat = 0xffe7f0 + 8 * i := bv_ofNat_toNat_of_lt (by omega)
    rw [memMid _ (by omega), gMem _ (.inr (.inl (by omega))), fm]
    have ne : ∀ c, c < 560 → i ≠ c → BitVec.ofNat 64 (0xffe7f0 + 8 * i) ≠ BitVec.ofNat 64 (0xffe7f0 + 8 * c) := fun c hc hne e => hne (by
      have := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
      omega)
    rcases (by omega : i = 311 ∨ i = 159 ∨ i = 482 ∨ i = 402 ∨ i = 322 ∨ (i ≠ 311 ∧ i ≠ 159 ∧ i ≠ 482 ∧ i ≠ 402 ∧ i ≠ 322)) with
      h | h | h | h | h | ⟨h1, h2, h3, h4, h5⟩
    · subst h; rw [if_pos (by decide)]; decide +kernel
    · subst h; rw [if_neg (by decide), if_pos (by decide)]; decide +kernel
    · subst h; rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; decide +kernel
    · subst h; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; decide +kernel
    · subst h; rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; decide +kernel
    · rw [if_neg (ne 311 (by decide) h1), if_neg (ne 159 (by decide) h2), if_neg (ne 482 (by decide) h3), if_neg (ne 402 (by decide) h4),
        if_neg (ne 322 (by decide) h5)]
      exact (aMs i hi).trans ((SgGen.msGen_eq i hi).resolve_right (by omega))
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
    have hxn : x.toNat < 0xffe4f0 := by omega
    have nf : ∀ c : Word, 0xffe4f0 ≤ c.toNat → x ≠ c := fun c hc e => by rw [e] at hxn; omega
    rw [memMid x (by omega), gMem x (.inl (by omega)), fm x, if_neg (nf _ (by decide)), if_neg (nf _ (by decide)), if_neg (nf _ (by decide)),
      if_neg (nf _ (by decide)), if_neg (nf _ (by decide))]
    exact aMem x (.inl (by omega))

end ShrincsGolfCandidate.S2769.Machine.SignBoot
