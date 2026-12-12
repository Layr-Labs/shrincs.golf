import ShrincsGolfCandidate.Match.Machine.SgGen
import ShrincsGolfCandidate.Match.Machine.MtExpand
import ShrincsGolfCandidate.Match.Machine.Rodec

namespace ShrincsGolfCandidate.S2769.Machine.SignBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.VmHybrid

set_option maxRecDepth 8000

private def mtPrepCode := (CODE_SG_mt_boot.drop 86).take 3
private def endCode := (CODE_SG_mt_boot.drop 146).take 1

shrincs_block sgMtPrep := symRun {} mtPrepCode 0x2770#64 6
shrincs_block sgEnd := symRun {} endCode 0x2860#64 2

private theorem codeAt_mtPrep : CodeAt coldSignImage 0x2770#64 mtPrepCode :=
  CodeAt.sub (codeAt_cold codeAt_SG_sg_mt_boot) 86 3 (by decide)

private theorem codeAt_mt : CodeAt coldSignImage 0x277c#64 MtExpand.bodyWords := by
  have h := CodeAt.sub (codeAt_cold codeAt_SG_sg_mt_boot) 89 24 (by decide)
  have e : (CODE_SG_mt_boot.drop 89).take 24 = MtExpand.bodyWords := by decide +kernel
  rwa [e] at h

private theorem codeAt_ro : CodeAt coldSignImage 0x27dc#64 Rodec.rodecCode := by
  have h := CodeAt.sub (codeAt_cold codeAt_SG_sg_mt_boot) 113 19 (by decide)
  have e : (CODE_SG_mt_boot.drop 113).take 19 = Rodec.rodecCode := by decide +kernel
  rwa [e] at h

private theorem codeAt_lz : CodeAt coldSignImage 0x2828#64 NibbleTail.vfWords := by
  have h := CodeAt.sub (codeAt_cold codeAt_SG_sg_mt_boot) 132 14 (by decide)
  have e : (CODE_SG_mt_boot.drop 132).take 14 = NibbleTail.vfWords := by decide +kernel
  rwa [e] at h

private theorem sg_mt_slice : ∀ i < 142, sgData.getD (124 + i) 0#8 = mtPacked.getD i 0#8 := by
  have h1 : msParams.length = 124 := by decide +kernel
  have h2 : mtPacked.length = 142 := by decide +kernel
  intro i hi
  unfold sgData bootData
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : msParams.length ≤ 124 + i), h1,
    show 124 + i - 124 = i by omega, List.getElem?_append_left (by omega : i < mtPacked.length)]

private theorem sg_vf_slice : ∀ i < 396, sgData.getD (266 + i) 0#8 = vfData.getD i 0#8 := by
  have h1 : msParams.length = 124 := by decide +kernel
  have h2 : mtPacked.length = 142 := by decide +kernel
  intro i hi
  unfold sgData bootData
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : msParams.length ≤ 266 + i), h1,
    show 266 + i - 124 = 142 + i by omega, List.getElem?_append_right (by omega : mtPacked.length ≤ 142 + i), h2,
    show 142 + i - 142 = i by omega]

/-- Cold VM boot (`CODE_SG_mt_boot` from `SG_PC_sg_mt_boot = 0x2864#64` to `SG_PC_VM_BOOT_EXIT`). -/
theorem run (s : MachineState) (hpc : s.pc = SG_PC_sg_mt_boot) (hsp : s.getReg .x2 = 0xfffd60#64)
    (hs0 : s.getReg .x8 = 0#64) (hleb : SgGen.LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 20000 ∧ cyc ≤ 20000 ∧ SafeSteps coldSignImage s k cyc t ∧
      t.pc = SG_PC_sg_start_cold + BitVec.ofNat 64 (4 * 108) ∧ t.getReg .x27 = 0xffe7f0#64 ∧
      t.getReg .x4 = 0x1000000#64 ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe7f0 + 8 * k)) = msWords.getD k 0) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * k)) = bytesToWordLE ((r0Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * k)) = bytesToWordLE ((r1Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * k)) = bytesToWordLE ((r14Bytes.drop (8 * k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8 * k)) = bytesToWordLE ((mtBytes.drop (8 * k)).take 8)) ∧
      RodataAt t ∧ (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) := by
  obtain ⟨a, k, cyc, hk, hc, stA, pa, a2, a6, a17, a27, aMs, aMem⟩ :=
    SgGen.generate s hpc hsp hs0 hleb hzero
  have stMP := symRun_safe_sound sgMtPrep codeAt_mtPrep a pa trivial
  let p := sgMtPrep.res.toState a
  have p2 : p.getReg .x2 = BitVec.ofNat 64 0xfffddc := by
    have : p.getReg .x2 = a.getReg .x2 := rfl
    rw [this, a2]
  have p6 : p.getReg .x6 = 0xffe4f0#64 := by
    change a.getReg .x27 + 0xfffffffffffffd00#64 = 0xffe4f0#64
    rw [a27]; decide
  have p17 : p.getReg .x17 = 1#64 := a17
  have p27 : p.getReg .x27 = 0xffe7f0#64 := a27
  have pSrc : ∀ i < 142, p.getByte (BitVec.ofNat 64 (0xfffddc + i)) = mtPacked.getD i 0#8 := by
    intro i hi
    have hkeep : p.getByte (BitVec.ofNat 64 (0xfffddc + i)) = s.getByte (BitVec.ofNat 64 (0xfffddc + i)) := by
      change a.getByte (BitVec.ofNat 64 (0xfffddc + i)) = s.getByte (BitVec.ofNat 64 (0xfffddc + i))
      unfold MachineState.getByte
      rw [aMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffddc + i) (by omega)]; omega))]
    rw [hkeep, show 0xfffddc + i = 0xfffd60 + (124 + i) by omega, hleb (124 + i) (by omega), sg_mt_slice i hi]
  obtain ⟨g, stG, pg, g2, g6, g4, g29, gR0, gR1, gR14, gMt, gMem, gRegs⟩ :=
    MtExpand.run_body_safe codeAt_mt 0xfffddc (by decide) (by decide) p rfl p2 p6 rfl p17 rfl pSrc
  have gVf : ∀ i < 396, g.getByte (BitVec.ofNat 64 (0xfffe6a + i)) = vfData.getD i 0#8 := by
    intro i hi
    have hkeep : g.getByte (BitVec.ofNat 64 (0xfffe6a + i)) = s.getByte (BitVec.ofNat 64 (0xfffe6a + i)) := by
      unfold MachineState.getByte
      have hhi : 0xfffa70 ≤ (alignToDword (BitVec.ofNat 64 (0xfffe6a + i))).toNat := by
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xfffe6a + i) (by omega)]; omega
      have hpa : ∀ w, p.getMem w = a.getMem w := fun _ => rfl
      rw [gMem _ (.inr (.inr hhi)), hpa, aMem _ (.inr (by omega))]
    rw [hkeep, show 0xfffe6a + i = 0xfffd60 + (266 + i) by omega, hleb (266 + i) (by omega), sg_vf_slice i hi]
  obtain ⟨r, stR, pr, r2, r6, rRo, rMem, rRegs⟩ :=
    Rodec.rd_run_safe codeAt_ro 0xfffe6a (by decide) (by decide) g (pg.trans (by decide)) g2 g6 g4 g29
      (by
        rw [gMem _ (.inr (.inl (by decide)))]
        change a.getMem 0xfff968#64 = 0#64
        exact (aMs 559 (by decide)).trans (by decide +kernel))
      (fun i hi => gVf i (by omega))
  have rSrc : ∀ i < 176, r.getByte (BitVec.ofNat 64 (0xffff46 + i)) = NibbleTail.lzData i := by
    intro i hi
    have hkeep : r.getByte (BitVec.ofNat 64 (0xffff46 + i)) = g.getByte (BitVec.ofNat 64 (0xffff46 + i)) := by
      unfold MachineState.getByte
      rw [rMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (n := 0xffff46 + i) (by omega)]; omega))]
    rw [hkeep, show 0xffff46 + i = 0xfffe6a + (220 + i) by omega, gVf (220 + i) (by omega)]; rfl
  have rPre : ∀ m < 712, r.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = NibbleTail.roByte m := by
    intro m hm
    have hdw := rRo (m / 8) (by omega)
    unfold MachineState.getByte NibbleTail.roByte
    have hal : alignToDword (BitVec.ofNat 64 (0xfffa70 + m)) = BitVec.ofNat 64 (0xfffa70 + 8 * (m / 8)) := by
      apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hbo : byteOffset (BitVec.ofNat 64 (0xfffa70 + m)) = m % 8 := by
      unfold byteOffset; rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hal, hbo, hdw]
  have r4 : r.getReg .x4 = 0x1000000#64 := (rRegs .x4 (by decide)).trans g4
  obtain ⟨w, stW, pw, wRegs, wRo, wMem⟩ :=
    NibbleTail.run_vf_safe codeAt_lz 0xffff46 (by decide) (by decide) r (pr.trans (by decide)) r2 r6 r4 rSrc rPre
  have stFinal := symRun_safe_sound sgEnd (CodeAt.sub (codeAt_cold codeAt_SG_sg_mt_boot) 146 1 (by decide)) w (pw.trans (by decide)) trivial
  let t := sgEnd.res.toState w
  have w27 : w.getReg .x27 = 0xffe7f0#64 :=
    (wRegs .x27 (by decide)).trans ((rRegs .x27 (by decide)).trans ((gRegs .x27 (by decide)).trans p27))
  have t27 : t.getReg .x27 = 0xffe7f0#64 := w27
  have t4 : t.getReg .x4 = 0x1000000#64 := (wRegs .x4 (by decide)).trans r4
  have memFinal (x : Word) (hx : x.toNat < 0xfffd38) : t.getMem x = r.getMem x := wMem x hx
  have memMid (x : Word) (hx : x.toNat < 0xfffa70) : t.getMem x = g.getMem x :=
    (memFinal x (by omega)).trans (rMem x (.inl hx))
  refine ⟨t, _, _, by simp [sgMtPrep.res, sgEnd.res]; omega,
    by simp [sgMtPrep.res, sgEnd.res]; omega,
    ((((stA.trans stMP).trans stG).trans stR).trans stW).trans stFinal,
    rfl, t27, t4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
