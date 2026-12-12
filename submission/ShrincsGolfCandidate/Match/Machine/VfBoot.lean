import ShrincsGolfCandidate.Match.Machine.Rodec
import ShrincsGolfCandidate.Match.Machine.MtExpand

namespace ShrincsGolfCandidate.S2769.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

private theorem rowRecipeAt : CodeAt verifyImage 0x1000#64 verifyCode :=
  ⟨by decide, by decide, by decide +kernel, List.prefix_rfl⟩

private def rowRecipeBootExitWords : List (BitVec 32) := [0x4f018113#32, 0x000011b7#32]
shrincs_block rowRecipeBootExit := symRun {} rowRecipeBootExitWords 0x10d8#64 2

private theorem rowRecipeMtAt : CodeAt verifyImage 0x1000#64 MtExpand.words := by
  have cut := CodeAt.sub rowRecipeAt 0 29 (by decide +kernel)
  have words : (verifyCode.drop 0).take 29 = MtExpand.words := by decide +kernel
  rwa [words] at cut

private theorem rowRecipeRodAt : CodeAt verifyImage 0x1074#64 Rodec.rodecCode := by
  have cut := CodeAt.sub rowRecipeAt 29 13 (by decide +kernel)
  have words : (verifyCode.drop 29).take 13 = Rodec.rodecCode := by decide +kernel
  rwa [words] at cut

private theorem rowRecipeLzAt : CodeAt verifyImage 0x10a8#64 NibbleTail.vfWords := by
  have cut := CodeAt.sub rowRecipeAt 42 12 (by decide +kernel)
  have words : (verifyCode.drop 42).take 12 = NibbleTail.vfWords := by decide +kernel
  rwa [words] at cut

private theorem rowRecipeBootExitAt : CodeAt verifyImage 0x10d8#64 rowRecipeBootExitWords := by
  have cut := CodeAt.sub rowRecipeAt 54 2 (by decide +kernel)
  have words : (verifyCode.drop 54).take 2 = rowRecipeBootExitWords := by decide +kernel
  rwa [words] at cut

/-- The relocated boot starts directly at 0x1000 and falls through to unpacking. -/
theorem vf_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffde0#64) (hin : BootAt s) (hzero : s.getMem 0xfff968#64 = 0#64) :
    ∃ t, Steps verifyImage s 13515 13515 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧
      t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x1000000#64 ∧ VfTabsAt t ∧
      (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x2, .x3, .x4, .x5, .x6, .x7, .x10, .x17, .x28, .x29, .x30, .x31] s t := by
  obtain ⟨z, hz, zpc, zsp, z6, z4, z3, z29, hleb, zr0, zr1, zr14, zmt, zm, zr⟩ :=
    MtExpand.run rowRecipeMtAt s hpc hsp hin
  obtain ⟨s2, h2, s2pc, s2sp, s2dst, mainWords, mainMem, mainRegs⟩ :=
    Rodec.rd_run rowRecipeRodAt 0xfffe6e (by decide) (by decide) z (zpc.trans (by decide)) zsp z6 z4
      ( (zm _ (.inr (.inl (by decide)))).trans hzero)
      (fun i hi => hleb i (by omega))
  have htail_src : ∀ j < 176, s2.getByte (BitVec.ofNat 64 (0xffff48 + j)) = NibbleTail.lzData j := by
    intro j hj
    have hkeep : s2.getByte (BitVec.ofNat 64 (0xffff48 + j)) = z.getByte (BitVec.ofNat 64 (0xffff48 + j)) := by
      unfold MachineState.getByte
      rw [mainMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))]
    rw [hkeep, show 0xffff48 + j = 0xfffe6e + (218 + j) by omega, hleb (218 + j) (by omega)]; rfl
  have hpre : ∀ m < 712, s2.getByte (BitVec.ofNat 64 (0xfffa70 + m)) = NibbleTail.roByte m := by
    intro m hm
    have hdw := mainWords (m / 8) (by omega)
    unfold MachineState.getByte NibbleTail.roByte
    have hal : alignToDword (BitVec.ofNat 64 (0xfffa70 + m)) = BitVec.ofNat 64 (0xfffa70 + 8 * (m / 8)) := by
      apply BitVec.eq_of_toNat_eq; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega
    have hbo : byteOffset (BitVec.ofNat 64 (0xfffa70 + m)) = m % 8 := by
      unfold byteOffset; rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (7#64 : Word).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    rw [hal, hbo, hdw]
  have hs2x4 : s2.getReg .x4 = 0x1000000#64 := (mainRegs .x4 (by decide)).trans z4
  obtain ⟨u, hrun, up, ur, uRo, um⟩ := NibbleTail.run_vf rowRecipeLzAt 0xffff48 (by decide) (by decide) s2
    (s2pc.trans (by decide)) s2sp s2dst hs2x4 htail_src hpre
  have hx := symRun_sound rowRecipeBootExit rowRecipeBootExitAt u (up.trans (by decide)) trivial
  set t := rowRecipeBootExit.res.toState u
  have tr : RegsPreserved [.x2, .x3] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun a => rfl
  have tm0 : ∀ a : Word, a.toNat < 0xfffd38 → t.getMem a = s2.getMem a :=
    fun a ha => (tm a).trans (um a ha)
  let clobbered : List Reg := [.x2, .x3, .x4, .x5, .x6, .x7, .x10, .x17, .x28, .x29, .x30, .x31]
  have r2 : RegsPreserved clobbered s s2 := by
    exact zr.trans mainRegs (by decide) (by decide)
  have ru : RegsPreserved clobbered s u := r2.trans ur (fun _ h => h) (by decide)
  have clob : RegsPreserved clobbered s t := ru.trans tr (fun _ h => h) (by decide)
  refine ⟨t, Steps.of_eq (((hz.trans h2).trans hrun).trans hx) rfl rfl, rfl,
    ?_, ?_, rfl, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, clob⟩
  · exact clob .x1 (by decide)
  · have hu3 := (ur .x3 (by decide)).trans ((mainRegs .x3 (by decide)).trans z3)
    change u.getReg .x3 + 0x4f0#64 = BitVec.ofNat 64 RO_R0
    rw [hu3]; decide
  · rw [tr .x4 (by decide), ur .x4 (by decide), hs2x4]
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe4f0 + 8 * k)).toNat = 0xffe4f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]; exact zr0 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe5f0 + 8 * k)).toNat = 0xffe5f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]; exact zr1 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe6f0 + 8 * k)).toNat = 0xffe6f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]; exact zr14 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xfff970 + 8 * k)).toNat = 0xfff970 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]; exact zmt k hk
  · intro k hk; rw [tm]; exact uRo k hk
  · intro a ha
    unfold RO_R0 at ha
    exact (tm0 a (by omega)).trans ((mainMem a (.inl (by omega))).trans (zm a (.inl ha)))

end ShrincsGolfCandidate.S2769.Machine.Rodec
