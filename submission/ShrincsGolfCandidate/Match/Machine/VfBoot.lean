import ShrincsGolfCandidate.Match.Machine.RodecNib
import ShrincsGolfCandidate.Match.Machine.MtExpandV

namespace ShrincsGolfCandidate.S2769.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-- `lui s1, 0xffe; lui a3, 0x1000`: the base of the stack for the exit, and `0x1000000` for `unpack_sig`. -/
private def preCode : List (BitVec 32) := [0x00810113#32, 0x00ffe4b7#32, 0x010006b7#32]
private theorem vf_pre : CodeAt verifyImage 0x24a8#64 preCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1322).take 3 = preCode := by decide +kernel
  exact h ▸ List.take_prefix 3 (verifyImage.code.drop 1322)

private theorem vf_mt : CodeAt verifyImage 0x24b4#64 MtExpandV.words := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1325).take 26 = MtExpandV.words := by decide +kernel
  exact h ▸ List.take_prefix 26 (verifyImage.code.drop 1325)

private theorem vf_split : RodecNib.SplitCode verifyImage 0x251c#64 0x257c#64 0x1750#64 0x1770#64 false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 1351).take 13 = RodecNib.rodecNibCode.take 13 := by decide +kernel
    exact h ▸ List.take_prefix 13 (verifyImage.code.drop 1351)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 1364).take 3 = (RodecNib.rodecNibCode.drop 13).take 3 := by decide +kernel
    exact h ▸ List.take_prefix 3 (verifyImage.code.drop 1364)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 1367).take 8 = (RodecNib.rodecNibCode.drop 16).take 8 := by decide +kernel
    exact h ▸ List.take_prefix 8 (verifyImage.code.drop 1367)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 1375).take 4 = (RodecNib.rodecNibCode.drop 24).take 4 := by decide +kernel
    exact h ▸ List.take_prefix 4 (verifyImage.code.drop 1375)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 1379).take 2 = RodecNib.rnBlkNibInitVf := by decide +kernel
    exact h ▸ List.take_prefix 2 (verifyImage.code.drop 1379)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 468).take 8 = RodecNib.rnBlkNibLoop := by decide +kernel
    exact h ▸ List.take_prefix 8 (verifyImage.code.drop 468)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 476).take 1 = RodecNib.rnBlkNibEndVf := by decide +kernel
    exact h ▸ List.take_prefix 1 (verifyImage.code.drop 476)

private def exitCode : List (BitVec 32) := [0x4f048113#32, 0x18c0006f#32]
private abbrev vf_exit : BitVec 64 := 0x1774#64
private theorem codeAt_exit : CodeAt verifyImage vf_exit exitCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 477).take 2 = exitCode := by decide +kernel
  exact h ▸ List.take_prefix 2 (verifyImage.code.drop 477)

shrincs_block vfPre := symRun {} preCode 0x24a8#64 4
shrincs_block vfNibbleExit := symRun {} exitCode vf_exit 5

/-- The verifier boot: `jal ra` to `lui s1; lui a3`, the four weighted tables (`MtExpandV`), the read-only decoder
(`rodecNib_split`, pr760), then `addi sp, s1, 0x4f0` and the jump to `unpack_sig`. -/
theorem vf_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffda0#64) (hin : BootAtV s) :
    ∃ t, Steps verifyImage s 14480 14480 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ VfTabsAt t ∧
      (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x9, .x13, .x17, .x28, .x29, .x30, .x31] s t ∧ t.getReg .x13 = 0x1000000#64 := by
  have hfC : fetch verifyImage s = some (.base (.JAL .x1 0x14a8#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 0 0x4a8010ef#32 rfl s (by rw [hpc]; decide)]; rfl
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x14a8#21) with hs1
  have hs1r : RegsPreserved [.x1] s s1 := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by simpa using hr))]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hp := symRun_sound vfPre vf_pre s1 (by change s.pc + _ = _; rw [hpc]; decide) trivial
  set s2 := vfPre.res.toState s1
  have s2r : RegsPreserved [.x2, .x9, .x13] s1 s2 := SymState.regsPreserved (by decide) s1 _
  have s2m : ∀ a, s2.getMem a = s.getMem a := fun a => hs1m a
  have s2sp : s2.getReg .x2 = 0xfffda8#64 := by
    change s1.getReg .x2 + 8#64 = _; rw [hs1r .x2 (by decide), hsp]; decide
  obtain ⟨z, hz, zpc, zsp, hleb, zr0, zr1, zr14, zmt, zm, zr⟩ := MtExpandV.run vf_mt s2 rfl s2sp
    (hin.of_getMem_eq fun a _ => s2m a)
  obtain ⟨u, hrun, up, u2, u6, uro, um, ur⟩ := RodecNib.rodecNib_split vf_split z (zpc.trans (by decide)) zsp hleb
  have hx := symRun_sound vfNibbleExit codeAt_exit u (up.trans (by decide)) trivial
  set t := vfNibbleExit.res.toState u
  have tr : RegsPreserved [.x2] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun _ => rfl
  let clobbered : List Reg := [.x1, .x2, .x5, .x6, .x7, .x9, .x13, .x17, .x28, .x29, .x30, .x31]
  have r2 : RegsPreserved clobbered s s2 := hs1r.trans s2r (by decide) (by decide)
  have rz : RegsPreserved clobbered s z := r2.trans zr (fun _ h => h) (by decide)
  have ru : RegsPreserved clobbered s u := rz.trans ur (fun _ h => h) (by decide)
  have clob : RegsPreserved clobbered s t := ru.trans tr (fun _ h => h) (by decide)
  have z9 : z.getReg .x9 = 0xffe000#64 := by rw [zr .x9 (by decide)]; rfl
  have z13 : z.getReg .x13 = 0x1000000#64 := by rw [zr .x13 (by decide)]; rfl
  -- memory below `0xfffa70` of `t` is that of `z`
  have tz : ∀ a : Word, a.toNat < 0xfffa70 → t.getMem a = z.getMem a := fun a ha => (tm a).trans (um a ha)
  refine ⟨t, Steps.of_eq ((((h1.trans hp).trans hz).trans hrun).trans hx) rfl rfl, rfl, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, fun k hk => (tm _).trans (uro k hk)⟩, ?_, clob, ?_⟩
  · have hs : s1.getReg .x1 = 0x1004#64 := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
    rw [tr .x1 (by decide), ur .x1 (by decide), zr .x1 (by decide), s2r .x1 (by decide), hs]
  · have hx9 : u.getReg .x9 = 0xffe000#64 := by rw [ur .x9 (by decide), z9]
    change u.getReg .x9 + _ = _
    simp only [hx9, E.eval]; decide
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe4f0 + 8 * k)).toNat = 0xffe4f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tz _ (by omega)]; exact zr0 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe5f0 + 8 * k)).toNat = 0xffe5f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tz _ (by omega)]; exact zr1 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe6f0 + 8 * k)).toNat = 0xffe6f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tz _ (by omega)]; exact zr14 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xfff970 + 8 * k)).toNat = 0xfff970 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tz _ (by omega)]; exact zmt k hk
  · intro a ha
    unfold RO_R0 at ha
    exact (tz a (by omega)).trans ((zm a (.inl ha)).trans (s2m a))
  · rw [tr .x13 (by decide), ur .x13 (by decide), z13]

end ShrincsGolfCandidate.S2769.Machine.Rodec
