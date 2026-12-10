import ShrincsGolfCandidate.Match.Machine.RodecNib
import ShrincsGolfCandidate.Match.Machine.MtExpand

namespace ShrincsGolfCandidate.S2769.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

private def bumpCode : List (BitVec 32) := [0x00810113#32]
private theorem vf_bump : CodeAt verifyImage 0x251c#64 bumpCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1351).take 1 = bumpCode := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1351)

private theorem vf_mt : CodeAt verifyImage 0x2520#64 MtExpand.words := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1352).take 15 = MtExpand.words := by decide +kernel
  exact h ▸ List.take_prefix 15 (verifyImage.code.drop 1352)

/-- R12 uses the former padding slot for SUB, just before the nibble loop.
    JAL x0 is one instruction earlier and targets that slot with the same offset. -/
private theorem vf_nib_entry :
    RodecNib.VfNibEntry verifyImage 0x255c#64 0x1750#64 := by
  intro s hpc
  have jumpWord : verifyImage.code[1395]? = some 0x980ff06f#32 := by decide +kernel
  have subWord : verifyImage.code[467]? = some 0x407303b3#32 := by decide +kernel
  have fetchJ : fetch verifyImage s = some (.base (.JAL .x0 0x1ff180#21)) := by
    unfold fetch
    rw [hpc, if_pos (by decide)]
    rw [show ((0x255c#64 + 112#64).toNat - 0x1000) / 4 = 1395 by decide, jumpWord]
    rfl
  let u := s.setPC 0x174c#64
  have stepJ : ordinaryStep s (.base (.JAL .x0 0x1ff180#21)) = some u := by
    change some (s.setPC (s.pc + signExtend21 0x1ff180#21)) = some u
    rw [hpc]
    rfl
  have fetchS : fetch verifyImage u = some (.base (.SUB .x7 .x6 .x7)) := by
    unfold fetch
    rw [show u.pc = 0x174c#64 from rfl, if_pos (by decide)]
    rw [show ((0x174c#64).toNat - 0x1000) / 4 = 467 by decide, subWord]
    rfl
  have stepS : ordinaryStep u (.base (.SUB .x7 .x6 .x7)) =
      some ((s.setReg .x7 (s.getReg .x6 - s.getReg .x7)).setPC 0x1750#64) := rfl
  exact Steps.step fetchJ stepJ (Steps.step fetchS stepS (Steps.refl _))

private theorem vf_split : RodecNib.SplitCode verifyImage 0x255c#64 0x25bc#64 0x1750#64 0x1770#64 false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 1367).take 13 = RodecNib.rodecNibCode.take 13 := by decide +kernel
    exact h ▸ List.take_prefix 13 (verifyImage.code.drop 1367)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 1380).take 3 = (RodecNib.rodecNibCode.drop 13).take 3 := by decide +kernel
    exact h ▸ List.take_prefix 3 (verifyImage.code.drop 1380)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 1383).take 8 = (RodecNib.rodecNibCode.drop 16).take 8 := by decide +kernel
    exact h ▸ List.take_prefix 8 (verifyImage.code.drop 1383)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 1391).take 4 = (RodecNib.rodecNibCode.drop 24).take 4 := by decide +kernel
    exact h ▸ List.take_prefix 4 (verifyImage.code.drop 1391)
  · exact vf_nib_entry
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 468).take 8 = RodecNib.rnBlkNibLoop := by decide +kernel
    exact h ▸ List.take_prefix 8 (verifyImage.code.drop 468)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 476).take 1 = RodecNib.rnBlkNibEndVf := by decide +kernel
    exact h ▸ List.take_prefix 1 (verifyImage.code.drop 476)

private def exitCode : List (BitVec 32) := [0x97030113#32, 0x18c0006f#32]
private abbrev vf_exit : BitVec 64 := 0x1774#64
private theorem codeAt_exit : CodeAt verifyImage vf_exit exitCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 477).take 2 = exitCode := by decide +kernel
  exact h ▸ List.take_prefix 2 (verifyImage.code.drop 477)

shrincs_block vfBump := symRun {} bumpCode 0x251c#64 2
shrincs_block vfNibbleExit := symRun {} exitCode vf_exit 5

theorem vf_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffe50#64) (hin : BootAt s) :
    ∃ t, Steps verifyImage s 5164 5164 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_MT ∧ RodataAt t ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8*k)) = bytesToWordLE ((mtBytes.drop (8*k)).take 8)) ∧
      (∀ a : Word, a.toNat < RO_MT → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x17, .x28, .x29, .x30, .x31] s t := by
  have hfC : fetch verifyImage s = some (.base (.JAL .x1 0x151c#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 0 0x51c010ef#32 rfl s (by rw [hpc]; decide)]; rfl
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x151c#21) with hs1
  have hs1r : RegsPreserved [.x1] s s1 := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by simpa using hr))]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hb := symRun_sound vfBump vf_bump s1 (by change s.pc + _ = _; rw [hpc]; decide) trivial
  set s1b := vfBump.res.toState s1
  have hb_r : RegsPreserved [.x2] s1 s1b := SymState.regsPreserved (by decide) s1 _
  have hb_sp : s1b.getReg .x2 = 0xfffe58#64 := by
    change s1.getReg .x2 + 8#64 = _; rw [hs1r .x2 (by decide), hsp]; decide
  obtain ⟨z, hz, zpc, zsp, hleb, zmt, zm, zr⟩ := MtExpand.run vf_mt s1b rfl hb_sp
    ((hin.of_getMem_eq fun a _ => hs1m a).toMtBootAt)
  obtain ⟨u, hrun, up, u2, u6, uro, um, ur⟩ := RodecNib.rodecNib_split vf_split z (zpc.trans (by decide)) zsp hleb
  have hx := symRun_sound vfNibbleExit codeAt_exit u (up.trans (by decide)) trivial
  set t := vfNibbleExit.res.toState u
  have tr : RegsPreserved [.x2] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun _ => rfl
  let clobbered : List Reg := [.x1, .x2, .x5, .x6, .x7, .x17, .x28, .x29, .x30, .x31]
  have r1b : RegsPreserved clobbered s s1b := hs1r.trans hb_r (by decide) (by decide)
  have rz : RegsPreserved clobbered s z := r1b.trans zr (fun _ h => h) (by decide)
  have ru : RegsPreserved clobbered s u := rz.trans ur (fun _ h => h) (by decide)
  have clob : RegsPreserved clobbered s t := ru.trans tr (fun _ h => h) (by decide)
  refine ⟨t, Steps.of_eq ((((h1.trans hb).trans hz).trans hrun).trans hx) rfl rfl, rfl, ?_, ?_, ?_, ?_, ?_, clob⟩
  · have hs : s1.getReg .x1 = 0x1004#64 := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
    rw [tr .x1 (by decide), ur .x1 (by decide), zr .x1 (by decide), hb_r .x1 (by decide), hs]
  · change u.getReg .x6 + _ = _
    simp only [u6, E.eval]; decide
  · intro k hk; exact (tm _).trans (uro k hk)
  · intro k hk
    have he : (BitVec.ofNat 64 (0xfff970 + 8*k)).toNat = 0xfff970 + 8*k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm, um _ (by omega)]; exact zmt k hk
  · intro a ha
    unfold RO_MT at ha
    exact (tm a).trans ((um a (by omega)).trans ((zm a (.inl ha)).trans (hs1m a)))

end ShrincsGolfCandidate.S2769.Machine.Rodec
