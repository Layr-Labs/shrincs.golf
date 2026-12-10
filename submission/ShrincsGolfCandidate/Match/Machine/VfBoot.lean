import ShrincsGolfCandidate.Match.Machine.RodecNib
import ShrincsGolfCandidate.Match.Machine.MtExpand
import ShrincsGolfCandidate.Match.Machine.R3Expand
import ShrincsGolfCandidate.Match.Machine.Dig

namespace ShrincsGolfCandidate.S2769.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

private def bumpCode : List (BitVec 32) := [0x00810113#32]
private theorem vf_bump : CodeAt verifyImage 0x25c0#64 bumpCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1392).take 1 = bumpCode := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1392)

private theorem vf_r3 : CodeAt verifyImage 0x25c4#64 R3Expand.words := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1393).take 21 = R3Expand.words := by decide +kernel
  exact h ▸ List.take_prefix 21 (verifyImage.code.drop 1393)

private def retCode : List (BitVec 32) := [0xef1ff06f#32]
private theorem vf_ret : CodeAt verifyImage 0x2618#64 retCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1414).take 1 = retCode := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1414)

private def luiCode : List (BitVec 32) := [0x00ffe4b7#32]
private theorem vf_lui : CodeAt verifyImage 0x2508#64 luiCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1346).take 1 = luiCode := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1346)

private theorem vf_mt : CodeAt verifyImage 0x250c#64 MtExpand.words := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1347).take 15 = MtExpand.words := by decide +kernel
  exact h ▸ List.take_prefix 15 (verifyImage.code.drop 1347)

private theorem vf_split : RodecNib.SplitCode verifyImage 0x2548#64 0x25a8#64 0x1750#64 0x1770#64 false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide⟩
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 1362).take 13 = RodecNib.rodecNibCode.take 13 := by decide +kernel
    exact h ▸ List.take_prefix 13 (verifyImage.code.drop 1362)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 1375).take 3 = (RodecNib.rodecNibCode.drop 13).take 3 := by decide +kernel
    exact h ▸ List.take_prefix 3 (verifyImage.code.drop 1375)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 1378).take 8 = (RodecNib.rodecNibCode.drop 16).take 8 := by decide +kernel
    exact h ▸ List.take_prefix 8 (verifyImage.code.drop 1378)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 1386).take 4 = (RodecNib.rodecNibCode.drop 24).take 4 := by decide +kernel
    exact h ▸ List.take_prefix 4 (verifyImage.code.drop 1386)
  · refine ⟨by decide, by decide, by decide +kernel, ?_⟩
    have h : (verifyImage.code.drop 1390).take 2 = RodecNib.rnBlkNibInitVf := by decide +kernel
    exact h ▸ List.take_prefix 2 (verifyImage.code.drop 1390)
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

shrincs_block vfBump := symRun {} bumpCode 0x25c0#64 2
shrincs_block vfRet := symRun {} retCode 0x2618#64 2
shrincs_block vfLui := symRun {} luiCode 0x2508#64 2
shrincs_block vfNibbleExit := symRun {} exitCode vf_exit 5

private theorem tab_at {s t : MachineState} {b : Nat} {bs : List Byte} {w : Nat → Nat}
    (hb : b + 256 ≤ 0xfffa70) (hm : ∀ a : Word, a.toNat < 0x1000000 → b ≤ a.toNat → a.toNat < b + 256 → t.getMem a = s.getMem a)
    (hs : ∀ k < 32, s.getMem (BitVec.ofNat 64 (b + 8 * k)) = bytesToWordLE ((bs.drop (8 * k)).take 8))
    (hw : ∀ k < 32, bytesToWordLE ((bs.drop (8 * k)).take 8) = BitVec.ofNat 64 (w k)) :
    ∀ k < 32, t.getMem (BitVec.ofNat 64 (b + 8 * k)) = BitVec.ofNat 64 (w k) := fun k hk => by
  have he : (BitVec.ofNat 64 (b + 8 * k)).toNat = b + 8 * k := bv_ofNat_toNat_of_lt (by omega)
  rw [hm _ (by omega) (by omega) (by omega), hs k hk, hw k hk]

/-- The verifier boot: `jal ra` to `addi sp, sp, 8` and the radix tables (`R3Expand`), back to `lui s1`, the middle table (`MtExpand`), the read-only decoder
(`rodecNib_split`), then `addi sp, s1, 0x4f0` and the jump to `unpack_sig`. -/
theorem vf_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffdb0#64) (hin : BootAt s) :
    ∃ t, Steps verifyImage s 15788 15788 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ RodataAt t ∧ CodeW.Dig.M.MidTabAt t ∧
      (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x9, .x17, .x28, .x29, .x30, .x31] s t := by
  have hfC : fetch verifyImage s = some (.base (.JAL .x1 0x15c0#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 0 0x5c0010ef#32 rfl s (by rw [hpc]; decide)]; rfl
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x15c0#21) with hs1
  have hs1r : RegsPreserved [.x1] s s1 := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by simpa using hr))]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hb := symRun_sound vfBump vf_bump s1 (by change s.pc + _ = _; rw [hpc]; decide) trivial
  set s1b := vfBump.res.toState s1
  have hb_r : RegsPreserved [.x2] s1 s1b := SymState.regsPreserved (by decide) s1 _
  have hb_sp : s1b.getReg .x2 = 0xfffdb8#64 := by
    change s1.getReg .x2 + 8#64 = _; rw [hs1r .x2 (by decide), hsp]; decide
  have hb_m : ∀ a, s1b.getMem a = s.getMem a := fun a => hs1m a
  obtain ⟨v, hr3, vpc, vsp, vmt, vr0, vr1, vr14, vm, vr⟩ := R3Expand.run vf_r3 s1b rfl hb_sp
    (hin.of_getMem_eq fun a _ => hb_m a).toR3BootAt
  have hret := symRun_sound vfRet vf_ret v (vpc.trans (by decide)) trivial
  set v1 := vfRet.res.toState v
  have v1r : RegsPreserved [.x9] v v1 := SymState.regsPreserved (by decide) v _
  have hlui := symRun_sound vfLui vf_lui v1 rfl trivial
  set v2 := vfLui.res.toState v1
  have v2r : RegsPreserved [.x9] v1 v2 := SymState.regsPreserved (by decide) v1 _
  have v2m : ∀ a, v2.getMem a = v.getMem a := fun _ => rfl
  have v2sp : v2.getReg .x2 = 0xfffe58#64 := by
    rw [v2r .x2 (by decide), v1r .x2 (by decide), vsp]
  obtain ⟨z, hz, zpc, zsp, hleb, zmt, zm, zr⟩ := MtExpand.run vf_mt v2 rfl v2sp
    (vmt.of_getMem_eq fun a _ => v2m a)
  obtain ⟨u, hrun, up, u2, u6, uro, um, ur⟩ := RodecNib.rodecNib_split vf_split z (zpc.trans (by decide)) zsp hleb
  have hx := symRun_sound vfNibbleExit codeAt_exit u (up.trans (by decide)) trivial
  set t := vfNibbleExit.res.toState u
  have tr : RegsPreserved [.x2] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun _ => rfl
  let clobbered : List Reg := [.x1, .x2, .x5, .x6, .x7, .x9, .x17, .x28, .x29, .x30, .x31]
  have rb : RegsPreserved clobbered s s1b := hs1r.trans hb_r (by decide) (by decide)
  have rv : RegsPreserved clobbered s v := rb.trans vr (fun _ h => h) (by decide)
  have rv1 : RegsPreserved clobbered s v1 := rv.trans v1r (fun _ h => h) (by decide)
  have rv2 : RegsPreserved clobbered s v2 := rv1.trans v2r (fun _ h => h) (by decide)
  have rz : RegsPreserved clobbered s z := rv2.trans zr (fun _ h => h) (by decide)
  have ru : RegsPreserved clobbered s u := rz.trans ur (fun _ h => h) (by decide)
  have clob : RegsPreserved clobbered s t := ru.trans tr (fun _ h => h) (by decide)
  -- memory below `0xfffa70` of `t` is that of `v` outside the middle table
  have tv : ∀ a : Word, a.toNat < 0xfff970 → t.getMem a = v.getMem a := fun a ha =>
    (tm a).trans ((um a (by omega)).trans ((zm a (.inl ha)).trans (v2m a)))
  have tvr : ∀ a : Word, a.toNat < 0x1000000 → ∀ {b : Nat}, b + 256 ≤ 0xfff970 → b ≤ a.toNat → a.toNat < b + 256 → t.getMem a = v.getMem a :=
    fun a _ _ hb _ h' => tv a (by omega)
  refine ⟨t, Steps.of_eq (((((((h1.trans hb).trans hr3).trans hret).trans hlui).trans hz).trans hrun).trans hx) rfl rfl, rfl, ?_, ?_,
    fun k hk => (tm _).trans (uro k hk), ⟨?_, ?_, ?_, ?_⟩, ?_, clob⟩
  · have hs : s1.getReg .x1 = 0x1004#64 := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
    rw [tr .x1 (by decide), ur .x1 (by decide), zr .x1 (by decide), v2r .x1 (by decide), v1r .x1 (by decide), vr .x1 (by decide), hb_r .x1 (by decide), hs]
  · have hx9 : u.getReg .x9 = 0xffe000#64 := by
      rw [ur .x9 (by decide), zr .x9 (by decide)]; rfl
    change u.getReg .x9 + _ = _
    simp only [hx9, E.eval]; decide
  · exact tab_at (b := 0xffe4f0) (by decide) (fun a h h' h'' => tvr a h (by decide) h' h'') vr0 r0_words
  · exact tab_at (b := 0xffe5f0) (by decide) (fun a h h' h'' => tvr a h (by decide) h' h'') vr1 r1_words
  · exact tab_at (b := 0xffe6f0) (by decide) (fun a h h' h'' => tvr a h (by decide) h' h'') vr14 r14_words
  · intro k hk
    have he : (BitVec.ofNat 64 (0xfff970 + 8*k)).toNat = 0xfff970 + 8*k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm, um _ (by omega), zmt k hk, mt_words k hk]
  · intro a ha
    unfold RO_R0 at ha
    exact (tv a (by omega)).trans ((vm a (.inl ha)).trans (hb_m a))

end ShrincsGolfCandidate.S2769.Machine.Rodec
