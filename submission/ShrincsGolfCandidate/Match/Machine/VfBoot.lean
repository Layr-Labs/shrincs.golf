import ShrincsGolfCandidate.Match.Machine.Rodec
import ShrincsGolfCandidate.Match.Machine.MtExpand

namespace ShrincsGolfCandidate.S2769.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

private theorem vf_mt : CodeAt verifyImage 0x2690#64 MtExpand.words := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1444).take 28 = MtExpand.words := by decide +kernel
  exact h ▸ List.take_prefix 28 (verifyImage.code.drop 1444)

private abbrev vf_main : BitVec 64 := 0x1924#64
private theorem codeAt_main : CodeAt verifyImage vf_main rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 585).take 21 = rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 21 (verifyImage.code.drop 585)

private def enterMainCode : List (BitVec 32) := [0xa24ff06f#32]
private theorem enterMainAt : CodeAt verifyImage 0x2700#64 enterMainCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1472).take 1 = enterMainCode := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1472)

private theorem enterMainRun (s : MachineState) (hp : s.pc = 0x2700#64) :
    Steps verifyImage s 1 1 (s.setPC 0x1924#64) := by
  let off := 0x1ff224#21
  have hf : fetch verifyImage s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at enterMainAt 0 0xa24ff06f#32 rfl s (by rw [hp]; decide)]
    rfl
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC 0x1924#64) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, hp, off, signExtend21]
  exact Steps.step hf hs (Steps.refl _)

private def leaveMainCode : List (BitVec 32) := [0x58d0006f#32]
private theorem leaveMainAt : CodeAt verifyImage 0x1978#64 leaveMainCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 606).take 1 = leaveMainCode := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 606)

private theorem leaveMainRun (s : MachineState) (hp : s.pc = 0x1978#64) :
    Steps verifyImage s 1 1 (s.setPC 0x2704#64) := by
  let off := 0xd8c#21
  have hf : fetch verifyImage s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at leaveMainAt 0 0x58d0006f#32 rfl s (by rw [hp]; decide)]
    rfl
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC 0x2704#64) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, hp, off, signExtend21]
  exact Steps.step hf hs (Steps.refl _)

private def prepCode : List (BitVec 32) := [0x01000fb7#32]
private abbrev vf_prep : BitVec 64 := 0x2704#64
private theorem codeAt_prep : CodeAt verifyImage vf_prep prepCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1473).take 1 = prepCode := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1473)

private abbrev vf_loop : BitVec 64 := 0x2708#64
private theorem codeAt_loop : CodeAt verifyImage vf_loop NibbleTail.loopWords := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1474).take 8 = NibbleTail.loopWords := by decide +kernel
  exact h ▸ List.take_prefix 8 (verifyImage.code.drop 1474)

private def exitCode : List (BitVec 32) := [0x00ffe137#32, 0x4f010113#32, 0xa9cff06f#32]
private abbrev vf_exit : BitVec 64 := 0x2728#64
private theorem codeAt_exit : CodeAt verifyImage vf_exit exitCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1482).take 3 = exitCode := by decide +kernel
  exact h ▸ List.take_prefix 3 (verifyImage.code.drop 1482)

private abbrev nibbleData (i : Nat) : BitVec 8 := vfData.getD (400 + i) 0#8
private abbrev tailWord (i : Nat) : Word := S2769.Machine.roWords.getD (160 + i) 0

private theorem nibble_words : ∀ k < 18, ∀ b < 4,
    NibbleTail.low (nibbleData (4 * k + b)) = extractByte (tailWord k) (2 * b) ∧
    NibbleTail.high (nibbleData (4 * k + b)) = extractByte (tailWord k) (2 * b + 1) := by decide +kernel

shrincs_block vfNibblePrep := symRun {} prepCode vf_prep 5
shrincs_block vfNibbleExit := symRun {} exitCode vf_exit 5

theorem vf_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffd60#64) (hin : BootAt s) :
    ∃ t, Steps verifyImage s 14362 14362 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ VfTabsAt t ∧
      (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31] s t := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hfC : fetch verifyImage s = some (.base (.JAL .x1 0x1690#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 0 0x690010ef#32 rfl s (by rw [hpc]; decide)]; rfl
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x1690#21) with hs1
  have hs1r : RegsPreserved [.x1] s s1 := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by simpa using hr))]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨z, hz, zpc, zsp, hleb, zr0, zr1, zr14, zmt, zm, zr⟩ := MtExpand.run vf_mt s1
    (by change s.pc + _ = _; rw [hpc]; decide) (by rw [hs1r .x2 (by decide), hsp])
    (hin.of_getMem_eq fun a _ => hs1m a)
  have enter := enterMainRun z (zpc.trans (by decide))
  obtain ⟨s2, h2, s2pc, s2sp, s2dst, mainWords, mainMem, mainRegs⟩ :=
    rd_run codeAt_main (z.setPC vf_main) rfl zsp hleb
  change ∀ a : Word, (a.toNat < 0xfffa70 ∨ 0xffff70 ≤ a.toNat) → s2.getMem a = z.getMem a at mainMem
  change RegsPreserved _ z s2 at mainRegs
  have leave := leaveMainRun s2 (s2pc.trans (by decide))
  have hprep := symRun_sound vfNibblePrep codeAt_prep (s2.setPC vf_prep) rfl trivial
  set v := vfNibblePrep.res.toState (s2.setPC vf_prep)
  have vp : v.pc = vf_loop := rfl
  have vr : RegsPreserved [.x31] s2 v := SymState.regsPreserved (by decide) (s2.setPC vf_prep) _
  have vm : ∀ a, v.getMem a = s2.getMem a := fun a => rfl
  have v6 : v.getReg .x6 = 0xffff70#64 := (vr .x6 (by decide)).trans s2dst
  have vh (i : Nat) (hi : i < 72) : v.getByte (BitVec.ofNat 64 (0xffffb8 + i)) = nibbleData i := by
    let a := BitVec.ofNat 64 (0xffffb8 + i)
    have hkeep : s2.getByte a = z.getByte a := by
      unfold MachineState.getByte
      rw [mainMem]
      right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
      omega
    have load := hleb (400 + i) (by omega)
    have ha : BitVec.ofNat 64 (0xfffe28 + (400 + i)) = a := by unfold a; congr 1; omega
    rw [ha] at load
    exact (getByte_of_memEq vm a).trans (hkeep.trans load)
  obtain ⟨u, hrun, up, ur, out, um, u6⟩ := NibbleTail.run codeAt_loop nibbleData v vp
    ((vr .x2 (by decide)).trans s2sp) v6 rfl vh
  have hx := symRun_sound vfNibbleExit codeAt_exit u (up.trans (by decide)) trivial
  set t := vfNibbleExit.res.toState u
  have tr : RegsPreserved [.x2] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun a => rfl
  have tm0 : ∀ a : Word, a.toNat < 0xffff70 → t.getMem a = s2.getMem a :=
    fun a ha => (tm a).trans ((um a ha).trans (vm a))
  let clobbered : List Reg := [.x1, .x2, .x5, .x6, .x7, .x28, .x29, .x30, .x31]
  have r2 : RegsPreserved clobbered s s2 := by
    have r1 : RegsPreserved clobbered s z := hs1r.trans zr (by decide) (by decide)
    exact r1.trans mainRegs (fun _ h => h) (by decide)
  have rv : RegsPreserved clobbered s v := r2.trans vr (fun _ h => h) (by decide)
  have ru : RegsPreserved clobbered s u := rv.trans ur (fun _ h => h) (by decide)
  have clob : RegsPreserved clobbered s t := ru.trans tr (fun _ h => h) (by decide)
  refine ⟨t, Steps.of_eq (((((((h1.trans hz).trans enter).trans h2).trans leave).trans hprep).trans hrun).trans hx) rfl rfl, rfl,
    ?_, rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, clob⟩
  · have hs : s1.getReg .x1 = 0x1004#64 := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
    rw [tr .x1 (by decide), ur .x1 (by decide), vr .x1 (by decide), mainRegs .x1 (by decide), zr .x1 (by decide), hs]
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe4f0 + 8 * k)).toNat = 0xffe4f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]
    exact zr0 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe5f0 + 8 * k)).toNat = 0xffe5f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]
    exact zr1 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe6f0 + 8 * k)).toNat = 0xffe6f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]
    exact zr14 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xfff970 + 8 * k)).toNat = 0xfff970 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]
    exact zmt k hk
  · intro k hk
    by_cases h : k < 160
    · have e : (BitVec.ofNat 64 (RODATA_LO + 8 * k)).toNat < 0xffff70 := by rw [hR, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [tm0 _ e, hR, mainWords k h]
    · have eq : RODATA_LO + 8 * k = 0xffff70 + 8 * (k - 160) := by omega
      rw [tm, eq, NibbleTail.words out tailWord nibble_words (k - 160) (by omega)]
      unfold tailWord
      rw [show 160 + (k - 160) = k by omega]
  · intro a ha
    unfold RO_R0 at ha
    exact (tm0 a (by omega)).trans ((mainMem a (.inl (by omega))).trans ((zm a (.inl ha)).trans (hs1m a)))

end ShrincsGolfCandidate.S2769.Machine.Rodec
