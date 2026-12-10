import ShrincsGolfCandidate.Match.Machine.Rodec
import ShrincsGolfCandidate.Match.Machine.RodecQ
import ShrincsGolfCandidate.Match.Machine.MtExpandQ
import ShrincsGolfCandidate.Match.Machine.TailLZ

namespace ShrincsGolfCandidate.S2769.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! The start-up of the verifier (q60, on 722b1b0a's layout): `MtExpandQ`, a jump to `RodecQ` (dwords 0 to 102) in the words freed in the middle
of the code, a jump back to `TailLZ` (the rest), then `sp` and the jump to `unpack_sig`. -/

private theorem vf_mt : CodeAt verifyImage 0x2550#64 MtExpandQ.words := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1364).take 15 = MtExpandQ.words := by decide +kernel
  exact h ▸ List.take_prefix 15 (verifyImage.code.drop 1364)

private def jmpCode : List (BitVec 32) := [0x990ff06f#32]
private theorem codeAt_jmp : CodeAt verifyImage 0x258c#64 jmpCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1379).take 1 = jmpCode := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1379)

private abbrev vf_main : BitVec 64 := 0x171c#64
private theorem codeAt_main : CodeAt verifyImage vf_main RodecQ.rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 455).take 21 = RodecQ.rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 21 (verifyImage.code.drop 455)

private def backCode : List (BitVec 32) := [0x6210006f#32]
private theorem codeAt_back : CodeAt verifyImage 0x1770#64 backCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 476).take 1 = backCode := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 476)

private abbrev vf_lz : BitVec 64 := 0x2590#64
private theorem codeAt_lz : CodeAt verifyImage vf_lz CODE_tail_lz := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1380).take 17 = CODE_tail_lz := by decide +kernel
  exact h ▸ List.take_prefix 17 (verifyImage.code.drop 1380)

private def jlzCode : List (BitVec 32) := [0x9a0ff06f#32]
private theorem codeAt_jlz : CodeAt verifyImage 0x25d4#64 jlzCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1397).take 1 = jlzCode := by decide +kernel
  exact h ▸ List.take_prefix 1 (verifyImage.code.drop 1397)

/-- The exit, in the last two words of the freed block (`CODE_VF_gap` words 22 and 23). -/
private def exitCode : List (BitVec 32) := [
  0x97078113#32, 0x18c0006f#32]
private abbrev vf_exit : BitVec 64 := 0x1774#64
private theorem codeAt_exit : CodeAt verifyImage vf_exit exitCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 477).take 2 = exitCode := by decide +kernel
  exact h ▸ List.take_prefix 2 (verifyImage.code.drop 477)

shrincs_block vfLzJump := symRun {} jlzCode 0x25d4#64 2
shrincs_block vfLzExit := symRun {} exitCode vf_exit 5

theorem vf_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffe70#64) (hin : BootAtQ s) :
    ∃ t, Steps verifyImage s 7286 7286 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_MT ∧ RodataAt t ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8*k)) = bytesToWordLE ((mtBytes.drop (8*k)).take 8)) ∧
      (∀ a : Word, a.toNat < RO_MT → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x5, .x6, .x7, .x15, .x28, .x29, .x30, .x31] s t := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hfC : fetch verifyImage s = some (.base (.JAL .x1 0x1550#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 0 0x550010ef#32 rfl s (by rw [hpc]; decide)]; rfl
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x1550#21) with hs1
  have hs1r : RegsPreserved [.x1] s s1 := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by simpa using hr))]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨z,hz,zpc,zsp,hleb,zmt,zm,zr⟩ := MtExpandQ.run vf_mt s1
    (by change s.pc + _ = _; rw [hpc]; decide) (by rw [hs1r .x2 (by decide), hsp])
    (hin.of_getMem_eq fun a _ => hs1m a)
  -- the jump from the end of the image to the table reader in the freed words
  have hfJ : fetch verifyImage z = some (.base (.JAL .x0 0x1ff190#21)) := by
    rw [CodeAt.fetch_at codeAt_jmp 0 0x990ff06f#32 rfl z (by rw [zpc]; decide)]; rfl
  have hJ := Steps.of_j hfJ
  set zj := z.setPC (z.pc + signExtend21 0x1ff190#21) with hzj
  obtain ⟨s2, h2, s2pc, s2sp, s2dst, mainWords, mainMem0, mainRegs0⟩ :=
    RodecQ.rd_run codeAt_main zj (by rw [hzj]; show z.pc + _ = _; rw [zpc]; decide) (by rw [hzj, MachineState.getReg_setPC]; exact zsp)
      (fun i hi => by
        have h := hleb i hi
        rw [hzj]; unfold MachineState.getByte at h ⊢; rw [MachineState.getMem_setPC]; exact h)
  have mainMem : ∀ a : Word, (a.toNat < 0xfffa70 ∨ 0xfffda8 ≤ a.toNat) → s2.getMem a = z.getMem a := fun a ha =>
    (mainMem0 a ha).trans MachineState.getMem_setPC
  have mainRegs : RegsPreserved [.x2, .x6, .x5, .x7, .x28, .x29, .x30, .x31] z s2 := fun r hr =>
    (mainRegs0 r hr).trans MachineState.getReg_setPC
  have htail : TailLZ.TailAt 0xffff88 s2 := by
    intro i hi
    let a := BitVec.ofNat 64 (0xffff88+i)
    have hkeep : s2.getByte a = z.getByte a := by
      unfold MachineState.getByte
      rw [mainMem]
      right
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]
      omega
    have load := hleb (256+i) (by omega)
    have ha : BitVec.ofNat 64 (0xfffe88 + (256+i)) = a := by unfold a; congr 1; omega
    rw [ha] at load
    exact hkeep.trans (load.trans (TailLZ.tailPl_get i hi).symm)
  -- the jump back from the freed words to the byte decoder
  have hfB : fetch verifyImage s2 = some (.base (.JAL .x0 0xe20#21)) := by
    rw [CodeAt.fetch_at codeAt_back 0 0x6210006f#32 rfl s2 (by rw [s2pc]; decide)]; rfl
  have hB := Steps.of_j hfB
  set s3 := s2.setPC (s2.pc + signExtend21 0xe20#21) with hs3
  have e3 : ∀ r, s3.getReg r = s2.getReg r := fun r => MachineState.getReg_setPC
  have htail3 : TailLZ.TailAt 0xffff88 s3 := by
    intro i hi
    have h := htail i hi
    rw [hs3]; unfold MachineState.getByte at h ⊢; rw [MachineState.getMem_setPC]; exact h
  obtain ⟨u, hrun, up, u15, out, um0, ur⟩ := TailLZ.run codeAt_lz 0xffff88 (by decide) (by decide) s3
    (by rw [hs3]; show s2.pc + _ = _; rw [s2pc]; decide) ((e3 .x2).trans s2sp) ((e3 .x6).trans s2dst) htail3
  have um : ∀ a : Word, a.toNat < 0xfffda8 → u.getMem a = s2.getMem a := fun a ha =>
    (um0 a ha).trans MachineState.getMem_setPC
  have hj := symRun_sound vfLzJump codeAt_jlz u (up.trans (by decide)) trivial
  set u' := vfLzJump.res.toState u
  have tr0 : RegsPreserved [] u u' := SymState.regsPreserved (by decide) u _
  have hx := symRun_sound vfLzExit codeAt_exit u' rfl trivial
  set t := vfLzExit.res.toState u'
  have tr1 : RegsPreserved [.x2] u' t := SymState.regsPreserved (by decide) u' _
  have tr : RegsPreserved [.x2] u t := fun r hr => (tr1 r hr).trans (tr0 r (by simp))
  have tm : ∀ a, t.getMem a = u.getMem a := fun a => rfl
  have tm0 : ∀ a : Word, a.toNat < 0xfffda8 → t.getMem a = s2.getMem a :=
    fun a ha => (tm a).trans (um a ha)
  let clobbered : List Reg := [.x1, .x2, .x5, .x6, .x7, .x15, .x28, .x29, .x30, .x31]
  have r2 : RegsPreserved clobbered s s2 := by
    have r1 : RegsPreserved clobbered s z := hs1r.trans zr (by decide) (by decide)
    exact r1.trans mainRegs (fun _ h => h) (by decide)
  have r3 : RegsPreserved clobbered s s3 := fun r hr => (e3 r).trans (r2 r hr)
  have ru : RegsPreserved clobbered s u := r3.trans ur (fun _ h => h) (by decide)
  have clob : RegsPreserved clobbered s t := ru.trans tr (fun _ h => h) (by decide)
  refine ⟨t, Steps.of_eq ((((((h1.trans hz).trans hJ).trans h2).trans hB).trans hrun).trans (hj.trans hx)) rfl rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, clob⟩
  · have hs : s1.getReg .x1 = 0x1004#64 := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
    rw [tr .x1 (by decide), ur .x1 (by decide), e3, mainRegs .x1 (by decide), zr .x1 (by decide), hs]
  · change u'.getReg .x15 + _ = _
    rw [tr0 .x15 (by simp)]
    simp only [u15, E.eval]
    decide
  · intro k hk
    by_cases h : k < 103
    · have e : (BitVec.ofNat 64 (RODATA_LO + 8*k)).toNat < 0xfffda8 := by rw [hR, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [tm0 _ e, hR, mainWords k h]
    · have eq : RODATA_LO + 8*k = 0xfffda8 + 8*(k-103) := by omega
      rw [tm, eq, out (k-103) (by omega)]
      rw [show 103+(k-103)=k by omega]
  · intro k hk
    have he : (BitVec.ofNat 64 (0xfff970 + 8*k)).toNat = 0xfff970 + 8*k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm0 _ (by omega), mainMem _ (.inl (by omega))]
    exact zmt k hk
  · intro a ha
    unfold RO_MT at ha
    exact (tm0 a (by omega)).trans ((mainMem a (.inl (by omega))).trans ((zm a (.inl ha)).trans (hs1m a)))

end ShrincsGolfCandidate.S2769.Machine.Rodec
