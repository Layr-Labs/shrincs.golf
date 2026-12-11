import ShrincsGolfCandidate.Match.Machine.MtExpand
import ShrincsGolfCandidate.Match.Machine.RodecQ
import ShrincsGolfCandidate.Match.Machine.TailLZ

-- Addresses after the `bgs_verify` tree loop exit of yukonautominer's PR #794, submission 13ca10bb.

namespace ShrincsGolfCandidate.S2769.Machine.Rodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

private theorem vf_mt : CodeAt verifyImage 0x22ec#64 MtExpand.words := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1211).take 26 = MtExpand.words := by decide +kernel
  exact h ▸ List.take_prefix 26 (verifyImage.code.drop 1211)

private theorem vf_rq : CodeAt verifyImage 0x2354#64 RodecQ.rodecCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1237).take 21 = RodecQ.rodecCode := by decide +kernel
  exact h ▸ List.take_prefix 21 (verifyImage.code.drop 1237)

private theorem vf_lz : CodeAt verifyImage 0x23a8#64 CODE_tail_lz := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1258).take 17 = CODE_tail_lz := by decide +kernel
  exact h ▸ List.take_prefix 17 (verifyImage.code.drop 1258)

private def exitCode : List (BitVec 32) := [0x000011b7#32, 0x00ffe137#32, 0xbe0ff06f#32]
private abbrev vf_exit : BitVec 64 := 0x23ec#64
private theorem codeAt_exit : CodeAt verifyImage vf_exit exitCode := by
  refine ⟨by decide, by decide, by decide +kernel, ?_⟩
  have h : (verifyImage.code.drop 1275).take 3 = exitCode := by decide +kernel
  exact h ▸ List.take_prefix 3 (verifyImage.code.drop 1275)

shrincs_block vfExit := symRun {} exitCode vf_exit 5

theorem vf_rodec (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffdc0#64) (hin : BootAt s) :
    ∃ t, Steps verifyImage s 14459 14459 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = 0xffe000#64 ∧ VfTabsAt t ∧
      (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) ∧
      RegsPreserved [.x1, .x2, .x3, .x5, .x6, .x7, .x15, .x28, .x29, .x30, .x31] s t ∧
      t.getReg .x31 = 0x1000000#64 ∧ t.getReg .x3 = 0x1000#64 := by
  have hfC : fetch verifyImage s = some (.base (.JAL .x1 0x12ec#21)) := by
    rw [CodeAt.fetch_at codeAt_VF_vf_start 0 0x2ec010ef#32 rfl s (by rw [hpc]; decide)]; rfl
  have h1 := Steps.of_jal_ra hfC
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x12ec#21) with hs1
  have hs1r : RegsPreserved [.x1] s s1 := fun r hr => by
    rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm (by simpa using hr))]
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1, MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs1_pc : s1.pc = 0x22ec#64 := by change s.pc + _ = _; rw [hpc]; decide
  have hs1_sp : s1.getReg .x2 = 0xfffdc0#64 := by rw [hs1r .x2 (by decide), hsp]
  have hs1_in : MtBootAt s1 := fun i hi => (hin.of_getMem_eq fun a _ => hs1m a) i hi
  obtain ⟨z, hz, zpc, zsp, hleb, zr0, zr1, zr14, zmt, zm, zr⟩ := MtExpand.run vf_mt s1 hs1_pc hs1_sp hs1_in
  obtain ⟨q, hq, qpc, qsp, q6, qw, qm, qr⟩ := RodecQ.rd_run vf_rq z (zpc.trans (by decide)) zsp hleb
  have qtail : TailLZ.TailAt 0xffff78 q := by
    intro i hi
    have heq : q.getByte (BitVec.ofNat 64 (0xffff78 + i)) = z.getByte (BitVec.ofNat 64 (0xffff78 + i)) := by
      unfold MachineState.getByte
      rw [qm _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))]
    rw [heq, show 0xffff78 + i = 0xfffe58 + (288 + i) by omega, hleb (288 + i) (by omega), ← TailLZ.tailPl_get i hi]
  obtain ⟨u, hu, upc, u31, uw, um, ur⟩ := TailLZ.run vf_lz 0xffff78 (by decide) (by decide) q (qpc.trans (by decide)) qsp q6 qtail
  have hx := symRun_sound vfExit codeAt_exit u (upc.trans (by decide)) trivial
  set t := vfExit.res.toState u
  have tr : RegsPreserved [.x2, .x3] u t := SymState.regsPreserved (by decide) u _
  have tm : ∀ a, t.getMem a = u.getMem a := fun _ => rfl
  let clobbered : List Reg := [.x1, .x2, .x3, .x5, .x6, .x7, .x15, .x28, .x29, .x30, .x31]
  have rz : RegsPreserved clobbered s z := hs1r.trans zr (by decide) (by decide)
  have rq : RegsPreserved clobbered s q := rz.trans qr (fun _ h => h) (by decide)
  have ru : RegsPreserved clobbered s u := rq.trans ur (fun _ h => h) (by decide)
  have clob : RegsPreserved clobbered s t := ru.trans tr (fun _ h => h) (by decide)
  refine ⟨t, Steps.of_eq ((((h1.trans hz).trans hq).trans hu).trans hx) rfl rfl, rfl, ?_, rfl, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, clob, (tr .x31 (by decide)).trans u31, rfl⟩
  · have hs : s1.getReg .x1 = 0x1004#64 := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
    rw [tr .x1 (by decide), ur .x1 (by decide), qr .x1 (by decide), zr .x1 (by decide), hs]
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe4f0 + 8 * k)).toNat = 0xffe4f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm, um _ (by omega), qm _ (.inl (by omega))]; exact zr0 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe5f0 + 8 * k)).toNat = 0xffe5f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm, um _ (by omega), qm _ (.inl (by omega))]; exact zr1 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xffe6f0 + 8 * k)).toNat = 0xffe6f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm, um _ (by omega), qm _ (.inl (by omega))]; exact zr14 k hk
  · intro k hk
    have he : (BitVec.ofNat 64 (0xfff970 + 8 * k)).toNat = 0xfff970 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm, um _ (by omega), qm _ (.inl (by omega))]; exact zmt k hk
  · intro k hk
    rw [tm]
    by_cases hlt : k < 103
    · have he : (BitVec.ofNat 64 (RODATA_LO + 8 * k)).toNat = 0xfffa70 + 8 * k := by
        change (BitVec.ofNat 64 (0xfffa70 + 8 * k)).toNat = _; exact bv_ofNat_toNat_of_lt (by omega)
      rw [um _ (by omega)]
      exact qw k hlt
    · have hge : 103 ≤ k := by omega
      have ha : BitVec.ofNat 64 (RODATA_LO + 8 * k) = BitVec.ofNat 64 (0xfffda8 + 8 * (k - 103)) := by
        congr 1; unfold RODATA_LO; omega
      rw [ha]
      have h75 := uw (k - 103) (by omega)
      rwa [show 103 + (k - 103) = k by omega] at h75
  · intro a ha
    unfold RO_R0 at ha
    exact (tm a).trans ((um a (by omega)).trans ((qm a (.inl (by omega))).trans ((zm a (.inl ha)).trans (hs1m a))))

end ShrincsGolfCandidate.S2769.Machine.Rodec
