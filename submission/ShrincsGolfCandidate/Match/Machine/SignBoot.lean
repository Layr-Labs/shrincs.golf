import ShrincsGolfCandidate.Match.Machine.SgGen
import ShrincsGolfCandidate.Match.Machine.MtExpand
import ShrincsGolfCandidate.Match.Machine.RodecQ
import ShrincsGolfCandidate.Match.Machine.TailLZ

namespace ShrincsGolfCandidate.S2769.Machine.SignBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

set_option maxRecDepth 8000

private def entryCode : List (BitVec 32) := CODE_sg_start.take 1
private def bumpCode : List (BitVec 32) := CODE_SG_boot.take 1
private def endCode : List (BitVec 32) := (CODE_SG_boot.drop 151).take 4

shrincs_block sgEntry := symRun {} entryCode 0x1000#64 2
shrincs_block sgBump := symRun {} bumpCode 0x3e04#64 2
shrincs_block sgEnd := symRun {} endCode 0x4060#64 6

private theorem codeAt_bump : CodeAt signImage 0x3e04#64 bumpCode := by
  have h := CodeAt.sub codeAt_SG_sg_boot 0 1 (by decide)
  exact h

private theorem codeAt_mt : CodeAt signImage 0x3f60#64 MtExpand.words := by
  have h := CodeAt.sub codeAt_SG_sg_boot 87 26 (by decide)
  have e : (CODE_SG_boot.drop 87).take 26 = MtExpand.words := by decide +kernel
  rwa [e] at h

private theorem codeAt_rq : CodeAt signImage 0x3fc8#64 RodecQ.rodecCode := by
  have h := CodeAt.sub codeAt_SG_sg_boot 113 21 (by decide)
  have e : (CODE_SG_boot.drop 113).take 21 = RodecQ.rodecCode := by decide +kernel
  rwa [e] at h

private theorem codeAt_lz : CodeAt signImage 0x401c#64 CODE_tail_lz := by
  have h := CodeAt.sub codeAt_SG_sg_boot 134 17 (by decide)
  have e : (CODE_SG_boot.drop 134).take 17 = CODE_tail_lz := by decide +kernel
  rwa [e] at h

private theorem codeAt_end : CodeAt signImage 0x4060#64 endCode := by
  have h := CodeAt.sub codeAt_SG_sg_boot 151 4 (by decide)
  exact h

private theorem data_boot : ∀ i < 565, sgData.getD (138 + i) 0#8 = (mtPacked ++ vfDataQ).getD i 0#8 := by decide +kernel

theorem run (s : MachineState) (hpc : s.pc = 0x1000#64) (hsp : s.getReg .x2 = 0xfffd30#64)
    (hs0 : s.getReg .x8 = 0#64) (hleb : SgGen.LebAt s)
    (hzero : ∀ a : Word, 0xffe7f0 ≤ a.toNat → a.toNat < 0xfff970 → s.getMem a = 0#64) :
    ∃ t k cyc, k ≤ 21000 ∧ cyc ≤ 21000 ∧ Steps signImage s k cyc t ∧
      t.pc = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 RO_R0 ∧ t.getReg .x15 = 0x1000000#64 ∧
      (∀ k < 560, t.getMem (BitVec.ofNat 64 (0xffe7f0 + 8*k)) = msWords.getD k 0) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe4f0 + 8*k)) = bytesToWordLE ((r0Bytes.drop (8*k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe5f0 + 8*k)) = bytesToWordLE ((r1Bytes.drop (8*k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xffe6f0 + 8*k)) = bytesToWordLE ((r14Bytes.drop (8*k)).take 8)) ∧
      (∀ k < 32, t.getMem (BitVec.ofNat 64 (0xfff970 + 8*k)) = bytesToWordLE ((mtBytes.drop (8*k)).take 8)) ∧
      RodataAt t ∧ (∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a) := by
  have stE := symRun_sound sgEntry (by have h := CodeAt.sub codeAt_SG_sg_start 0 1 (by decide); rw [List.drop_zero] at h; exact h) s hpc trivial
  set s1 := sgEntry.res.toState s with hs1
  have s1p : s1.pc = 0x3e04#64 := rfl
  have s1m : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have s1sp : s1.getReg .x2 = 0xfffd30#64 := (SymState.regsPreserved (clob := []) (by decide) s _ .x2 (by decide)).trans hsp
  have s1x8 : s1.getReg .x8 = 0#64 := (SymState.regsPreserved (clob := []) (by decide) s _ .x8 (by decide)).trans hs0
  have stB := symRun_sound sgBump codeAt_bump s1 s1p trivial
  set s2 := sgBump.res.toState s1 with hs2
  have s2p : s2.pc = SgGen.SG_PC_sg_gen_a := rfl
  have s2m : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl s1 _ a).trans (s1m a)
  have s2sp : s2.getReg .x2 = 0xfffd3e#64 := by
    rw [hs2, Result.toState_getReg]; simp only [sgBump.res, RegFile.get, E.eval, BinOp.eval, s1sp]; decide
  have s2x8 : s2.getReg .x8 = 0#64 := (SymState.regsPreserved (clob := [.x2]) (by decide) s1 _ .x8 (by decide)).trans s1x8
  obtain ⟨u, kG, cG, hkG, hcG, stG, up, u2, uMs, uMem⟩ :=
    SgGen.generate_exact s2 s2p s2sp s2x8 (hleb.of_getMem_eq fun a _ => s2m a) (fun a h1 h2 => (s2m a).trans (hzero a h1 h2))
  have uBoot : MtBootAt u := fun i hi => by
    have hmem : u.getMem (alignToDword (BitVec.ofNat 64 (0xfffdc8 + i))) = s.getMem (alignToDword (BitVec.ofNat 64 (0xfffdc8 + i))) :=
      (uMem _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (s2m _)
    change u.getByte (BitVec.ofNat 64 (0xfffdc8 + i)) = _
    rw [MachineState.getByte, hmem]
    have hlb := hleb (138 + i) (by omega)
    rw [show (0xfffd3e + (138 + i) : Nat) = 0xfffdc8 + i by omega] at hlb
    exact hlb.trans (data_boot i hi)
  obtain ⟨z, stM, zp, z2, zleb, zr0, zr1, zr14, zmt, zm, _⟩ := MtExpand.run codeAt_mt u up u2 uBoot
  obtain ⟨q, stQ, qp, q2, q6, qlo, qm, _⟩ := RodecQ.rd_run codeAt_rq z zp z2 zleb
  have htail : TailLZ.TailAt 0xffff80 q := fun i hi => by
    have hqm : q.getMem (alignToDword (BitVec.ofNat 64 (0xffff80 + i))) = z.getMem (alignToDword (BitVec.ofNat 64 (0xffff80 + i))) :=
      qm _ (.inr (by rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by omega)]; omega))
    change q.getByte (BitVec.ofNat 64 (0xffff80 + i)) = _
    rw [MachineState.getByte, hqm]
    have hzl := zleb (288 + i) (by omega)
    rw [show (0xfffe60 + (288 + i) : Nat) = 0xffff80 + i by omega] at hzl
    exact hzl.trans (TailLZ.tailPl_get i hi).symm
  obtain ⟨w, stL, wp, _, whi, wm, _⟩ := TailLZ.run codeAt_lz 0xffff80 (by decide) (by decide) q qp q2 q6 htail
  have stX := symRun_sound sgEnd codeAt_end w wp trivial
  set t := sgEnd.res.toState w with ht
  have tm : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
  have tp : t.pc = 0x1004#64 := by rw [ht, Result.toState_pc]; simp only [sgEnd.res, E.eval]
  have tsp : t.getReg .x2 = BitVec.ofNat 64 RO_R0 := by rw [ht, Result.toState_getReg]; simp only [sgEnd.res, RegFile.get, E.eval, BinOp.eval]
  have ta5 : t.getReg .x15 = 0x1000000#64 := by rw [ht, Result.toState_getReg]; simp only [sgEnd.res, RegFile.get, E.eval, BinOp.eval]
  have hlow : ∀ a : Word, a.toNat < RO_R0 → t.getMem a = s.getMem a := fun a ha => by
    unfold RO_R0 at ha
    rw [tm a, wm a (by omega), qm a (.inl (by omega)), zm a (.inl (by omega)), uMem a (.inl (by omega)), s2m a]
  refine ⟨t, _, _, by simp only [sgEntry.res, sgBump.res, sgEnd.res]; omega, by simp only [sgEntry.res, sgBump.res, sgEnd.res]; omega, (((((stE.trans stB).trans stG).trans stM).trans stQ).trans stL).trans stX,
    tp, tsp, ta5, ?_, ?_, ?_, ?_, ?_, ?_, hlow⟩
  · intro k hk
    have ha : (BitVec.ofNat 64 (0xffe7f0 + 8 * k)).toNat = 0xffe7f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm, wm _ (by omega), qm _ (.inl (by omega)), zm _ (.inr (.inl (by omega)))]
    exact uMs k hk
  · intro k hk
    have ha : (BitVec.ofNat 64 (0xffe4f0 + 8 * k)).toNat = 0xffe4f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm, wm _ (by omega), qm _ (.inl (by omega))]
    exact zr0 k hk
  · intro k hk
    have ha : (BitVec.ofNat 64 (0xffe5f0 + 8 * k)).toNat = 0xffe5f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm, wm _ (by omega), qm _ (.inl (by omega))]
    exact zr1 k hk
  · intro k hk
    have ha : (BitVec.ofNat 64 (0xffe6f0 + 8 * k)).toNat = 0xffe6f0 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm, wm _ (by omega), qm _ (.inl (by omega))]
    exact zr14 k hk
  · intro k hk
    have ha : (BitVec.ofNat 64 (0xfff970 + 8 * k)).toNat = 0xfff970 + 8 * k := bv_ofNat_toNat_of_lt (by omega)
    rw [tm, wm _ (by omega), qm _ (.inl (by omega))]
    exact zmt k hk
  · intro k hk
    by_cases h103 : k < 103
    · rw [tm, wm _ (by rw [bv_ofNat_toNat_of_lt (by unfold RODATA_LO; omega)]; unfold RODATA_LO; omega)]
      exact qlo k h103
    · have e : RODATA_LO + 8 * k = 0xfffda8 + 8 * (k - 103) := by unfold RODATA_LO; omega
      rw [tm, e]
      have := whi (k - 103) (by omega)
      rwa [show 103 + (k - 103) = k by omega] at this

end ShrincsGolfCandidate.S2769.Machine.SignBoot
