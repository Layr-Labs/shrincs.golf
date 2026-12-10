import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.UnpackSig

/-! # Lane U: `unpack_sig` (verify) -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795 (FracCodec.decode FracCodec.decode_cons FracCodec.decodeChecked)
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafByteSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.DivLimbs

set_option maxRecDepth 8000

theorem unpackSig_spec (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x2000#64)
    (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    ∃ t k cyc, k ≤ unpackCycles ∧ cyc ≤ unpackCycles ∧ Steps verifyImage s k cyc t ∧
      Ret s t allClob [(0x1060, 0x10e0), (0x1800, 0x1fc8), (0x2000, 0x30a0), stk s 80] ∧
      match decodeSig sig with
      | none => t.getReg .x10 = 0#64
      | some p => t.getReg .x10 = 1#64 ∧ SigInMem t p := by
  have hsp' : 0x200000 ≤ (s.getReg .x2).toNat - 80 ∧ (s.getReg .x2).toNat - 80 < 2 ^ 64 := by
    have := hsp.2.1; have := (s.getReg .x2).isLt; omega
  obtain ⟨t1, g1, i1⟩ := UnpackU.digits_run s hpc hgp htp sig hro hsig hsp hhi
  obtain ⟨t2, g2, p2, i2⟩ := UnpackU.test_run hsp' t1 i1
  by_cases hN : UnpackU.smallN sig < smallRad.prod
  · rw [if_pos hN] at p2
    have hdec : ∃ p, decodeSig sig = some p := by
      unfold decodeSig
      rw [UnpackU.small_ext, FracCodec.decodeChecked, if_pos hN]
      exact ⟨_, rfl⟩
    obtain ⟨p, hp⟩ := hdec
    rw [hp]
    obtain ⟨t3, g3, i3⟩ := UnpackU.mid_run hsp' t2 i2 p2
    obtain ⟨t4, g4, i4⟩ := UnpackU.slots_run hsp' t3 i3
    obtain ⟨t5, g5, i5⟩ := UnpackU.car_start hsp' t4 i4
    obtain ⟨t6, g6, i6⟩ := UnpackU.Go.loop (n := 4) (a := 124) (fun _ hi s hs => UnpackU.car_step hsp' hi s hs) i5
    obtain ⟨t7, g7, p7, v7, i7, q1, q2, q3, q4, q5⟩ := UnpackU.top_run hsp' t6 i6
    obtain ⟨t8, g8, v8, m8, hret⟩ := UnpackU.ret_run hsp hhi _ i7.fr p7
    obtain ⟨k, c, hk, hc, hst⟩ := (((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8).mono (b := unpackCycles) (by decide)
    have e : MemEqOutside [] t7 t8 := fun a _ => m8 a
    exact ⟨t8, k, c, hk, hc, hst, hret, v8.trans v7, UnpackU.sig_in_mem hN hp (i7.digs.keep le_rfl e (by simp)) (q1.keep le_rfl e (by simp)) (q2.keep e (by simp))
      (fun c hc => by rw [m8, m8]; exact q3 c hc) ((m8 _).trans q4) ((m8 _).trans q5)⟩
  · rw [if_neg hN] at p2
    have hnone : decodeSig sig = none := by
      unfold decodeSig
      rw [UnpackU.small_ext, FracCodec.decodeChecked, if_neg hN]
    rw [hnone]
    have g3 := UnpackU.go_sym UnpackU.zC 1 (by decide) (by decide) t2 p2 (by simp [Result.obligs, UnpackU.zC.res, Oblig.all])
    have i3 := i2.fr.next hsp' (SymState.regsPreserved (clob := [.x10]) (by decide) t2 _) (by decide) (u := UnpackU.zC.res.toState t2) (rs := []) (fun a _ => rfl) (by simp)
    obtain ⟨t4, g4, v4, -, hret⟩ := UnpackU.ret_run hsp hhi _ i3 rfl
    obtain ⟨k, c, hk, hc, hst⟩ := (((g1.trans g2).trans g3).trans g4).mono (b := unpackCycles) (by decide)
    exact ⟨t4, k, c, hk, hc, hst, hret, v4⟩

/-- The form that `VerifyTop` uses, with one written range instead of two. -/
theorem unpack_spec : UnpackSpec := fun s sig hpc hgp htp hro hsig hsp hhi => by
  obtain ⟨t, k, c, hk, hc, hst, ⟨r1, r2, r3⟩, h⟩ := unpackSig_spec s hpc hgp htp sig hro hsig hsp hhi
  refine ⟨t, k, c, hk, hc, hst, ⟨r1, r2, fun a ha => r3 a fun r hr => ?_⟩, h⟩
  have h2 : a.toNat < 0x1800 ∨ 0x30a0 ≤ a.toNat := ha (0x1800, 0x30a0) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ha _ (by simp)
  · show a.toNat < 0x1800 ∨ 0x1fc8 ≤ a.toNat; omega
  · show a.toNat < 0x2000 ∨ 0x30a0 ≤ a.toNat; omega
  · exact ha _ (by simp)

end ShrincsGolfCandidate.S2769.Machine
