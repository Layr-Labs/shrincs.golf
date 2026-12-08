import ShrincsGolfCandidate.S2795.Machine.Rod
import ShrincsGolfCandidate.S2795.Machine.DivLimbs
import ShrincsGolfCandidate.S2795.Machine.UnpackSig

/-! # Lane U: `unpack_sig` (verify) -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

theorem unpackSig_spec (s : MachineState) (hpc : s.pc = VF_PC_unpack_sig) (sig : Sig) (hro : RodataAt s) (hsig : readBuffer s 80 S_BYTES = sig)
    (hsp : StackOK s 80) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO) :
    ∃ t k cyc, k ≤ 65000 ∧ cyc ≤ 65000 ∧ Steps verifyImage s k cyc t ∧
      match decodeSig sig with
      | none => fetch verifyImage t = none
      | some p => Ret s t allClob [(0x1060, 0x10e0), (0x1800, 0x1fa0), (0x2000, 0x3520), stk s 80] ∧ SigInMem t p := by
  have hsp' : 0x200000 ≤ (s.getReg .x2).toNat - 80 ∧ (s.getReg .x2).toNat - 80 < 2 ^ 64 := by
    have := hsp.2.1; have := (s.getReg .x2).isLt; omega
  obtain ⟨t1, g1, i1⟩ := UnpackU.digits_run s hpc sig hro hsig hsp hhi
  obtain ⟨t2, g2, p2, i2⟩ := UnpackU.test_run hsp' t1 i1
  rw [CodecBits.decodeSig_eq, UnpackU.small_ext, FracCodec.decodeChecked]
  by_cases hN : UnpackU.smallN sig < smallRad.prod
  · rw [if_pos hN] at p2 ⊢
    obtain ⟨t3, g3, i3⟩ := UnpackU.mid_run hsp' t2 i2 p2
    obtain ⟨t4, g4, i4⟩ := UnpackU.slots_run hsp' t3 i3
    obtain ⟨t5, g5, i5⟩ := UnpackU.car_start hsp' t4 i4
    obtain ⟨t6, g6, i6⟩ := UnpackU.Go.loop (n := 5) (a := 124) (fun _ hi s hs => UnpackU.car_step hsp' hi s hs) i5
    obtain ⟨t8, g8, -, m8, hret⟩ := UnpackU.ret_run hsp hhi _ i6.fr i6.pc
    obtain ⟨k, c, hk, hc, hst⟩ := ((((((g1.trans g2).trans g3).trans g4).trans g5).trans g6).trans g8).mono (b := 65000) (by decide)
    have hm : UnpackU.Slots t8 sig (UnpackU.smallN sig) 169 ∧ UnpackU.Hd t8 sig (UnpackU.smallN sig) ∧ UnpackU.Cars t8 sig (UnpackU.smallN sig) 5 := by
      have e : MemEqOutside [] t6 t8 := fun a _ => m8 a
      exact ⟨i6.slots.keep le_rfl e (by simp), i6.hd.keep e (by simp), fun c hc => by rw [m8, m8]; exact i6.cars c hc⟩
    exact ⟨t8, k, c, hk, hc, hst, hret, UnpackU.sig_in_mem hm.1 hm.2.1 hm.2.2⟩
  · rw [if_neg hN] at p2 ⊢
    obtain ⟨k, c, hk, hc, hst⟩ := (g1.trans g2).mono (b := 65000) (by decide)
    -- the rejecting branch went to `pc + 2`: the fetch faults
    have hne : t2.pc.toNat % 4 ≠ 0 := p2 ▸ (by decide : (UnpackU.PU 58 + 2#64 : Word).toNat % 4 ≠ 0)
    exact ⟨t2, k, c, hk, hc, hst, by show fetch verifyImage t2 = none; unfold fetch; rw [if_neg (fun hc => hne hc.2)]⟩

end ShrincsGolfCandidate.S2795.Machine.Specs
