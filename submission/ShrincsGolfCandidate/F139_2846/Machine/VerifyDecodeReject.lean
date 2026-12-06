import ShrincsGolfCandidate.F139_2846.Machine.VerifyAssemble
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeToRank

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeReject

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeFrame

/-- On a malformed tail, return zero to the verifier without unpacking nodes. -/
theorem decode (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (invalid : (WireCodec.decodeSig raw).validTail = false) :
    VerifyAssemble.DecodeRun msg pk raw 26629 := by
  intro s hpc hsp hret hSaved hl
  obtain ⟨a, b, t, hab, hb, hst, htSp, htRet, htSaved, htLoaded, ht⟩ :=
    VerifyDecodeToRank.run s msg pk raw hpc hsp hret hSaved hl
  rw [invalid] at ht
  obtain ⟨t', htt', ht'Pc, ht'Sp, ht'0, ht'Mem⟩ := VerifyDecodeFrame.finish t ht.1 htSp htRet
  refine ⟨a + 15, b + 15, t', by omega, by omega, hst.trans htt', ht'Pc, ht'Sp,
    (congrFun ht'Mem _).trans htSaved, htLoaded.of_mem ht'Mem, ?_, ?_⟩
  · rw [invalid]
    exact ht'0.trans ht.2
  · rw [invalid]
    exact fun h => (Bool.noConfusion h : False).elim

/-- A malformed tail refines the wire verifier's immediate rejection. -/
theorem refinement (msg : Message) (pk : PublicKey) (raw : Bytes SIG_BYTES)
    (invalid : (WireCodec.decodeSig raw).validTail = false) :
    VerifyProof.Refinement msg pk raw := by
  apply VerifyAssemble.refinement_when_valid msg pk raw 26629 0 (by decide)
    (decode msg pk raw invalid)
  intro h
  rw [invalid] at h
  exact (Bool.noConfusion h : False).elim

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeReject
