import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestSeedHead
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestSeedCopy
namespace ShrincsGolfCandidate.Sparse2928.SignForestSeed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignForestSeedWord
set_option maxRecDepth 18000
set_option maxHeartbeats 700000
set_option exponentiation.threshold 2048
local instance (r : Reg) : Decidable (SignForestSeedHead.held r) := by unfold SignForestSeedHead.held; infer_instance
local instance (r : Reg) : Decidable (SignForestSeedCopy.held r) := by unfold SignForestSeedCopy.held; infer_instance
structure Result (s t:MachineState) (i:Nat) (a:BitVec 256):Prop where
  pc:t.pc=0x1adc
  lo:t.getMem 0xffaae8=a.extractLsb' 0 64
  hi:t.getMem 0xffaaf0=a.extractLsb' 64 64
  more:t.getMem 0xffaaf8=a.extractLsb' 128 64
  index:t.getReg .x26=W i <<< (16:Nat)
  regs (k:Reg) (h:SignForestSeedHead.held k):t.getReg k=s.getReg k
  frame (x:Word) (h:x.toNat<src ∨ src+64≤x.toNat) (no:x.toNat<dst ∨ dst+32≤x.toNat):t.getMem x=s.getMem x

private theorem opcode (s:MachineState) (hp:s.pc=0x1ad8):fetch Images.signImage s=some (.base .ECALL):=by unfold fetch;rw [hp];rfl

theorem issue (answer:Tape) (index:Nat) (s:MachineState) (sk:SecretKey) (row i:Nat) (a:Word) (hr:row<11) (hi:i<16)
    (h:SignForestSeedHead.Input s sk row i a):
    let query:=Frames.seedRequest (Frames.seed sk) 1 row i 0 a
    ∃ k c t,Trace Images.signImage answer index s k c 1 1 t ∧ k≤165 ∧ c≤296 ∧ Result s t i (answer index query) := by
  intro query
  obtain ⟨u,entry,out⟩:=SignForestSeedHead.run s sk row i a hr hi h
  obtain ⟨k,c,v,copy,kb,cb,ready⟩:=SignForestSeedCopy.run u out.pc out.ret ((out.regs _ (by decide)).trans h.sp_) out.target out.src_ out.len
  have packet : hashInput v=query:=by
    rw [hashInput_words v src 0 ready.src ready.size (by decide) (by decide)]
    unfold query Frames.seedRequest
    apply qBlock1_congr
    · exact (ready.frame.mem _ (by decide)).trans (out.packet 0)
    · exact (ready.frame.mem _ (by decide)).trans (out.packet 1)
    · exact ready.low.trans out.key0
    · exact ready.high.trans out.key1
    · exact (ready.frame.mem _ (by decide)).trans (out.packet 4)
    · exact (ready.frame.mem _ (by decide)).trans (out.packet 5)
    · exact (ready.frame.mem _ (by decide)).trans (out.packet 6)
    · exact (ready.frame.mem _ (by decide)).trans (out.packet 7)
  let an:=answer index query
  let t:=writeHash v an
  have valid:hashArgumentsValid v=true:=by unfold hashArgumentsValid;rw [ready.src,ready.size,ready.dst];decide
  have hash:Trace Images.signImage answer index v 1 (ORACLE_QUERY_RISCV_CYCLES*1) 1 1 t :=
    Trace.oneHash (opcode v ready.pc) ready.svc valid packet (show 0<6 by decide)
  have bounds0:SignForestSeedHead.prep.res.steps≤49 ∧ SignForestSeedHead.prep.res.cycles≤49:=by decide +kernel
  have bound1:ORACLE_QUERY_RISCV_CYCLES*1≤132:=by decide
  have wr:=writeHash_words v an (W dst) ready.dst
  refine ⟨_,_,t,Trace.ordinary (entry.trans copy) hash,by omega,by omega,
    ⟨?_,?_,?_,?_,(ready.frame.regs _ (by decide)).trans out.q,?_,?_⟩⟩
  · change v.pc+4=_;rw [ready.pc];rfl
  · change (writeHash v an).getMem 0xffaae8=_;rw [wr];rfl
  · change (writeHash v an).getMem 0xffaaf0=_;rw [wr];rfl
  · change (writeHash v an).getMem 0xffaaf8=_;rw [wr];rfl
  · intro r keep
    have ke:SignForestSeedCopy.held r :=by cases r <;> first | decide | exact False.elim (absurd keep (by decide))
    exact (ready.frame.regs r ke).trans (out.regs r keep)
  · intro ad ha hd
    have outside (x:Word) (hx:x=0xffdcc8 ∨ x=0xffdcd0) : ad≠x:=by
      rintro rfl;rcases hx with h|h <;> subst ad <;> rcases ha with a|b <;> contradiction
    have hd' : ad.toNat < (W dst).toNat ∨ (W dst).toNat + 24 < ad.toNat := by change ad.toNat<dst ∨ dst+24<ad.toNat;omega
    exact (writeHash_frame_outside v an ad (W dst) ready.dst (by decide) hd').trans
      ((ready.frame.mem ad ⟨outside _ (Or.inl rfl),outside _ (Or.inr rfl)⟩).trans (out.frame ad ha))
end ShrincsGolfCandidate.Sparse2928.SignForestSeed
#print axioms ShrincsGolfCandidate.Sparse2928.SignForestSeed.issue
