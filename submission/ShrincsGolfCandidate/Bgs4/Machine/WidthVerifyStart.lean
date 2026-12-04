import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifySetup
import ShrincsGolfCandidate.Bgs4.Machine.WidthInitMemory
import ShrincsGolfCandidate.Bgs4.WidthPublic
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base WidthImages WidthVerifyPublic WidthVerifySetup
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

def input (s : MachineState) := call_code.res.toState s
def good (s : MachineState) := resume_code.res.toState ((WidthInit.retState (WidthInit.output (input s))).setPC 0x1e44)
def bad (s : MachineState) := fail_code.res.toState ((WidthInit.retState (WidthInit.invalid (input s))).setPC 0x1e3c)

theorem branch_test (sig : WidthWire.Short) (s : MachineState) (bytes : SigBytes s sig) :
    (WidthInit.rankWord ((input s).getMem 3064)).ult 1820 ↔ WidthCounter.rankField (WidthWire.short sig).2.2 < 1820 := by
  have hload := public_load sig s bytes 3
  change s.getMem 3064 = (WidthInit.wireWords _ (WidthWire.short sig).2.2 (WidthWire.short sig).2.1).extractLsb' 192 64 at hload
  change (WidthInit.rankWord (s.getMem 3064)).ult 1820 ↔ _
  rw [hload,WidthInit.rank_spec,BitVec.ult_iff_toNat_lt,BitVec.toNat_setWidth_of_le (by decide)]
  rfl

theorem good_steps (s : MachineState) (pc : s.pc=0x1008)
    (h : (WidthInit.rankWord ((input s).getMem 3064)).ult 1820) :
    Steps verifyImage s 631 865 (good s) := by
  have link := call_init s pc
  have sub := WidthInit.success_steps _ image_matches (input s) rfl h
  have ra : (input s).getReg .x1=0x1e38#64 := rfl
  have retpc := (WidthInit.success_return (input s)).1
  rw [ra] at retpc
  have rt := hook_branch (WidthInit.retState (WidthInit.output (input s))) (retpc.trans (by decide))
  have result := (WidthInit.success_return (input s)).2.2
  rw [if_pos result] at rt
  exact ((link.trans sub).trans rt).trans (resume _ rfl)

theorem bad_steps (s : MachineState) (pc : s.pc=0x1008)
    (h : ¬(WidthInit.rankWord ((input s).getMem 3064)).ult 1820) :
    Steps verifyImage s 38 38 (bad s) := by
  have link := call_init s pc
  have sub := WidthInit.failure_steps _ image_matches (input s) rfl h
  have ra : (input s).getReg .x1=0x1e38#64 := rfl
  have retpc := (WidthInit.failure_return (input s)).1
  rw [ra] at retpc
  have rt := hook_branch (WidthInit.retState (WidthInit.invalid (input s))) (retpc.trans (by decide))
  have status : (WidthInit.retState (WidthInit.invalid (input s))).getReg .x10 ≠ 0 := by
    rw [(WidthInit.failure_return (input s)).2.2]
    decide
  rw [if_neg status] at rt
  exact ((link.trans sub).trans rt).trans (fail _ rfl)

theorem inputs (s₀ s : MachineState) (h : Setup s₀ s) (sig : WidthWire.Short) (hbytes : SigBytes s₀ sig) :
    SigBytes s sig := by
  intro i hi
  have small : (BitVec.ofNat 64 (80+i)).toNat < 4096 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  unfold MachineState.getByte
  rw [h.inputs _ (by rw [alignToDword_toNat];omega)]
  exact hbytes i hi

theorem rejected (msg : Message) (pk : PublicKey) (sig : WidthWire.Short)
    (large : WidthCounter.rankField (WidthWire.short sig).2.2 ≥1820) :
    ∃ k c t, k≤6719 ∧ c≤6719 ∧ Steps verifyImage (initialState submission .verify (msg,pk,sig)) k c t ∧
      fetch verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧ t.getReg .x10=1 ∧
      WidthPublic.verify (msg,pk,sig)=pure none := by
  let z := initialState submission .verify (msg,pk,sig)
  obtain ⟨k,c,s,hk,hc,pre,setup⟩ := establish z (initialState_verify_pc ..)
  have bytes := inputs z s setup sig (initialState_verify_sigBytes msg pk sig)
  have no : ¬(WidthInit.rankWord ((input s).getMem 3064)).ult 1820 :=
    fun yes => (Nat.not_lt.mpr large) ((branch_test sig s bytes).mp yes)
  refine ⟨_,_,_,by omega,by omega,pre.trans (bad_steps s setup.pc no),?_,?_,?_,?_⟩
  · have term : (bad s).pc=0x1e40#64 := rfl
    change fetch verifyImage (initialMachine.setPC (bad s).pc) = _
    rw [term]
    rfl
  · rfl
  · rfl
  · simp [WidthPublic.verify,WidthPublic.replay,large]

theorem entered (msg : Message) (pk : PublicKey) (sig : WidthWire.Short)
    (small : WidthCounter.rankField (WidthWire.short sig).2.2 <1820) :
    ∃ k c s, k≤7312 ∧ c≤7546 ∧ Setup (initialState submission .verify (msg,pk,sig)) s ∧
      Steps verifyImage (initialState submission .verify (msg,pk,sig)) k c (good s) ∧
      (good s).pc=0x100c ∧ (good s).getReg .x2=BitVec.ofNat 64 MEMORY_BYTES ∧
      SigBytes s sig := by
  let z := initialState submission .verify (msg,pk,sig)
  obtain ⟨k,c,s,hk,hc,pre,setup⟩ := establish z (initialState_verify_pc ..)
  have bytes := inputs z s setup sig (initialState_verify_sigBytes msg pk sig)
  have path := good_steps s setup.pc ((branch_test sig s bytes).mpr small)
  refine ⟨_,_,s,by omega,by omega,setup,pre.trans path,rfl,?_,bytes⟩
  exact setup.sp.trans (initialState_verify_sp ..)

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyStart
