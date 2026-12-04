import ShrincsGolfCandidate.V3.Selective2940Loader
import ShrincsGolfCandidate.V3.Compact2941.VerifyGridRoute
import ShrincsGolfCandidate.V3.Compact2941.VerifyInput
import ShrincsGolfCandidate.V3.Compact2941.ShortModel
import ShrincsGolfCandidate.V3.Compact2941.VerifyFieldBits

namespace ShrincsGolfCandidate.V3.Compact2941.VerifierPrelude
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon
open Wire VerifyGridRoute VerifyInput

set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

private abbrev image := Images.verifyImage

shrincs_block unpack := pathRun {} image 0x20d0 110 0x1004 (pin SymState.init .x31 0x2000)
shrincs_block rangeRank := symRunAux {} (Images.verifyCode.drop 1076) 0x20d0 1 SymState.init
shrincs_block setRank := pathRun {} image 0x20d8 2 0x20d4 SymState.init
shrincs_block gridFinish := pathRun {} image 0x2260 95 0x2168
  (pin (pin SymState.init .x21 0x2600) .x3 0x2200)
shrincs_block gridGuard := symRunAux {} (Images.verifyCode.drop 1176) 0x2260 1 SymState.init
shrincs_block bad := pathRun {} image 0x1f60 2 0x2270 SymState.init
shrincs_block request := pathRun {} image 0 55 0x2264 hashBases

theorem prefix_steps (s : MachineState) (pc : s.pc=0x1000) :
    Steps image (Selective2940Loader.afterLui s) unpack.res.steps unpack.res.cycles (unpack.res.toState s) :=
by
  have run := (pathRun_sound {} image 0x20d0 s _ _ _ _ unpack ((Oblig.all_iff s _).mp (by trivial))).1
  have lifted : (pin SymState.init .x31 0x2000).toState s 0x1004=Selective2940Loader.afterLui s := by
    calc
      _ = ((pin SymState.init .x31 0x2000).toState s s.pc).setPC 0x1004 :=
        (SymState.toState_setPC _ _ _ _).symm
      _ = ((SymState.init.toState s s.pc).setReg .x31 0x2000).setPC 0x1004 :=
        congrArg (fun t : MachineState => t.setPC 0x1004)
          (SymState.toState_setReg SymState.init s s.pc .x31 (.c 0x2000)).symm
      _ = _ := by rw [SymState.init_toState];rfl
  rw [←lifted]
  exact run

theorem prefix_pc (s : MachineState) : (unpack.res.toState s).pc=0x20d0 := rfl

theorem scratch (s : MachineState) : (unpack.res.toState s).getReg .x21=0x2600 := rfl

theorem starts (s : MachineState) : (unpack.res.toState s).getReg .x31=0x2000 ∧
    (unpack.res.toState s).getReg .x3=0x2200 := ⟨rfl,rfl⟩

theorem initial_frame (s : MachineState) (a : Word) (ha : a.toNat<0x2000) :
    (unpack.res.toState s).getMem a = s.getMem a :=
  result_frame_outside_constants unpack.res s 0x2000 0x2640 a (Or.inl ha) (by decide)

theorem stopBad (s : MachineState) (pc : s.pc=0x2270) :
    ∃ t, Steps image s 1 1 t ∧ t.pc=0x1f60 := by
  exact ⟨_,path_steps bad trivial (init_entry s pc),rfl⟩

theorem init_guard (s : MachineState) (pc : s.pc=0x20d0) :
    Steps image s 1 1 (rangeRank.res.toState s) :=
  block_steps rangeRank (codeAt_drop image 0x20d0 1076 rfl (by decide)) trivial (init_entry s pc)

theorem finish_guard (s : MachineState) (pc : s.pc=0x2260) :
    Steps image s 1 1 (gridGuard.res.toState s) :=
  block_steps gridGuard (codeAt_drop image 0x2260 1176 rfl (by decide)) trivial (init_entry s pc)

theorem tailRead (m : Message) (p : PublicKey) (q : ShortParts) (i : Fin 4) :
    (loaded m p (compactView.symm q)).getMem (BitVec.ofNat 64 (0xbe0+8*i.val)) =
    (SignMachine.tail q).extractLsb' (64*i.val) 64 := by
  have h := signature_word m p (compactView.symm q) (2912+8*i.val) (by omega) (by have := i.isLt;omega)
  change (loaded m p (compactView.symm q)).getMem (BitVec.ofNat 64 (128+(2912+8*i.val))) = _ at h
  rw [show 0xbe0+8*i.val=128+(2912+8*i.val) by omega,h,SignMachine.wireAppend]
  calc
    _ = (SignMachine.tail q).extractLsb' (8*(2912+8*i.val)-23296) 64 :=
      BitVec.extractLsb'_append_eq_of_le (xhi:=SignMachine.tail q) (xlo:=q.lowNodes) (by omega)
    _ = _ := congrArg (fun a => (SignMachine.tail q).extractLsb' a 64) (by omega)

end ShrincsGolfCandidate.V3.Compact2941.VerifierPrelude
