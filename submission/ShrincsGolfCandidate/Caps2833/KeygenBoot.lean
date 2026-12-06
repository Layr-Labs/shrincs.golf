import ShrincsGolfCandidate.Caps2833.Images
import ShrincsGolfCandidate.F5_2871.Machine.Base

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KeygenBoot
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def literalImage : Image := ⟨sectionWords 32 814 keygenCodeChunks, keygenData⟩
theorem literal_eq : literalImage = keygenImage := by rw [literalImage,←keygenCode_literal];rfl

shrincs_block boot := pathRun {} literalImage 0x115c#64 63 0x1000#64 SymState.init

theorem entry (s : MachineState) (hp : s.pc = 0x1000#64) :
  ∃ t, Steps keygenImage s 62 65 t ∧ t.pc = 0x115c#64 ∧ t.getReg .x5=0 ∧
    t.getReg .x10=0xdfff28#64 ∧ t.getReg .x11=64 ∧ t.getReg .x12=0xdfff08#64 ∧
    t.getReg .x14=0x160000#64 ∧ t.getReg .x2=0xdffee0#64 ∧
    t.getMem 0xdfff28#64=813 ∧ t.getMem 0xdfff30#64=0 ∧
    t.getMem 0xdfff38#64=s.getMem 0 ∧ t.getMem 0xdfff40#64=s.getMem 8 ∧
    t.getMem 0xdfff48#64=0 ∧ t.getMem 0xdfff50#64=0 ∧
    t.getMem 0xdfff58#64=0 ∧ t.getMem 0xdfff60#64=0 := by
  have run := (pathRun_sound {} literalImage 0x115c#64 s 63 0x1000#64 SymState.init boot.res boot (by simp [boot.res])).1
  rw [←hp,SymState.init_toState,literal_eq] at run
  refine ⟨_,run,?_⟩
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms entry
end ShrincsGolfCandidate.Caps2833.KeygenBoot
end

section

namespace ShrincsGolfCandidate.Caps2833.KeygenState
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem pc_written (s : MachineState) (a : Word) (bs : List Byte) :
  (s.writeBytesAsWords a bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s a with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b tl =>
      rw [MachineState.writeBytesAsWords]
      have hn : ((b::tl).drop 8).length < (b::tl).length := by simp
      rw [ih _ hn];rfl

abbrev start (sk : SecretKey) := initialState submission .keygen sk

theorem loaded (sk : SecretKey) : start sk =
   ((Riscv.initialMachine.writeBytesAsWords 0xfffc40#64 keygenData).writeBytesAsWords 0#64 (bytes sk)).setReg .x2 0xfffc40#64 := by
  change ((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (dataBase keygenImage)) keygenData).writeBytesAsWords 0#64 (bytes sk)).setReg .x2 (BitVec.ofNat 64 (dataBase keygenImage)) = _
  rw [keygen_dataBase]

theorem secret (sk : SecretKey) : (start sk).pc = 0x1000#64 ∧
  (start sk).getMem 0 = sk.extractLsb' 0 64 ∧ (start sk).getMem 8 = sk.extractLsb' 64 64 := by
  have bytes_ok : ∀ i < 32, (start sk).getByte (0#64+BitVec.ofNat 64 i) = sk.extractLsb' (8*i) 8 := by
    intro i hi; rw [loaded]
    exact getByte_writeBytesAsWords_bytes _ 0 sk (by decide) (by decide) i hi
  constructor
  · rw [loaded]; change ((Riscv.initialMachine.writeBytesAsWords _ _).writeBytesAsWords _ _).pc = _
    rw [pc_written,pc_written];rfl
  · exact ⟨getMem_of_getByte _ 0 sk (by decide) (by decide) bytes_ok 0 (by decide),
           getMem_of_getByte _ 0 sk (by decide) (by decide) bytes_ok 1 (by decide)⟩

#print axioms secret
end ShrincsGolfCandidate.Caps2833.KeygenState
end
