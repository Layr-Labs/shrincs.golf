import ShrincsGolfCandidate.Wct5.Machine.UnpackEntry
import ShrincsGolfCandidate.Wct5.GroupedScheme

namespace ShrincsGolfCandidate.Wct5.Machine.GroupedNormalize
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Wct5.Machine.Helpers
open ShrincsGolfCandidate.Wct5
open GroupedWire GroupedScheme
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

def word0 (a : Word) := (a <<< 1) >>> 1
def word1 (a m : Word) := ((a >>> 63) <<< 2) ||| ((((m <<< 51) >>> 51) <<< 3)) |||
  ((((m <<< 36) >>> 49) <<< 17)) ||| ((((m <<< 21) >>> 49) <<< 33)) ||| ((((m <<< 6) >>> 49) <<< 49))
def word2 (m n : Word) := ((m >>> 58) <<< 1) ||| (((n <<< 55) >>> 55) <<< 7) |||
  (((n <<< 40) >>> 49) <<< 17)

def normCode : List (BitVec 32) := [0x00001db7#32, 0xda8db403#32, 0xdb0db483#32, 0xdb8db903#32, 0x00141c13#32, 0x001c5c13#32, 0x00000c93#32, 0x00000d13#32, 0x03f45e93#32, 0x002e9e93#32, 0x01dcecb3#32, 0x03349e93#32, 0x033ede93#32, 0x003e9e93#32, 0x01dcecb3#32, 0x02449e93#32, 0x031ede93#32, 0x011e9e93#32, 0x01dcecb3#32, 0x01549e93#32, 0x031ede93#32, 0x021e9e93#32, 0x01dcecb3#32, 0x00649e93#32, 0x031ede93#32, 0x031e9e93#32, 0x01dcecb3#32, 0x03a4de93#32, 0x001e9e93#32, 0x01dd6d33#32, 0x03791e93#32, 0x037ede93#32, 0x007e9e93#32, 0x01dd6d33#32, 0x02891e93#32, 0x031ede93#32, 0x011e9e93#32, 0x01dd6d33#32, 0xdb8db423#32, 0xdb9db823#32, 0xdbadbc23#32]

shrincs_block normSym := symRun {} normCode 0x1000#64 42

theorem independent : allPcIndep normCode = true := rfl

def normalized (s : MachineState) (pc : Word) : MachineState :=
  normSym.res.st.toState s (normSym.res.pc.eval s + (pc - 0x1000#64))

theorem steps {image : Image} {pc : Word} (hc : CodeAt image pc normCode)
    (s : MachineState) (hpc : s.pc = pc) :
    Steps image s 41 41 (normalized s pc) := by
  have ho : normSym.res.obligs s := by
    simp [Result.obligs, normSym.res, Oblig.all]
  exact symRun_reloc normSym independent hc s hpc ho

theorem pc_eq (s : MachineState) (pc : Word) :
    (normalized s pc).pc = pc + 164#64 := by
  simp only [normalized, SymState.toState_pc, normSym.res, E.eval]
  rw [BitVec.add_comm 4260#64, show 4260#64 = 4096#64 + 164#64 by decide,
    ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem sp_eq (s : MachineState) (pc : Word) : (normalized s pc).getReg .x2 = s.getReg .x2 := by
  simp [normalized,normSym.res,RegFile.get,E.eval]

theorem mem_eq (s : MachineState) (pc u : Word) :
    (normalized s pc).getMem u =
      if u = 0xdb8#64 then word2 (s.getMem 0xdb0#64) (s.getMem 0xdb8#64)
      else if u = 0xdb0#64 then word1 (s.getMem 0xda8#64) (s.getMem 0xdb0#64)
      else if u = 0xda8#64 then word0 (s.getMem 0xda8#64)
      else s.getMem u := by
  simp only [normalized,SymState.toState_getMem,normSym.res,memEval,Addr.eval,E.eval,BinOp.eval,
    word0,word1,word2,BitVec.zero_or]
  rfl

end ShrincsGolfCandidate.Wct5.Machine.GroupedNormalize
