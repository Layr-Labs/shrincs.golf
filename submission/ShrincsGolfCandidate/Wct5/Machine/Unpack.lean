import ShrincsGolfCandidate.Wct5.Machine.UnpackWords
import ShrincsGolfCandidate.Wct5.Machine.Helpers

namespace ShrincsGolfCandidate.Wct5.Machine.Unpack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Wct5.Machine.Rv ShrincsGolfCandidate.Wct5.Machine.Helpers
set_option maxRecDepth 16000

def unpackCode : List (BitVec 32) := [
  0x000012b7#32, 0xdb82b403#32, 0xdc02b483#32, 0xdc82b903#32, 0x01445993#32, 0x07800a13#32,
  0x0349fab3#32, 0x0349d9b3#32, 0x0349fb33#32, 0x0349d9b3#32, 0x0349fbb3#32, 0x0349d9b3#32,
  0x0349fc33#32, 0x0349d9b3#32, 0x0349fcb3#32, 0x0349d9b3#32, 0x02c41d13#32, 0x02cd5d13#32,
  0x03049313#32, 0x03035313#32, 0x01431313#32, 0x006d6d33#32, 0x02499313#32, 0x006d6d33#32,
  0x0104d313#32, 0x03031313#32, 0x006d6d33#32, 0x0204d313#32, 0x03031313#32, 0x03035313#32,
  0x00831313#32, 0x006aedb3#32, 0x018b1313#32, 0x006dedb3#32, 0x0304d313#32, 0x02031313#32,
  0x006dedb3#32, 0x030b9313#32, 0x006dedb3#32, 0x03891313#32, 0x006dedb3#32, 0x00895313#32,
  0x03831313#32, 0x03835313#32, 0x008c1393#32, 0x00736e33#32, 0x01095313#32, 0x03031313#32,
  0x03035313#32, 0x01031313#32, 0x006e6e33#32, 0x020c9313#32, 0x006e6e33#32, 0xdba2bc23#32,
  0xddb2b023#32, 0xddc2b423#32
]

shrincs_block unpackSym := symRun {} unpackCode 0x1000#64 58

theorem independent : allPcIndep unpackCode = true := rfl

def unpacked (s : MachineState) (pc : Word) : MachineState :=
  unpackSym.res.st.toState s (unpackSym.res.pc.eval s + (pc - 0x1000#64))

theorem steps {image : Image} {pc : Word} (hc : CodeAt image pc unpackCode)
    (s : MachineState) (hpc : s.pc = pc) :
    Steps image s 56 86 (unpacked s pc) := by
  have ho : unpackSym.res.obligs s := by
    simp [Result.obligs, unpackSym.res, Oblig.all]
  exact symRun_reloc unpackSym independent hc s hpc ho

theorem pc_eq (s : MachineState) (pc : Word) :
    (unpacked s pc).pc = pc + 224#64 := by
  simp only [unpacked, SymState.toState_pc, unpackSym.res, E.eval]
  change 4320#64 + (pc - 4096#64) = pc + 224#64
  rw [BitVec.add_comm 4320#64, show 4320#64 = 4096#64 + 224#64 by decide,
    ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem base_eq (s : MachineState) (pc : Word) : (unpacked s pc).getReg .x5 = 0x1000#64 := by
  simp [unpacked, unpackSym.res, RegFile.get, E.eval]
theorem sp_eq (s : MachineState) (pc : Word) : (unpacked s pc).getReg .x2 = s.getReg .x2 := by
  simp [unpacked, unpackSym.res, RegFile.get, E.eval]

theorem mem_eq (s : MachineState) (pc u : Word) :
    (unpacked s pc).getMem u =
      if u = 0xdc8#64 then legacy2 (s.getMem 0xdb8#64) (s.getMem 0xdc8#64)
      else if u = 0xdc0#64 then legacy1 (s.getMem 0xdb8#64) (s.getMem 0xdc0#64) (s.getMem 0xdc8#64)
      else if u = 0xdb8#64 then legacy0 (s.getMem 0xdb8#64) (s.getMem 0xdc0#64)
      else s.getMem u := by
  simp only [unpacked, SymState.toState_getMem, unpackSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
    legacy0, legacy1, legacy2, lowBits, hiDigit, hiQuot]
  rfl

end ShrincsGolfCandidate.Wct5.Machine.Unpack
