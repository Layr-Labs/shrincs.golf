import ShrincsGolfCandidate.BigRung.M.Main.SignLSearch
import ShrincsGolfCandidate.BigRung.M.Lib.PUTBITS

namespace ShrincsGolfCandidate.BigRung.M.Main.Layers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.ShrincsRv

def rawEntry (s : MachineState) := s.getReg .x2 + 512 + s.getReg .x8 * 24
def rawQ (s : MachineState) := s.getMem 0x500 >>> ((BigRung.Rv.hw (s.getMem (rawEntry s + 8)) 1).toNat % 64)
def rawH (s : MachineState) := (BigRung.Rv.hw (s.getMem (s.getReg .x21)) 1).toNat % 64
/-- `sp + 512 + 24 s0`, the executor's form of the entry address. -/
def EntE : E := .bin .add (.bin .add (.reg .x2) (.c 512)) (.bin .mul (.reg .x8) (.c 24))

structure Blocks (image : Image) where
  search : LSearch.Blocks image
  put : M.Lib.PUTBITS.Blocks image
  tree : Word
  setup : ∀ s : MachineState, s.pc = search.entry + 304 → Oblig.all s [.align8 EntE, .valid ⟨some EntE, 10⟩ 2] →
    ∃ t, Steps image s 13 16 t ∧ t.pc = search.entry + 356 ∧ t.getReg .x18 = 0 ∧
      t.getReg .x21 = rawEntry s ∧ t.getReg .x9 = rawQ s ∧ t.getReg .x8 = s.getReg .x8 ∧
      t.getReg .x2 = s.getReg .x2 ∧ ∀ a, t.getMem a = if a = 0x140 then
        ((s.getReg .x8 <<< 8) ||| (rawQ s <<< 24)) ||| 5 else s.getMem a
  putCall : ∀ s : MachineState, s.pc = search.entry + 400 →
    Oblig.all s [.align8 (.reg .x21), .valid ⟨some (.reg .x21), 18⟩ 2] →
    ∃ t, Steps image s 3 3 t ∧ t.pc = put.entry ∧ t.getReg .x31 = search.entry + 412 ∧
      t.getReg .x10 = s.getReg .x18 ∧ t.getReg .x11 = BigRung.Rv.hw (s.getMem (s.getReg .x21 + 16)) 1 ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
      t.getReg .x21 = s.getReg .x21 ∧ ∀ a, t.getMem a = s.getMem a
  treeCall : ∀ s : MachineState, s.pc = search.entry + 412 →
    Oblig.all s [.valid ⟨some (.reg .x21), 4⟩ 2, .valid ⟨some (.reg .x21), 12⟩ 2, .align8 (.reg .x21),
      .valid ⟨some (.reg .x21), 2⟩ 2] →
    ∃ t, Steps image s 11 11 t ∧ t.pc = tree ∧ t.getReg .x3 = search.entry + 456 ∧
      t.getReg .x11 = s.getReg .x9 >>> rawH s ∧
      t.getReg .x12 = s.getReg .x9 &&& ((1#64 <<< rawH s) + 0xffffffffffffffff) ∧
      t.getReg .x13 = BigRung.Rv.hw (s.getMem (s.getReg .x21 + 8)) 2 + (BigRung.Rv.hw (s.getMem (s.getReg .x21)) 2 <<< 4) ∧
      t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x21 = s.getReg .x21 ∧
      ∀ a, t.getMem a = s.getMem a
  finish : ∀ s : MachineState, s.pc = search.entry + 456 →
    ∃ t, Steps image s 7 7 t ∧ t.pc = search.entry + 484 ∧ t.getReg .x6 = 4 ∧
      t.getReg .x8 = s.getReg .x8 + 1 ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ a, t.getMem a = if a = 0x158 then s.getMem 8200 else if a = 0x150 then s.getMem 8192 else s.getMem a
  branch : ∀ s : MachineState, s.pc = search.entry + 484 → fetch image s = some (.base (.BNE .x8 .x6 0x1f4c))
  evenPut : (search.entry + 412).toNat % 2 = 0
  evenTree : (search.entry + 456).toNat % 2 = 0

end ShrincsGolfCandidate.BigRung.M.Main.Layers
