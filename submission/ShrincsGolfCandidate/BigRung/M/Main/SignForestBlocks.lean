import ShrincsGolfCandidate.BigRung.M.Main.SignStartBlocks
import ShrincsGolfCandidate.BigRung.M.Dig.UNRANK

namespace ShrincsGolfCandidate.BigRung.M.Main.SignStart

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.ShrincsRv

def indexAddr (s : MachineState) (shift : ℕ) (base : Word) : Word := (s.getReg .x8 <<< shift) + base

structure ForestBlocks (image : Image) where
  start : Blocks image
  rank : Dig.UNRANK.Blocks image
  tree : Word
  callRank : ∀ s : MachineState, s.pc = start.search.entry + 200 → accessValid (indexAddr s 3 1320) 8 = true →
    ∃ t, Steps image s 3 3 t ∧ t.pc = rank.entry ∧ t.getReg .x1 = start.search.entry + 212 ∧
      t.getReg .x10 = s.getMem (indexAddr s 3 1320) ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x8 = s.getReg .x8 ∧ ∀ a, t.getMem a = s.getMem a
  callTree : ∀ s : MachineState, s.pc = start.search.entry + 212 → ∃ t, Steps image s 2 2 t ∧
    t.pc = tree ∧ t.getReg .x1 = start.search.entry + 220 ∧ t.getReg .x10 = s.getReg .x8 ∧
    t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x8 = s.getReg .x8 ∧ ∀ a, t.getMem a = s.getMem a
  save : ∀ s : MachineState, s.pc = start.search.entry + 220 →
    (accessValid (indexAddr s 4 720) 8 = true ∧ accessValid (indexAddr s 4 712) 8 = true) →
    ∃ t, Steps image s 8 8 t ∧ t.pc = start.search.entry + 252 ∧ t.getReg .x8 = s.getReg .x8 + 1 ∧
      t.getReg .x6 = 4 ∧ t.getReg .x2 = s.getReg .x2 ∧ ∀ a, t.getMem a =
        if a = indexAddr s 4 720 then s.getMem 8200 else if a = indexAddr s 4 712 then s.getMem 8192 else s.getMem a
  back : ∀ s : MachineState, s.pc = start.search.entry + 252 → fetch image s = some (.base (.BNE .x8 .x6 0x1fcc))
  froot : ∀ s : MachineState, s.pc = start.search.entry + 256 → ∃ t, Steps image s 7 7 t ∧
    t.pc = start.search.hn.entry ∧ t.getReg .x31 = start.search.entry + 284 ∧ t.getReg .x10 = 704 ∧
    t.getReg .x11 = 128 ∧ t.getReg .x2 = s.getReg .x2 ∧ ∀ a, t.getMem a =
      if a = 704 then s.getMem 1280 <<< 24 ||| 12 else s.getMem a
  initLayers : ∀ s : MachineState, s.pc = start.search.entry + 284 → ∃ t, Steps image s 5 5 t ∧
    t.pc = start.search.entry + 304 ∧ t.getReg .x8 = 0 ∧ t.getReg .x2 = s.getReg .x2 ∧
    ∀ a, t.getMem a = if a = 344 then s.getMem 208 else if a = 336 then s.getMem 200 else s.getMem a
  even212 : (start.search.entry + 212).toNat % 2 = 0
  even220 : (start.search.entry + 220).toNat % 2 = 0
  even284 : (start.search.entry + 284).toNat % 2 = 0

end ShrincsGolfCandidate.BigRung.M.Main.SignStart
