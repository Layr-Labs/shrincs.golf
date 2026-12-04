import ShrincsGolfCandidate.BigRung.M.Grouped.TailBits
import ShrincsGolfCandidate.BigRung.M.Dig.DECODE

namespace ShrincsGolfCandidate.BigRung.M.Grouped

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Image (verifyImage)
open Lib (block)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384

shrincs_block readPad := pathRun {} verifyImage 0x1010 3 0x1008 SymState.init

private theorem zero_shift (a b c d : Word) : expand3 a b c d >>> 62 = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro j _
  simp only [BitVec.getLsbD_ushiftRight]
  rw [show (0:Word) = 0#64 from rfl, BitVec.getLsbD_zero]
  by_cases h : 62+j < 64
  · have eq : j=0 ∨ j=1 := by omega
    rcases eq with rfl|rfl <;> rw [expand3_bit _ _ _ _ _ (by decide)] <;> rfl
  · apply BitVec.getLsbD_of_ge; omega

theorem pad_after (s p : MachineState) (pc : p.pc=0x1008) (hx : p.getReg .x9=5328)
    (mem : p.getMem 5352 = expandMemory s 5352) :
    ∃ t, Steps verifyImage p 3 3 t ∧ t.pc=0x1014 ∧ t.getReg .x9=5328 ∧
      t.getReg .x2=p.getReg .x2 ∧ ∀ a, t.getMem a=p.getMem a := by
  let u := readPad.res.toState p
  have ok : Oblig.all p readPad.res.st.obl := by
    change accessValid (p.getReg .x9+24) 8=true
    rw [hx]; decide
  have r : Steps verifyImage p 2 2 u :=
    (block readPad p pc ((Oblig.all_iff p _).1 ok)).1
  have pu : u.pc=0x1010 := rfl
  have val : u.getReg .x6 = 0 := by
    change p.getMem (p.getReg .x9+24) >>> 62 = 0
    rw [hx]
    change p.getMem 5352 >>> 62 = 0
    rw [mem]
    exact zero_shift (s.getMem 5328) (s.getMem 5336) (s.getMem 5344) (s.getMem 5352) 
  have f : fetch verifyImage u=some (.base (.BNE .x6 .x0 0xfc)) := by
    unfold fetch; rw [pu]; rfl
  have b := Dig.DECODE.bne_steps f
  rw [if_neg (not_not_intro (show u.getReg .x6 = u.getReg .x0 from val))] at b
  exact ⟨_,r.trans b,rfl,hx,rfl,fun _=>rfl⟩

end ShrincsGolfCandidate.BigRung.M.Grouped
