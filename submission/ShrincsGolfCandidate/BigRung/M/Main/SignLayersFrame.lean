import ShrincsGolfCandidate.BigRung.M.Main.SignLayersState

namespace ShrincsGolfCandidate.BigRung.M.Main.Layers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Rv (tailBit tailDw tailField tailField_testBit)
open SignContracts

def Saved (a : Word) := CoreAddr a ∨ AllSlots a ∨ InTail a
def Same (s t : MachineState) := ∀ a, Saved a → t.getMem a = s.getMem a

theorem same_trans {s t u} (h : Same s t) (h' : Same t u) : Same s u := fun a ha => (h' a ha).trans (h a ha)

theorem same_tail {s t : MachineState} (hm : ∀ a, InTail a → t.getMem a = s.getMem a) (b : ℕ) (hb : b < 256) :
    tailBit t b = tailBit s b := by
  unfold Rv.tailBit tailDw; rw [hm]; simp only [InTail, BitVec.toNat_ofNat, show Rv.TAIL.base = 5328 from rfl]; omega

theorem Same.bit {s t} (hm : Same s t) (b : ℕ) (hb : b < 256) : tailBit t b = tailBit s b :=
  same_tail (fun a ha => hm a (Or.inr (Or.inr ha))) b hb

theorem Same.fresh {s t n} (hm : Same s t) (hz : Fresh n s) : Fresh n t := by
  exact ⟨fun i hi a ha => (hm a (Or.inr (Or.inl (slots_all ha)))).trans (hz.slot i hi a ha),
    fun i hi b hb => (hm.bit b (bits_lt hb)).trans (hz.bit i hi b hb)⟩

theorem same_search {s t : MachineState} (hm : ∀ a, ¬ LSearch.Written a → t.getMem a = s.getMem a) : Same s t := by
  intro a ha; apply hm; intro hw
  simp only [Saved, CoreAddr, allSlots_iff, InTail] at ha
  change a = 0x148 ∨ (200 ≤ a.toNat ∧ a.toNat < 232) ∨ (1352 ≤ a.toNat ∧ a.toNat < 1384) at hw
  rcases hw with eq | h | h
  · subst a; rw [show (0x148 : Word).toNat = 328 from rfl] at ha; omega
  all_goals omega

theorem saved_ne_header {a : Word} (h : Saved a) : a ≠ 0x140 := by
  rintro rfl; revert h; unfold Saved CoreAddr AllSlots InSlots InTail; decide

theorem saved_ne_message {a : Word} (h : Saved a) : a ≠ 0x150 ∧ a ≠ 0x158 := by
  constructor <;> rintro rfl <;> revert h <;> unfold Saved CoreAddr AllSlots InSlots InTail <;> decide

theorem core_not_tail {a : Word} (h : CoreAddr a) : ¬ InTail a := by unfold CoreAddr at h; unfold InTail; dsimp only at h; omega
theorem slot_not_tail {a : Word} (h : AllSlots a) : ¬ InTail a := by rw [allSlots_iff] at h; unfold InTail; omega

open M.Lib.PUTBITS (pos)

theorem put_away {s t : MachineState} (h : M.Lib.PUTBITS.Post s t) (hp : M.Lib.PUTBITS.Pre s) {a : Word}
    (ha : ¬ InTail a) : t.getMem a = s.getMem a := by
  have hb := hp.pos
  apply h.frame <;> rintro rfl <;> apply ha <;>
    simp only [InTail, BitVec.toNat_ofNat, show Rv.TAIL.base = 5328 from rfl] <;> omega

theorem put_other_bit {s t : MachineState} (h : M.Lib.PUTBITS.Post s t) (hp : M.Lib.PUTBITS.Pre s)
    (w b : ℕ) (hb : b < 256) (hv : (s.getReg .x10).toNat < 2^w) (outside : ¬ (pos s ≤ b ∧ b < pos s+w)) :
    tailBit t b = tailBit s b := by
  have high : ∀ j, w ≤ j → (s.getReg .x10).getLsbD j = false := fun j hj => by
    rw [← BitVec.testBit_toNat]; exact Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) hj))
  unfold Rv.tailBit
  by_cases h0 : b / 64 = pos s / 64
  · rw [h0, h.dw0, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    by_cases hlow : b % 64 < pos s % 64
    · simp [hlow]
    · rw [high _ (by omega)]; simp
  by_cases h1 : b / 64 = pos s / 64 + 1
  · rw [h1, h.dw1, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
      high _ (by omega), Bool.or_false]
  · unfold tailDw
    rw [h.frame]; all_goals intro he; have ht := congrArg BitVec.toNat he; have hp' := hp.pos
    all_goals simp only [BitVec.toNat_ofNat, show Rv.TAIL.base = 5328 from rfl] at ht; omega

theorem field_zero {i : Fin LAYERS} {s : MachineState} (hz : ∀ b, Counter i b → tailBit s b = false) :
    tailField s (layerCounterBit i) (layer i).counterBits = 0 := by
  have hw := (layout i).2.2.2.2.2.1
  apply Nat.eq_of_testBit_eq; intro d; rw [tailField_testBit _ _ _ _ (by omega), Nat.zero_testBit]
  by_cases hd : d < (layer i).counterBits
  · rw [hz _ ⟨by omega, by omega⟩, Bool.and_false]
  · simp [hd]

end ShrincsGolfCandidate.BigRung.M.Main.Layers

#print axioms ShrincsGolfCandidate.BigRung.M.Main.Layers.put_other_bit
