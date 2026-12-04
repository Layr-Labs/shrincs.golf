import ShrincsGolfCandidate.BigRung.M.Main.SignForestRecords

namespace ShrincsGolfCandidate.BigRung.M.Main.SignForestRecords

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Spec
open Tree.STREEF (Params word64 recorded)
open Rv (tailBit read128)
open SignContracts (sigSlot Recorded InSlots InTail Scratch TailFrame)

abbrev values (H : Hash) (p : Params) := (eval H (p.leaf p.sel)).2
abbrev firstSlot (p : Params) := 1 + 18*p.tree.val
abbrev PathSlots (p : Params) (a : Word) := p.slots+176 ≤ a.toNat ∧ a.toNat < p.slots+288

private theorem bounds (p : Params) : 2048 ≤ p.slots ∧ p.slots+288 ≤ 5328 ∧ p.bits+11 ≤ 256 ∧
    2048 + 16 * firstSlot p = p.slots := by
  have := p.tree.isLt; unfold Tree.STREEF.Params.slots Tree.STREEF.Params.bits firstSlot; omega

private theorem notScratch {a : Word} (hl : 2048 ≤ a.toNat) (hu : a.toNat < 5360) : ¬ Scratch a := by
  change ¬ ((_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _) ∨ (_ ∧ _) ∨ (8192 ≤ a.toNat ∧ a.toNat < 24576))
  omega

theorem readback (H : Hash) (p : Params) (origin final : MachineState)
    (count : (values H p).length = 11)
    (zero : ∀ i < 11, tailBit origin (p.bits+i) = false)
    (frame : ∀ a, ¬ Scratch a → ¬ PathSlots p a → final.getMem a = recorded H p a (origin.getMem a)) :
    (∀ i < 11, Recorded final (firstSlot p+i) (p.bits+i) ((values H p).getD i 0)) ∧
      TailFrame origin final p.bits 11 ∧
      ∀ a, ¬ Scratch a → ¬ InSlots (firstSlot p) 18 a → ¬ InTail a → final.getMem a = origin.getMem a := by
  obtain ⟨floor,ceil,bcap,start⟩ := bounds p
  have room : p.slots+16*(values H p).length ≤ 5328 := by omega
  have bitRoom : p.bits+(values H p).length ≤ 256 := by omega
  have slot (i : ℕ) (hi : i < 11) (off : ℕ) (ho : off = 0 ∨ off = 8) :
      final.getMem (word64 (p.slots+16*i+off)) = (if off = 0 then Rv.lo64 else Rv.hi64) (lo ((values H p).getD i 0)) := by
    let a := word64 (p.slots+16*i+off)
    have addr : a.toNat = p.slots+16*i+off := Nat.mod_eq_of_lt (by omega)
    have inside : Rv.SIG.contains a := by change 2048 ≤ a.toNat ∧ a.toNat < 5360; omega
    rw [frame a (notScratch (by omega) (by omega)) (by unfold PathSlots; omega), recorded, if_pos inside]
    exact writes_slot (values H p) p.slots p.bits i off _ room bitRoom (by omega) ho
  have bits (b : ℕ) (hb : b < 256) : tailBit final b =
      (tailBit origin b || (if p.bits ≤ b ∧ b < p.bits+11 then xbit ((values H p).getD (b-p.bits) 0) else false)) := by
    let a := word64 (5328+8*(b/64))
    have addr : a.toNat = 5328+8*(b/64) := Nat.mod_eq_of_lt (by omega)
    have inside : Rv.SIG.contains a := by change 2048 ≤ a.toNat ∧ a.toNat < 5360; omega
    change (final.getMem a).getLsbD _ = ((origin.getMem a).getLsbD (b%64) || _)
    rw [frame a (notScratch (by omega) (by omega)) (by unfold PathSlots; omega), recorded, if_pos inside]
    simpa only [count] using writes_bit (values H p) p.slots p.bits b (origin.getMem a) room bitRoom hb
  refine ⟨?_,?_,?_⟩
  · intro i hi
    constructor
    · have low := slot i hi 0 (Or.inl rfl)
      have high := slot i hi 8 (Or.inr rfl)
      simp at low high
      unfold sigSlot read128
      rw [show 2048+16*(firstSlot p+i) = p.slots+16*i by omega,
        show word64 (p.slots+16*i) + 8 = word64 (p.slots+16*i+8) from BitVec.ofNat_add_ofNat ..,
        high,low,Rv.hi64_append_lo64]; rfl
    · rw [bits _ (by omega),zero i hi,if_pos (by omega),Nat.add_sub_cancel_left,Bool.false_or]; rfl
  · intro b hb free
    rw [bits b hb,if_neg (by omega),Bool.or_false]
  · intro a ns nslots nt
    unfold InSlots at nslots
    rw [frame a ns (by unfold PathSlots; omega),recorded]
    split
    · exact writes_outside (values H p) a p.slots p.bits _ room bitRoom (by omega) nt
    · rfl

end ShrincsGolfCandidate.BigRung.M.Main.SignForestRecords

#print axioms ShrincsGolfCandidate.BigRung.M.Main.SignForestRecords.readback
