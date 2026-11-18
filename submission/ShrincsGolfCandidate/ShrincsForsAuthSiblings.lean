import ShrincsGolfCandidate.ShrincsForsAuthInputMemory

/-! Each authentication level reads its sibling from the original input buffer. -/
namespace ShrincsGolfCandidate.ShrincsForsAuthSiblings
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsAuthInvariant ShrincsForsAuthCost ShrincsForsAuthStep
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem sibling_at_level (hash : Hash) (s : MachineState) (base level : Nat)
    (hs : Invariant base 0 s) (hl : level < 13) (hb : base + 208 ≤ 6000) :
    let t := (evalWithAnswerFn hash (walk level s)).state
    siblingNode t = s.getMem (BitVec.ofNat 64 (base + 16*level + 8)) ++
      s.getMem (BitVec.ofNat 64 (base + 16*level)) := by
  let t := (evalWithAnswerFn hash (walk level s)).state
  have ht : Invariant base level t := by
    simpa only [Nat.zero_add] using walk_invariant hash level base 0 s (by omega) hs
  have hp := ShrincsForsAuthBounds.sibling_address t base ⟨level, hl⟩ ht.path ht.position
  change siblingNode t = _
  unfold siblingNode
  rw [hp]
  have ha : BitVec.ofNat 64 (base + 16*level) + 8 =
      BitVec.ofNat 64 (base + 16*level + 8) := by
    change BitVec.ofNat 64 (base + 16*level) + BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_add]
  rw [ha]
  have h0 : (BitVec.ofNat 64 (base + 16*level)).toNat < 6000 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have h1 : (BitVec.ofNat 64 (base + 16*level + 8)).toNat < 6000 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [ShrincsForsAuthInputMemory.walk_input hash level s _ h1,
    ShrincsForsAuthInputMemory.walk_input hash level s _ h0]

end ShrincsGolfCandidate.ShrincsForsAuthSiblings
#print axioms ShrincsGolfCandidate.ShrincsForsAuthSiblings.sibling_at_level
