-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.CodeWBase
import ShrincsGolfCandidate.S2795.Shape

namespace ShrincsGolfCandidate.CodeW

def plainN (r : Nat) : Nat := if r = 0 then 141 else if r = 1 then 176 else if r < 14 then 47 else 120

theorem caps_length_s2795 (r : Nat) : (caps r).length = (S2795.caps r).length := by
  unfold caps S2795.caps; split_ifs <;> rfl

end ShrincsGolfCandidate.CodeW
