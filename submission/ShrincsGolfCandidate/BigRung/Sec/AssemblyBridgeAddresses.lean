import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge

open ShrincsGolfCandidate.BigRung.Spec
open Sites PrivateEncoding AssemblyGame

private def decodeSource : PrivateInput → Option Site
  | .oseed i q c => if hc : c.toNat < (layer i).chains then some (.oseed i q ⟨_, hc⟩) else none
  | .fseed idx gc g c => if hg : g.toNat < child.k then
      if hc : c.toNat < child.s then some (.fseed idx gc ⟨_, hg⟩ ⟨_, hc⟩) else none else none
  | .rand _ => none

private theorem decodeSource_of {v : Site} {x : PrivateInput} (h : privOf v = some x) :
    decodeSource x = some v := by
  cases v <;> simp only [privOf, Option.some.injEq, reduceCtorEq] at h
  case oseed i q c =>
    subst x
    have hc : c.val < 2 ^ 8 := lt_of_lt_of_le c.isLt ((layer_chains_le i).1.trans (by decide))
    simp only [decodeSource, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, dif_pos c.isLt]
  case fseed idx gc g c =>
    subst x
    have hg : g.val < 2 ^ 4 := lt_of_lt_of_le g.isLt (by decide : child.k ≤ 2 ^ 4)
    have hc : c.val < 2 ^ 8 := lt_of_lt_of_le c.isLt (by decide : child.s ≤ 2 ^ 8)
    simp only [decodeSource, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hc,
      dif_pos g.isLt, dif_pos c.isLt]

theorem privOf_injective {v w : Site} {x : PrivateInput} (hv : privOf v = some x)
    (hw : privOf w = some x) : v = w :=
  Option.some.inj ((decodeSource_of hv).symm.trans (decodeSource_of hw))

end ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge.privOf_injective
