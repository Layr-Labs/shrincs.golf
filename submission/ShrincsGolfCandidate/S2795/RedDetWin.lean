-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedDetFact
import ShrincsGolfCandidate.S2795.RedHtBill
import ShrincsGolfCandidate.S2795.RedSignHt

/-!
# A forgery strikes or uses a new digest (`RedDetWin.lean`)

`extractFact`: proof of `ExtractFact` from `verify_extract` and `strike_billed`.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme

/-- Fewer calls carry the same strike, if all its calls are among them. -/
theorem Strike.restrict {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {sc : Ctrs} {Q Q' : Query → Prop} (a : Strike h v sd sw sc Q)
    (h1 : ∀ s xs, Q (siteQuery s xs) → Q' (siteQuery s xs)) (h2 : ∀ s i x, Q (siteRepQuery s i x) → Q' (siteRepQuery s i x))
    (h3 : ∀ f c m, IsWotsStrike h v sw sc Q f c m → Q' (wotsQuery f c m.1 m.2)) : Strike h v sd sw sc Q' := by
  rcases a with ⟨s, xs, a⟩ | ⟨f, c, m, a⟩
  · exact .inl ⟨s, xs, a.len, h1 _ _ a.first, fun i hi => h2 _ _ _ (a.rep i hi), a.hit, a.bad⟩
  · exact .inr ⟨f, c, m, h3 _ _ _ a, a.other, a.hit⟩

theorem tag_wots (f : WotsLeaf) (c : Nat) (a b : Node) : queryTag (wotsQuery f c a b) = TAG_H_WOTS := queryTag_wireHWots _ _ _ _ _ _

end ShrincsGolfCandidate.S2795.Red
