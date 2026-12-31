import ShrincsGolfCandidate.S2795.RedFts
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Red
open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (covL HalfBad RootBad)
variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {Q : Query → Prop} {pos : PosN} {s : Site} {xs : List Node}
def PartIn (sd : List GoodDigest) (sw : Words) (s : Site) : Prop := (∃ u ∈ parents s, Disclosed sd sw u) ∧ ∃ u ∈ parents s, ¬ Disclosed sd sw u
def ChainPair : Site → Prop
  | .bgsMerge .. => True
  | .bgsNode _ _ _ d _ _ => d.val ≠ 0
  | _ => False
inductive StrikeKind (v : CircuitVals) (sd : List GoodDigest) (sw : Words) : Site → List Node → Prop
  | second {s : Site} {xs : List Node} (hd : ∀ u ∈ parents s, Disclosed sd sw u) (hx : xs ≠ (parents s).map (labelNode v)) : StrikeKind v sd sw s xs
  | hidden {s : Site} {xs : List Node} (hd : ∀ u ∈ parents s, ¬ Disclosed sd sw u) : StrikeKind v sd sw s xs
  | part {s : Site} {xs : List Node} (hs : ChainPair s) (hd : PartIn sd sw s) : StrikeKind v sd sw s xs
  | half {xs : List Node} (pos : PosN) (o : Fin (posU pos.val)) (hd : PartIn sd sw (ownerRoot pos o)) (hH : HalfBad sd) : StrikeKind v sd sw (ownerRoot pos o) xs
  | root {xs : List Node} (pos : PosN) (k : Fin (posULog pos.val - 1)) (i : Fin (2 ^ (posULog pos.val - 1 - k.val))) (hd : PartIn sd sw (.bgsMerkle pos k i)) (hR : RootBad sd) : StrikeKind v sd sw (.bgsMerkle pos k i) xs
theorem IsStrike.call (a : IsStrike h v sd sw Q s xs) (h1 : siteExtra s = 1) :
    (Q (siteQuery s xs) ∧ xs = (parents s).map (labelNode v) ∧ ∃ u ∈ parents s, ¬ Disclosed sd sw u) ∨
    (Q (siteQuery s xs) ∧ xs ≠ (parents s).map (labelNode v) ∧ h (siteQuery s xs) = callAns v s 0) ∨
    ∃ x, x ≠ callAns v s 0 ∧ Q (siteRepQuery s 0 x) ∧ matchesSite v s (h (siteRepQuery s 0 x)) := by
  by_cases hx : xs = (parents s).map (labelNode v)
  · refine .inl ⟨a.first, hx, ?_⟩
    by_contra hd
    push Not at hd
    exact a.bad ⟨hx, hd⟩
  by_cases hc : h (siteQuery s xs) = callAns v s 0
  · exact .inr (.inl ⟨a.first, hx, hc⟩)
  have b := a.hit
  rw [h1] at b
  exact .inr (.inr ⟨_, hc, a.rep 0 (by omega), b⟩)
def ftsPart (g : GoodDigest) (p : ParsedSig) : Node × List Node × List Node :=
  (p.guard, (List.range 46).map fun i => p.chainLike (1 + i), (List.range g.pos.uLog).map p.node)
end ShrincsGolfCandidate.S2795.Red
