-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedFts

/-!
# Kinds of strikes, and strong unforgeability of the few-time part (`RedFtsStrike.lean`)

* `IsStrike.kind`: the five kinds of few-time strikes, told apart by what is disclosed at the site.
* `IsStrike.call`: at a doubled (hypertree) node, which of the two calls is the strike. Few-time nodes are hashed once.
* `ftsVerify_strong`: without a strike the few-time part of a signature is the one that the signer makes for the same digest.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (covL HalfBad RootBad)

variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {Q : Query → Prop} {pos : PosN} {s : Site} {xs : List Node}

/-! ### Kinds -/

/-- Some inputs of `s` are disclosed, some are not. -/
def PartIn (sd : List GoodDigest) (sw : Words) (s : Site) : Prop := (∃ u ∈ parents s, Disclosed sd sw u) ∧ ∃ u ∈ parents s, ¬ Disclosed sd sw u

/-- Pair sites with a chain output: merged leaves and the nodes inside an owner. -/
def ChainPair : Site → Prop
  | .bgsMerge .. => True
  | .bgsNode _ _ _ d _ _ => d.val ≠ 0
  | _ => False

/-- What the site bill pays for. `part` needs no bad event; `half` and `root` do. -/
inductive StrikeKind (v : CircuitVals) (sd : List GoodDigest) (sw : Words) : Site → List Node → Prop
  /-- All inputs are disclosed, and the call has other inputs. -/
  | second {s : Site} {xs : List Node} (hd : ∀ u ∈ parents s, Disclosed sd sw u) (hx : xs ≠ (parents s).map (labelNode v)) : StrikeKind v sd sw s xs
  /-- No input is disclosed. -/
  | hidden {s : Site} {xs : List Node} (hd : ∀ u ∈ parents s, ¬ Disclosed sd sw u) : StrikeKind v sd sw s xs
  /-- A pair with one known half and a chain output. -/
  | part {s : Site} {xs : List Node} (hs : ChainPair s) (hd : PartIn sd sw s) : StrikeKind v sd sw s xs
  /-- A round-0 root with one known half. -/
  | half {xs : List Node} (pos : PosN) (o : Fin (posU pos.val)) (hd : PartIn sd sw (ownerRoot pos o)) (hH : HalfBad sd) : StrikeKind v sd sw (ownerRoot pos o) xs
  /-- A node of the owner tree with one known child. -/
  | root {xs : List Node} (pos : PosN) (k : Fin (posULog pos.val - 1)) (i : Fin (2 ^ (posULog pos.val - 1 - k.val))) (hd : PartIn sd sw (.bgsMerkle pos k i)) (hR : RootBad sd) : StrikeKind v sd sw (.bgsMerkle pos k i) xs

/-- A few-time strike is one call, and its answer gives the honest node. -/
theorem IsStrike.single (hs : ftsPos s = some pos) (a : IsStrike h v sd sw Q s xs) :
    Q (siteQuery s xs) ∧ siteRed s (h (siteQuery s xs)) = labelNode v (.inr s) := by
  have b := a.hit
  rw [siteExtra_fts hs, matchesSite, if_neg (ne_topRoot_fts hs)] at b
  exact ⟨a.first, b⟩

/-- **Which call strikes at a doubled node.** The first one, if it has the honest inputs (not all disclosed) or gives all 256 bits of the honest
first answer from other inputs; else the second one, from a wrong first answer. -/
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

/-! ### Strong unforgeability -/

theorem edgeOff_list : (List.range 15).flatMap (fun r => (List.range (roundL r)).map fun d => ftsEdgeOff r + d) = List.range 46 := by decide +kernel

/-- Few-time part of a parsed signature: guard value, edges, path. -/
def ftsPart (g : GoodDigest) (p : ParsedSig) : Node × List Node × List Node :=
  (p.guard, (List.range 46).map fun i => p.chainLike (1 + i), (List.range g.pos.uLog).map p.node)

end ShrincsGolfCandidate.S2795.Red
