-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.RedFts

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

theorem partIn_of_not (h : ¬ AllOrNone sd sw s) : PartIn sd sw s := by
  unfold AllOrNone at h
  push Not at h
  exact ⟨h.2, h.1⟩

theorem allOrNone_single {u : Label} (hp : parents s = [u]) : AllOrNone sd sw s := by
  unfold AllOrNone; rw [hp]
  by_cases h : Disclosed sd sw u
  · exact .inl fun w hw => by rwa [List.mem_singleton.1 hw]
  · exact .inr fun w hw => by rwa [List.mem_singleton.1 hw]

theorem IsStrike.kind (hs : ftsPos s = some pos) (a : IsStrike h v sd sw Q s xs) : StrikeKind v sd sw s xs := by
  by_cases hA : AllOrNone sd sw s
  · rcases hA with hd | hd
    · exact .second hd fun hx => a.bad ⟨hx, hd⟩
    · exact .hidden hd
  have hp := partIn_of_not hA
  cases s with
  | bgsGuard | bgsEdge => exact absurd (allOrNone_single rfl) hA
  | bgsMerge => exact .part trivial hp
  | bgsNode pos r ow d i hr =>
    by_cases hd : d.val = 0
    · obtain ⟨o, e⟩ := bgsNode_root (pos := pos) (ow := ow) (i := i) (hr := hr) hd
      rw [e] at hp hA ⊢
      exact .half pos o hp (by by_contra hH; exact hA (allOrNone_ownerRoot hH pos o))
    · exact .part hd hp
  | bgsMerkle pos k i => exact .root pos k i hp (by by_contra hR; exact hA (allOrNone_bgsMerkle hR pos k i))
  | htF | htLeaf | htH => cases hs

theorem IsStrike.single (hs : ftsPos s = some pos) (a : IsStrike h v sd sw Q s xs) :
    Q (siteQuery s xs) ∧ siteRed s (h (siteQuery s xs)) = labelNode v (.inr s) := by
  have b := a.hit
  rw [siteExtra_fts hs, matchesSite, if_neg (ne_topRoot_fts hs)] at b
  exact ⟨a.first, b⟩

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

theorem edgeOff_list : (List.range 15).flatMap (fun r => (List.range (roundL r)).map fun d => ftsEdgeOff r + d) = List.range 46 := by decide +kernel

def ftsPart (g : GoodDigest) (p : ParsedSig) : Node × List Node × List Node :=
  (p.guard, (List.range 46).map fun i => p.chainLike (1 + i), (List.range g.pos.uLog).map p.node)

end ShrincsGolfCandidate.S2795.Red
