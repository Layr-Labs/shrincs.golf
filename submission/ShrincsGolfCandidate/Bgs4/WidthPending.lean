import ShrincsGolfCandidate.Bgs4.WidthHonest
import ShrincsGolfCandidate.Bgs4.Security.BlindBound

namespace ShrincsGolfCandidate.Bgs4.WidthPending
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Wire Codebook Scheme
open Security.Circuit Security.BlindGame Security.BlindBound
open scoped ENNReal
noncomputable section
attribute [local instance 10] Classical.propDecidable

def isNarrow (s : Site) : Bool := decide (WidthEdges.narrow s)
def isShort : Label → Bool | .inl _ => true | .inr s => isNarrow s
def smallOut (s : Site) : Bool := decide (s = topRootSite) || isNarrow s
theorem isShort_spec (u : Label) : isShort u = true ↔ WidthEdges.short u := by
  cases u <;> simp [isShort,isNarrow,WidthEdges.short]
theorem smallOut_spec (s : Site) : smallOut s = true ↔ s=topRootSite ∨ WidthEdges.narrow s := by
  simp [smallOut,isNarrow]

def siteGuesses (low : Bool) (s : Site) (v : Node) : List PendingGuess :=
  if low then [.site s (mkNode (nodeLo v) false), .site s (mkNode (nodeLo v) true)] else [.site s v]
def parentGuesses (u : Label) (v : Node) : List PendingGuess :=
  match u with
  | .inl sd => [.seed sd (nodeLo v)]
  | .inr s => siteGuesses (isNarrow s) s v
def outputGuesses (s : Site) (v : Node) := siteGuesses (smallOut s) s v
def same (low : Bool) (v x : Node) : Bool :=
  if low then decide (nodeLo v = nodeLo x) else decide (v=x)
def outputHit (s : Site) (v x : Node) : Bool := same (smallOut s) v x
def parentList {mF mW : Nat} (st : BlindState mF mW) (s : Site) (xs : List Node) :=
  match firstUndisclosedIdx st.sd st.sw 0 (parents s) with
  | none => []
  | some (i,u) => match xs[i]? with
    | none => []
    | some v => parentGuesses u v

def recordFrame {mF mW : Nat} (st : BlindState mF mW) (q : Query) (y : BitVec 256)
    (s : Site) (xs : List Node) : BlindState mF mW :=
  let pend := parentList st s xs ++ st.pending
  let stC := {st with cache:=st.cache.cacheQuery q y,pending:=pend}
  match st.nvMap s with
  | some v => {stC with badNonTag3 := st.badNonTag3 || outputHit s (ansNode y) v}
  | none => {stC with pending := outputGuesses s (ansNode y) ++ pend}

def recordBad {mF mW : Nat} (st : BlindState mF mW) (q : Query) (y : BitVec 256) : BlindState mF mW :=
  match frame q with
  | some (s,xs) => recordFrame st q y s xs
  | none => blindRecordBad st q y

private theorem lo_eq (v x : Node) : mkNode (nodeLo v) false=x ∨ mkNode (nodeLo v) true=x ↔ nodeLo v=nodeLo x := by
  constructor
  · rintro (h|h) <;> simpa only [nodeLo_mkNode] using congrArg nodeLo h
  · intro eq
    have eta := mkNode_eta x
    rw [←eq] at eta
    cases hi : nodeHi x <;> simp only [hi] at eta
    · exact Or.inl eta
    · exact Or.inr eta

theorem site_guesses_hit {mF mW : Nat} (sec : FullSecrets mF mW) (low : Bool) (s : Site) (v : Node) :
    (siteGuesses low s v).any (pendingHit sec) = same low v (sec.v.nv s) := by
  cases low
  · simp [siteGuesses,same,pendingHit]
  · apply Bool.eq_iff_iff.mpr
    simp [siteGuesses, same, pendingHit, lo_eq]

theorem output_hit {mF mW : Nat} (sec : FullSecrets mF mW) (s : Site) (v : Node) :
    (outputGuesses s v).any (pendingHit sec) = outputHit s v (sec.v.nv s) := site_guesses_hit .. 

theorem parent_hit {mF mW : Nat} (sec : FullSecrets mF mW) (u : Label) (v : Node) :
    (parentGuesses u v).any (pendingHit sec) =
      same (isShort u) v (labelNode sec.v u) := by
  cases u with
  | inl sd => simp [parentGuesses,pendingHit,same,isShort,labelNode,seedNode,nodeLo_mkNode]
  | inr s => exact site_guesses_hit sec _ _ _

end
end ShrincsGolfCandidate.Bgs4.WidthPending
