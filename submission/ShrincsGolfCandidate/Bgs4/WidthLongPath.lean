import ShrincsGolfCandidate.Bgs4.WidthForestPrefix

namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme
attribute [local irreducible] parsed WidthWire.expand WidthWire.long WidthWire.short WidthFlags.ht WidthFlags.forest

def longPath (h : Hash) (p : ParsedSig) : Nat → Nat → Node → List Bool → Option (Node × List Bool)
  | 0, _, nd, fs => some (nd,fs)
  | rem+1, pos, nd, fs => do
    let l := D_LAYERS-(rem+1)
    let j : Fin D_LAYERS := ⟨l,by dsimp [l];unfold D_LAYERS;omega⟩
    let tr := pos/2^htHeight l
    let lf := pos%2^htHeight l
    let cw ← WidthBook.decode l (h (wireHWots l tr lf (p.ctrsHt j).toNat nd))
    let root := evalWithAnswerFn (WidthProjected.hash h) (verifyTreeM l tr lf (htHeight l) (htVf cw)
      (sliceNodes p.nodes (htSigBase l) (htL l)) (sliceNodes p.nodes (htSigBase l+htL l) (htHeight l)))
    longPath h p rem tr root (fs++WidthFlags.ht l cw)

theorem longPath_prefix (h : Hash) (p : ParsedSig) : ∀ rem pos nd fs top final,
    longPath h p rem pos nd fs=some (top,final) → ∃ r, final=fs++r := by
  intro rem;induction rem with
  | zero => intro pos nd fs top final eq; cases eq; exact ⟨[],by simp⟩
  | succ n ih =>
    intro pos nd fs top final eq
    simp only [longPath] at eq
    cases hd : WidthBook.decode _ (h (wireHWots _ _ _ _ nd)) with
    | none => rw [hd] at eq;cases eq
    | some cw =>
      rw [hd] at eq
      obtain ⟨r,he⟩ := ih _ _ _ _ _ eq
      exact ⟨_++r, by simpa only [List.append_assoc] using he⟩

end ShrincsGolfCandidate.Bgs4.WidthPublic
