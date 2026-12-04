import ShrincsGolfCandidate.Bgs4.WidthWalkEq
namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme
attribute [local irreducible] parsed WidthWire.expand WidthWire.long WidthWire.short WidthFlags.ht WidthFlags.forest

private def oldTry (h : Hash) (cs : Counters) (n pos : Nat) (nd : Node) :=
  let l : Fin D_LAYERS := ⟨D_LAYERS-(n+1),by unfold D_LAYERS;omega⟩
  decodeWots l.val (h (wireHWots l.val (pos/2^htHeight l.val) (pos%2^htHeight l.val) (cs l).toNat nd))

private def oldCont (h : Hash) (p : ParsedSig) (n pos : Nat) : Option WotsDigits → Option Node
  | none => none
  | some cw =>
    let l := D_LAYERS-(n+1)
    let tr := pos / 2^htHeight l
    let lf := pos % 2^htHeight l
    let next := evalWithAnswerFn h (verifyTreeM l tr lf (htHeight l) (htVf cw)
      (sliceNodes p.nodes (htSigBase l) (htL l)) (sliceNodes p.nodes (htSigBase l+htL l) (htHeight l)))
    evalWithAnswerFn h (verifyHtLoop p.nodes p.ctrsHt n tr next)

private theorem old_step (h : Hash) (p : ParsedSig) (n pos : Nat) (nd : Node) :
    evalWithAnswerFn h (verifyHtLoop p.nodes p.ctrsHt (n+1) pos nd) =
    oldCont h p n pos (oldTry h p.ctrsHt n pos nd) := by
  simp only [verifyHtLoop,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,oldTry]
  cases hd : decodeWots _ (h (wireHWots _ _ _ _ nd)) with
  | none => rfl
  | some cw => exact evalWithAnswerFn_bind ..

private theorem oldTry_eq (h : Hash) (cs : Counters) (n pos : Nat) (nd : Node) :
    oldTry (WidthProjected.hash h) cs n pos nd = tryWord h cs n pos nd :=
  WidthProjected.decode_hash_wots h ⟨D_LAYERS-(n+1),by unfold D_LAYERS;omega⟩ _ _ _ nd

private theorem old_walk (h : Hash) (p : ParsedSig) (n pos : Nat) (nd : Node) :
    evalWithAnswerFn (WidthProjected.hash h) (verifyHtLoop p.nodes p.ctrsHt (n+1) pos nd) =
    oldCont (WidthProjected.hash h) p n pos (tryWord h p.ctrsHt n pos nd) :=
  (old_step _ _ _ _ _).trans (congrArg (oldCont _ _ _ _) (oldTry_eq _ _ _ _ _))

theorem long_verifies (h : Hash) (p : ParsedSig) (rem pos nd fs top m)
    (hw : longPath h p rem pos nd fs = some (top,m)) :
      evalWithAnswerFn (WidthProjected.hash h) (verifyHtLoop p.nodes p.ctrsHt rem pos nd) = some top := by
  rw [fixed_walk] at hw
  induction rem generalizing pos nd fs with
  | zero => cases hw;rfl
  | succ n ih =>
    rw [old_walk]
    simp only [walk,walkStep] at hw
    cases he : tryWord h p.ctrsHt n pos nd with
    | none => rw [he] at hw;cases hw
    | some cw =>
      rw [he] at hw
      exact ih _ _ _ hw

theorem scan_sound (h : Hash) (s : WidthWire.Short) (rem pos nd fs top m)
    (hr : rem≤D_LAYERS) (hl : fs.length=htSigBase (D_LAYERS-rem))
    (he : evalWithAnswerFn h (scanHt s rem pos nd fs) = some (top,m)) :
    (∃ r,m=fs++r) ∧ evalWithAnswerFn (WidthProjected.hash h)
      (verifyHtLoop (parsed m s).nodes (parsed m s).ctrsHt rem pos nd)=some top := by
  have hw := (scan_iff _ _ _ _ _ _ _ _ hr hl).mp he
  exact ⟨longPath_prefix _ _ _ _ _ _ _ _ hw,long_verifies _ _ _ _ _ _ _ _ hw⟩

end ShrincsGolfCandidate.Bgs4.WidthPublic
