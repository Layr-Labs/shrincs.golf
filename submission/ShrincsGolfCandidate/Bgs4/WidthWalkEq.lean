import ShrincsGolfCandidate.Bgs4.WidthWalk
namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme
attribute [local irreducible] parsed WidthWire.expand WidthWire.long WidthWire.short WidthFlags.ht WidthFlags.forest

def publicRead (s : WidthWire.Short) : ReadNodes := fun fs => (parsed fs s).nodes

theorem public_walk (s : WidthWire.Short) (h : Hash) : ∀ rem pos nd fs,
    evalWithAnswerFn h (scanHt s rem pos nd fs) = walk h (parsed [] s).ctrsHt (publicRead s) rem pos nd fs := by
  intro rem;induction rem with
  | zero => intros;rfl
  | succ n ih =>
    intro pos nd fs
    simp only [scanHt,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,walk,walkStep]
    let l : Fin D_LAYERS := ⟨D_LAYERS-(n+1),by unfold D_LAYERS;omega⟩
    let tr := pos/2^htHeight l.val
    let lf := pos%2^htHeight l.val
    let c := ((parsed [] s).ctrsHt l).toNat
    have e : tryWord h (parsed [] s).ctrsHt n pos nd = WidthBook.decode l.val (h (wireHWots l.val tr lf c nd)) := rfl
    rw [e]
    cases d : WidthBook.decode l.val (h (wireHWots l.val tr lf c nd)) with
    | none => rfl
    | some cw =>
      dsimp only
      simp only [evalWithAnswerFn_bind,WidthAction.eval_run]
      exact ih _ _ _

theorem fixed_walk (p : ParsedSig) (h : Hash) : ∀ rem pos nd fs,
    longPath h p rem pos nd fs = walk h p.ctrsHt (fun _ => p.nodes) rem pos nd fs := by
  intro rem;induction rem with
  | zero => intros;rfl
  | succ n ih =>
    intro pos nd fs
    simp only [longPath,walk,walkStep,tryWord]
    cases hd : WidthBook.decode _ (h (wireHWots _ _ _ _ nd)) with
    | none => rfl
    | some cw => exact ih _ _ _

theorem scan_iff (h : Hash) (s : WidthWire.Short) (rem pos nd fs top m)
    (hr : rem≤D_LAYERS) (hl : fs.length=htSigBase (D_LAYERS-rem)) :
    evalWithAnswerFn h (scanHt s rem pos nd fs) = some (top,m) ↔
      longPath h (parsed m s) rem pos nd fs = some (top,m) := by
  rw [public_walk,fixed_walk,ht_stable s m []]
  constructor
  · apply walk_transport h (parsed [] s).ctrsHt (publicRead s) (fun _ => (parsed m s).nodes) m _ rem pos nd fs top hr hl
    rintro f ⟨r,rfl⟩ i k hi
    exact (slice_stable s f r i k hi).symm
  · apply walk_transport h (parsed [] s).ctrsHt (fun _ => (parsed m s).nodes) (publicRead s) m _ rem pos nd fs top hr hl
    rintro f ⟨r,rfl⟩ i k hi
    exact slice_stable s f r i k hi

end ShrincsGolfCandidate.Bgs4.WidthPublic
