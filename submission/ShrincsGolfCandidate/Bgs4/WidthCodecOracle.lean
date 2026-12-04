import ShrincsGolfCandidate.Bgs4.WidthWalkEq
import ShrincsGolfCandidate.Bgs4.WidthPublicCost

namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme Security.FiniteTable
attribute [local irreducible] parsed WidthWire.expand WidthWire.long WidthWire.short WidthFlags.ht WidthFlags.forest

/-- Full long-wire verifier traversal with online shape accumulation. -/
def longScan (p : ParsedSig) : Nat → Nat → Node → List Bool → OracleComp HashSpec (Option (Node × List Bool))
  | 0, _, root, fs => pure (some (root,fs))
  | n+1, pos, nd, fs => do
    let l : Fin D_LAYERS := ⟨D_LAYERS-(n+1),by unfold D_LAYERS;omega⟩
    let tr := pos/2^htHeight l.val
    let lf := pos%2^htHeight l.val
    let a ← hQuery (wireHWots l.val tr lf (p.ctrsHt l).toNat nd)
    match WidthBook.decode l.val a with
    | none => pure none
    | some cw =>
      let root ← WidthProjected.run (verifyTreeM l.val tr lf (htHeight l.val) (htVf cw)
        (sliceNodes p.nodes (htSigBase l.val) (htL l.val))
        (sliceNodes p.nodes (htSigBase l.val+htL l.val) (htHeight l.val)))
      longScan p n tr root (fs++WidthFlags.ht l.val cw)

theorem longScan_path (h : Hash) (p : ParsedSig) : ∀ n pos nd fs,
    evalWithAnswerFn h (longScan p n pos nd fs) = longPath h p n pos nd fs := by
  intro n; induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro pos nd fs
    simp only [longScan,longPath,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery]
    cases hd : WidthBook.decode _ (h (wireHWots _ _ _ _ nd)) with
    | none => rfl
    | some cw =>
      dsimp only
      rw [evalWithAnswerFn_bind,WidthAction.eval_run];exact ih _ _ _

def recover (msg : Message) (s : WidthWire.Short) : OracleComp HashSpec (Option WidthWire.Long) := do
  let r ← replay msg s
  pure (Prod.snd <$> r)

def reconstruct (msg : Message) (w : WidthWire.Long) : OracleComp HashSpec (Option WidthWire.Short) := do
  let p := (decodeSig w).get (by rfl)
  let a ← hQuery (wireHMsg p.ctrFts.toNat p.r msg)
  match decodeHMsg a with
  | none => pure none
  | some gd =>
    let root ← WidthProjected.run (bgsVerifyFtsM gd p.nodes)
    let path ← longScan p D_LAYERS gd.pos.toNat root (WidthFlags.forest gd)
    pure (do let (_,m) ← path; WidthWire.pack m w)

theorem reconstruct_when (h : Hash) (msg : Message) (w : WidthWire.Long) (p : ParsedSig) (gd : GoodDigest)
    (hw : decodeSig w = some p) (hd : decodeHMsg (h (wireHMsg p.ctrFts.toNat p.r msg))=some gd) :
    evalWithAnswerFn h (reconstruct msg w) =
      (longPath h p D_LAYERS gd.pos.toNat (evalWithAnswerFn (WidthProjected.hash h) (bgsVerifyFtsM gd p.nodes))
        (WidthFlags.forest gd) >>= fun r => WidthWire.pack r.2 w) := by
  have ep : (decodeSig w).get (by rfl) = p := by exact Option.some.inj ((Option.some_get _).trans hw)
  simp only [reconstruct,ep,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,hd,evalWithAnswerFn_pure,
    WidthAction.eval_run,longScan_path]

theorem calls_le_blocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) : calls h p ≤ compBlocks h p := by
  induction p using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind q k ih => exact Nat.add_le_add (by change 1 ≤ q.1+1;omega) (ih (h q))

theorem recover_calls (h : Hash) (msg : Message) (s : WidthWire.Short) : calls h (recover msg s) ≤ 2441 := by
  apply (calls_le_blocks _ _).trans
  simp only [recover,compBlocks_bind,compBlocks_pure,Nat.add_zero]
  exact replay_cost _ _ _

private theorem longScan_cost (h : Hash) (p : ParsedSig) : ∀ rem pos nd fs, rem ≤ D_LAYERS →
    compBlocks h (longScan p rem pos nd fs) ≤ htVerBound rem := by
  intro rem
  induction rem with
  | zero => intros;rfl
  | succ rem ih =>
    intro pos nd fs hr
    have cs : rem=0 ∨ rem=1 ∨ rem=2 ∨ rem=3 := by unfold D_LAYERS at hr;omega
    have hpos : 1 ≤ htVerBound (rem+1) := by rcases cs with rfl|rfl|rfl|rfl <;> decide
    simp only [longScan,compBlocks_bind,compBlocks_hQuery,blocks_wireHWots,evalWithAnswerFn_hQuery]
    generalize ha : h (wireHWots _ _ _ _ nd) = a
    cases hw : WidthBook.decode (D_LAYERS-(rem+1)) a with
    | none => simp only [compBlocks_pure];omega
    | some cw =>
      simp only [compBlocks_bind,WidthAction.blocks_run,compBlocks_verifyTreeM,sliceNodes,List.length_map,List.length_range]
      rw [htVf_sum ((WidthBook.some_iff _ _ _).mp hw).2.1]
      refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (ih _ _ _ (by omega)) _) 1) ?_
      rcases cs with rfl|rfl|rfl|rfl <;> decide

theorem reconstruct_calls (h : Hash) (msg : Message) (s : WidthWire.Long) : calls h (reconstruct msg s) ≤ 2441 := by
  apply (calls_le_blocks _ _).trans
  simp only [reconstruct,compBlocks_bind,compBlocks_hQuery,blocks_wireHMsg,evalWithAnswerFn_hQuery]
  cases hd : decodeHMsg (h (wireHMsg _ _ _)) with
  | none => simp
  | some gd =>
    simp only [compBlocks_bind,WidthAction.blocks_run,compBlocks_bgsVerifyFtsM,compBlocks_pure,Nat.add_zero]
    have hh := longScan_cost h ((decodeSig s).get (by rfl)) D_LAYERS gd.pos.toNat
      (evalWithAnswerFn h (WidthProjected.run (bgsVerifyFtsM gd ((decodeSig s).get (by rfl)).nodes)))
      (WidthFlags.forest gd) le_rfl
    change _ ≤ 2114 at hh
    change 1+(326 + _) ≤ 2441
    omega

end ShrincsGolfCandidate.Bgs4.WidthPublic
