import ShrincsGolfCandidate.Bgs4.WidthPublic

namespace ShrincsGolfCandidate.Bgs4.WidthPublic
open ShrincsGolf OracleComp OracleSpec Wire Codebook Scheme

private theorem scan_cost (h : Hash) (s : WidthWire.Short) : ∀ rem pos nd fs, rem ≤ D_LAYERS →
    compBlocks h (scanHt s rem pos nd fs) ≤ htVerBound rem := by
  intro rem
  induction rem with
  | zero => intros; rfl
  | succ rem ih =>
    intro pos nd fs hr
    have cs : rem=0 ∨ rem=1 ∨ rem=2 ∨ rem=3 := by unfold D_LAYERS at hr;omega
    have hpos : 1 ≤ htVerBound (rem+1) := by rcases cs with rfl|rfl|rfl|rfl <;> decide
    simp only [scanHt,compBlocks_bind,compBlocks_hQuery,blocks_wireHWots,evalWithAnswerFn_hQuery]
    generalize ha : h (wireHWots _ _ _ _ nd) = a
    cases hw : WidthBook.decode (D_LAYERS-(rem+1)) a with
    | none => simp only [compBlocks_pure];omega
    | some cw =>
      simp only [compBlocks_bind,WidthAction.blocks_run,compBlocks_verifyTreeM,sliceNodes,List.length_map,List.length_range]
      rw [htVf_sum ((WidthBook.some_iff _ _ _).mp hw).2.1]
      refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left (ih _ _ _ (by omega)) _) 1) ?_
      rcases cs with rfl|rfl|rfl|rfl <;> decide

theorem replay_cost (h : Hash) (msg : Message) (s : WidthWire.Short) :
    compBlocks h (replay msg s) ≤ 2441 := by
  unfold replay
  dsimp only
  split_ifs
  · simp
  · rw [compBlocks_bind,compBlocks_hQuery,blocks_wireHMsg,evalWithAnswerFn_hQuery]
    cases hgd : decodeHMsg (h (wireHMsg _ _ _)) with
    | none => simp
    | some gd =>
      simp only [compBlocks_bind,WidthAction.blocks_run,compBlocks_bgsVerifyFtsM,compBlocks_pure,Nat.add_zero]
      have hcap := scan_cost h s D_LAYERS gd.pos.toNat
        (evalWithAnswerFn h (WidthProjected.run (bgsVerifyFtsM gd (parsed (WidthFlags.forest gd) s).nodes)))
        (WidthFlags.forest gd) le_rfl
      change _ ≤ 2114 at hcap
      change 1+(326 + _) ≤ 2441
      omega

theorem verify_cost (h : Hash) (i : Message × PublicKey × WidthWire.Short) : compBlocks h (verify i) ≤ 2441 := by
  simp only [verify,compBlocks_bind,compBlocks_pure,Nat.add_zero]
  exact replay_cost _ _ _

end ShrincsGolfCandidate.Bgs4.WidthPublic
