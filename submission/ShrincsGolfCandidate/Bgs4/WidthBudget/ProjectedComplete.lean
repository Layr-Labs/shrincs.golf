import ShrincsGolfCandidate.Bgs4.WidthProjected
import ShrincsGolfCandidate.Bgs4.WidthBudget.Law
import ShrincsGolfCandidate.Bgs4.WidthBudget.AllMessages
namespace ShrincsGolfCandidate.Bgs4.WidthBudget
open ShrincsGolf OracleComp Wire Scheme Codebook Budgets
open scoped BigOperators ENNReal
open private canonHtCurRoot_zero evalWithAnswerFn_bind_prod canonHtCurRoot_congr
  from ShrincsGolfCandidate.Bgs4.Budgets
open private searchLoop_le_witness from ShrincsGolfCandidate.Bgs4.Compact.Path

theorem underlying_of_good (h : Hash) (sk : SecretKey) (msg : Message)
    (hfts : ∃ c < 2^25,
      (decodeHMsg (h (wireHMsg c ((h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128) msg))).isSome)
    (hht : ∀ pos, ∃ w : Fin 4 → Nat, (∀ l, w l < htMaxCtr l.val ∧
        (decodeWots l.val (h (CompactPath.pathQuery h (skSeedOf sk) pos l (w l)))).isSome) ∧
      ∑ l, w l / width l ≤ 12) :
    ∃ p : ParsedSig, Encodable p ∧ p.ctrFts.toNat < 2^25 ∧
      (∑ l, (p.ctrsHt l).toNat / width l) ≤ 12 ∧
      evalWithAnswerFn h (signIdeal (sk,msg)) = some (encodeSig p) := by
  unfold signIdeal
  dsimp only
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery]
  obtain ⟨fts, hftsLt, hftsGood⟩ := hfts
  obtain ⟨ctrFts, gd, hctr, hsearch⟩ := searchLoop_le_witness h
    (fun c => wireHMsg c ((h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128) msg)
    decodeHMsg fts M_FTS 0 (Nat.zero_le _) (lt_of_lt_of_le hftsLt (by decide)) hftsGood
  rw [evalWithAnswerFn_bind, hsearch]
  dsimp only
  have hroot := (evalWithAnswerFn_bgsSignFtsM_spec h (skSeedOf sk) gd).1
  rw [evalWithAnswerFn_bind_prod h _ _ hroot]
  dsimp only
  rw [←canonHtCurRoot_zero]
  let pos : Fin (2^37) := ⟨gd.pos.toNat, gd.pos.isLt⟩
  obtain ⟨w, hw, hsum⟩ := hht pos
  obtain ⟨ns, cs, heval, hb⟩ := CompactPath.signHtLoop_path h (skSeedOf sk) pos w hw D_LAYERS
    (canonHtCurRoot h (skSeedOf sk) 0 gd.pos.toNat) (evalWithAnswerFn h (bgsSignFtsM (skSeedOf sk) gd)).2 []
    le_rfl (fun _ => rfl) rfl (by simp)
  change evalWithAnswerFn h (signHtLoop (skSeedOf sk) D_LAYERS gd.pos.toNat _ _ []) = some _ at heval
  rw [evalWithAnswerFn_bind, heval]
  dsimp only [evalWithAnswerFn_pure]
  refine ⟨_,fun l => lt_of_le_of_lt (hb l) (hw l).1,?_,?_,rfl⟩
  · exact lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_le_of_lt hctr hftsLt)
  · exact le_trans (Finset.sum_le_sum fun j _ => Nat.div_le_div_right (hb j)) hsum


def projectedRoots (sk : SecretKey) : Roots := fun h idx =>
  canonHtCurRoot (WidthProjected.hash h) (skSeedOf sk) idx.1.val idx.2.val

theorem projectedStable (sk : SecretKey) : Stable (projectedRoots sk) := by
  intro h h' agree idx
  apply canonHtCurRoot_congr
  intro q small
  change WidthAction.reply _ q (h q) = WidthAction.reply _ q (h' q)
  rw [agree _ small]

def Filtered (h : Hash) (sk : SecretKey) (msg : Message) : Prop :=
  ∃ p : ParsedSig, Encodable p ∧ p.ctrFts.toNat < 2^25 ∧
    (∑ l, (p.ctrsHt l).toNat / width l) ≤ 12 ∧
    evalWithAnswerFn h (WidthProjected.sign (sk,msg)) = some (encodeSig p)

theorem filtered_of_paths (h : Hash) (sk : SecretKey) (F : ∀ msg, GoodDigestCounter h sk msg)
    (T : ∀ pos, GoodPath WidthBook.decode (projectedRoots sk) h pos) :
    ∀ msg, Filtered h sk msg := by
  intro msg
  unfold Filtered WidthProjected.sign
  rw [WidthAction.eval_run]
  apply underlying_of_good
  · obtain ⟨c,hc,hf⟩ := F msg
    refine ⟨c,hc,?_⟩
    change (decodeHMsg (WidthProjected.hash h (wireHMsg c
      ((WidthProjected.hash h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128) msg))).isSome
    rw [WidthProjected.hash_prfmsg h (skPrfOf sk) msg,WidthProjected.hash_mdig]
    exact hf
  · intro pos
    obtain ⟨w,hw,hs⟩ := T pos
    refine ⟨w,fun l => ⟨(hw l).1,?_⟩,hs⟩
    change (decodeWots l.val (WidthProjected.hash h
      (CompactPath.pathQuery (WidthProjected.hash h) (skSeedOf sk) pos l (w l)))).isSome
    unfold CompactPath.pathQuery
    rw [WidthProjected.decode_hash_wots h l]
    exact (hw l).2

theorem projected_all {sk : SecretKey}
    (oa : OracleComp HashSpec Bool)
    (adequate : ∀ h : Hash, (∀ msg, Filtered h sk msg) → evalWithAnswerFn h oa = true) :
    1 - FAILURE ≤ Pr[= true | withRandomOracle oa] := by
  apply all_filtered WidthBook.decode loss (projectedRoots sk) (projectedStable sk) sk oa
  intro h F T
  exact adequate h (filtered_of_paths h sk F T)

end ShrincsGolfCandidate.Bgs4.WidthBudget
#print axioms ShrincsGolfCandidate.Bgs4.WidthBudget.projected_all
