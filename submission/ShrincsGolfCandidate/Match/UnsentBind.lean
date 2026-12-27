-- Modified 2026-12-18 by Kasimir for paired history and actual rank decisions.
import ShrincsGolfCandidate.ProofArchive
import ShrincsGolfCandidate.Match.RedPkD
import ShrincsGolfCandidate.Match.Bind2
import ShrincsGolfCandidate.Match.RedPkFMenu
import ShrincsGolfCandidate.Match.RedBillDet5
import ShrincsGolfCandidate.Match.J8GuessR1
import ShrincsGolfCandidate.Match.PkRootWeight
import ShrincsGolfCandidate.Match.SaltCore
import ShrincsGolfCandidate.Match.BudCode
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Red.UBind
open ShrincsGolf OracleComp OracleSpec
open S2769.SaltCore S2769.Scheme S2769.PkH
open S2769.Bind (SWords SCtrs lvls leafIdx_top)
open S2769.Bind2 (Vals Strike signedAt EOk TopOk honestLayer honestFts honestSig carryOf lvls_len own_lt verify_extract tree_three)
open S2769.Red.PkE (posU_nat hist_nat nat_inj disclosed_edge disclosed_edgeEnd disclosed_guard disclosed_chain htLeaf_nat below_zero below_succ edgeEnd_eq htL_pos disclosed_iff discK_end)
open S2769.PairedVerify (row)
open S2769.Bind2 (pairedRow row_fin)
open S54F (Row)
open S2795 (TAG_H_MSG TAG_CIRCUIT TAG_H_WOTS TAG_PRF)
open S2795.Wire (wireHMsg queryTag queryTag_wireCircuit queryTag_wireHWots queryTag_wirePrf wireCircuit_inj)
open S2795.Red (cap_pos roundL_pos prfMsgFrame queryTag_of_prfMsgFrame decodeBy decodeBy_spec decodeBy_eq ReadsFrom searchV searchV_some)
section
variable {l : Fin 4} {q : VT × VT}
proof_archive 1759 "rVRNb9NAEL33V7wLkt0upvExJSAQAk6oEseqWOt43V3Zjl17m48SJKRKiCPiwLVH4BfAmZ+SX8LsrhO7pY2KVCdKbO/s2zdv5o2WoqxFAamj5iyGlyqNIV4q3RxyVcOT+q3klUAeTHnu49THcAd0rT5/RIIMitHPHrxkb+BjRDCvhTqR2sVj9ekrFB4jfOcCzLOXUdz+ZknqF0JUa3x6a+HNAReYMxCpZ9rQ6OMSD3M04TRlITCn4O/tNlju8JqOtdndPyNr2Sofc9q1xD7LmGKCScUijJ4gXlgwyacCUmI4gneYvQqMROpcNMj9IKTPwEbVMxy1IjGi/wX017gnlUYTcQIvXoBonnD/GFyDFN5spOwiXVaUjji2L9VEi5pYRmPe0EnKvvzzC2LOxxqryx8Rq9OcEUYwWF3+3LIcuuUlKNcuP5n3EjQMqnJGhR+PLTXpzitjzdXEwM2ZpG9KUEaFtkdMiyRURqOhpx6Ffi/Dm2+7fK0wPV0o37qEPHBimzNySKPtQV8ymV5RrNHCSNbhE0snn1NtjpnS0r5YIi9nJmWnkEwDkauiXTqrMAVHjIIi2v6JF630VHfqsAcIqcsG7SIpXYtUTYTRJmZ0fqOKCkeZStgbrgMtGv1c6ehc1CWTx+xptK6RuRwF6kxiFO5a5fYGhK7Qabb69ruNuGMb2yJs0HyfsknrsjCZhv5NtPk90L5P0kSZbygP/B3dDSSqzx3m0XszCYagRD7Qcka31Jl2sFwZGTYfTypbVjuRrs2qh66liY8nE4OyGVPh7r+Daj0FL9YttGVUOatsxpUXdI3nm563duxMlzBhDWfRE4abeRIaKWm2W9vDM5U0To6qWiSROI3KNKrKpmcTP2gWReFqa7wkOtP/h+VV3+NSXbV5Z3JsdXlym8uvOfhW/15zbzcBp4w6nBWUhUn0Lw=="
end
proof_archive 3866 "tVdPb9xEFL/vp3gXVJssJt60pZQEFFpBK62SqCnpATUrxx7vTDLr8Y5nd7NUXCt6Q1w4lgMS8Am4wzfZT8J7M2N71/kDFKFIG7+ZN+/P7/3e89hwpjSbQMHmTEOwhIfwuTAnLIXBvfshShOmLyQ7UBk7zGEJqzc/eYUokfKwYBXEg4/h4R7kswI47H0KZ8seAE/mDHhMG6kqxnpfj+tzRh0kBnijNCClYBmxS6OT1AyrszuwjVa3w0hUQ9Po7WA0HbV48ADu3w29yffgydPRPuy6f2gUF6OJykbSwAiCsyVkLBUZCxuTd9GkP3MvtnE0SqijF/D1evr9jQxGKsffzprHpN+4ZlPUowDIvZqwcRK+BEo/RgdW7hlfAm5GZWI4vJIgcwwMTXwLAZf4KDHAuyEKtI6bu6h8AJISAXg1xcWT5/Dnj/iLJ3JhcOELYaqjRGBNuTnmSclQHaZYUXsmmRl+RM6sryns2VWAIBiKykQ6KcYMAjmXldPYgkEYRpOktGU+xzL7AwDzRO4b8vKEiTE31g0EFUco1KI+fY7BS5bkT7NLt/QhDE7P4fT0FOKwX9sqVPE3pjpmwtDVjLA8M4koYPX2Vy76nK3e/kZbXnlkVIkHuHXN86b+HIGKLZq1R8vFo4svI6xGJb5BeqNF2ecSDYbRAP/i+jQj3Dt5diCDvY7pmgRNBAIzeQgb0OzCAE6vWKrzdLQkemVijsQaiZz4NZrMpOVYqSphxFyYZdhfvf4e5cWomqXpHUc7YU2wS+wgJ5C1mg19iuOZmhnWrzgmRXQcssJFgWCuR0SpzIpcyaxW+8Sl9hKNJmUpMdOSFY7SbIqLojBaIXf4uXdrfXQAjIks6KvLH7tVo9e6wCrNSsSK4FkrFFAPEBqVmJSgCrn0wVHH/PE7aJaLgsEaiqoB8bORhShrjjag13AmWebwOfcBrzEWPrjKfdIKw+sAbLJpS5JduhAdWtzueW7rnGYBobPd4RLUpahd+wELUJUSoWhENNyesUAUyYSNBPDCNyEl6unYF/moYGPce+k3O6DUEwz7NlWTcmaSM8lwfuZQZPi2CBYY7pFMChPaEuFMKuwYM5oxFJ/jP5xiEU4QXLwA4YYevXVo4GKO6EUyA4bSPSb1yGJM53s0rEoccPuwIAsVuosqDXjctJNqSi+kKxPKeZwCugyjMTOPIbj6TguvSYtlY3aSyM3MsONIUtUBChoUZJhJZa5LRuSgbflW3/2CaruwAzj9HfS4d10+QZSbiroaGbT2jK/GYwS/PQ6kP54lOsNcKaQ6Dp/htmOZrNg17++e38EYaCRqjCy+Z4NU+FgcLgqmK5vpV2Tb4aebLLSaFdnQLwgaYKdBthWHVkYkVm9+hkcIwosoTUoqxaYhhSezNhOZnDFpMauBINiHtGoTwz7XfR7FNOLxWeHzoJEyK7Wy8LJfwWBqeRDWWW9fU2mi2O2V/md89QXr3Vhfx9e1aiKtcYNJlhqGqKCjrZ2QiEqcPnluIWtLelNBr2bE55108NJAYSw409RN6dx3Fs2n1BJ4ryaEvX/YaloF94bihjJE3zTTaK+9mFgxtdLQS54GdCVh2QnTIl9GB2zxTC2ihcjsTSTF4RnfxoOU4xh0RHDDvikzhbXBA5l3iJDeQoSaBngDyWoQbHn/BQC2dHbsLW4KjkQy23pL/4u3nruwrZEloPF4s/PQDTziEdEDb7Q1kdqQ0AqxfH2MNWHRBvX2zkcu23oa2oRxs8/J59rRxuo48yPp8naLdn5Zk67i63b94cam0fb4JnJdg3Ubb4a4UQRdNLHdaKeBWhTYUn4Or1kMEcLgwftq69Lfko+0yqK8Hb6tu/KC3Cyi8qJHXVkt6EVZUVu+UDqrqC2P7VP9TdU2pb10v2tHWjgqi4NlCDiK9BuOQN0+fd8/rkFwgSCz8SNrmIs6pahf2KBNNcTrAqxe/wCHpREKBxh9jOHXCH1K2AFpk3pk9P+SU4BxvFtSt5fqLw=="
section
variable (w : Plant) (p : HTPos) {l : Nat} (hl : l < 4)
include hl in
theorem route_ok : l < 4 ∧ htTree l p.nat < 2 ^ htTreeBits l ∧ p.leafAt l < htN l := ⟨hl, htTree_lt hl (HTPos.nat_lt p), Red.leafAt_lt p hl⟩
proof_archive 1966 "pVRNb9QwEL33V8zRgRCxqAhU2AMSQhxW3aqU7gGhVdaerKO6dmR7N1sQVySuXDj2wgF+AXf4J/tLGDvpbvqx/VAviWPPvPdm5jn5ZGJxDv6Vhx14d2ARYacPmfSwPP2lUpBqefo7rKWPhwqqTOeeDuL3WHkKAfb2YM+4cBA2qoRytrxEY/EYXD0sxrkH5mqiGBkrXEKLsE0PAmTnoRNgVaYwL0iSSqAfglhtvBs0e11dVRLUirIYV8YBs2bmcWyOoKLzZK2AtwpGUUCDBMuv32FY+dJoYLt0+u8HDErngdZJFEhZMLqFPka4mwUm2XFewZ41IiucT7Ip+tfwmGRvwY3CtYiyj6AkPUEXvZic5wrqJNPiKm0htk+JpL2+7wgj2DmhAUTdYfaaX1cA31wAY3XmUCH3KIAFd8bOhNOmodpojsPi6n7eVSafB5mfOTjf6PxCujgtObwklEGYM5PxkB7Lbz9hLy8tikO0ZXGS7WK9b+qsLoWXVAiHR9A7Vymf32ijyB1qAFD5BNWuEQh1RgBkDy7zUg/C9r1HSjlr2hT2UbRfMWQNzAmLhzXJosqTuzf4KvAAmga8bvexcbkFA4KGfzYDooztWHWRnBCrhE5kn7KneBgCqJ/GvSl1+Cl0sTr/hwsKVwq8vcam3ra0jTM9VXyJ79JF2UhldaQysNhQpdUtXQhpLkKpqxnlZIV3HdKEXM+ePzAPF7f7x2xSNG3MH+i69je0NGT/p70nwfxB7oI+ty/ehN6zSyVM550S4pCms9yK2LXW0evWnfH2YXJCMDNdGCWAYh3h0IarVOnp/fcPWNT5MY5LkC/AzSaU5XxklvkcQepWsR7WGm1D8r5DFagT6G0HLmlioq3hQ7Rf2toopW5pnAKbnIBAXgpM0o7pV7up1GnnY5FS17JPaM1YIYzJ3WnEh1XlXRRpQkZzCz42OgrVlIiLnPvNM/sP"
end
def Found (w : Plant) (t : STree) : Prop := (pairA w.vals (w.sr t) t).isSome
section
variable {w : Plant}
proof_archive 7688 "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"
end
theorem signed_some {T : Words} {sd : List PairedVerify.Item} {f : WotsLeaf} {ds : List Nat} (h : signedWords T sd f = some ds) : T f = some ds := by
  unfold signedWords at h; split_ifs at h; exact h
theorem signed_at {T : Words} {sd : List PairedVerify.Item} {g : PairedVerify.Item} (hg : g ∈ sd) (l : Fin 4) : signedWords T sd (wotsLeafAt l g.pos) = T (wotsLeafAt l g.pos) :=
  if_pos ⟨g, hg, rfl⟩
open S2769.Fold S2769.Scheme.Fold
open S2795.Wire
open S2795.Red (Within within_bind within_hQuery)
proof_archive 532 "hVFNawIxEL37K+a4AVmwpyJ4KEKxRalWac9xM5pFTdxMbPRWKJQ991f0d+0v6WTXLa2HlhwyH3kz770oXMHYEkESoA/TrTReQOJkzIbeLeSS0yNxNs7Jw1BjthHxpbN76A86AElSlW+QaajKEo7U5TBdSsUDrVP0sIKQvsgt8UUOeLBI6wYEwYhPuL9OH631o9xDYHhTnJ9MW+iQd4fMHxzCwskMIdG8fiRJiz85k2o5T2XuUD2hy1en9M7jTjBr5p1FLZfKkhkXZgd0J6jeP2qZ33KDRoeMlYYCR3FBVb620ptxtfyreGAAuk16jNoYG8wZUnRhBkXc0FCxezQ3hj2JBgFTTyhfG1TPtVP/OUlKQCHSnOZ2h9G/Zqie0PrWyR1Ofnfhx39dkO4x6aLzBQ=="
section
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop}
theorem Trace.static (H : Trace h w raw sd checks Q)
    (s : Site) (xs : List Node) (hx : xs.length = (parents s).length)
    (hq : Q (siteQuery s xs)) (hit : s.output (h (siteQuery s xs)) w)
    (hv : s.virtual = false) (hs : s.inSearch = false) :
    Loss w raw checks ∨ (xs = (parents s).map (labelNode w.vals) ∧ InOpen sd (signedWords (wordsOf w.vals w.sr raw).words sd) s) := by
  have hf := PkG.frame_siteQuery s xs hx hv hs
  rcases H.known _ hq with ho | hm | ⟨ch,hch,e⟩
  · simp only [openAns,hf] at ho
    split at ho
    · rename_i ht; exact .inr ⟨ht.1,ht.2.1⟩
    · cases ho
  · obtain ⟨a,ha⟩ := Option.isSome_iff_exists.1 hm
    have := queryTag_of_hMsgFrameM ha
    rw [PkACD.queryTag_siteQuery] at this
    exact absurd this (by decide)
  · refine .inl (.inl (.inl ⟨ch,hch,?_⟩))
    unfold Check.bad queryBad
    rw [H.answered ch hch,e,hf]
    exact .inr hit
theorem Trace.source (H : Trace h w raw sd checks Q)
    (s a : Site) (xs : List Node) (hx : xs.length = (parents s).length)
    (hv : a.virtual = false) (hs : a.inSearch = false) (hp : parents a = parents s)
    (hn : ¬ (xs = (parents s).map (labelNode w.vals) ∧ InOpen sd (signedWords (wordsOf w.vals w.sr raw).words sd) s))
    (hq : Q (siteQuery a xs)) :
    ∃ ch ∈ checks, ch.2.2.1 = siteQuery a xs ∧ ch.2.2.2 = h (siteQuery a xs) := by
  rcases H.known _ hq with ho | hm | ⟨ch,hm,he⟩
  · simp only [openAns,PkG.frame_siteQuery a xs (by rw [hp,hx]) hv hs] at ho
    split at ho
    · rename_i hcanon
      exact (hn ⟨by rw [← hp]; exact hcanon.1, by rw [InOpen,← hp]; exact hcanon.2.1⟩).elim
    · cases ho
  · obtain ⟨b,hb⟩ := Option.isSome_iff_exists.1 hm
    have := queryTag_of_hMsgFrameM hb
    rw [PkACD.queryTag_siteQuery] at this
    exact absurd this (by decide)
  · exact ⟨ch,hm,he,by rw [H.answered ch hm,he]⟩
theorem Trace.merge (H : Trace h w raw sd checks Q) (p : HTPos) {r o x : Nat} (hr : r < 14)
    (ho : o < nOwners p.U r) (hx : x < 2 ^ roundL r) (tp : Node × Node)
    (hq : ∀ q ∈ mergeQueries (Bind2.mergeSite p hr ho hx) tp, Q q)
    (hit : mergeEval h (Bind2.mergeSite p hr ho hx) tp = labelNode w.vals (.inr (Bind2.mergeSite p hr ho hx))) :
    Loss w raw checks ∨
      ([tp.1,tp.2] = (parents (Bind2.mergeSite p hr ho hx)).map (labelNode w.vals) ∧
        InOpen sd (signedWords (wordsOf w.vals w.sr raw).words sd) (Bind2.mergeSite p hr ho hx)) := by
  let s := Bind2.mergeSite p hr ho hx
  have len : [tp.1,tp.2].length = (parents s).length := rfl
  change ∀ q ∈ mergeQueries s tp, Q q at hq
  change mergeEval h s tp = labelNode w.vals (.inr s) at hit
  rcases hs : s.sources with _ | ⟨a,b⟩
  · have hv := (readSites_depth (s := s) (a := s) (by simp [Site.readSites,hs])).1
    refine H.static s _ len (hq _ (by simp [mergeQueries,Site.readSites,hs])) ?_ hv rfl
    have e : siteRed s (h (siteQuery s [tp.1,tp.2])) = labelNode w.vals (.inr s) := by
      simpa only [mergeEval,siteValue,hs] using hit
    exact e
  · by_cases ho : [tp.1,tp.2] = (parents s).map (labelNode w.vals) ∧ InOpen sd (signedWords (wordsOf w.vals w.sr raw).words sd) s
    · exact .inr ho
    obtain ⟨va,vb,_,ha,hb,_⟩ := Site.sources_ok hs
    have hh : a.inSearch = false ∧ b.inSearch = false := by
      unfold Site.sources at hs
      split at hs
      · cases hs; exact ⟨rfl,rfl⟩
      · cases hs
    obtain ⟨ca,ma,qa,ea⟩ := H.source s a _ len va hh.1 ha ho
      (hq _ (by simp [mergeQueries,Site.readSites,hs]))
    obtain ⟨cb,mb,qb,eb⟩ := H.source s b _ len vb hh.2 hb ho
      (hq _ (by simp [mergeQueries,Site.readSites,hs]))
    refine .inl (.inr ⟨s,a,b,tp,hs,ca,ma,cb,mb,qa,qb,?_⟩)
    rw [ea,eb]
    simpa only [mergeEval,siteValue,hs] using hit
theorem root_at (hT : TreesOk w.vals w.sr) :
    rootPair w.vals w.sr = ((hval w).nd 3 0 8 0,(hval w).nd 3 0 8 1) := by
  obtain ⟨q,e⟩ := Option.isSome_iff_exists.1 (top_found hT)
  have he := (pairA_none (v := w.vals) (f := w.sr topTree) up_top).symm.trans e
  simp only [rootPair,topPair,he,Option.map_some,Option.getD_some]
  dsimp only [hval]
  simp only [dif_pos (show 3 < 4 ∧ 0 < 2 ^ htTreeBits 3 from ⟨by decide,by decide⟩)]
  change nodesOf q = (_, _)
  have eq : pairA w.vals (w.sr (.ht ⟨3,by decide⟩ ⟨0,by decide⟩)) (.ht ⟨3,by decide⟩ ⟨0,by decide⟩) = some q := e
  dsimp only [ndOf]
  rw [eq]
  simp only [Option.map_some,Option.getD_some,valAt,sub_top q (show 8+1 = htHeight 3 by decide)]
  rfl
end
section
variable {w : Plant} {h : Hash} {sd : List PairedVerify.Item} {sw : Words} {Q : Query → Prop}
proof_archive 6806 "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"
end
section
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop}
theorem ht_hit {l : Nat} (hl : l < 4) (p : HTPos) {y : BitVec 256}
    (hit : leafNodeOf l y = (hval w).nd l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l))) :
    ∃ node, w.selected (tAt p hl) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l)) = some node ∧
      merkleNodeOf y = node.val := by
  rw [nd_at w p hl] at hit
  let lf := p.leafAt l
  let t := tAt p hl
  change merkleNodeOf y = ((pairA w.vals (w.sr t) t).map fun q =>
    valAt (htHeight l) q (shallow l lf) (leafIdx l lf)).getD (BitVec.allOnes 129) at hit
  cases e : pairA w.vals (w.sr t) t with
  | none => rw [e] at hit; exact (never y hit).elim
  | some q =>
    obtain ⟨hi,he⟩ := leafIdx_top l hl lf (Red.leafAt_lt p hl)
    have hh : 1 < htHeight l := (PkG.ht_sizes ⟨l,hl⟩).2.2.1
    rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_succ'] at hi
    have hl' : shallow l lf = 0 → leafIdx l lf < htDeep l := by
      unfold shallow leafIdx; split <;> omega
    obtain ⟨node,hnode,_⟩ := ht_sub (l := ⟨l,hl⟩) (fitsPair_good (PkF.pair_good w t e))
      (lvls l lf+1) (shallow l lf) (leafIdx l lf) (by dsimp only; omega) hi hl'
    refine ⟨node,?_,?_⟩
    · change (pairA w.vals (w.sr t) t).bind _ = some node
      rw [e]; exact hnode
    · simpa only [e,Option.map_some,Option.getD_some,valAt,hnode] using hit
open S2795.Scheme (evalWithAnswerFn_hQuery)
proof_archive 6321 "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"
end
proof_archive 624 "bVK7asNAEOz9FVNKIARJaXBh3CTgYAtMVJ+l1QPbknKrWBgTSBVc5yfS5CvyKf6S7F5kxYFUYvZm5mbnlFKGuKwqsjw3HcZY2rrBeDICzqdXHN1oa6r2BUfrCLPWrsxaYGMcPXPIa3aCHjgX5MNbGybBd4YLPxAvYEstCjFGo26Uogs3dIDXha1ZQ7zEQC7wodJBEauiq23Ki0wUe7Nl+bBVqiN5mpJTcIcnmAB1Q9W0EpIyhoMJuN4RDM5v75JCB8ZX4DxWlogXmz/+SlRrTyzGmJfcYmlKS+kj2TI7hPct7WTPpKBkwxfGTJFMIxlEz2QPzkYb7UtwaXMxPkm0ANNtuaepbpmHTc2/iRwvKRzx54rgWpsU4U0w+Ijs9KGz2/BGNy3zitJYO0Mcuu6c4Hpfk5DUMHTUbxG5uF+fmNd8abA/ukj7X0XEXiFlQd5L9B538jzefzdLPCmEEzmPfUSjbw=="
open S2795.Red (asked asked_bind asked_pure asked_hQuery)
open S2795.Scheme (evalWithAnswerFn_hQuery)
open S2769.Signer (Alone Fit entryLog finishAt)
/- Every examined entry in a successful execution belongs to the log
of a selected subtree. Matching the selected endpoint identifies the
input, even if the answer was read before, or in the batch phase. -/
namespace Log
open PkF (All Below)
variable {w : Plant} {t : STree} {c : Ctx} {q : Query}
proof_archive 7108 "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"
end Log
namespace Log
open PkF (All Below)
variable {w : Plant} {t : STree} {q : Query} {p : VT × VT} {c : Ctx}
proof_archive 4090 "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"
end Log
proof_archive 952 "lVO9btswEN77FDfKCStU7hLY9ZAlU5EaSDMVLkGJJ5GIRBIiFTkNMnXpW2Rtn6B7HsVP0qNsqQmSFi2n++N9991HBoW2xQaqTrSSuxY9mgC3PSxgXQsT7uDWRdv68ztIVEn2me2MhB6StAwe3GwGiQUJGnyg7LkIs1dAJ1GWXAvvwFl/CS69FjWVKklRSdG30dHkaHLmnxN5nFGrxXB39+0rbBn06TDWaQAHE8QKvG0QtrBYQX5D5TYPQhvY3X93QrdMud39j5j84IK2JtX+guq5LkuOW+2DTxsHqqSLSlwjqCLWEhNe2MbVGBCSLobi1O9tNQ2e30BnSlvLMbME6luJA9tSB78mfF5ZKyFZX52lbnJ74KBoU1Ta9vBp2OzIje09H0Q72tq4bopjjUVAyQplSZtT4scOzHJtJI/LYBcfW8RUoa5U2BCINgFbGpsXwqMHSaGHn48WJVjOCtYwPKxKFWnnILmK9nzPdc9tMCUWWiLZpNIbUunIHus960iGBE99l/Mv2FqGmyXgVhQhonDWljUh/A969lf07Bm6V7aH+etslcFU+69TmKcz1NTpMTbhzf/IlmQpGb6ghK7MZWzFBxE9Cc+HroUSpkI4ie3owZ8c/f4VyzE5JEAEUHp8XJsB+TmZXw=="
namespace Log
variable {w : Plant} {p : PosN} {q : Query}
proof_archive 2235 "vVXNbtw2EL7nKeZSVLJlNSv7ELjdAmmAIIc2zqFND0EiUCJ3yUoiZZGydmsH6DFvkWPaJ+i9j+In6UdKq7XdtOiPUe9qTQ45M998M5rRRpemaXvHiloQFytitdFrigY6pRc10y6mqPVrY59jaYiTIusgec782cavDBcxnS4fEIkLVn+vnHys7SC6pxqGUitYV8pnzEqK0pWz1MZQxOKJZEp/Q20KJXpIo+2H3vomfuCkMJ1oSGjeGqUdXVY4DW7f0qV3+/LbtxTJCquKvqDjGO4JAn9JQZC9iVpjv/varEcPh8dHlXcsva5HVYvSCT5jIm9/SdY0Av7pNJirhQOq0yVlR9UsaILgTcQPF6PTIV33rOOPHbUUqc+aGDqR+gT/o5K1CInHs+UQ7PW7D0Hx+t1PdJ6ADKWVldD/U7pKtzlbwRG07Q25x3wepwtaBns0pW/4CyBR6Wn3OYPBj/uDSZ9PKrawCu5FB7d5yayw5Gn47VfqBnqFVKS2L/IfRWeS1gw54zzxwqbHbdM0r4k5kipAK422rutLZ7qwhw2xYaWjF9XTFEnOhVpLJ0fgj2IP2/96c1xd5LXLzcr/wjZMxlO4NN5oDMcZuIiKLaq4VCjIOGw8TivNQI8Ogt1DmEUuFGIj5GPNXn8+wpCb+DauVa8pp+WXAeCYoBAphPNnz0XwcbfekJY7smz2+98JO0fNITUjYyeBsZP7ZOzkINgFYyf/G2PZHxhb3GbM9mX56T+iSbJ6NXKUBY6y++QoOwh2wVF2jxztel8nrKkvBF3yqcs+YXXtm57f8/Ss8u2swPor02uOt57vmqCE8JlyXse3gFtvOU/R09LzmIZdlxtSpTEDppMKz9wJI57qhKcMT7HvCaZw6CF0/f7nTSLx7a/f/+IPZYFD1rb1lmR/655LqkQlOmFJMd3lOB9biqMBIwPbK5IO3ARMe9VtIvEVOxfy5nG3qr3wrHXK6NQjRig/gIBtardNk7qOaTtnYcqJCK5Cq9t5s6ppyWjgfjXRNtbY6My2tXI39r6ChWaNyBXJaiqaPWCxTsRqgjuPLwwqydNFmgHNpOGrKMzY3fhIxpo6ijBt/MSo9rU/V+audNE6chRoImUyRd+wNvcMBORiPWmMMUeY7Hk80RHdpUus478T10cT8S9TQdQwV0qEOOXe/11hQl3RAk/mX5EQ+XyUHx574ZzD3wE="
end Log
structure Clean (h : Hash) (w : Plant) (raw : CtrTab) (sd : List PairedVerify.Item)
    (checks : List Check) (Q : Query → Prop) : Prop extends Trace h w raw sd checks Q where
  agree : ∀ ds ws q a, openAns w raw ds ws q = some a → h q = a
  safe : ¬ Loss w raw checks
  alive : ∀ g ∈ sd, AliveAt (wordsOf w.vals w.sr raw) g.pos
  prior : ∀ ch ∈ checks, (∀ g ∈ ch.1, g ∈ sd) ∧ ch.2.1 = signedWords (wordsOf w.vals w.sr raw).words ch.1
namespace Clean
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop} (H : Clean h w raw sd checks Q)
local notation "W" => wordsOf w.vals w.sr raw
local notation "sw" => signedWords (CWords.words W) sd
include H
theorem forced {q : Query} (hq : Q q) (ht : queryTag q ≠ TAG_H_MSG)
    (hit : ∀ ds ws, queryBad (W).words ds ws q (h q) w) :
    openAns w raw sd sw q = some (h q) := by
  rcases H.known _ hq with ho | hm | ⟨ch,hc,e⟩
  · obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp ho
    exact ha.trans (congrArg some (H.agree _ _ _ _ ha).symm)
  · obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp hm
    exact (ht (queryTag_of_hMsgFrameM e)).elim
  · refine (H.safe (.inl (.inl ⟨ch,hc,?_⟩))).elim
    rw [Check.bad,H.answered ch hc,e]
    exact hit _ _
omit H in
theorem memo_eq {t : STree} {q : Query} {v : Prop} {y : BitVec 256}
    (ho : openRead w t q v = some y) :
    q ∈ callsOf w.vals (w.sr t) t ∧ v ∧ w.searchHash t q = y := by
  simp only [openRead,Plant.readAt] at ho
  split_ifs at ho with hv hm
  refine ⟨hm,hv,?_⟩
  rw [Plant.searchHash,Memo.oracle,Memo.answer,Memo.callsOf_fresh hm]
  exact Option.some.inj ho
proof_archive 1117 "jVPBjtMwEL3vV8yxkSxLXIuKBIhlD4iCOFZV5MSTtdXETmJ3kwg4celf7BGQuHPfT+mXMHZCSculkax4xvPezDyPvULbYgXGSoTPEpbwnnavRVl+hYUKtuTrXUL7hvYfyWqCoT1Zd9qHYJDkGA+6BJY3QF/Htan3nrxh7WhpWIGzFcJCcsMkF7SyBI6H7xHw9AveiLYcIqGT4Dqi7cJxYKb/AXIqyq0L4n4QpYNFx10bEiQxy3IF2UBUSjwgKBvsO17YNkcJVPsiG6DtYPNh95Z7cZ+GfrfPJeZaYgLF3oB00DlYvRhpAJyuarCmHGDT7LEdXgnJArpoRYURD2r0hP1t9Dbk2kY09iL3QCq0QGLdnNHZGs1L465jA+GpHSKwmRfawPHxh6qYMgyb4+PP0GaFlU2xGaPG9gu6nVu7N0HCuThzFs92TDPDBMsmIhkjRgZHDMfDN+gZ6e2wxNyTkB52cLrIfkYLdDsOHQV02qvJ9QWUD4KOWlDKlJEWPFfWOkxdjTl/RqlP0YUP+k/mmWLTpI1iRDmnkLqkSbxwPv2edUkpkaVTg+vaa2t4JWrSKw1NpLooOKWZ4+ci9Uz1l/BMG/kfHmfwU78B/a/BWNk1Wpynn5Ird3FWM1VfVVo/G8gpTrtPU0SKvXbeUWD7l3Qs41ToO3vPW3S2DGNBTz3YWZwtsmjSVJVMr0vABpttEoZTVYHlDw=="
end Clean
namespace Clean
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop} (H : Clean h w raw sd checks Q)
local notation "W" => wordsOf w.vals w.sr raw
local notation "sw" => signedWords (CWords.words W) sd
include H
proof_archive 1739 "nVVNj+NEEL3Pr6ijvbRaOyMuzBCkMCuU0yaIFZdVZLXjdrpxu+2120lGwBWtOPEPVuIC/K38El617c2gHcQIR0q6q+vj1XvVTjC66XRNJlDS0i2t3myaPqUfHVVksX+tws+UGIeloy/p85QSRTkfNIVOrwhPYjz2SVgGasm4VK5Uz6eUVJ9dp2Rnr3fw+paSo+306jWyJSa86bTGqpVeBXii5ktC+nQOsQExte4qpznjuoTtmRloEXNwloNydEylL54KmUHSbfRXtPiviIqSmxcIOL//I4bkzw3hQrcLyh8Q5nSgwLuZtslWTNTeK+f4+PzhzyAAUVjxUiiRnz/8BU+jDpoM+xZyXU1+xovvuKz096rN2qanTJSDp4wWX1FXusehOoa+A/JnkMn5N9Xy/pU0IVN9RYaT4oN03ZHenn/5DRm3pAJBZIg22X2RwXSM7Y2n0PP86+9PHcO2M8rv9SdyA2bKDCetst2SjhJM9xgC2XcElCGVtWqJGz2h0agIPMAqGlppu8dkuxRns9Byr8MrSr624Xu9k6B57XVP1zdfpBNEhqJ62JikfykK2oKB40/kG68jwehIz13ekT6pHSB4fdAdqIItldrZOsb0Ta1j5hlwkwdlPYt4EoM4iFqYE+Ri4kH50FIyD4MThoXE3JY29BvkyPZNU1Cyqb6R7cftERD1dI1wBeKIVAiyvMDsGi+v+esGP0n+ME4FV2PTzR0Vva1barx74I5e3BEQ79WYb5ygHuSADu30LugC5SZ+IVVsL5GAfaKBDlRfxp4fZmrjlA8fo8XONL32S6G3M3PmFL0vMN5qsW6DbTzLnXGJec96joaoO6jbXpSc4Q4MIVlJzy8m3BwMKtjMhOkFHJlReR3dpyk8SuvbITzRV7yG46wMV//sJ4ZwyglZbjHjHLV95H7RGndSjPcy3rCuKaQ+hcyWpazbWbreNEdKBh5AceDveBkihLJrato1ft8tu/0Y3+P9k0zVuTAg/YDC0yRcShslTD4V7oc82xnrivgPsIiDmX46MzOgA29PsNe8gLbjbA5YdLw4zNM1Kjj4skFqX6zLx/sQX3xgRf9/nbkHoZhi7crt1d8="
omit H in
proof_archive 1031 "lVLNjtMwEL7zFHMjoaGQitPuFsSJclmtYG+oRG7i1A5OHMVOuwVxReK2b7CXPSxPwJ1H6ZPw2XWbsqyESBp1PD/f+PtmrOC64zV1urecopZOaHZ5oU1MXxTsc2a/UiScqeiMXsQUVTs3LOHMirbfb0mtlEFG1I4VZ+VrSyqO6eQR4Yksji0JFY9nzJzrAm2MYErp9b2KUTVKAevOb4ure8Fnk4+RiwN2SosNoBWHv3THIQ1uvbBMNrS9uRMyEXx788OlBNDM6hbAIITK6B0vQmWmwh0BINiKkxDgloKysDMulwLYDia6+PRmLGxm5GduXA+VCIUW8XiCN0V1Lliz5H/Kgl7MkqiGcPT+suMcSEcYlD2okCr/0kWVBzUA2a3pww4uVM/hLIysW9KNckp1vJQNd60WG9I1X7LkVYYfmiL666eHwEzHhVxBiUyWpfure4wAFa020sqVtJs42X67xnmdmT7PH889LenH/P8QrCgSX0pkBKgeKf30IQFG5CnTdJB1NKE9o7mH4lcsD1cCrcUmy5nBoPymHiMCrMKXAiz1hcgOi9OVyq/1lJ7vVm2HH27ql+Ofi4A35A9zcFpZIU0IdI7q3j7MR1SHsbinb0qtisPN90t0FApLsdexVdJpb1zqEzo7fUmN7uqs6Wt/GJiAr+KlPQ2u3w=="
omit H in
theorem f_node {u : PosN} (hf : Found w (.fts u)) (k i : Nat) (hk : k < posULog u.val) :
    ∃ x, w.selected (.fts u) (k+3) i = some x := by
  obtain ⟨pair,hp⟩ := Option.isSome_iff_exists.mp hf
  have hc := fts_complete (u := posULog u.val) (by unfold posULog; omega)
    (fitsPair_good (PkF.pair_good w (.fts u) hp))
  obtain ⟨x,e,_⟩ := hc.node (posULog u.val-1-k) (k+3) i (by omega)
  refine ⟨x,?_⟩
  rw [Plant.selected,chosenA,hp,Option.bind_some,STree.height]
  exact e
omit H in
proof_archive 565 "bVDLTsMwELzzFXO0RZQDCA4VvSBUcUAtErSXqorcdlNbeThK3CZV1RMX/qJH4Au48yn9EtahQCWIZMWznt2dGafJlpRBTe2KsCnQwe3jva222CQwjPrK8X3Nt2vjRjTD2cXlFkInXElwhSJc3tmFPAF/QhvH5YzKJKW+ndMgxhpdrq9UilqGrmR+rhx3GolO29Szy3yOGiKMXQVR2KpnchRSYv/8wucJTYA6rCilmaP5PzyRnJ5LFttFZTNC4xvb0fgrpQm9lE4X0zVTyhpjV0bKBa4kGql0AhbHLvitKlJ28wtrVfDv4x3UqJmDyGlFJc/kZxlSajI/j3KVUWSgY0ZacaTaJ8Jih5zSkepWRveQntfzYBb5MDwQI59RxCPs1Cnm73evTaCr/e7NU+MoZ0MQSw9+JkLUHteSl/t8IaZrNqgw1m4iD2Z1FQwKZ2weZqqIfFzfeEHupi0cRfDllJfrOPD7Ay6zhpNP"
proof_archive 1207 "hVRNjtowFN5zirdrXExUBlaodNGREIu2M1VnukE0coKDrZg4OM4AF6i6nBvMsq00p5ijcJK+FzKBSnSKInDs773vx094Ja2TK6iKQjoIChjB9ObalgyCDDS+fRIe1wJiWtuFxBeV4Trr9uEtFGH1wS5ZB/ATKMJr3L34FhwOev1exqhijSefIdhoJ98vy4/SZUZicS48EA22Z20Tj9hVjSC+qxT3/lMJY8TcCQMbFnrXnAaokIFmMKobi7OgDIKL14jZ//iJDv+NoFajMcQ77GWkB09vX26clGHqS8zNlhOdQ8Ga86RJ61IYQ9D9wy/Ps+6Qa/6GCx7vH34jUok7CYr8Yv0t5nXSKCQh4ybgmk0v89uwAUYkLWpbqPpChnQh5xt1YXDQD3Yll6It1K9OruxsaXfQwySH7OgfwG0EzEplN/ByTauf5qAln7fslFISXmVNQvgoxVETpsMP4eaXooiwN0Q8rXKIYPwOXGpO45N1kzVyvTAjxIB1HdIOs/33e6ybA57jZOLE4b6NvUADpCHlW67w2SENFYrYElHWIKlDbR4HrDtAXkq+NVc33R7V0eRPtadhwKnAUUatDDYnaZZ6VYDNzQ5mDZAn3HOdRrnEZGuqp8fmfgctE5vX1XIrEk+yj5pb8opYgmmYEzmmTWblmoX9v/wa7rgyXOG34CpuTF9nkzBR2iyczOm/YEQ+B4xmTVVYX+WpNQuY2Cpf1J5T3FyceEkOURhQrgnNu0h4/vwt5Vdh2l90S9eM2R9XtShy2Xp8Ftj5Aw=="
end Clean
proof_archive 2105 "pZXdbtRGFMfveYpzU2Gr1ohdUgSUIKUpUSMiEokmvUDBmvWM16N4Z1x7Nl4LcQ9PAXdtJe6551HyJPyP13Z2s0pIVK32Y2bO1/+cn2d9pl2pZ2T1uS7jJJPGUtDQU/rN+BOd0PiXRyFW7cErp/RhSg1dfPzcnQuZ54dWVzQaP6Gn25TOLWW0/ZwmzT2iTJ5rykZ8kDg7LXfKae/n3SvpKRuMxmwUNEIvfCkTf1BN7tMDRB2FwlQHfrB7iGKumI3Gj+nRVtiF/In+2I936NnyC0GxKWZOxbmnmIJJQ0onRulwCLmFkJ0P1LLLYASbsqY3K+qjNQGxS/F5Za9rSTRk1n/DjvNzdjfTUxmeEqsfIX67vue7MRSlOZdex5nx9K5GYUe5tP49vSu4yD+PXIXfjhQZqjy2kAIb6/N6j6hEQeaw6yCqEMchlgpLheVDXhgsDAt+G6ifR2HYuRi/MWtMJTuXOdWh0AqxLAp/QH0JYKN13XNzq6imQKS+oqBw1R5AKsKQLj78Q7WYzmWpdvzKyRACGSo0gYK1vOFyDt0AtIrRZq2m+kTmkUljhKGLT/+WaR5l6uLTf8t+GuakKnLIuFzWssDXt6+kFyCGglXSGzaCsNzMOJO2cqZjQ1nKg5l4NkGWRZQtkIMranXERakrbRGr5r0aDS34x6W2LB3kLTuLwZe1pDevzdQeCxgex2jkKSwVSuhUZovosPDGWTHV/veYu7Kia1k+yslS1CPAv0Wnh+eq7SEsRdXMZiHK3WDKnd0BqYpxOTDYOZKm1OpElyZtxL7XM5wu2A6T6lFLsb4WgXX4Og+OcCssFr3HGTx2kfMvcWJ0LV4Ahpet4/GKuwCqLd8IAAlXDzbBfXF4NgDOHsWKDS0GCOc2dbnqNPJImBD0vvLlPPGuXBJ2K1T7vXaMp78SDpbeQNJO9XUa2ydvRVq3jocXV3XWampJ6xmL2KGFrbPosTCWbzjrb8HF7aCQNPnfWIxuxiJIJA9IhT0dsncc3+QYGNxxm86T3tnC+dsX2u86sk5Ol5rV4f1jbi7TyPbyu87yalFo3jZCA5WVBxYt5BtiRMFuLqvKJDIXk2bXWTz+yiR8WVz+50JHIIzN20siAlegLQwjrncz5PguIcv1kHy7fAc="
namespace Clean
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop} (H : Clean h w raw sd checks Q)
local notation "W" => wordsOf w.vals w.sr raw
local notation "sw" => signedWords (CWords.words W) sd
include H
proof_archive 4609 "1VbLbttGFN33K+4mCGlPWZHSooirFm3QwAWCOG3sVeAQQ3KkGZicoUnKiv0BRZfddZll2+/on/hLei8fI1GSJVcWUMSWaJJz349zXElhCpGBmWtRgJPDCzg9f2tKFxyD9294hXc8oluTCPjnj/ovvpN0bOAbyL0L9wvAH0de46ufwZmrQvxiTPUGzzSvUGoAPPJ8ugRuJ6wqlM5EcZUKMnk2wXc7dWGMUjc8hbnrVUUrMwDjwova7LnJz66sCJQJ5HQMlMEYolsUSkUFd/SUm/KV0pC37+I2x5c8Ten4/tNf3qQq4Y4NmWEDRlHQJbj/9DeqSH4jQA5QaUBFMOXFazOFO488165gpicmTbqjEzCZmHKraZ539cPznl4x5/D+nZrqC4/OQkzx0qpRlLGHOTYR4gc1Ysn1VMBwLZBjGLZ+WV2ehSx5Dj44PfHj4ZdD96Txj433eJKE5SwKY65jkV5i3uzdeSGEp1/yPERVCNlkpiGE8bdQTNKmMCaqOJYVI5MT9pFJ/Ag8oYB5ZDAHZ1GbetS82aI8LuBc9I3MmNRMZq2JU0/THDoJPcQuFQTHDuUWnmytSqzV3FM6n1XgNL10sUgGh6hEb+AsNdUle3LWc52ygsmUSbxyJqM2grdXr7xYqjQphAanbgRqU1JdBqWNwKdThzSETkLJ0wmOHo00tZ9UEhErWieZ0jxzXYITGz0tvi+mTYySe+VtlrnWZLDZpL9usnjIZGRNio88rkBp0tBVaK5ATvpGfPJITZbUZNm0JMN1CPFXlkxSwasWROpoVjBELVAEOhhZhQ9CA3xUNJMbsOSHaVmDj912zFYBmutjCU620itQskV1GUpEsiQxQIlBByg/boQTH5zgSGHcMacXvosm73/7c6v0sb8s/xQ8ClhwZI4VYRKLlgd+T0xRpFab3AwKzXLUwQJagvelNHNYk4LxyjsfuqVguZkjlMTx88vaSAtC1iccLYW8ipTbIC/YBnmY2CMxq3aUqBv05NRBuV9ROqatXi+ezCQLsWckpjaJies67Gs83zqIS6Vtc9ok7tiwXBon692tTYwhtL3BLBiGSHWmx/tff8dQLgGt4EqtgetkAc55oW54JUJaJtzOHgqoVrNpSLNup6qqQ4xp2TBRF+bruZzllTLay3DsVYIr6ZUVL3C2vQpb12ZBmxjWAQqbxUIvVEmIDWsyECctZNWiu0ii4Qa5HPpGSrCRLBMDi55ECf46JdjNCY4W/kZ4g+Bgx6fJM0X0bjU6IuZlaeLmtHiAX65nWFv8L474oMGnjhO6MPZkmVXDBGWrph/BNjzP09udbIOCSleFwZGzOlJTNcREaWEJCDtEBPRd2KxwO3A/tdYJfe9W1wYLv9icZnXwWxeaL21OR2dd2k9jtNGjGC3Yn9GCnYzm72a0oM9owXZGC1YZLXgao/lsdHhGGz3MaP6jGM1fY7Sgz2i4l4z2M5ulYWyyDKvyoafg9uiuC2i0N935h6e7UbMgox1014g9G+1Nd8F/o7surBqdrffPmO78rob/O93ZSA5Id4PtdGf9fX1AuhNqKit5eLZbsfsZkV1vaYjs7N48THb/Ag=="
omit H in
theorem eighth_label {X : Words} {p : HTPos} {o i : Nat} (ho : o < nOwners (posU (posFin p).val) 0) (hi : i < 2 ^ (3 + 1))
    {a : Node} {u : Label}
    (hu : u = edgeEnd (posFin p) 0 ⟨o,ho⟩ ⟨3,by decide⟩ ⟨i,hi⟩)
    (ha : Disclosed sd X u) (ea : a = labelNode w.vals u) :
    EOk (hval w) sd p 0 o 3 i (cap 0 3) a := by
  subst u
  exact @eok_end w sd X p 0 o 3 i (by decide) (by decide) ho (by decide) hi a ea ha
omit H in
theorem owner_lt (u j : Nat) (hj : j < 8*u) : j/8 < nOwners u 0 := Nat.div_lt_of_lt_mul hj
omit H in
theorem eighth_split (z : PosN) (j : Nat) (hj : j < 8*posU z.val)
    (ho : j/8 < nOwners (posU z.val) 0) (hi : 2*(j%8) < 16) (hi2 : 2*(j%8)+1 < 16) :
    STree.eighth z j hj =
      (edgeEnd z 0 ⟨j/8,ho⟩ ⟨3,by decide⟩ ⟨2*(j%8),hi⟩,
       edgeEnd z 0 ⟨j/8,ho⟩ ⟨3,by decide⟩ ⟨2*(j%8)+1,hi2⟩) := rfl
omit H in
proof_archive 800 "jVJLTuNAEN1zirdBcgdkwNlECCSQALFAgAQIVkTtuEjbGLdxOwSE2HMDllnCnGNukpPw2jEz/CSwN6Wu96l+1bURW8kVJB2a2vSlSBzuz7CKU1sl7gFByXr3+NA6hfuM9b6ueWp8mWENvU5p3Qlh1u2kBUoV3uhczYFfoBF7gk1EIRix3NOx5Pj7NCtalFyzM8I6jo4rkXA2yDtB2pisxRpN7FbqBrl1ksAlOMMoXKG8ib/rRG8enqfpkXtjPxHGflDXssWz4+/7kcJqo7J9cEkfnmKsvEGJZQTZUk+hiyDqBNl8T1FroH2jq+g3fXz+NXNh5T2X86wjviPb6BuBsT7upR4DLw7GhVSuCehL7iSTZz2in9fo8zfZP5GUIhE6aPwoFeEcQRcLoHVjB3slQ/0fH30gEPczSfyhXId1pQsO2T4rV+bp2zj+MhyF6n45cqsHNaaTl40W2mwA49kGyzamfkvSfl+MyRbDarMa4rCySXjhavCF8W2IXmzy/o1WxIy53M9irkgasRgSTyd/5l4B"
omit H in
proof_archive 469 "bZCxTsMwEIb3PsU/JsiygAlVdGBhQm0kYEIochqnTojtkDgkTdWdN2DsCDwHb9In4dwGCSE8/b77v/9O55S0tdQobRfLZ2wGTBHZZr7FpoChz1w40gKJ1zaV9GlJ3ohElvh6O4rtBPQClVOnwCUuTirb3GPgL6IMqe6J4PaulpJnrsEQ8txULalTss/QWC3RhmOIInN3NCAY/b+NgWGCJWGI6QEQVC/9En47Amlkg5afYf/6Tlv/2zzHdIZkTbxNnMgN9ruPnqmeyX6/+/TNReVya3iSm5TuEvvBcZ5lXFdQ6g9XMM3qrGTxyEZP15zuiQ4DYtBRVE9E3eFBi1QuMqZaNuZrUR2yHyEcpLfJXiwdotqmXPbuZ2awtGZVX9WrY6cxKYIxwuN0rYLIMOTNWuvJNw=="
proof_archive 1720 "pVTNbtNAEL7zFHNB2O1iSsqhaikXBOoBtSDoCbXW2t5kV8S7iXddQx4AceQNOAKv1Sfhm7XjuALBgSiJ9uebmW9mvtmglWtUTcosdNCUrOiYzt69dj6lxJEhi/25DNhJKnjtKoWNdlg7ekqr7JK3BluD7VF6j/BJNNtZHNTnzpaKnjBojbM3lHSmUS9iuHOYWxmoD4QA6dbcBGBLLY3lgBdzHP3DkE6BuZFL6tJMVcP9ARAzYA5SOo6eX1x8GGHkAYuQQ0pmewYUS8kHhylc3n75/lf0/uMpvmB8jGCnRBo7IXp8SsUnYJYq0IZ3K+dfGiCGs3Io73O5XPL17bcf2Tx42ogDcbTn9o2wQori9ttPGGh5o0i7B9s2OH9Jm4zDxjDUdJLevzULe5nxXQ4SV6OZYbPokltGe7+bu1ot5IjvJvDZdcLoV27RG+wfPuTqDkHpPcSS+bbIN6pxYuW6XFaV4MO6Xealq2tU7/qOh/TqhNRHWQYmNtSiZY9v3zVKZYMyN5RECumA6pm1LJMsZMauWpSqzD7gZ9ACjwx6L5WZ54jH5WzmSwHraQXL6AB97guOL3Nl8vky5L4tS8qF7mAitBXz1pKm02fbZHV7ReiuPqFSeuVJT1yrdXS9Bpm/CHdUBbHc7UL9AZwMmT86Ssf1fax7B6eUR3Pm47XraETjyo3NFNO7+3xnxjtWBpvffv4K2n1Ka9Q54NwVAVPItdFzoRUSjNJtzI0MKudBxVuQwFOlSsNvA96C3rIvcD/KZyawtKFxDDKKklL3e+YXq2CczWoMlakw7pkPsgncXwzZwJznPI8E1Zj1zi43VY4e9RmoUVbqbh4erVRC10MuZ5llapACJz3lDlXQK9ddrJTl8fdd5LIV2Y5/8QnKtqGRpIt4MMS1Ksard7rRBels1qtkwkgKXQxsELSFrnf1A4eu1zcl/XuQ7sqxVXoSn4Y4h9rf8a2kUFvfS4yjWsf5x+RoPUpV820/aLmylUfx+QSvXoK8sfJVitePDVlyLWGSYMrpKEmquPd/8uN2KT04aWwug9CaRdnXkbPQ2WOBv5lAZC7fLw=="
end Clean
namespace Log
variable {w : Plant} {p : PosN} {o d i : Nat} {g : GuardRead}
theorem next (w : Plant) (p : PosN) (o d i s : Nat) (x : Node) :
    along w p o d i (s+1) x = chainNodeOf (w.searchHash (.fts p)
      (wireBgsGuard p.val 0 o d i s (along w p o d i s x))) := by
  let h := w.searchHash (.fts p)
  suffices hh : ∀ (m y), evalWithAnswerFn h (ftsChainM p.val 0 o d i m (s+1) y) =
      chainNodeOf (h (wireBgsGuard p.val 0 o d i (m+s) (evalWithAnswerFn h
        (ftsChainM p.val 0 o d i m s y)))) by
    have he := hh 0 x
    rw [Nat.zero_add] at he
    exact he
  induction s with
  | zero => intro m y; rfl
  | succ s ih =>
    intro m y
    rw [ftsChainM,evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,ih,ftsChainM,
      evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,show m+1+s = m+(s+1) by omega]
/-- Every evaluated guard address comes from a prefix of one logged
entry. Physical aliases keep the same predecessor and step. -/
theorem prefix_read (ho : o < posU p.val) (hd : d < 3) (hi : i < 2^(d+1)) (x : Node) :
    ∀ n k, k+n ≤ cap 0 d → g.q ∈ asked (w.searchHash (.fts p))
      (ftsChainM p.val 0 o d i k n (along w p o d i k x)) →
    ∃ (s : Nat) (hs : s < cap 0 d),
      g = ⟨p,⟨o,ho⟩,⟨d,hd⟩,⟨i,hi⟩,⟨s,hs⟩,along w p o d i s x⟩
  | 0,_,_,hm => by rw [ftsChainM,asked_pure] at hm; cases hm
  | n+1,k,hn,hm => by
    rw [ftsChainM,asked_bind,asked_hQuery,evalWithAnswerFn_hQuery,
      List.mem_append,List.mem_singleton] at hm
    rcases hm with he | hm
    · exact ⟨k,by omega, GuardRead.q_inj he⟩
    · apply prefix_read ho hd hi x n (k+1) (by omega)
      rw [next]
      exact hm
proof_archive 3545 "lVbNcts2EL77KfZIxgxrO7e4bifJTNJD2mSa5pRxORAJEbBIkCEgS4qbaya5dfoC6aGH9gl676P4SfotSJCSrSStLVEEFlh8+/ctnJJNJ2uyy/lcrzP5mq7WtKH79ENTyLd0ZflVuLcUKX61dP3hD8pFS0dUxAeEv0hJCETVmJJW1FJDBWksXNPZntlNTPf9tpuiKCjdu3GSAtsZzTbQUUojO1HpNzIAwkZDwtEdSLUplrnTjSGTELAvrYZGmJJWMpuEK+0UVv9CM2ElnX1Dci1yR0r6SbvMc6jMSCuWdSt6ZeTaJf6h1flBIef0vJOFzKW1TUfRCr54XgnjYopKvD9Ziq74UQogh6BrWsCH6ko6sk7yiFZpyYseOCrTtrF4NitYll6KCu/F8Kv5Fzv9rqhMreOJw+MYRtumlnCREtpw2J7NgSO1UnS5+k5YRVE6d7bXHuPndRzT9bvffBi8uqAtqCrT9YEbEqPtJCdGLVwORaqBGQ19TVD1klreBENVgdkCs/d4oDHQGJz8HBXAF7JkjunHzdIUCGsPqAWOaD3kWli2xHjyyO34B2s/kz+TdQRV1onOjSdSdHK34GcP7k5zqEed64ChBga4ia7fvydhF7LY608PHy+P2O/f984Agh7O0Q6gkPTbqbKickzlZuagg64//mkTZZNuXl1//Iulg/c7JJDPLWRLTAgCPA4/r5GZOGi2IcAvBST1jjKRKDEo8g7NoM5Kg/SejzCDMmxEAplS0rOWKyOtAV/3ln/Rg6MLBZefElDGtTJpynSRzZfmfBRbXSNyptrQK11M09q4DoC0m+DsSQb7f9K+HaK60p18WFpfkDeCZW+nk+WowS4G5tGwPdfvfiVf+r7CAy44OdmylFGdT/uUuJTEFHm2xbHgo8iqZnWb57xpYh8Desna2zLvmjqEiY9Ltbng4+LxPMXnoZY4Nxj5FwGfDsSX49TuQVf2zlW+LD8ZCAuc2eCbGycoaEQajzRSNWUpi8zL6WpBF6DVobNcCZqFhvN5rlD5sO6RqKr02YJzvJcmi+QiMYlIZsj3UMas9eGg5fMrtwse9dFtnjblp2s+d2vk2opTyG7Nw6iBdKLoxU+dlIMkBYVQbzEsjftGsJ8HuC1s28iC/cgHrwewyVMNCq9lnYm2laaYxtz2oLYZaq8eU8QEmz/8Tjl+A4ZQhNK/+7UQPV88SQ1QPe5ELTNkcO7FoSp8MrO2M4rGANWLiTQm+7HI569MIlbaE5NomWLKOD32MJ3S1uvP0ZVtGPa4vbdUnYLKmupSZpWcwy4zyhewa8G9aMuivnstQrfn1n6E7zG+J9zYEQxdyEGSHd6bLgKPEWOZykrXFHmfmsZl7FejK2CJh6AVfNjJ3cUwrP2wJ8gR2Ngke2C0NPOmKqg47dl7XHeBdRd9/+Quy6no6erw3t1F7I3P0+P0ZFzPLfniq3qnKW/ZziHy4bmlDMECwMOd+T3AkrZZZaIYWLrP8d45fJsq9GVWuayZ87NeVv0KdsKaQXyZnTn52Enc6YzcvW/0zSnic+qmwAlwTE+cRzC33gJbn7J92ulL7TaoMVDImr7N8IHqf/4OjaWP8dQhLxOFz3Jokmp2Q6y4lABrkGPUNpr754LDpC6nElHYMFBuhA3eqNR1woAhbjI1bsyp3dT1IOdD4uGaNFKtNu3S7ZZPaHieAobOZHZDjM6MZYt9QQyxQiAz+HJoYb61J9Az0LX3VSjqF7o0L9MXMC+1eGROtBI3jvB/1AfmjewaFCFl8bkHU2y19nWSJ3VSJCMlvD4PDCM7ZFvW1zfK9XS8eZfbV8/pYr2nJ/QX2n0cnuMsu8XRSLxud9ON0f3/cDXDx4GD9cjBiZKJyhM1S1S4r/mLGqACjWc3J8qh55VbndRx3/QB5Hy0y5kF5R2EqtppldGC1aLuowt+wWU18olm8CL4Bbe+aObR+qRHi0TfU9XBvw=="
end Log
namespace Clean
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop} (H : Clean h w raw sd checks Q)
local notation "W" => wordsOf w.vals w.sr raw
local notation "sw" => signedWords (CWords.words W) sd
include H
proof_archive 1639 "pVTbbtQwEH3nK+aNRFgWfV20oLLqRYJS7jxUVeQkjsfajZ21s92sxAfwF30EJN5576f0Sxg7yXapiqBiV8rN4zNzjs9Mi9I6WYNaCVdComACR+HxrRRlCglW9OHQrkwJa0h41XpQvLE+TR8A/RJc0vob+rYMwbqltzWPWPttH0lXuzbS8QuxoOdyuOt4TxT3bXh6tJfCNEICeFtLSAoU2ryypTytCDlmSFOYxJj7pBgzwLQHVryD6y9fI86M4D/xj1qu+UGp5AtICO1DDxr2RE6+BV/ufnv8b/kmU8g3lMbmLTGB68tvaBg6hmuG8vryewh4PT/qqWSiEY7oULwrhJcejvncUBbIgDRe6xYBLXwGrOlCWAUyLFjAoS1XP3eyCIZigD9tWm0N1/4dMc90VWWyIz6e1w2hRQlQXEiQyxB9zIVyUlLG/o8iRnhN0dYsNnBmG2n2jWeKV04QorFGsh1WLHI5jGvLcxDtiLGjQc3wgqEaKqxlbTNKP8TFahDDyktLkjtZykJ6bx2QE4l78BhvnTCeHGKNcvtOQVKtDHQwfXqHdbrBqeRVuRx2Ip3Rpq7TYUl2omhjbchmC+G9LsSC55uZNRRf6iKICCEHzkMSvIjBc4ZILP7jBOqd9CL3q9CASbBEK1TWN6RKY6kj5eVKus17WrVVhideRalPSDZqjSTfAKmlS5n2BfVimofUk1c/yJe5KKFAvje2E3X06NHw08TWAubDq5OVNpJM4UVFmnJtFsN1675nGbHc6tuna0ZbG5s1jlp3OZn204HKc2s4+43f+ZObim8w6h2M2qt7YoSAGcpiHggzMrXxa0lGIu4QWuZ8HDM3vo6yPqfoPxi7YViP27ZuUcxVC4Z5b4Cx9u6eE/Cu8TQZJ+Ff3BgtHw44nIuLpuwYNUg4lVvO7tjtWcdrayyQ3Q54mHFZ/3pMPaep26JWKXkl27bPX4rZrSV6hCzSRX8EgX4B"
end Clean
namespace Log
proof_archive 3280 "lVZLb9w2EL7nV8xRAlQhNloUdeACboDAbZPaQbzJwTAErpZa0SuRMkmtd+ME6CnIseihPebY9phTe27v+RH7SzpDSlruI0XqXaz5GA7n8c18tCVXmtcgpBETDncf3sMRXCwb/hruLA6fXWiO46jE8SkzZQxRg8MzzfKKP1R141afNTyHD+9jOLoH+Pfs8Muvvki/aSdTbk16Jqvl05ZrwQ1EI2m4tJ+n3/r7bAwNrN78DKu3P8IN/r4FZmZ8AiU0CWwLo8TRMYyXeImQkza3Qkk83xohp4FJ6bB5JuFW2BLlX0HTag7HXwNfsNxC0UrI8FPSklQ1s3kJXvAGbV1mY1SC981AkIhzS0irFZQNMCiZW8lLJqd8n52rt785nxbJ/4tGNINFDMziNeENzIUG3T8a4oOSmJWb2Et7e3TODOp9LIxNa15nuZImxRyVzMUBdFGhg53w3392sSib9GBzBX3OUHuTHkIWU5TYPdsBpRDa2EwVBdcQzREKD4XOW2Gfs8qg+QWuvFDWPOasiDdgc4LD7ygIsbsrGuP8B0YuV6AJdBqHC1jSsppwnKgZjk9ISVSb6VMoALfR32OwuuU92CjKEq7hFBHjFipuISeg5HYxwkMR/j8rYA5FatpxPMg0Wk1JzOrlEzxwApobO4IxkD1ONi25mJbWq3fn1nZsYpVUEYz5nFUvMNIn0txy/Uj2e8dgVM07rEeLZEleSHTToGVNgGpCmNzAdwDhlxx3Ea9ezLn8AIzABF+SE4kzJyOgXzl50+Y5nt9GsDvo5hN3WCEkQ4DXUHIPp9sNxVQSyYAt1jRcTq4c+monXrI5h/I+edMDuwugi2Ygg+dJqqxTjLmq5jyreOGLshyMBWBj0+oJREOdYPgzy6YdElKzrOvUaiaDUqLtqOtmiOJOE+INC3CUkqtZIaoKkYqXGYpmfzIvRTUhmADtBvn/7CCG+ygbjZeAWZyyOB7Uwn8q0ruKDjYVURNyFVbGOKGNCc/R9ngzAdu4crnwsfepmnLJNavES76LQSxlcvmJa3iZv/GY0O7Pu3SE7YN2XLtYvfs9S4YPAgoX8MuSl6t3fyQ3Bn/x27cOf7izZ42snUvQp73u7DpZUqNcJn1cEYWZVsqGfpO2AJ1+2J37VH1Jl80taK+hTvyCHUPJDu2b4XJodvHiN9Rd6z4gZNvqzU+4nIgia5QBNds1ypVr4BGAGlsmpGvWWCRnDbWBlPoHEtv1Wsy36nOtJilf2EwUBbZ6DWGxPM3oBL+J08PeKNNUwm5cR5ZyyWqeCaQCZswAbnKgs9xthA0mqHvHU10o9umU2woln+Lqtopdy3ZhtaPbBJUYajfb2iGkNsf8rs31tOYIDXt5dIucc14xaXfI7G5NTq89haGKo21KyFlVUVO/TTHRWOq3qenYJA4JKEJKPoJr4sMRRGYmmrPvcb+iU3E/wK5D5znTeUks6hXsZ0On9Y7eZs8v4J9f8ZdebTRvmNAnH7dn4KaeUD9OT8SalmZ9P/fd3C1F57NH6elFeoHPMO6qxrKGU+dZ8AkFsLMAw2qs5qzuTLFdM41wkZ8TV3aWYgIurzBL8SZHuKKUymZ0hRTVYMWcrHjCa4XyrhGaT7p838WDTo7h22mnmymxezWsCZ9obp4edDTlXnVe92IXO/458Un6vdpDR4Gw+uUvzAJqbmWhkHps33MX93oO8QoSTFvWNlfhftCpLylyo6Roq2q0IROwi+czU1Jy0ckyFPOlimvDi8WKhpgxqOFXcK2wuY3xXULvrPWDPHhXdm4W+9BPZOmfaBQ1rCL/jm8ooHjBvw=="
end Log
proof_archive 1654 "lVTBbtswDL3nK3irjXpGsu6ULQOKDcMORVssbS9FYCixHBlVJM2S43Ztv6PHXrfv2J/0S0ZKtpOsLbDlYIiUyDw+PtIJriu+giJz2sBtA2M4lUy5e7g1rKzQvDiD3w/4vYeoplttj2OIrvB4zFw8APxFQqB5tX+wP4IJGG3Pj/QS6nTN5P5B98TgE0p5CA1dWIia1FYQpYWzUMdxf8IUVq+4fxzD2IcrnXN7Ungf3keu4vyCSWighisYJrDrGGHcBOY3GGvLlQGt5A1ctm8SX2BqueQLx/NkIbTl6jARJjkxrtQqnZcqzwhD5yjtFK3gKpGqquaJxzU9w5yp4OVSuMTWc8+iBylEF7xiZifZkrvP3jHDFFUhB67twcouM+Z2mhARa1/PkPQYbmXgHL2CjhI+wLvA7rNebXEuuQNHdESNdvaIs+LQwdPjT5kI+fT4C0ycInAfEH4vNMnFmOIf2iLW1II4xUrAIMCuCfmmC1igMOhaMMstPmlKJ9C8A1svFmhPPvrMVQOXxCd59zCXkLM+FIBfswUaztOdBe8d/OCV3okXuoEISx22pY7hS6mQM4Q6hKLSK6Lft41C97b/QbA1B0GCHyLNJq1J0b4cqFWhZR664v3vAXlZsq04GocQ82b011REeCAUSLsfj56jPnr8yltK0uOYlkt1nrYPM4XAszbHBgtxgHq31I7EVait8J1tcVi0FGYEGmvvtGhYxZX7fzmiURDPulY5DmPkUGzUvbiTTEj8iVXVTaexsAdeUydM2sIiVjsxnLqqJGlFvdi8m+QWx+nbnk49dwypw1QkThxuL4AJ7E50WRQZvy6tQ5IQZjHoOsjpLQpMG64QPpblaNQz6bwVmo+0k8PQ8vrG81R6+N5FJbdCF0wt+TP0ZJ4yJ8gwbSSWEAY3emlRblG5dfbrBHJesFo6NEfBMYShp2PidUFK2Ky3fgElgidHWHxaEUQ/axn/nuHCCm7aXAut7Gx3j/o7n4Qu/ewkKISU5XkwjG423rxcZ1rxxCvRkzAb/AE="
namespace Clean
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop} (H : Clean h w raw sd checks Q)
local notation "W" => wordsOf w.vals w.sr raw
local notation "sw" => signedWords (CWords.words W) sd
include H
proof_archive 3285 "nVbNbtw2EL77KeYWCRUEp87JiRO4AVwDdeMYcZBDYAiyRImqJVEWudZuTgUKBDkWvfSYY9sn6L19Ez9JvyEpreQEMdK190fD+ePMNz9GCtWLhnRVtiJPTC8EBfKc9ukcP/XpFQ3xTVprfOk+pKDAyRtl9IlICzxKfg70QEUYV/qVakRI+zuE15FatTkNFMTSUBHXeLNyHB/Q5QYsMr0RJDXkbz/8QiU+P5DOIyrogAZv4dCJlnGn9CRItGoLVefe5zeqzzWlhmRhD3VXV2b2/M/flGq9ajpTqXakZKkW2nGoS5NWLd1+/LOMZBmJ249/sSmpJx8NP2eqLfvDvkQIVi2tZ2Ggg6f0iqPFN13D3bW/qYCGfqC3Wqphy7GNBS5qcEN3O5ARwROc96qBzQsIX24S7+ge7DEHUgGpvR17CeuduHZHTGY/j6o2Fmvcfs/e1d/ggQ3zz1TjGxz0KCIncfv+t5kT3gX4pTr2dxZzXKVqTa8g1xe1J4l1mplZaKZL7gEboycB3zUxkvVZM2FoxTk07FmCO1zsbNXBdlJY9Mjz2UWlZG8GZNufBsdxWlc4KUmWnD8foG8eRpcbAhTLFLkcbaXIw+oy0asse+BvG4xs4YXFi9wxvhoaXX4C9QaPL1Qu6N/f7TdIOaP3pNKGXqTGGQok5+MM7Lo8A5ab+CHe34ZcK8zNpYL4atilXI8yAOw+5SKD2tdTnoMu7UVrnqd9v5lXIdnC+4yFrVpfg1xYXVr1kf08HJUETkuMeITuaxRlNkj9QQ0oLbzRp4UjLqs2t9Xoe4aVtOWyLaWbSOI/97V0amsvbtIuEdeWP6mKIm461rSQs95K/lyKut7CUolYI+CahYM5GL7A2LPmBB4xHMKFvUFHEm8g+n5Xb7aS4EfCBo0ouVDIfIyNSUsmvG41cvcoRpISJk15WpiXRSTbSI6XfXn1fdyqJKv6bAVIBNf7B3eSbDHLhQOdF4+BmApAnNLSzZR0ffH1Chj3WxW2Cr5WxcCBQdUc9SlgcRekI9CCItqNQIwscf/AwpXNTqIJ/zpbCWA/sRa9ITwlkzHF3h7HheozgXZx/VnXiBs2pLhP+2amKyRUtfWG3l6zie/SPBpzAfhFHAgAY96V4qodcZQDNJVBznYWmlQn2sNWzxQNrq+oRc43kdxE4vp+vC3FZBPB9DidGtEoCJCcalLLqjAIAg5Fm50WhegTro9l5xgTQRs/m0beiKoisU3RTivuHGt6F9Eyf0ifJ+DQTSobksRXkGuk3hVv4fb9r2jwkSdG/CiFC0xlmEcUVSuWxR+dqDJW7JfgHaIAMulZQmNjgFQm07YEjn5a5SV6ZqCvqu70h7F3hlMT3Q1jdcW5J9OvxoHspVx8EvcXAoxwiFPuEs6HrxPdiQyg1tNoyNBujOi/uCRxc+CJgBaOX8fnLzHzKMgm6iejxI8BlqvpCT3iBs/sGR6k+TFdPzc91XcmzFD14pgHFGQCaey8rqmLW2c5rt0ChWBk2yExHzicZGAZMwldHoPpPjXTfOER4TeAcWhBNl0ZufvK9FXHT4Hk8A9hbMkEWhja7udePMD+1wU+nXIZk4BienOvnnG0Tc5xi2N3x/HmYcVxf2ghmt1t+mxt1/G75WFRpdwa8C/HJdIhnHdAxDiBQtR17cDPg68W2PfcWjMtvNBSR9LOo25qdIVrdPMtHfgr7h971iG/Bo3V6PaK0RsoH9efz0zibac6tsFCK2AAAINYZ6zItn6fJeDGZpu22jb+rYUudFVrI5FtIxFxkWHHuFh20llTxDs6WrWZJWSq6ZJcWHa3GNsiHUuYnjx+apfT/wA="
end Clean
proof_archive 1325 "bVRLbtswEN3nFLOzhBAECnRVIIuiQT9AmqRt0E1gCJQ0MllTlExSsQQ32yLL3iDb9gTZ5yg+SYeU6jitDRkgOTNvHt88yUtsLNZw1iy4aUyBsFnDK7jUwvhb2Ghav1UGXtLaW9pcWcRz0PxG6BCupngi/XSa3h4B/Tbmb6Q+j7BTEDY9Bb5ejVmJDLs1d6ix8FhCwqUHDd6mkDgptG7WYyXoKgJAolFUH8r+n+MTcE2N0KcT7kC4NdqlxvOmxIsKkjUXNxH/jABiDyoGk4baPoJMpTWVFoLEUIXQnzq0AzGkuDtUDdu7u1hHlZ60+dyZXTbdy+7dKN1fcy9aTKmTidc4gSg+8SRBTiAfCFOjBxd2X5TH/zpTghQ3CLIKKZfLd7yyosbMUfJImhgkrbBovAOX8lq0JJ7IUQdFJpKB1Jlynms0Cy+zkJSlYCsd/tSjyb2gKW7vf7VCWSZblm3vf4eWF61XjeG5MmWGqyzIn6mq4nULsqdKWwiHLhprrbxB50BSqIbkcvn6zSlfBZJXYrHHOAu9KVlGRaknPZ4tmWI1Eyynxkx6JkuWMYmBxveQpGfM2xnT1YyZGetnFMUVk7SQHSUR1uMDFFKYBYInpTMQHqSPPVyXOw/j2q7hmsSyA1GexxyM51PpYUu4YAC4zuZwfAzCLcnDGSRtZzHc5QkkgMdwFmIsai7aFkk8o/S4r7EmMcyCBt+YfQbjoOXzQZswRVnu0Lc/flL+WDYKiL0oPIjcdZbeLCm5G+qaeysMjaKiyecDjEN6fEhHmcZO0XXJbi6ZMt8O2uTQGa5S/mLULUJLFzeTj4KxnrwTPMMjOE3rGbvpPSaF9ACy210yfpfocyFsId8LJ9lHrBveWFFoHNdUvkbLKtVjGd4Y9nxuTFbzcfKKjNoYgr92TFWZtx2yidcC/Wk09HxPRzkc/QE="
section
variable {w : Plant} {h : Hash} {raw : CtrTab} {checks : List Check} {sd : List PairedVerify.Item}
    {Q : Query → Prop}
theorem Clean.leaf (H : Clean h w raw sd checks Q)
    (l : Nat) (p : HTPos) (n : Nat) (xs : List Node) (hl : l < 4)
    (hn : n < mNonce l) (hlen : xs.length = 3)
    (hq : Q (wireFoldLeaf l (htTree l p.nat) (p.leafAt l) n xs))
    (hit : leafNodeOf l (h (wireFoldLeaf l (htTree l p.nat) (p.leafAt l) n xs)) =
      (hval w).nd l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l))) :
    n = (hval w).nc l (htTree l p.nat) (shallow l (p.leafAt l)) (leafIdx l (p.leafAt l)) := by
  let f := wotsLeafAt ⟨l,hl⟩ p
  let s := Site.htLeaf f.l f.tree f.leaf ⟨n,hn⟩
  have hf := PkG.frame_siteQuery s xs (by rw [hlen]; rfl) rfl rfl
  change Q (siteQuery s xs) at hq
  obtain ⟨x,hx,he⟩ := ht_hit hl p hit
  change merkleNodeOf (h (siteQuery s xs)) = _ at he
  have ho := H.forced hq (by rw [PkACD.queryTag_siteQuery];decide) fun _ _ => by
    simp only [queryBad,hf]
    exact .inr ⟨x,hx,he⟩
  simp only [openAns,hf] at ho
  split at ho
  swap
  · cases ho
  rename_i hcanon
  rw [← Option.some.inj ho] at he
  have hm : Examined w s := hcanon.2.2
  rw [nc_at w p hl,hx,Option.map_some,Option.getD_some]
  exact Log.nonce (l := f.l) (tr := f.tree) (lf := f.leaf) (n := ⟨n,hn⟩) hx he hm
theorem Clean.winners (H : Clean h w raw sd checks Q) (hT : TreesOk w.vals w.sr) :
    Winners h (hval w) sd (swOf (signedWords (wordsOf w.vals w.sr raw).words sd))
      (scOf (wordsOf w.vals w.sr raw)) Q := by
  refine ⟨H.leaf,?_,?_,H.counter hT,?_,?_,H.owner,H.upper⟩
  · intro l p a b hl hq hit
    exact H.ht p hl a b (Clean.route p hl 0 (Nat.zero_le _)) hq hit
  · rintro l p j k i a b hl hj rfl rfl hq hit
    have hr := Clean.route p hl (j+1) hj
    rw [show shallow l (p.leafAt l) + (j+1) = shallow l (p.leafAt l) + 1 + j by omega] at hr
    exact H.ht p hl a b hr hq hit
  · rintro p r o d i st x hr hown hd hi hst ⟨rfl,hpriv⟩ hq hit
    have hu : o < p.U := hown
    obtain ⟨hf,he⟩ := private_hit hu hpriv hi hit
    let g : GuardRead := ⟨posFin p,⟨o,by rw [SignU.posU_nat];exact hown⟩,⟨d,hpriv⟩,⟨i,hi⟩,⟨st,hst⟩,x⟩
    obtain ⟨he,hk⟩ := H.guard g hf hq he
    exact private_ok hf hpriv he hk
  · rintro p r o d i n a b hr hown hd hi hn ⟨rfl,hpriv⟩ hq hit
    interval_cases d
    · rw [ftsNodeM,if_neg (by decide),within_bind,within_hQuery] at hq
      rw [ftsNodeM,if_neg (by decide),evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,
        evalWithAnswerFn_pure] at hit
      obtain ⟨ha,hb⟩ := H.half p o i a b hown hi hq.1 hit
      exact ⟨ha,hb,by intro _ h; cases h⟩
    · rw [ftsNodeM,if_neg (by decide),within_bind,within_hQuery] at hq
      rw [ftsNodeM,if_neg (by decide),evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,
        evalWithAnswerFn_pure] at hit
      obtain ⟨ha,hb⟩ := H.quarter p o i a b hown hi hq.1 hit
      exact ⟨ha,hb,by intro _ h; cases h⟩
    · rw [ftsNodeM,if_pos (by decide),within_bind,within_hQuery] at hq
      rw [ftsNodeM,if_pos (by decide),evalWithAnswerFn_bind,evalWithAnswerFn_hQuery,
        evalWithAnswerFn_pure] at hit
      obtain ⟨ha,hb,he⟩ := H.eighth p o i n a b hown hi hn hq.1 hit
      exact ⟨ha,hb,fun _ _ => he⟩
end
theorem winners : WinnersLaw := by
  intro w raw pa pm base h W ho hT sd checks Q ha hc tr no
  have H : Clean h w raw sd checks Q := ⟨tr,ho,no,ha,hc⟩
  exact H.winners hT
section
variable (winners : WinnersLaw)
include winners
proof_archive 2058 "lVXNjts2EL7vU8wtEiAIsIui7aZOsC16aY16kTU2hyIQuBIlsitRXpLxD9BDT0HOfYFcmyfovY+yT5JvSFmW0+yhtiGZ1HDmm/nmG3kleys7kntvRenpkn7QptKmWYodXS7o7nBBpI23Pe3IYm8jaNPRnXCS1IrUmpxuHJVKlveOOtfwGkfemrpvK/oputW9Gd0ochW5Hd2SgimpUpHaSkvKwOMDzJTY4l8pLMA8vv+TREbXQltZ3Uqr60PuhW2kpwQW9rCqKVFb0dIuTUnQ4sum7Vc/Dsa7HMYON2fZ/nKBgESVbqTzRdmbxlL91pAmpWnxgkKMYtMK4zlXpUd8/f0AryVvpaS2psplSAxBkN1pd0Gu7yQe0uO7v87hve69W/0CWzxErTnw1BtJhhAYGAsa/AtPMmy6Tat9oWsXtminPYrZhkdyz3T+/G3+apbvelu5VV0Ac7LlSLEKKSXOxiVXI7GRctzS4ILo8cPf+LWZavPZ44ePGRYMj9fzcaet43qONX4MPAGzRlZFyDxZs9dkADFlIISK6BhLxXauSklyfFuixxxtQ6mKY38mio0UzLnX8Be3NMQLhzUvQopDU0zdJi7kN1B0zDFxZdgtuZWeApkGwkOfxiI7+oOrY7MmUzZTVabKfpspgVpVssyUkygFIvz7D7Wy9iHW3aGIObW9A+G05FtUVdRPsMKJyB1bhZ3QcKLVuMaWa3B9j5QyuuLdK/80cGryTe9GJfMnyhDKa4aN/s4LbTidfab2ma1bphFHltr5vJNd0YlNPjsdiPiSoN89qX2az05APet2DbIgkiE7UDAMiATZMfab+TfffZ2/klUu3L2sYHmbHsUY2o61wJOhZAkkPCTCCpEy9RBLe8ThbW76wnmr7xFyfaR1p42R1n0+rUYoxVDS5MlQ85STYRpAv4tk2h39xrPpDStOVae0FYbJ/6Ejiv2k78ENdy4at+VzuGq39MNjjsytWyBw9BIfByReafcfNjGP5MDkasMzGPY3UCQGRg1BgVwHVr94dJ/JWVacH0YTFPIhaJo94OiZzGU6ASpnb54TGmlSn1KY3ugSaV2SzX3/K2B/TzdXy3VxHQYEv3jmuTRlX8kCIsKNWEzgnKfL6RucWllrvDFybewoxDHEuSYzrjX3KZf7ZXHsHhuFwIfrduj6i/MyFPDybKjC2O1TG5xCOntGhUHfTKrFNQG439FR1bPcHbouxwQzDiml0wT4tRewJde2r3LMueD0ZZFOWpwLfXoLcbjZEDQZ+2jgAlVNznQ7/0zYKbVoZ5Ee4TgZ0F18Ag=="
end
theorem binding : BindingLaw := extract winners
end ShrincsGolfCandidate.S2769.Red.UBind
