-- Modified 2026-12-18 by Kasimir to use paired digest selections and owner-dependent digits.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPlantMerge
import ShrincsGolfCandidate.Match.Bind2Ht
set_option debug.skipKernelTC true

/-!
# Few-time extraction with a matched top (`Bind2Fts.lean`)

Port of `S2795/RedFts.lean`. `fts_back`: if the few-time verifier ends in the honest top pair and no call strikes, then the signed digests cover `g`,
and guard value, edges, nonce and all 4, 5 or 6 path nodes (16, 32 or 64 owners) are the honest ones. The verifier is read backwards: top pair,
matched path, owner root at nonce zero, then the active eighth nonce and the rounds down to the guard.
-/

namespace ShrincsGolfCandidate.S2769.Bind2

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Bind (SWords SCtrs)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.CodeW (capAt)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order evalWithAnswerFn_hQuery ftsEdgeOff)
-- `CodeW.View.EdgeK`, `CodeW.View.GuardK`, `CodeW.View.covered_of_needsK`, `digitAt_le`, `owner_lt_nOwners`, ... are the paired variants in CodeW.View, with owners and leaves projected by path.
open ShrincsGolfCandidate.S2795.Red (Within within_bind within_hQuery order_back sib_lt)

section
variable {h : Hash} {v : Vals} {sd : List PairedVerify.Item} {sw : SWords} {sc : SCtrs} {Q : Query → Prop}

theorem edge_back (hn : ¬ Strike h v sd sw sc Q) (p : HTPos) {r o d i : Nat} (hr : r < 15) (ho : o < nOwners p.U r) (hd : d < roundL r) (hi : i < 2 ^ (d + 1)) :
    ∀ n st x, st + n = capAt p.U o r d → Within h Q (ftsChainM p.nat r o d i st n x) →
      EOk v sd p r o d i (capAt p.U o r d) (evalWithAnswerFn h (ftsChainM p.nat r o d i st n x)) → EOk v sd p r o d i st x
  | 0, st, x, e, _, a => by obtain rfl : st = capAt p.U o r d := by omega
                            exact a
  | n + 1, st, x, e, hw, a => by
    rw [ftsChainM, within_bind, within_hQuery] at hw
    rw [ftsChainM, evalWithAnswerFn_bind] at a
    obtain ⟨b, _⟩ := edge_back hn p hr ho hd hi n (st + 1) _ (by omega) hw.2 a
    by_contra hb
    refine hn (.edge p r o d i st x hr ho hd hi (by omega) hw.1 ?_ hb)
    rw [evalWithAnswerFn_hQuery, ftsRed, if_neg] at b
    · exact b
    · rintro ⟨rfl, rfl, _⟩; exact absurd hd (by decide)

theorem guard_back (hn : ¬ Strike h v sd sw sc Q) (p : HTPos) {o i : Nat} (ho : o < 512) (hi : i < 4) :
    ∀ n st x, st + n = 17 → Within h Q (ftsChainM p.nat 14 o 2 i st n x) →
      evalWithAnswerFn h (ftsChainM p.nat 14 o 2 i st n x) = v.gv p.nat o i 17 → CodeW.View.GuardK p.U (signedAt sd p) o i 17 →
      x = v.gv p.nat o i st ∧ CodeW.View.GuardK p.U (signedAt sd p) o i st
  | 0, st, x, e, _, a, k => by obtain rfl : st = 17 := by omega
                               exact ⟨a, k⟩
  | n + 1, st, x, e, hw, a, k => by
    rw [ftsChainM, within_bind, within_hQuery] at hw
    rw [ftsChainM, evalWithAnswerFn_bind] at a
    obtain ⟨b, _⟩ := guard_back hn p ho hi n (st + 1) _ (by omega) hw.2 a k
    by_contra hb
    exact hn (.guard p o i st x ho hi (by omega) hw.1 b hb)

/-- The leaf node of the last round is the end of the guard chain. -/
theorem guardK_leaf {U : Nat} {S : Set CodeW.Paired.Selection} {o x : Nat} (k : CodeW.View.EdgeK U S 14 o 1 x 0) : CodeW.View.GuardK U S o x 17 :=
  CodeW.View.guardK_end.mpr k

/-- **One owner read backwards**, from level 0 to level `d`. -/
theorem level_back (hn : ¬ Strike h v sd sw sc Q) (p : HTPos) {r o : Nat} (hr : r < 15) (ho : o < nOwners p.U r) (ds : List Nat) (eds : Nat → Node)
    (n : Nat) (hnc : n < mNonce 4) (hds : ∀ d, ds.getD d 0 ≤ capAt p.U o r d) : ∀ d < roundL r, ∀ idx < 2 ^ (d + 1), ∀ cur, Within h Q (ftsVerifyClimbM p.U p.nat r o n ds eds (d + 1) idx cur) →
      TopOk v sd p r o (evalWithAnswerFn h (ftsVerifyClimbM p.U p.nat r o n ds eds (d + 1) idx cur)) →
      EOk v sd p r o d idx 0 cur ∧
        (r = 0 → 3 ≤ d → n = v.rn p.nat o (idx / 2 ^ (d - 2))) ∧
        ∀ d' ≤ d, EOk v sd p r o d' (idx / 2 ^ (d - d') ^^^ 1) (capAt p.U o r d' - ds.getD d' 0) (eds d') := by
  intro d
  induction d with
  | zero =>
    intro hd idx hi cur hw a
    rw [ftsVerifyClimbM] at hw a
    simp only [within_bind, evalWithAnswerFn_bind, if_true, evalWithAnswerFn_pure] at hw a
    have h0 : idx / 2 = 0 := by omega
    have hi' : idx ^^^ 1 < 2 ^ (0 + 1) := by have := sib_lt (L := 1) (d := 0) (lf := idx) (by decide) hi; simpa using this
    obtain ⟨k1, k2⟩ := order_back (f := fun i x => EOk v sd p r o 0 i (capAt p.U o r 0) x) (idx := idx) (by rw [h0]; exact a.1) (by rw [h0]; exact a.2)
    refine ⟨edge_back hn p hr ho hd hi _ _ _ (Nat.zero_add _) hw.1 k1, fun _ h => by omega, fun d' hd' => ?_⟩
    obtain rfl : d' = 0 := by omega
    rw [Nat.sub_self, pow_zero, Nat.div_one]
    exact edge_back hn p hr ho hd hi' _ _ _ (Nat.sub_add_cancel (hds 0)) hw.2.1 k2
  | succ d ih =>
    intro hd idx hi cur hw a
    rw [ftsVerifyClimbM] at hw a
    simp only [within_bind, evalWithAnswerFn_bind, Nat.succ_ne_zero, if_false] at hw a
    obtain ⟨hwa, hwb, hwn, hw⟩ := hw
    have hi2 : idx / 2 < 2 ^ (d + 1) := by rw [pow_succ] at hi; omega
    have hi' : idx ^^^ 1 < 2 ^ (d + 1 + 1) := by
      have := sib_lt (L := d + 2) (d := d + 1) (lf := idx) (by omega) hi; simpa using this
    obtain ⟨hnd, hprev, hrest⟩ := ih (by omega) (idx / 2) hi2 _ hw a
    have key := Classical.byContradiction fun hb => hn (.inner p r o d (idx / 2) n _ _ hr ho hd hi2 hnc hwn hnd.1 hb)
    obtain ⟨k1, k2⟩ := order_back (f := fun i x => EOk v sd p r o (d + 1) i (capAt p.U o r (d + 1)) x) key.1 key.2.1
    refine ⟨edge_back hn p hr ho hd hi _ _ _ (Nat.zero_add _) hwa k1, ?_, fun d' hd' => ?_⟩
    · intro hr0 h2
      rcases Nat.eq_or_lt_of_le h2 with he | hlt
      · obtain rfl : d = 2 := by omega
        exact key.2.2 hr0 rfl
      · have e := hprev hr0 (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show d - 2 + 1 = d + 1 - 2 by omega] at e
        exact e
    rcases Nat.eq_or_lt_of_le hd' with rfl | hlt
    · rw [Nat.sub_self, pow_zero, Nat.div_one]
      exact edge_back hn p hr ho hd hi' _ _ _ (Nat.sub_add_cancel (hds _)) hwb k2
    · have := hrest d' (by omega)
      rwa [Nat.div_div_eq_div_mul, ← pow_succ', show d - d' + 1 = d + 1 - d' by omega] at this

/-! ### Rounds -/

/-- Leaf node of round `r`, from the guard (last round) or the top pair `t` of the next round. -/
def leafM (g : PairedVerify.Item) (sg : ParsedSig) (r : Nat) (t : Node × Node) : OracleComp HashSpec Node :=
  if r = 14 then ftsChainM g.pos.nat 14 (g.owner 14) 2 (g.ch.leaf r) (cap 14 2 - (g.c.digitsAt g.pos.U r).getD 2 0) ((g.c.digitsAt g.pos.U r).getD 2 0) sg.guard
  else ftsVerifyMergeM g.pos.U g.pos.nat r (g.owner r) (g.ch.leaf r) t

theorem rounds_succ (g : PairedVerify.Item) (sg : ParsedSig) (r : Nat) (t : Node × Node) : PairedVerify.rounds PairedVerify.books g sg (r + 1) t =
    (leafM g sg r t >>= fun nd => ftsVerifyClimbM g.pos.U g.pos.nat r (g.owner r) (sg.non 4) (g.c.digitsAt g.pos.U r) (fun d => sg.chainLike (1 + ftsEdgeOff r + d))
      (roundL r) (g.ch.leaf r) nd >>= fun t' => PairedVerify.rounds PairedVerify.books g sg r t') := by
  rw [PairedVerify.rounds, leafM]; dsimp only; split_ifs <;> rfl

theorem own_lt (g : PairedVerify.Item) {r : Nat} (hr : r < 15) : g.owner r < nOwners g.pos.U r := owner_lt_nOwners (Nat.two_pow_pos _) g.ch r hr

/-- Guard value and edges that the signature of `g` sends. -/
def GuardOk (v : Vals) (sd : List PairedVerify.Item) (g : PairedVerify.Item) (x : Node) : Prop :=
  x = v.gv g.pos.nat (g.owner 14) (g.ch.leaf 14) (17 - g.c.digitAt g.pos.U 14 2) ∧ CodeW.View.GuardK g.pos.U (signedAt sd g.pos) (g.owner 14) (g.ch.leaf 14) (17 - g.c.digitAt g.pos.U 14 2)
def EdgeOk (v : Vals) (sd : List PairedVerify.Item) (g : PairedVerify.Item) (r d : Nat) (x : Node) : Prop :=
  EOk v sd g.pos r (g.owner r) d (g.ch.leaf r / 2 ^ (roundL r - 1 - d) ^^^ 1) (capAt g.pos.U (g.owner r) r d - g.c.digitAt g.pos.U r d) x

/-- **The rounds read backwards**, from the top pair of round 0 to the guard. -/
theorem rounds_back (hn : ¬ Strike h v sd sw sc Q) (g : PairedVerify.Item) (sg : ParsedSig) (hnc : sg.non 4 < mNonce 4) : ∀ n ≤ 15, ∀ t, Within h Q (PairedVerify.rounds PairedVerify.books g sg n t) →
    TopOk v sd g.pos 0 (g.owner 0) (evalWithAnswerFn h (PairedVerify.rounds PairedVerify.books g sg n t)) →
    (n < 15 → TopOk v sd g.pos n (g.owner n) t) ∧ (n = 15 → GuardOk v sd g sg.guard) ∧
      (0 < n → sg.non 4 = v.rn g.pos.nat (g.owner 0) (g.ch.leaf 0 / 2)) ∧
      ∀ r < n, ∀ d < roundL r, EdgeOk v sd g r d (sg.chainLike (1 + ftsEdgeOff r + d)) := by
  intro n
  induction n with
  | zero => intro _ t _ a; exact ⟨fun _ => a, fun h => absurd h (by decide), fun h => absurd h (by decide), fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro hr t hw a
    have hr' : r < 15 := hr
    rw [rounds_succ, within_bind, within_bind] at hw
    rw [rounds_succ, evalWithAnswerFn_bind, evalWithAnswerFn_bind] at a
    obtain ⟨hwn, hwc, hwr⟩ := hw
    obtain ⟨htop, _, hnonce, hed⟩ := ih (by omega) _ hwr a
    have hL := roundL_pos r
    have e1 : roundL r - 1 + 1 = roundL r := Nat.sub_add_cancel hL
    have hlf := choice_leaf_lt g.ch hr'
    have lb := level_back hn g.pos hr' (own_lt g hr') (g.c.digitsAt g.pos.U r) (fun d => sg.chainLike (1 + ftsEdgeOff r + d)) (sg.non 4) hnc (CodeW.View.digitAt_le g.pos.U g.c hr') (roundL r - 1) (by omega)
      (g.ch.leaf r) (by rwa [e1])
    rw [e1] at lb
    obtain ⟨hleaf, heighth, hlev⟩ := lb _ hwc (htop hr')
    refine ⟨fun h15 => ?_, fun h15 => ?_, fun _ => ?_, fun r' hr1 d hd => ?_⟩
    · have h14 : ¬ r = 14 := by omega
      rw [leafM, if_neg h14] at hwn hleaf
      have hr14 : r < 14 := by omega
      let p := Red.posFin g.pos
      let u : Fin 14 := ⟨r, hr14⟩
      let o : Red.OwnerN p.val u.val := ⟨g.owner r, by
        change g.owner r < nOwners (Red.posU g.pos.nat) r
        rw [posU_at]
        exact own_lt g hr'⟩
      let x : Fin (2 ^ roundL u.val) := ⟨g.ch.leaf r, hlf⟩
      rw [← posU_at g.pos] at hwn
      rw [← posU_at g.pos] at hleaf
      have hq := (Red.within_verify_merge h Q p u o x t).mp hwn
      have hit := (Red.eval_verify_merge h p u o x t).symm.trans hleaf.1
      rw [show g.owner (r + 1) = child r (g.owner r) (g.ch.leaf r) from owner_succ g.pos.U g.ch hr']
      by_contra hb
      exact hn (.merge g.pos r (g.owner r) (g.ch.leaf r) t hr14 (own_lt g hr') hlf hq hit hb)
    · obtain rfl : r = 14 := by omega
      rw [leafM, if_pos rfl] at hwn hleaf
      have hd : (g.c.digitsAt g.pos.U 14).getD 2 0 ≤ 17 := CodeW.View.digitAt_le g.pos.U g.c hr' 2
      exact guard_back hn g.pos (own_lt g hr') hlf _ _ _ (Nat.sub_add_cancel hd) hwn (hleaf.1.trans (if_pos rfl).symm) (guardK_leaf hleaf.2)
    · by_cases hr0 : r = 0
      · subst r
        exact heighth rfl (by decide)
      · exact hnonce (by omega)
    · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hr1) with rfl | hlt
      · exact hlev d (by omega)
      · exact hed r' hlt d hd

/-! ### The whole few-time part -/

theorem covered_of_ok (g : PairedVerify.Item) {x : Node} {y : Nat → Nat → Node} (hg : GuardOk v sd g x) (he : ∀ r < 15, ∀ d < roundL r, EdgeOk v sd g r d (y r d)) :
    CodeW.View.Route.covered g.pos.U (signedAt sd g.pos) g.c :=
  CodeW.View.covered_of_needsK
    ⟨fun r hr d hd => by rw [show roundL r - (d + 1) = roundL r - 1 - d by omega]; exact (he r hr d hd).2, hg.2⟩

theorem fts_eq (g : PairedVerify.Item) (sg : ParsedSig) : PairedVerify.verifyM PairedVerify.books g sg = (PairedVerify.rounds PairedVerify.books g sg 15 0 >>= fun t =>
    hQuery (wireRootN g.pos.nat (g.owner 0) 0 t.1 t.2) >>= fun ans =>
    climbM (wireBgsMerkle g.pos.nat) (sibAt g.pos sg) (g.pos.uLog - 1) 0 (g.owner 0) (merkleNodeOf ans) >>= fun nd =>
      pure (order (g.owner 0 / 2 ^ (g.pos.uLog - 1)) nd (sibAt g.pos sg (g.pos.uLog - 1) nd))) := rfl

/-- The few-time part of `sg` is what the signer sends for `g`. -/
structure FtsOk (v : Vals) (sd : List PairedVerify.Item) (g : PairedVerify.Item) (sg : ParsedSig) : Prop where
  cov : CodeW.View.Route.covered g.pos.U (signedAt sd g.pos) g.c
  guard : sg.guard = v.gv g.pos.nat (g.owner 14) (g.ch.leaf 14) (17 - g.c.digitAt g.pos.U 14 2)
  edge : ∀ r < 15, ∀ d < roundL r, sg.chainLike (1 + ftsEdgeOff r + d) =
    v.ed g.pos.nat r (g.owner r) d (g.ch.leaf r / 2 ^ (roundL r - 1 - d) ^^^ 1) (capAt g.pos.U (g.owner r) r d - g.c.digitAt g.pos.U r d)
  nonce : sg.non 4 = v.rn g.pos.nat (g.owner 0) (g.ch.leaf 0 / 2)
  /-- Every path node, made from the honest node next to it, is the honest one. -/
  path : ∀ j < g.pos.uLog, sibAt g.pos sg j (v.tr g.pos.nat j (g.owner 0 / 2 ^ j)) = v.tr g.pos.nat j (g.owner 0 / 2 ^ j ^^^ 1)

/-- **Few-time extraction.** -/
theorem fts_back (hn : ¬ Strike h v sd sw sc Q) (g : PairedVerify.Item) {sg : ParsedSig} (henc : Encodable sg) (hw : Within h Q (PairedVerify.verifyM PairedVerify.books g sg))
    (a : evalWithAnswerFn h (PairedVerify.verifyM PairedVerify.books g sg) = v.msg g.pos 0) : FtsOk v sd g sg := by
  have hu : 4 ≤ g.pos.uLog := Nat.le_add_right _ _
  have ho : g.owner 0 < 2 ^ g.pos.uLog := own_lt g (r := 0) (by decide)
  rw [fts_eq, within_bind, within_bind, within_bind, within_hQuery] at hw
  rw [fts_eq, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at a
  simp only [evalWithAnswerFn_hQuery] at hw a
  obtain ⟨w1, w2, w3, -⟩ := hw
  generalize hL : g.pos.uLog - 1 = L at *
  have hL1 : g.pos.uLog = L + 1 := by omega
  have e0 : g.owner 0 / 2 ^ L / 2 = 0 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, ← hL1]; exact Nat.div_eq_of_lt ho
  have a' := Prod.mk.inj (a.trans (show v.msg g.pos 0 = (v.tr g.pos.nat L 0, v.tr g.pos.nat L 1) by rw [← hL]; rfl))
  obtain ⟨t1, t2⟩ := order_back (f := fun i x => x = v.tr g.pos.nat L i) (by rw [e0]; exact a'.1) (by rw [e0]; exact a'.2)
  obtain ⟨c1, c2⟩ := climb_back2 (f := v.tr g.pos.nat) _ _ _ _ _ (fun j hj x y hq hit => by
    by_contra hb
    refine hn (.top g.pos (0 + j) _ x y (by omega) ?_ hq hit hb)
    rw [hL, Nat.zero_add]
    apply Nat.div_lt_of_lt_mul
    rw [← pow_add, show j + 1 + (L - j) = L + 1 by omega, ← hL1]; exact ho) w3 (by rw [Nat.zero_add]; exact t1)
  rw [t1] at t2
  have htop : TopOk v sd g.pos 0 (g.owner 0) (evalWithAnswerFn h (PairedVerify.rounds PairedVerify.books g sg 15 0)) := by
    by_contra hb
    exact hn (.owner g.pos (g.owner 0) _ ho w2 c1 hb)
  obtain ⟨_, hg, hnon, he⟩ := rounds_back hn g sg (non_lt henc (by decide)) 15 le_rfl 0 w1 htop
  refine ⟨covered_of_ok g (hg rfl) he, (hg rfl).1, fun r hr d hd => (he r hr d hd).1, hnon (by decide), fun j hj => ?_⟩
  rcases Nat.lt_or_ge j L with hlt | hge
  · have := c2 j hlt
    rwa [Nat.zero_add] at this
  · obtain rfl : j = L := by omega
    exact t2

end

end ShrincsGolfCandidate.S2769.Bind2
