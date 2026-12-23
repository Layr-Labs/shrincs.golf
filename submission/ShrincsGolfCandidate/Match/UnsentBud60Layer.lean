-- Modified 2026-12-18 by Kasimir. Apply the paired round, carry, leaf and stopped search charges.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.UnsentBud60Gen
import ShrincsGolfCandidate.Match.PairedProg
set_option debug.skipKernelTC true

/-! # The 2 → 1 → 0 → F attempt
Every successful prefix keeps its selected tree. On a miss only the
failure continuation is multiplied by the deterministic hard cap.
-/
namespace ShrincsGolfCandidate.S2769.BudU60

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2769.BudU
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono V V_pure V_bind_le V_of_compBlocks_le RCache roRun
  roRun_preserves_fresh zSign one_le_zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_pow qE_one qE_nat qE_div)
open scoped BigOperators ENNReal

variable {S : SearchFn} {U : WordFn} {D : Query → Prop} {n : Nat}
  {c : PrefixCache} {ch : RCache} {γ : Type}

theorem z_nn (i : Nat) (hi : i < 14) : 0 ≤ Next60.z i :=
  zero_le_one.trans (Next60.signs.2.2.2.1 i hi)
theorem direct_nn (i : Nat) : 0 ≤ Next60.direct i := by unfold Next60.direct; positivity
theorem failRate_nn (i : Nat) : 0 ≤ Next60.failRate i := by
  unfold Next60.failRate Match2769.Offers.freshFail Match2769.Offers.issue Match2769.Offers.skip
    Match2769.Offers.listErr Match2769.Offers.miss
  have hp : 0 ≤ Match2769.Offers.penalty := by norm_num [Match2769.Offers.penalty]
  positivity

theorem distribute {pre x cap : Nat} {s f : ℚ} (hs : zSign ^ (pre + x) ≤ qE s)
    (hf : zSign ^ (pre + cap) ≤ qE f) (sr pr Bs Bf : ℝ≥0∞) :
    zSign ^ pre * (zSign ^ x * sr * Bs + zSign ^ cap * pr * Bf) ≤
      qE s * sr * Bs + qE f * pr * Bf := by
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← pow_add, ← mul_assoc, ← mul_assoc, ← pow_add]
  exact add_le_add (mul_le_mul' (mul_le_mul' hs le_rfl) le_rfl) (mul_le_mul' (mul_le_mul' hf le_rfl) le_rfl)

/-- A cache hit reuses the selected parent and cannot introduce another search. -/
theorem paired_hit_cost (U : WordFn) (h : Hash) (seed : BitVec 128) (p : HTPos) (l : Nat) (hl : l < 3)
    (up : Node) (c : PrefixCache) (win : Selected)
    (hit : c.wins.lookup (l, htTree l p.nat) = some win) :
    compBlocks h (pairedTreeS U seed p l up c) ≤ Next60.sibC l := by
  simp only [pairedTreeS, hit, compBlocks_bind, compBlocks_pure, Nat.add_zero]
  rw [PairedVerify.NewRow.coef_blocks, PairedVerify.NewRow.cost_htLeaf]
  have e : ∀ i < 3, PairedVerify.NewRow.calls i + PairedVerify.NewRow.leafBlocks i ≤ Next60.sibC i :=
    by decide +kernel
  exact e l hl

theorem paired_hit_moment (U : WordFn) (seed : BitVec 128) (p : HTPos) (l : Nat) (hl : l < 3)
    (up : Node) (c : PrefixCache) (win : Selected)
    (hit : c.wins.lookup (l, htTree l p.nat) = some win) (ch : RCache) :
    V zSign (pairedTreeS U seed p l up c) ch ≤ qE (Next60.zT l) :=
  (V_of_compBlocks_le _ one_le_zSign _ _ (fun h => paired_hit_cost U h seed p l hl up c win hit) ch).trans
    (Next60.Bud.sib_le l hl)

attribute [local irreducible] PairedVerify.NewRow.htLeafM PairedVerify.NewRow.coefsM in
theorem paired_hit_plain (U : WordFn) (seed : BitVec 128) (p : HTPos) (l : Nat)
    (up : Node) (c : PrefixCache) (win : Selected)
    (hit : c.wins.lookup (l, htTree l p.nat) = some win) :
    OnlyQueries Plain (pairedTreeS U seed p l up c) := by
  simp only [pairedTreeS, hit]
  exact onlyQueries_bind
    (f := fun co => PairedVerify.NewRow.htLeafM l (htTree l p.nat) (p.leafAt l) co true >>=
      fun lv => pure (some (win,lv.2,c)))
    (PairedVerify.NewRow.pl_coefs seed l (htTree l p.nat)) fun co =>
      onlyQueries_bind
        (β := Option (Selected × Active × PrefixCache))
        (f := fun lv : List Node × Active => pure (some (win,lv.2,c)))
        (PairedVerify.NewRow.pl_leaf l (htTree l p.nat) (p.leafAt l) co true)
        (fun lv => onlyQueries_pure Plain (some (win,lv.2,c)))

theorem V_tree60 (C : SearchCosts60 S U) (hd : ∀ q, D q → queryTag q = 3)
    (h : Inv D n c ch) (seed : BitVec 128) (p : HTPos) (live : Live c p) {l : Nat} (hl : l < 3)
    (up : Node) (K : Option (Selected × Active × PrefixCache) → OracleComp HashSpec γ) (Bs Bf : ℝ≥0∞)
    (hs : ∀ w a c' ch', Inv D n c' ch' → Live c' p → V zSign (K (some (w,a,c'))) ch' ≤ Bs)
    (hf : ∀ ch', Inv D (n+1) (c.mark p (l+1)) ch' → V zSign (K none) ch' ≤ Bf) :
    V zSign (pairedTreeS U seed p l up c >>= K) ch ≤
      qE (Next60.stage l) * Bs + qE (Next60.failC l) * Bf := by
  rw [Next60.stage, Next60.failC, Next60.zT, qE_mul (z_nn (4+l) (by omega)), qE_mul (z_nn (11+l) (by omega))]
  cases hit : c.wins.lookup (l, htTree l p.nat) with
  | some win =>
    have hv := paired_hit_moment U seed p l hl up c win hit ch
    refine (V_bind_le _ _ _ _ Bs fun x hx => ?_).trans ((mul_le_mul' (hv.trans
      (le_mul_of_one_le_right' (show 1 ≤ qE (Next60.direct l) by
        rw [← qE_one]; exact qE_mono (Next60.direct_ok l (by omega) (by omega)).2.1))) le_rfl).trans le_self_add)
    have h' := h.pre hd (paired_hit_plain U seed p l up c win hit) hx
    obtain ⟨g,_,hg⟩ := (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support _ ch x.1).mpr ⟨x.2,hx⟩
    rw [← hg]
    simp only [pairedTreeS, hit, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    exact hs _ _ _ _ h' live
  | none =>
    simp only [pairedTreeS, hit, pairedTreeU, bind_assoc, pure_bind]
    let B := zSign ^ 1 * qE (Next60.direct l) * Bs +
      zSign ^ (Next60.HB l + Next60.mT l + 1) * qE (Next60.failRate l) * Bf
    refine (V_bind_le _ _ _ _ B fun x hx => ?_).trans
      ((mul_le_mul' (V_of_compBlocks_le _ one_le_zSign _ (Next60.newTree l)
        (fun g => (PairedVerify.NewRow.cost_leaves g seed (by omega : l < 4) _ _).le) _) le_rfl).trans
        (distribute (Next60.Bud.zT_le l hl) (by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact Next60.Bud.zC_le l hl) _ _ _ _))
    have h' := h.pre hd (PairedVerify.NewRow.pl_leaves _ _ _ _) hx
    have ha := at_ht hl p x.1.1
    have fr := h'.offer (by omega : l+1 < 4) (p := p) ⟨live,.inr hit⟩ ha
    have cr := strip_lt (by omega : l+1 < 4) up
    have fail := none_le C.same hl (C.laws.ht l hl p x.1.1 _ cr x.2 fr)
    have capH : ∀ g, compBlocks g (U (upOf p l x.1.1) (JudgeAt (l+1) (auth0Strip (l+1) up).2)
        (htShape l) (htHeight l)) ≤ Next60.HB l + Next60.mT l + 1 := by
      intro g
      refine (C.cap g (upOf p l x.1.1) _ _ _ (fun _ => 1) (Bud.one_up (one_ht _ _ _) _ _ _ _)
        (weigh_ht g l (htTree l p.nat) x.1.1) (ht_caps l hl).1).trans ?_
      rw [(ht_caps l hl).2, Next60.hard_values.1 l hl]; omega
    refine (V_two one_le_zSign _ _ x.2 capH fail (Bs := Bs) (Bf := Bf) ?_ ?_).trans
      (add_le_add (mul_le_mul' (C.ht l hl p x.1.1 _ cr _ fr) le_rfl) le_rfl)
    · rintro ⟨q,a⟩ y hy _
      exact hs _ _ _ _ (h'.win hd hl (ha.touch C.own hy) _) live
    · intro y hy _
      exact hf _ (h'.mark hd (by omega) (ha.touch C.own hy))

noncomputable def fCost (s : Nat) (B : ℝ≥0∞) : ℝ≥0∞ :=
  qE (Next60.z (1+s)) * qE (Next60.direct (4+s)) * qE (Next60.zT 3) +
    qE (Next60.z (8+s)) * qE (Next60.failRate (4+s)) * B

theorem V_fts60 (C : SearchCosts60 S U) (hd : ∀ q, D q → queryTag q = 3)
    (h : Inv D n c ch) (seed : BitVec 128) (gd : PairedVerify.Item) (live : Live c gd.pos)
    (sib : Node) (K : Option (FtsOut × List Nat) → OracleComp HashSpec γ) (B : ℝ≥0∞)
    (hs : ∀ q ch', V zSign (K (some q)) ch' ≤ qE (Next60.zT 3))
    (hf : ∀ ch', Inv D (n+1) (c.mark gd.pos 0) ch' → V zSign (K none) ch' ≤ B) :
    V zSign (pairedOffer U seed gd sib >>= K) ch ≤ fCost gd.pos.sh B := by
  have sh := sh_lt gd.pos
  have h4 : 4 ≤ gd.pos.uLog := Nat.le_add_right _ _
  have h7 : gd.pos.uLog < 7 := by unfold HTPos.uLog; omega
  simp only [pairedOffer, bind_assoc, pure_bind]
  let M := zSign ^ 1 * qE (Next60.direct (4+gd.pos.sh)) * qE (Next60.zT 3) +
    zSign ^ (Next60.FB gd.pos.sh + Next60.mF + 1) * qE (Next60.failRate (4+gd.pos.sh)) * B
  refine (V_bind_le _ _ _ _ M fun x hx => ?_).trans
    ((mul_le_mul' (V_of_compBlocks_le _ one_le_zSign _ (Next60.FS (2^gd.pos.uLog))
      (fun g => ((PairedVerify.cost_allRounds g seed gd).trans (fts_nums _ sh)).le) _) le_rfl).trans
      (distribute (Next60.Bud.fs_le _ sh)
        ((pow_le_pow_right₀ one_le_zSign (by omega)).trans (Next60.Bud.zC0_le _ sh)) _ _ _ _))
  have h' := h.pre hd (PairedVerify.plain_sign seed gd ROUNDS (by decide) []) hx
  have ha := at_fts gd.pos x.1.1 (PairedVerify.digits PairedVerify.books gd 0)
  have fr := h'.offer (by decide : 0 < 4) (p := gd.pos) ⟨live,.inl rfl⟩ ha
  have cr := strip_lt (by decide : 0 < 4) sib
  have dg := PairedVerify.head_bound gd
  have fail := none_fts_le C.same h4 h7 (C.laws.fts _ _ _ dg _ cr _ fr)
  have capF : ∀ g, compBlocks g (U (upF gd.pos x.1.1 (PairedVerify.digits PairedVerify.books gd 0)) (PairedVerify.choose0 (auth0Strip 0 sib).2)
      (ftsShape gd.pos.uLog) (gd.pos.uLog+3)) ≤ Next60.FB gd.pos.sh + Next60.mF + 1 := by
    intro g
    refine (C.cap g (upF gd.pos x.1.1 (PairedVerify.digits PairedVerify.books gd 0)) _ _ _ ftsWeight (Bud.one_up (one_fts _ _ _) _ _ _ _)
      (weigh_fts g gd.pos.nat x.1.1 _ dg) (fts_caps _ sh).1).trans ?_
    unfold HTPos.uLog
    rw [(fts_caps _ sh).2, show 4+gd.pos.sh+3 = 7+gd.pos.sh by omega, Next60.hard_values.2.2 _ sh]; omega
  refine (V_two one_le_zSign _ _ x.2 capF fail (Bs := qE (Next60.zT 3)) (Bf := B) ?_ ?_).trans
    (add_le_add (mul_le_mul' (C.fts gd.pos x.1.1 _ dg _ cr _ (h'.fresh 0 (by decide) gd.pos ⟨live,.inl rfl⟩)) le_rfl) le_rfl)
  · intro q y hy _
    exact hs _ _
  · intro y hy _
    exact hf _ (h'.mark hd (by decide) (ha.touch C.own hy))


noncomputable def step (l : Nat) (B Y : ℝ≥0∞) : ℝ≥0∞ :=
  qE (Next60.stage l) * Y + qE (Next60.failC l) * B

noncomputable def attempt (s : Nat) (B : ℝ≥0∞) : ℝ≥0∞ :=
  step 2 B (step 1 B (step 0 B (fCost s B)))

/-- Exact affine form before the deduction for already excluded positions. -/
theorem attempt_eq {s : Nat} (hs : s < 3) {X : ℚ} (hx : 0 ≤ X) :
    attempt s (qE X) =
      qE (Next60.success (Next60.fStage s) + Next60.failure (Next60.fFail s) * X) := by
  have a (l : Nat) (hl : l < 3) : 0 ≤ Next60.stage l :=
    mul_nonneg (z_nn (4+l) (by omega)) (direct_nn _)
  have b (l : Nat) (hl : l < 3) : 0 ≤ Next60.failC l :=
    mul_nonneg (z_nn (11+l) (by omega)) (failRate_nn _)
  have a0 := a 0 (by decide)
  have a1 := a 1 (by decide)
  have a2 := a 2 (by decide)
  have b0 := b 0 (by decide)
  have b1 := b 1 (by decide)
  have b2 := b 2 (by decide)
  have f := z_nn (1+s) (by omega)
  have g := z_nn (8+s) (by omega)
  have d := direct_nn (4+s)
  have r := failRate_nn (4+s)
  have op : 0 ≤ Next60.zT 3 := z_nn 7 (by decide)
  unfold attempt step fCost Next60.success Next60.failure Next60.fStage Next60.fFail
  repeat first | rw [qE_add (by positivity) (by positivity)] | rw [qE_mul (by positivity)]
  ring

theorem floor_le_attempt {s : Nat} (hs : s < 3) {X : ℚ} (hx : 0 ≤ X) :
    qE (Next60.floorAt X) ≤ attempt s (qE X) := by
  rw [attempt_eq hs hx]
  obtain ⟨a,b⟩ := Next60.floors s hs
  exact qE_mono (add_le_add a (mul_le_mul_of_nonneg_right b hx))

/-- If a position is skipped, only the part above its ordinary attempt
needs to be added back. This works even for a terminal stale position. -/
theorem skip_excess {s : Nat} (hs : s < 3) {X : ℚ} (hx : 0 ≤ X)
    (Y : ℚ) : qE Y ≤ qE (max 0 (Y - Next60.floorAt X)) + attempt s (qE X) := by
  have h : 0 ≤ Next60.floorAt X :=
    add_nonneg (by decide +kernel : 0 ≤ Next60.floorA)
      (mul_nonneg (by decide +kernel : 0 ≤ Next60.floorB) hx)
  refine le_trans ?_ (add_le_add le_rfl (floor_le_attempt hs hx))
  rw [← qE_add (le_max_left _ _) h]
  exact qE_mono ((sub_le_iff_le_add).mp (le_max_right _ _))

attribute [local irreducible] encodeSig signTopM openLayer mkSig
set_option maxHeartbeats 400000 in
theorem V_attempt60 (C : SearchCosts60 S U) (hd : ∀ q, D q → queryTag q = 3)
    (h : Inv D n c ch) (seed : BitVec 128) (t3 : Top) (r : MRVal) (gd : PairedVerify.Item)
    (hb : c.banned gd.pos = false) (K : PrefixCache ⊕ Sig → OracleComp HashSpec γ) (B : ℝ≥0∞)
    (hs : ∀ s ch', V zSign (K (.inr s)) ch' ≤ 1)
    (hf : ∀ c' ch', Inv D (n+1) c' ch' → V zSign (K (.inl c')) ch' ≤ B) :
    V zSign (pairedAttempt S U seed t3 r gd c >>= K) ch ≤
      if c.failed gd.pos then B else attempt gd.pos.sh B := by
  cases he : c.failed gd.pos
  case true =>
    simp only [pairedAttempt, he, if_true, pure_bind]
    exact hf _ _ h.mono
  case false =>
    simp only [pairedAttempt, he, Bool.false_eq_true, if_false, bind_assoc]
    unfold attempt step
    refine V_tree60 C hd h seed gd.pos ⟨hb,he⟩ (by decide : 2 < 3) _ _ _ _ ?_ ?_
    · intro w2 a2 c2 ch2 h2 l2
      simp only [bind_assoc]
      refine V_tree60 C hd h2 seed gd.pos l2 (by decide : 1 < 3) _ _ _ _ ?_ ?_
      · intro w1 a1 c1 ch1 h1 l1
        simp only [bind_assoc]
        refine V_tree60 C hd h1 seed gd.pos l1 (by decide : 0 < 3) _ _ _ _ ?_ ?_
        · intro w0 a0 c0 ch0 h0 l0
          simp only [bind_assoc]
          refine V_fts60 C hd h0 seed gd l0 _ _ _ ?_ ?_
          · rintro ⟨f,d⟩ ch'
            simp only [pure_bind, bind_assoc]
            refine (V_bind_le zSign (signTopM seed t3 gd.pos w2.word) _ ch' 1 ?_).trans ?_
            · intro x _; exact hs _ x.2
            rw [mul_one]
            exact (V_of_compBlocks_le _ one_le_zSign _ Next60.opC
              (fun g => (Sparse.cost_signTopM g seed t3 gd.pos w2.word).le) _).trans Next60.Bud.op_le
          · intro ch' h'; simp only [pure_bind]; exact hf _ _ h'
        · intro ch' h'; simp only [pure_bind]; exact hf _ _ h'
      · intro ch' h'; simp only [pure_bind]; exact hf _ _ h'
    · intro ch' h'; simp only [pure_bind]; exact hf _ _ h'

end ShrincsGolfCandidate.S2769.BudU60
