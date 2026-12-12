import ShrincsGolfCandidate.Match.UnsentBud60Gen

/-!
# Signing moment of 2,757: one attempt (`UnsentBud60Layer.lean`)

Top-down signer (`T2 -> T1 -> T0 -> FTS -> openLayerM/signTopM`) with uniform H0-LN and `c2`/`c1` caching across rejections.
`V_tree60`: one tree `l < 3` with its offers to layer `l + 1`.
`V_fts60`: the few-time top with its offers to layer `0`.
`V_attempt60`: all together, proving `≤ z(1 + sh) * k 0 + k 1 * X` on a fresh position (`L0 = 0`) and `≤ k 2 + k 3 * X` below an old leaf of layer 1 (`L0 ≠ 0`),
matching `Next60.affine` and `Next60.level` in `Next60Num.lean`.
-/

namespace ShrincsGolfCandidate.S2769.BudU60

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono V V_pure V_bind_le V_of_compBlocks_le RCache roRun
  roRun_preserves_fresh zSign one_le_zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_pow qE_one qE_nat qE_div)
open ShrincsGolfCandidate.S2769.BudU (Plain TQ FQ tag_TQ tag_FQ not_plain_TQ not_plain_FQ not_TQ_FQ tq_ask fq_ask pl_coefs pl_leafOpen pl_leaves pl_rounds only_full
  cost_leaves cost_leafOpen leafC cost_allRounds rdC lvsC opC sh_lt upOf one_up V_two)
open scoped BigOperators ENNReal

/-! ### Calls of a position -/

/-- Message calls of layer `l` for position `p`. -/
def cov (l : Nat) (p : HTPos) (q : Query) : Prop := ∃ c a b, c < 2 ^ 24 ∧ q = wireHWots l (htTree l p.nat) (p.leafAt l) c a b

theorem tag_cov {l : Nat} {p : HTPos} {q : Query} (h : cov l p q) : queryTag q = 4 := by
  obtain ⟨c, a, b, -, rfl⟩ := h; exact queryTag_wireHWots _ _ _ _ _ _
theorem pos_lt (p : HTPos) : p.lf0.val < 512 ∧ p.lf1.val < 992 ∧ p.lf2.val < 512 ∧ p.lf3.val < 412 := ⟨p.lf0.isLt, p.lf1.isLt, p.lf2.isLt, p.lf3.isLt⟩
theorem nat_lt (p : HTPos) : p.nat < 2 ^ 40 := by have := pos_lt p; unfold HTPos.nat; omega
theorem tree_lt (l : Nat) (p : HTPos) : htTree l p.nat < 2 ^ 64 := (Nat.div_le_self _ _).trans_lt ((nat_lt p).trans (by norm_num))
theorem leafAt_lt (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < htN l := by
  interval_cases l
  exacts [p.lf0.isLt, p.lf1.isLt, p.lf2.isLt, p.lf3.isLt]
theorem leafAt_lt' (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < 4096 :=
  (leafAt_lt p hl).trans_le (by interval_cases l <;> decide)

theorem cov_inj {l l' : Nat} {p p' : HTPos} {q : Query} (hl : l < 4) (hl' : l' < 4) (h : cov l p q) (h' : cov l' p' q) :
    l = l' ∧ htTree l p.nat = htTree l' p'.nat ∧ p.leafAt l = p'.leafAt l' := by
  obtain ⟨c, a, b, hc, e⟩ := h
  obtain ⟨c', a', b', hc', e'⟩ := h'
  obtain ⟨h1, h2, h3, -⟩ := wireHWots_inj (by omega) (by omega) (tree_lt l p) (tree_lt l' p') (leafAt_lt' p hl) (leafAt_lt' p' hl') hc hc' (e.symm.trans e')
  exact ⟨h1, h2, h3⟩

/-- Same leaf of layer 3, 2 or 1: same leaves above it too. -/
theorem same_up {l : Nat} (hl : l < 4) {p p' : HTPos} (h1 : htTree l p.nat = htTree l p'.nat) (h2 : p.leafAt l = p'.leafAt l) :
    p.lf3.val = p'.lf3.val ∧ (l < 3 → p.lf2.val = p'.lf2.val) ∧ (l < 2 → p.lf1.val = p'.lf1.val) := by
  have a := pos_lt p
  have b := pos_lt p'
  interval_cases l <;> simp only [htTree, htBitOffset, htHeight, HTPos.nat, HTPos.leafAt] at h1 h2 <;> omega

/-- A tree of layer `l` hangs below a leaf of layer `l + 1`. -/
theorem same_tree {l : Nat} (hl : l < 3) {p p' : HTPos} (h : htTree l p.nat = htTree l p'.nat) :
    p.lf3.val = p'.lf3.val ∧ (l < 2 → p.lf2.val = p'.lf2.val) ∧ (l < 1 → p.lf1.val = p'.lf1.val) := by
  have a := pos_lt p
  have b := pos_lt p'
  interval_cases l <;> simp only [htTree, htBitOffset, htHeight, HTPos.nat] at h <;> omega
theorem same_pos {p p' : HTPos} (h : p.nat = p'.nat) : p.lf3.val = p'.lf3.val ∧ p.lf2.val = p'.lf2.val ∧ p.lf1.val = p'.lf1.val := by
  have a := pos_lt p
  have b := pos_lt p'
  simp only [HTPos.nat] at h; omega

/-- What a top-down attempt at `p` may ask down to layer `low` (4: plain only; 3: `T2`; 2: `T2, T1`; 1: `T2, T1, T0`; 0: all including `FTS`). -/
def Mine (p : HTPos) (low : Nat) (q : Query) : Prop :=
  Plain q ∨ (low = 0 ∧ FQ p.nat q) ∨ (∃ l, low ≤ l ∧ l < 4 ∧ cov l p q) ∨ (∃ l, low ≤ l + 1 ∧ l < 3 ∧ TQ l (htTree l p.nat) q)

def Sub (c0 : RCache) (p : HTPos) (low : Nat) (c : RCache) : Prop := ∀ q, c0 q = none → ¬ Mine p low q → c q = none

theorem Mine_mono {p : HTPos} {low low' : Nat} (h : low' ≤ low) {q : Query} (hm : Mine p low q) : Mine p low' q :=
  hm.imp id (Or.imp (fun ⟨e, hf⟩ => ⟨by omega, hf⟩) (Or.imp (fun ⟨l, h1, h2, hc⟩ => ⟨l, by omega, h2, hc⟩) (fun ⟨l, h1, h2, ht⟩ => ⟨l, by omega, h2, ht⟩)))
theorem Sub_mono {c0 : RCache} {p : HTPos} {low low' : Nat} (h : low' ≤ low) {c : RCache} (hs : Sub c0 p low c) : Sub c0 p low' c :=
  fun q h0 hn => hs q h0 fun hm => hn (Mine_mono h hm)
theorem Sub_run {α : Type} {oa : OracleComp HashSpec α} {c0 : RCache} {p : HTPos} {low : Nat} (hoa : OnlyQueries (Mine p low) oa) {c : RCache}
    (hs : Sub c0 p low c) : ∀ x ∈ support (roRun oa c), Sub c0 p low x.2 :=
  fun x hx q h0 hn => roRun_preserves_fresh hoa hn c (hs q h0 hn) x hx

theorem cov_mine {l : Nat} {p : HTPos} {q : Query} (hl : l < 4) (h : cov l p q) {low : Nat} (hlow : l < low) : ¬ Mine p low q := by
  have ht := tag_cov h
  rintro (h' | ⟨-, h'⟩ | ⟨l', h1, hl', h'⟩ | ⟨l', -, hl', h'⟩)
  · have := h'.1; omega
  · have := tag_FQ h'; omega
  · have := (cov_inj hl hl' h h').1; omega
  · have := tag_TQ (by omega) h'; omega

theorem tq_mine {l : Nat} {p : HTPos} {q : Query} (hl : l < 3) (h : TQ l (htTree l p.nat) q) {low : Nat} (hlow : l + 1 < low) : ¬ Mine p low q := by
  have ht := tag_TQ (by omega) h
  rintro (h' | ⟨-, h'⟩ | ⟨l', -, hl', h'⟩ | ⟨l', h1, hl', h'⟩)
  · exact not_plain_TQ (by omega) h h'
  · exact not_TQ_FQ (by omega) h h'
  · have := tag_cov h'; omega
  · have a := h.1; have b := h'.1; rcases a with a | a <;> rcases b with b | b <;> omega

theorem fq_mine {p : HTPos} {q : Query} (h : FQ p.nat q) {low : Nat} (hlow : 0 < low) : ¬ Mine p low q := by
  have ht := tag_FQ h
  rintro (h' | ⟨e, -⟩ | ⟨l', -, -, h'⟩ | ⟨l', -, hl', h'⟩)
  · exact not_plain_FQ h h'
  · omega
  · have := tag_cov h'; omega
  · exact not_TQ_FQ (by omega) h' h

theorem strip_lt {l : Nat} (hl : l < 4) (x : Node) : (auth0Strip l x).2 < htCarryT l := Nat.mod_lt _ (by interval_cases l <;> decide)

/-- Digits of a word, or of no word. -/
def Dig (l : Nat) (ds : List Nat) : Prop := ∀ c, ds.getD c 0 ≤ htW l - 1
theorem dig_of {l : Nat} (hl : l < 4) {t : Nat} {u : BitVec 256} : Dig l ((decodeHWotsTarget l t u).getD []) := fun c => by
  cases h : decodeHWotsTarget l t u with
  | none => exact Nat.zero_le _
  | some ds =>
    have hd := target_ok hl h
    rw [Option.getD_some]
    by_cases hc : c < ds.length
    · have := hd.2.1 _ (List.getElem_mem hc)
      rw [← List.getElem_eq_getD (h := hc)]; omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _

/-! ### Parts in front of a search -/

variable {S : SearchFn} {U : WordFn} {γ : Type}

/-- Work in front of everything else, with plain calls only. -/
theorem V_pre {A : Type} {C low : Nat} {pre : OracleComp HashSpec A} (hp : OnlyQueries Plain pre) (hC : ∀ h, compBlocks h pre ≤ C) {p : HTPos} {c0 c : RCache} (hs : Sub c0 p low c)
    (k : A → OracleComp HashSpec γ) (B : ℝ≥0∞) (hk : ∀ a, a ∈ Prod.fst '' support (roRun pre c) → ∀ c, Sub c0 p low c → V zSign (k a) c ≤ B) : V zSign (pre >>= k) c ≤ zSign ^ C * B :=
  (V_bind_le zSign pre k c B fun x hx => hk _ ⟨x, hx, rfl⟩ _ (Sub_run (onlyQueries_mono (fun _ h => .inl h) hp) hs x hx)).trans
    (mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ hC c) le_rfl)

/-- A call of the joint search of tree `l`: a message call of the leaf above, or a call of the tree. -/
theorem up_ask {l : Nat} (hl : l < 3) (p : HTPos) (tips : List (List Node)) (k i n : Nat) (a b : Node) :
    cov (l + 1) p ((upOf p l tips).ask k i n a b) ∨ TQ l (htTree l p.nat) ((upOf p l tips).ask k i n a b) := by
  by_cases hk : k = htHeight l
  · exact .inl ⟨0, a, b, by norm_num, if_pos hk⟩
  · refine .inr ?_
    rw [show (upOf p l tips).ask k i n a b = (htCtx l (htTree l p.nat) tips).ask k i n a b from if_neg hk]
    exact tq_ask (by omega) (tree_lt l p) tips k i n a b
theorem up_mine {l : Nat} (hl : l < 3) {p : HTPos} {q : Query} (h : cov (l + 1) p q ∨ TQ l (htTree l p.nat) q) : Mine p (l + 1) q :=
  h.elim (fun h => .inr (.inr (.inl ⟨l + 1, le_rfl, by omega, h⟩))) fun h => .inr (.inr (.inr ⟨l, le_rfl, hl, h⟩))

/-- A call of the search of the few-time top: a message call of leaf `lf0`, or a call of the top. -/
theorem upF_ask (p : HTPos) (tops : List (Node × Node)) (k i n : Nat) (a b : Node) :
    cov 0 p ((upF p tops).ask k i n a b) ∨ FQ p.nat ((upF p tops).ask k i n a b) := by
  by_cases hk : k = p.uLog
  · exact .inl ⟨0, a, b, by norm_num, if_pos hk⟩
  · refine .inr ?_
    rw [show (upF p tops).ask k i n a b = (ftsCtx p.nat tops).ask k i n a b from if_neg hk]
    exact fq_ask (nat_lt p) tops k i n a b
theorem upF_mine {p : HTPos} {q : Query} (h : cov 0 p q ∨ FQ p.nat q) : Mine p 0 q :=
  h.elim (fun h => .inr (.inr (.inl ⟨0, Nat.zero_le _, by decide, h⟩))) fun h => .inr (.inl ⟨rfl, h⟩)

/-! ### Numbers -/

/-- The calls of the parts are those of the sheet's rows. -/
theorem nums60 : (∀ l < 3, lvsC l + (2 * htN l - 2) = Next60.tree l) ∧ opC = Next60.opC ∧
    (∀ l < 3, leafC l + 5 ≤ Next60.sibC l) ∧
    (∀ s < 3, rdC s + (2 * 2 ^ (4 + s) - 2) ≤ Next60.FS (2 ^ (4 + s)) + 1 ∧ Next60.FS (2 ^ (4 + s)) ≤ Next60.FS 64) := by decide +kernel

theorem z_nn : ∀ i < 16, 0 ≤ Next60.z i := by decide +kernel
theorem pL_nn (l : Nat) : 0 ≤ Next60.pL l := by unfold Next60.pL; positivity
theorem sib_le_tree : ∀ l < 3, Next60.sib l ≤ Next60.Sr (l + 1) * Next60.zT l := by decide +kernel

/-! ### One tree -/

/-- **One tree** `l < 3` in top-down order: leaves (`htLeavesM`), then joint search `U` offering to layer `l + 1`. -/
theorem V_tree60 (C : SearchCosts60 S U) (seed : BitVec 128) (p : HTPos) {l : Nat} (hl : l < 3) {c0 : RCache} {fresh : Prop} [Decidable fresh]
    (hfr : fresh → ∀ q, cov (l + 1) p q ∨ TQ l (htTree l p.nat) q → c0 q = none) (auth0Up : Node)
    (k : Nat ⊕ TreeSignOut → OracleComp HashSpec γ) (Bs Bf : ℝ≥0∞)
    (hs : ∀ t c, t.saved.isSome = true → Dig (l + 1) t.dsUp → Sub c0 p (l + 1) c → V zSign (k (.inr t)) c ≤ Bs)
    (hf : ∀ c, Sub c0 p (l + 1) c → V zSign (k (.inl (l + 1))) c ≤ Bf) (c : RCache) (hsub : Sub c0 p (l + 2) c) :
    V zSign (signTreeS U seed p l auth0Up >>= k) c ≤
      if fresh then qE (Next60.Sr (l + 1)) * qE (Next60.zT l) * Bs + qE (Next60.f (l + 1)) * Bf
      else qE (Next60.zC (l + 1)) * (Bs + Bf) := by
  obtain ⟨-, -, gC, -, -⟩ := Next60.signs.1 (l + 1) (by omega)
  set hc := Next60.HB l + Next60.mT l + 1 with hhc
  have eT : lvsC l + ((2 * htN l - 2) + Next60.X l) = Next60.tree l + Next60.X l := by rw [← nums60.1 l hl]; omega
  have eC : lvsC l + hc ≤ Next60.tree l + Next60.HB l + Next60.mT l + 1 := by rw [hhc, ← nums60.1 l hl]; omega
  have zT := Next60.Bud.zT_le l hl
  have zC := Next60.Bud.zC_le l hl
  obtain ⟨B, hB, hU⟩ : ∃ B : ℝ≥0∞, zSign ^ lvsC l * B ≤ (if fresh then qE (Next60.Sr (l + 1)) * qE (Next60.zT l) * Bs + qE (Next60.f (l + 1)) * Bf
        else qE (Next60.zC (l + 1)) * (Bs + Bf)) ∧
      ∀ tips cr c (K : Option ((VT × VT) × BitVec 256) → OracleComp HashSpec γ), cr < htCarryT (l + 1) → Sub c0 p (l + 2) c →
        (∀ q c, Sub c0 p (l + 1) c → V zSign (K (some q)) c ≤ Bs) → (∀ c, Sub c0 p (l + 1) c → V zSign (K none) c ≤ Bf) →
        V zSign (U (upOf p l tips) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l) >>= K) c ≤ B := by
    have sub : ∀ tips cr c, Sub c0 p (l + 2) c → ∀ x ∈ support (roRun (U (upOf p l tips) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)) c), Sub c0 p (l + 1) x.2 :=
      fun tips cr c hc' x hx => Sub_run (onlyQueries_mono (fun _ => up_mine hl) (C.onlyU (up_ask hl p tips) _ _ _)) (Sub_mono (by omega) hc') x hx
    by_cases h : fresh
    · refine ⟨sr (l + 1) * zSign ^ ((2 * htN l - 2) + Next60.X l) * Bs + zSign ^ hc * qE (Next60.pL (l + 1)) * Bf, ?_, fun tips cr c K hcr hc' ks kf => ?_⟩
      · rw [if_pos h, sr_eq]
        calc _ = qE (Next60.Sr (l + 1)) * zSign ^ (lvsC l + ((2 * htN l - 2) + Next60.X l)) * Bs +
              zSign ^ (lvsC l + hc) * qE (Next60.pL (l + 1)) * Bf := by simp only [pow_add]; ring
          _ ≤ qE (Next60.Sr (l + 1)) * qE (Next60.zT l) * Bs + qE (Next60.zC (l + 1)) * qE (Next60.pL (l + 1)) * Bf :=
              add_le_add (mul_le_mul' (mul_le_mul' le_rfl (by rw [eT]; exact zT)) le_rfl)
                (mul_le_mul' (mul_le_mul' ((pow_le_pow_right₀ one_le_zSign eC).trans zC) le_rfl) le_rfl)
          _ = _ := by
              unfold Next60.f
              rw [qE_mul (zero_le_one.trans gC)]
      · have h0 : ∀ k i n a b, c ((upOf p l tips).ask k i n a b) = none := fun k i n a b => by
          have g := up_ask hl p tips k i n a b
          exact hc' _ (hfr h _ g) (g.elim (fun g => cov_mine (by omega) g (by omega)) fun g => tq_mine hl g (by omega))
        refine (V_two one_le_zSign _ K c (fun h => C.hardU h l hl p tips _) (C.fail l hl p tips cr hcr c h0) (fun q x hx _ => ks q _ (sub tips cr c hc' x hx))
          fun x hx _ => kf _ (sub tips cr c hc' x hx)).trans ?_
        exact add_le_add (mul_le_mul' (C.joint l hl p tips cr hcr c h0) le_rfl) le_rfl
    · refine ⟨zSign ^ hc * (Bs + Bf), ?_, fun tips cr c K _ hc' ks kf => ?_⟩
      · rw [if_neg h]
        calc _ = zSign ^ (lvsC l + hc) * (Bs + Bf) := by simp only [pow_add]; ring
          _ ≤ _ := mul_le_mul' ((pow_le_pow_right₀ one_le_zSign eC).trans zC) le_rfl
      · refine (V_bind_le zSign _ K c (Bs + Bf) fun x hx => ?_).trans ?_
        · obtain ⟨o, c1⟩ := x
          cases o with
          | none => exact (kf _ (sub tips cr c hc' _ hx)).trans le_add_self
          | some q => exact (ks q _ (sub tips cr c hc' _ hx)).trans le_self_add
        · exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => C.hardU h l hl p tips _) c) le_rfl
  refine le_trans ?_ hB
  unfold signTreeS htTreeU
  simp only [bind_assoc, pure_bind]
  refine V_pre (pl_leaves _ _ _ _) (fun h => (cost_leaves h seed (by omega) _ _).le) hsub _ _ fun lv _ c2 s2 => ?_
  refine hU lv.1 _ c2 _ (strip_lt (by omega) _) s2 (fun q c3 s3 => ?_) fun c3 s3 => ?_
  · dsimp only; rw [pure_bind]; exact hs _ _ rfl (dig_of (by omega)) s3
  · dsimp only; rw [pure_bind]; exact hf _ s3

/-! ### The few-time top -/

/-- **The few-time top with its offers**: rounds (`rdC`), then `U` on `upF`. -/
theorem V_fts60 (C : SearchCosts60 S U) (seed : BitVec 128) (gd : GoodDigest) (sib : Node) (c0 : RCache) (L0 : Nat)
    (h0f : L0 = 0 → ∀ q, cov 0 gd.pos q ∨ FQ gd.pos.nat q → c0 q = none)
    (K : Option (FtsOut × List Nat) → OracleComp HashSpec γ) (Bs Bf : ℝ≥0∞)
    (hs : ∀ f d c, Dig 0 d → Sub c0 gd.pos 0 c → V zSign (K (some (f, d))) c ≤ Bs)
    (hn : ∀ c, Sub c0 gd.pos 0 c → V zSign (K none) c ≤ Bf) (c : RCache) (hsub : Sub c0 gd.pos 1 c) :
    V zSign (ftsOfferU U seed gd sib >>= K) c ≤
      if L0 = 0 then qE (Next60.Sr 0) * qE (Next60.z (1 + gd.pos.sh)) * Bs + qE (Next60.z 15) * qE (Next60.pL 0) * Bf
      else qE (Next60.z 15) * (Bs + Bf) := by
  have hs3 := sh_lt gd.pos
  have hn6 := nums60.2.2.2 gd.pos.sh hs3
  set hcF := Next60.HB 3 + Next60.mF + 1
  have zF := Next60.Bud.fs_le gd.pos.sh hs3
  have zfo := Next60.Bud.fo_le
  have ecr : (auth0Strip 0 sib).2 < htCarryT 0 := strip_lt (by decide) _
  have efo : rdC gd.pos.sh + hcF ≤ Next60.FS 64 + 1 + Next60.HB 3 + Next60.mF + 1 := by
    have := hn6.1; have := hn6.2; omega
  simp only [ftsOfferU, bind_assoc, pure_bind]
  obtain ⟨B, hB, hU⟩ : ∃ B : ℝ≥0∞, zSign ^ rdC gd.pos.sh * B ≤ (if L0 = 0 then qE (Next60.Sr 0) * qE (Next60.z (1 + gd.pos.sh)) * Bs + qE (Next60.z 15) * qE (Next60.pL 0) * Bf
        else qE (Next60.z 15) * (Bs + Bf)) ∧
      ∀ tops c (K' : Option ((VT × VT) × BitVec 256) → OracleComp HashSpec γ), Sub c0 gd.pos 1 c →
        (∀ q c, Sub c0 gd.pos 0 c → V zSign (K' (some q)) c ≤ Bs) → (∀ c, Sub c0 gd.pos 0 c → V zSign (K' none) c ≤ Bf) →
        V zSign (U (upF gd.pos tops) (accU (skipOK 0) 0 (auth0Strip 0 sib).2) (ftsShape gd.pos.uLog) gd.pos.uLog >>= K') c ≤ B := by
    have sub : ∀ tops c, Sub c0 gd.pos 1 c → ∀ x ∈ support (roRun (U (upF gd.pos tops) (accU (skipOK 0) 0 (auth0Strip 0 sib).2) (ftsShape gd.pos.uLog) gd.pos.uLog) c),
        Sub c0 gd.pos 0 x.2 :=
      fun tops c hc' x hx => Sub_run (onlyQueries_mono (fun _ => upF_mine) (C.onlyU (upF_ask gd.pos tops) _ _ _)) (Sub_mono (by omega) hc') x hx
    by_cases h : L0 = 0
    · refine ⟨sr 0 * zSign ^ ((2 * 2 ^ gd.pos.uLog - 2) + Next60.X (4 + gd.pos.sh)) * Bs + zSign ^ hcF * qE (Next60.pL 0) * Bf, ?_,
        fun tops c K' hc' ks kf => ?_⟩
      · rw [if_pos h, sr_eq]
        have e1 : zSign ^ (rdC gd.pos.sh + ((2 * 2 ^ gd.pos.uLog - 2) + Next60.X (4 + gd.pos.sh))) ≤ qE (Next60.z (1 + gd.pos.sh)) :=
          (pow_le_pow_right₀ one_le_zSign (by unfold HTPos.uLog; omega)).trans zF
        have e2 : zSign ^ (rdC gd.pos.sh + hcF) ≤ qE (Next60.z 15) :=
          (pow_le_pow_right₀ one_le_zSign efo).trans zfo
        calc _ = qE (Next60.Sr 0) * zSign ^ (rdC gd.pos.sh + ((2 * 2 ^ gd.pos.uLog - 2) + Next60.X (4 + gd.pos.sh))) * Bs +
              zSign ^ (rdC gd.pos.sh + hcF) * qE (Next60.pL 0) * Bf := by simp only [pow_add]; ring
          _ ≤ qE (Next60.Sr 0) * qE (Next60.z (1 + gd.pos.sh)) * Bs + qE (Next60.z 15) * qE (Next60.pL 0) * Bf :=
              add_le_add (mul_le_mul' (mul_le_mul' le_rfl e1) le_rfl) (mul_le_mul' (mul_le_mul' e2 le_rfl) le_rfl)
      · have h0 : ∀ k i n a b, c ((upF gd.pos tops).ask k i n a b) = none := fun k i n a b => by
          have g := upF_ask gd.pos tops k i n a b
          exact hc' _ (h0f h _ g) (g.elim (fun g => cov_mine (by decide) g (by decide)) fun g => fq_mine g (by decide))
        refine (V_two one_le_zSign _ K' c (fun h => C.hardF h gd.pos tops _) (C.failF gd.pos tops _ ecr c h0) (fun q x hx _ => ks q _ (sub tops c hc' x hx))
          fun x hx _ => kf _ (sub tops c hc' x hx)).trans ?_
        exact add_le_add (mul_le_mul' (C.fts gd.pos tops _ ecr c h0) le_rfl) le_rfl
    · refine ⟨zSign ^ hcF * (Bs + Bf), ?_, fun tops c K' hc' ks kf => ?_⟩
      · rw [if_neg h]
        calc _ = zSign ^ (rdC gd.pos.sh + hcF) * (Bs + Bf) := by simp only [pow_add]; ring
          _ ≤ _ := mul_le_mul' ((pow_le_pow_right₀ one_le_zSign efo).trans zfo) le_rfl
      · refine (V_bind_le zSign _ K' c (Bs + Bf) fun x hx => ?_).trans ?_
        · obtain ⟨o, c1⟩ := x
          cases o with
          | none => exact (kf _ (sub tops c hc' _ hx)).trans le_add_self
          | some q => exact (ks q _ (sub tops c hc' _ hx)).trans le_self_add
        · exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => C.hardF h gd.pos tops _) c) le_rfl
  refine le_trans ?_ hB
  refine (V_bind_le zSign _ _ c B fun x hx => ?_).trans (mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => (cost_allRounds h seed gd).le) c) le_rfl)
  have s1' : Sub c0 gd.pos 1 x.2 := Sub_run (onlyQueries_mono (fun _ h => .inl h) (pl_rounds _ _ _ _)) hsub x hx
  obtain ⟨⟨tops, g, eds⟩, c1⟩ := x
  dsimp only
  refine hU tops c1 _ s1' (fun q c3 s3 => ?_) fun c3 s3 => ?_
  · exact hs _ _ _ (dig_of (by decide)) s3
  · exact hn _ s3

/-! ### Opening layers after success -/

theorem cost_top (h : Hash) (seed : BitVec 128) (t3 : Top) (p : HTPos) {ds : List Nat} (hd : Dig 3 ds) : compBlocks h (signTopM seed t3 p ds) ≤ opC := by
  have g5 : grpCalls 3 (p.leafAt 3 / 4) ≤ 5 := by unfold grpCalls grpLeaves; omega
  unfold signTopM
  rw [compBlocks_bind, compBlocks_bind, cost_coefs, cost_leafOpen _ _ _ _ _ _ hd]
  simp only [compBlocks_pure, leafC, htL, htW, opC]; omega

theorem cost_openLayer (h : Hash) (seed : BitVec 128) (p : HTPos) {l : Nat} (hl : l < 3) (t : TreeSignOut) {ds : List Nat} (hd : Dig l ds) :
    compBlocks h (openLayerM seed p l t ds) ≤ if t.saved.isSome then 0 else Next60.sibC l := by
  unfold openLayerM
  cases hs : t.saved with
  | some sv => simp [compBlocks_pure]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have g5 : grpCalls l (p.leafAt l / 4) ≤ 5 := by unfold grpCalls grpLeaves; omega
    rw [compBlocks_bind, compBlocks_bind, compBlocks_pure, cost_coefs, cost_leafOpen _ _ _ _ _ _ hd, Nat.add_zero]
    have hle := nums60.2.2.1 l hl
    omega

theorem V_openLayer (seed : BitVec 128) (p : HTPos) {l : Nat} (hl : l < 3) (t : TreeSignOut) {ds : List Nat} (hd : Dig l ds)
    (k : LayerOut → OracleComp HashSpec γ) (B : ℝ≥0∞) (hk : ∀ o c, V zSign (k o) c ≤ B) (c : RCache) :
    V zSign (openLayerM seed p l t ds >>= k) c ≤ (if t.saved.isSome then 1 else qE (Next60.sib l)) * B := by
  refine (V_bind_le zSign _ k c B fun x _ => hk x.1 x.2).trans (mul_le_mul' ?_ le_rfl)
  refine (V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => cost_openLayer h seed p hl t hd) c).trans ?_
  split_ifs
  · rw [pow_zero]
  · exact Next60.Bud.sib_le l hl

/-! ### Arithmetic of one attempt -/

theorem att60_le (L0 s : Nat) (hs : s < 3) {X : ℚ} (hX : 0 ≤ X) :
    (if L0 = 0 then
      qE (Next60.Sr 3) * qE (Next60.zT 2) * (qE (Next60.Sr 2) * qE (Next60.zT 1) * (qE (Next60.Sr 1) * qE (Next60.zT 0) *
        (qE (Next60.Sr 0) * qE (Next60.z (1 + s)) * qE (Next60.zT 3) + qE (Next60.z 15) * qE (Next60.pL 0) * qE X) + qE (Next60.f 1) * qE X) + qE (Next60.f 2) * qE X) + qE (Next60.f 3) * qE X
    else
      qE (Next60.Sr 3) * qE (Next60.zT 2) * (qE (Next60.Sr 2) * qE (Next60.zT 1) * (qE (Next60.zC 1) * (qE (Next60.z 15) * (qE (Next60.zT 3) + qE X) + qE X)) + qE (Next60.f 2) * qE X) + qE (Next60.f 3) * qE X) ≤
    if L0 = 0 then qE (Next60.z (1 + s)) * qE (Next60.k 0) + qE (Next60.k 1) * qE X else qE (Next60.k 2) + qE (Next60.k 3) * qE X := by
  obtain ⟨s1, -, s7, -, -⟩ := Next60.signs
  obtain ⟨k0, k1, k2, k3, -⟩ := Next60.affine
  have o := fun l (hl : l < 4) => zero_le_one.trans (s1 l hl).1
  have o2 := fun l (hl : l < 4) => zero_le_one.trans (s1 l hl).2.1
  have o3 := fun l (hl : l < 4) => zero_le_one.trans (s1 l hl).2.2.1
  have o5 := fun l (hl : l < 4) => (s1 l hl).2.2.2.2
  have a0 := o 0 (by decide); have a1 := o 1 (by decide); have a2 := o 2 (by decide); have a3 := o 3 (by decide)
  have b0 := o2 0 (by decide); have b1 := o2 1 (by decide); have b2 := o2 2 (by decide); have b3 := o2 3 (by decide)
  have c1 := o3 1 (by decide); have f1 := o5 1 (by decide); have f2 := o5 2 (by decide); have f3 := o5 3 (by decide)
  have zs := z_nn (1 + s) (by omega); have z15 := z_nn 15 (by decide); have p0 := pL_nn 0
  have kn0 := s7 0 (by decide); have kn1 := s7 1 (by decide); have kn2 := s7 2 (by decide); have kn3 := s7 3 (by decide)
  by_cases h : L0 = 0
  · rw [if_pos h, if_pos h]
    have eL : qE (Next60.z (1 + s) * (Next60.Sr 3 * Next60.zT 2 * Next60.Sr 2 * Next60.zT 1 * Next60.Sr 1 * Next60.zT 0 * Next60.Sr 0 * Next60.zT 3) +
        (Next60.f 3 + Next60.Sr 3 * Next60.zT 2 * Next60.f 2 + Next60.Sr 3 * Next60.zT 2 * Next60.Sr 2 * Next60.zT 1 * Next60.f 1 +
          Next60.Sr 3 * Next60.zT 2 * Next60.Sr 2 * Next60.zT 1 * Next60.Sr 1 * Next60.zT 0 * (Next60.z 15 * Next60.pL 0)) * X) =
        qE (Next60.Sr 3) * qE (Next60.zT 2) * (qE (Next60.Sr 2) * qE (Next60.zT 1) * (qE (Next60.Sr 1) * qE (Next60.zT 0) *
          (qE (Next60.Sr 0) * qE (Next60.z (1 + s)) * qE (Next60.zT 3) + qE (Next60.z 15) * qE (Next60.pL 0) * qE X) + qE (Next60.f 1) * qE X) + qE (Next60.f 2) * qE X) + qE (Next60.f 3) * qE X := by
      repeat first | rw [qE_add (by positivity) (by positivity)] | rw [qE_mul (by positivity)]
      ring
    rw [← eL, ← qE_mul zs, ← qE_mul kn1, ← qE_add (by positivity) (by positivity)]
    exact qE_mono (add_le_add (mul_le_mul_of_nonneg_left k0 zs) (mul_le_mul_of_nonneg_right k1 hX))
  · rw [if_neg h, if_neg h]
    have eL : qE (Next60.Sr 3 * Next60.zT 2 * Next60.Sr 2 * Next60.zT 1 * Next60.zC 1 * Next60.z 15 * Next60.zT 3 +
        (Next60.f 3 + Next60.Sr 3 * Next60.zT 2 * Next60.f 2 + Next60.Sr 3 * Next60.zT 2 * Next60.Sr 2 * Next60.zT 1 * (Next60.zC 1 + Next60.zC 1 * Next60.z 15)) * X) =
        qE (Next60.Sr 3) * qE (Next60.zT 2) * (qE (Next60.Sr 2) * qE (Next60.zT 1) * (qE (Next60.zC 1) * (qE (Next60.z 15) * (qE (Next60.zT 3) + qE X) + qE X)) + qE (Next60.f 2) * qE X) + qE (Next60.f 3) * qE X := by
      repeat first | rw [qE_add (by positivity) (by positivity)] | rw [qE_mul (by positivity)]
      ring
    rw [← eL, ← qE_mul kn3, ← qE_add kn2 (by positivity)]
    exact qE_mono (add_le_add k2 (mul_le_mul_of_nonneg_right k3 hX))

attribute [local irreducible] signTreeS ftsOfferU signTopM openLayerM getTreeS Next60.Sr Next60.zT Next60.f Next60.zC Next60.z Next60.pL Next60.sib Next60.k

/-- **One attempt (top-down, with `c2`/`c1` cache).** -/
theorem V_attempt60 (C : SearchCosts60 S U) (seed : BitVec 128) (t3 : Top) (c2 c1 : Option TreeCache) (r : RVal) (gd : GoodDigest) (c0 : RCache) (L0 : Nat)
    (hc2 : ∀ tc, c2 = some tc → Dig 3 tc.dsUp)
    (hc1 : ∀ tc, c1 = some tc → Dig 2 tc.dsUp)
    (hfr2 : c2 = none → ∀ q, cov 3 gd.pos q ∨ TQ 2 (htTree 2 gd.pos.nat) q → c0 q = none)
    (hfr1 : c1 = none → ∀ q, cov 2 gd.pos q ∨ TQ 1 (htTree 1 gd.pos.nat) q → c0 q = none)
    (hfr0 : L0 = 0 → ∀ q, cov 1 gd.pos q ∨ cov 0 gd.pos q ∨ TQ 0 (htTree 0 gd.pos.nat) q ∨ FQ gd.pos.nat q → c0 q = none)
    (k : (Nat × Option TreeCache × Option TreeCache) ⊕ Sig → OracleComp HashSpec γ) (X : ℚ) (hX : 0 ≤ X)
    (hkf : ∀ l tc2? tc1? c, l < 4 → (l < 3 → tc2?.isSome = true) → (l < 2 → tc1?.isSome = true) →
      (∀ tc, tc2? = some tc → Dig 3 tc.dsUp) → (∀ tc, tc1? = some tc → Dig 2 tc.dsUp) →
      Sub c0 gd.pos l c → V zSign (k (.inl (l, tc2?, tc1?))) c ≤ qE X)
    (hks : ∀ s c, V zSign (k (.inr s)) c ≤ 1) :
    V zSign (signAttemptS S U seed t3 c2 c1 r gd >>= k) c0 ≤
      if L0 = 0 then qE (Next60.z (1 + gd.pos.sh)) * qE (Next60.k 0) + qE (Next60.k 1) * qE X
      else qE (Next60.k 2) + qE (Next60.k 3) * qE X := by
  have opz : zSign ^ opC ≤ qE (Next60.zT 3) := by rw [nums60.2.1]; exact Next60.Bud.op_le
  have hs1 := sib_le_tree 1 (by decide)
  have hs2 := sib_le_tree 2 (by decide)
  have s1q : qE (Next60.sib 1) ≤ qE (Next60.Sr 2) * qE (Next60.zT 1) := by
    rw [← qE_mul (zero_le_one.trans (Next60.signs.1 2 (by decide)).1)]; exact qE_mono hs1
  have s2q : qE (Next60.sib 2) ≤ qE (Next60.Sr 3) * qE (Next60.zT 2) := by
    rw [← qE_mul (zero_le_one.trans (Next60.signs.1 3 (by decide)).1)]; exact qE_mono hs2
  refine le_trans ?_ (att60_le L0 gd.pos.sh (sh_lt gd.pos) hX)
  -- Continuation after T1 (independent of whether T2/T1 were cached, scaled by `M : ℝ≥0∞` for openLayerM 2 & 1!)
  have afterT1 : ∀ (t2 t1 : TreeSignOut) (M : ℝ≥0∞),
      Dig 3 t2.dsUp → Dig 2 t1.dsUp →
      (if t2.saved.isSome then 1 else qE (Next60.sib 2)) * (if t1.saved.isSome then 1 else qE (Next60.sib 1)) ≤ M →
      ∀ c, Sub c0 gd.pos 2 c →
      V zSign ((signTreeS U seed gd.pos 0 ((authPath 1 (gd.pos.leafAt 1) t1.pair).1.getD 0 0) >>= fun
        | .inl e => pure (.inl (e, some ⟨t2.pair, t2.dsUp⟩, some ⟨t1.pair, t1.dsUp⟩))
        | .inr t0 => ftsOfferU U seed gd ((authPath 0 (gd.pos.leafAt 0) t0.pair).1.getD 0 0) >>= fun
          | none => pure (.inl (0, some ⟨t2.pair, t2.dsUp⟩, some ⟨t1.pair, t1.dsUp⟩))
          | some (f, d0) => do
            let o3 ← signTopM seed t3 gd.pos t2.dsUp
            let o2 ← openLayerM seed gd.pos 2 t2 t1.dsUp
            let o1 ← openLayerM seed gd.pos 1 t1 t0.dsUp
            let o0 ← openLayerM seed gd.pos 0 t0 d0
            pure (.inr (encodeSig (mkSig r gd.pos f fun l => [o0, o1, o2, o3].getD l o3)))) >>= k) c ≤
      if L0 = 0 then
        qE (Next60.Sr 1) * qE (Next60.zT 0) * (qE (Next60.Sr 0) * qE (Next60.z (1 + gd.pos.sh)) * (qE (Next60.zT 3) * M) + qE (Next60.z 15) * qE (Next60.pL 0) * qE X) + qE (Next60.f 1) * qE X
      else
        qE (Next60.zC 1) * (qE (Next60.z 15) * (qE (Next60.zT 3) * M + qE X) + qE X) := by
    intro t2 t1 M hd3 hd2 hM c s2
    rw [bind_assoc]
    refine (V_tree60 C seed gd.pos (l := 0) (by decide) (fresh := L0 = 0)
      (fun h q hq => hfr0 h q (hq.elim (fun a => .inl a) (fun a => .inr (.inr (.inl a))))) _ _
      (if L0 = 0 then qE (Next60.Sr 0) * qE (Next60.z (1 + gd.pos.sh)) * (qE (Next60.zT 3) * M) + qE (Next60.z 15) * qE (Next60.pL 0) * qE X
       else qE (Next60.z 15) * (qE (Next60.zT 3) * M + qE X)) (qE X)
      (fun t0 c3 ht0 hd1 s1 => ?_) (fun c3 s1 => ?_) c s2).trans (by by_cases hL : L0 = 0 <;> simp [hL])
    · dsimp only
      rw [bind_assoc]
      refine V_fts60 C seed gd _ c0 L0 (fun h q hq => hfr0 h q (hq.elim (fun a => .inr (.inl a)) (fun a => .inr (.inr (.inr a))))) _
        (qE (Next60.zT 3) * M) (qE X) (fun f d0 c4 hd0 _ => ?_) (fun c4 s0 => ?_) c3 s1
      · dsimp only
        simp only [bind_assoc]
        refine (V_bind_le zSign _ _ c4 M fun x _ => ?_).trans (mul_le_mul' ((V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => cost_top h seed t3 gd.pos hd3) c4).trans opz) le_rfl)
        refine (V_openLayer seed gd.pos (by decide) t2 hd2 _ ((if t1.saved.isSome then 1 else qE (Next60.sib 1)) * 1) (fun o2 c5 => ?_) x.2).trans ?_
        · refine V_openLayer seed gd.pos (by decide) t1 hd1 _ 1 (fun o1 c6 => ?_) c5
          refine (V_openLayer seed gd.pos (by decide) t0 hd0 _ 1 (fun o0 c7 => ?_) c6).trans (by rw [if_pos ht0, one_mul])
          rw [pure_bind]; exact hks _ _
        · rw [mul_one]; exact hM
      · dsimp only; rw [pure_bind]; exact hkf 0 _ _ c4 (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ h => Option.some.inj h ▸ hd3) (fun _ h => Option.some.inj h ▸ hd2) s0
    · dsimp only; rw [pure_bind]; exact hkf 1 _ _ c3 (by decide) (fun _ => rfl) (fun _ => rfl) (fun _ h => Option.some.inj h ▸ hd3) (fun _ h => Option.some.inj h ▸ hd2) s1
  -- Continuation after T2
  have afterT2 : ∀ (t2 : TreeSignOut), Dig 3 t2.dsUp → ∀ c, Sub c0 gd.pos 3 c →
      V zSign ((getTreeS U seed gd.pos 1 ((authPath 2 (gd.pos.leafAt 2) t2.pair).1.getD 0 0) c1 >>= fun
        | .inl e => pure (.inl (e, some ⟨t2.pair, t2.dsUp⟩, none))
        | .inr t1 => signTreeS U seed gd.pos 0 ((authPath 1 (gd.pos.leafAt 1) t1.pair).1.getD 0 0) >>= fun
          | .inl e => pure (.inl (e, some ⟨t2.pair, t2.dsUp⟩, some ⟨t1.pair, t1.dsUp⟩))
          | .inr t0 => ftsOfferU U seed gd ((authPath 0 (gd.pos.leafAt 0) t0.pair).1.getD 0 0) >>= fun
            | none => pure (.inl (0, some ⟨t2.pair, t2.dsUp⟩, some ⟨t1.pair, t1.dsUp⟩))
            | some (f, d0) => do
              let o3 ← signTopM seed t3 gd.pos t2.dsUp
              let o2 ← openLayerM seed gd.pos 2 t2 t1.dsUp
              let o1 ← openLayerM seed gd.pos 1 t1 t0.dsUp
              let o0 ← openLayerM seed gd.pos 0 t0 d0
              pure (.inr (encodeSig (mkSig r gd.pos f fun l => [o0, o1, o2, o3].getD l o3)))) >>= k) c ≤
      if L0 = 0 then
        qE (Next60.Sr 2) * qE (Next60.zT 1) * (qE (Next60.Sr 1) * qE (Next60.zT 0) *
          (qE (Next60.Sr 0) * qE (Next60.z (1 + gd.pos.sh)) * (qE (Next60.zT 3) * (if t2.saved.isSome then 1 else qE (Next60.sib 2))) + qE (Next60.z 15) * qE (Next60.pL 0) * qE X) + qE (Next60.f 1) * qE X) + qE (Next60.f 2) * qE X
      else
        qE (Next60.Sr 2) * qE (Next60.zT 1) * (qE (Next60.zC 1) * (qE (Next60.z 15) * (qE (Next60.zT 3) * (if t2.saved.isSome then 1 else qE (Next60.sib 2)) + qE X) + qE X)) + qE (Next60.f 2) * qE X := by
    intro t2 hd3 c s3
    set M2 := if t2.saved.isSome then (1 : ℝ≥0∞) else qE (Next60.sib 2)
    have h1_le_M : (1 : ℝ≥0∞) ≤ qE (Next60.Sr 2) * qE (Next60.zT 1) := by
      have := Next60.signs.1 2 (by decide)
      have := Next60.signs.1 1 (by decide)
      have h1' : (1 : ℚ) ≤ Next60.Sr 2 * Next60.zT 1 := one_le_mul_of_one_le_of_one_le (Next60.signs.1 2 (by decide)).1 (Next60.signs.1 1 (by decide)).2.1
      rw [← qE_one, ← qE_mul (zero_le_one.trans (Next60.signs.1 2 (by decide)).1)]; exact qE_mono h1'
    cases hcc1 : c1 with
    | some tc1 =>
      rw [getTreeS, pure_bind]
      dsimp only
      refine (afterT1 t2 ⟨tc1.pair, none, tc1.dsUp⟩ (M2 * qE (Next60.sib 1)) hd3 (hc1 tc1 hcc1) (by simp [M2]) c (Sub_mono (by omega) s3)).trans ?_
      by_cases hL : L0 = 0
      · rw [if_pos hL, if_pos hL]
        refine le_trans ?_ le_self_add
        calc qE (Next60.Sr 1) * qE (Next60.zT 0) * (qE (Next60.Sr 0) * qE (Next60.z (1 + gd.pos.sh)) * (qE (Next60.zT 3) * (M2 * qE (Next60.sib 1))) + qE (Next60.z 15) * qE (Next60.pL 0) * qE X) + qE (Next60.f 1) * qE X
            ≤ qE (Next60.Sr 1) * qE (Next60.zT 0) * (qE (Next60.Sr 0) * qE (Next60.z (1 + gd.pos.sh)) * (qE (Next60.zT 3) * (M2 * (qE (Next60.Sr 2) * qE (Next60.zT 1)))) +
                qE (Next60.Sr 2) * qE (Next60.zT 1) * (qE (Next60.z 15) * qE (Next60.pL 0) * qE X)) + qE (Next60.Sr 2) * qE (Next60.zT 1) * (qE (Next60.f 1) * qE X) := by
              refine add_le_add (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl s1q))) (le_mul_of_one_le_left' h1_le_M))) (le_mul_of_one_le_left' h1_le_M)
          _ = _ := by ring
      · rw [if_neg hL, if_neg hL]
        refine le_trans ?_ le_self_add
        calc qE (Next60.zC 1) * (qE (Next60.z 15) * (qE (Next60.zT 3) * (M2 * qE (Next60.sib 1)) + qE X) + qE X)
            ≤ qE (Next60.zC 1) * (qE (Next60.z 15) * (qE (Next60.zT 3) * (M2 * (qE (Next60.Sr 2) * qE (Next60.zT 1))) + qE (Next60.Sr 2) * qE (Next60.zT 1) * qE X) + qE (Next60.Sr 2) * qE (Next60.zT 1) * qE X) := by
              refine mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl s1q)) (le_mul_of_one_le_left' h1_le_M))) (le_mul_of_one_le_left' h1_le_M))
          _ = _ := by ring
    | none =>
      rw [getTreeS, bind_assoc]
      refine (V_tree60 C seed gd.pos (l := 1) (by decide) (fresh := True) (fun _ => hfr1 hcc1) _ _
        (if L0 = 0 then qE (Next60.Sr 1) * qE (Next60.zT 0) * (qE (Next60.Sr 0) * qE (Next60.z (1 + gd.pos.sh)) * (qE (Next60.zT 3) * M2) + qE (Next60.z 15) * qE (Next60.pL 0) * qE X) + qE (Next60.f 1) * qE X
         else qE (Next60.zC 1) * (qE (Next60.z 15) * (qE (Next60.zT 3) * M2 + qE X) + qE X)) (qE X)
        (fun t1 c2 ht1 hd2 s2 => by dsimp only; exact afterT1 t2 t1 M2 hd3 hd2 (by rw [if_pos ht1, mul_one]) c2 s2)
        (fun c2 s2 => by dsimp only; rw [pure_bind]; exact hkf 2 _ _ c2 (by decide) (fun _ => rfl) (fun h => by omega) (fun _ h => Option.some.inj h ▸ hd3) (fun _ h => by cases h) s2) c s3).trans ?_
      rw [if_pos trivial]
      by_cases hL : L0 = 0 <;> simp [hL]
  -- Top step: T2
  unfold signAttemptS
  dsimp only
  have h1_le_M2 : (1 : ℝ≥0∞) ≤ qE (Next60.Sr 3) * qE (Next60.zT 2) := by
    have h1' : (1 : ℚ) ≤ Next60.Sr 3 * Next60.zT 2 := one_le_mul_of_one_le_of_one_le (Next60.signs.1 3 (by decide)).1 (Next60.signs.1 2 (by decide)).2.1
    rw [← qE_one, ← qE_mul (zero_le_one.trans (Next60.signs.1 3 (by decide)).1)]; exact qE_mono h1'
  cases hcc2 : c2 with
  | some tc2 =>
    rw [getTreeS, bind_assoc, pure_bind]
    dsimp only
    refine (afterT2 ⟨tc2.pair, none, tc2.dsUp⟩ (hc2 tc2 hcc2) c0 (fun _ h _ => h)).trans ?_
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    by_cases hL : L0 = 0
    · rw [if_pos hL, if_pos hL]
      refine le_trans ?_ le_self_add
      calc qE (Next60.Sr 2) * qE (Next60.zT 1) * (qE (Next60.Sr 1) * qE (Next60.zT 0) * (qE (Next60.Sr 0) * qE (Next60.z (1 + gd.pos.sh)) * (qE (Next60.zT 3) * qE (Next60.sib 2)) + qE (Next60.z 15) * qE (Next60.pL 0) * qE X) + qE (Next60.f 1) * qE X) + qE (Next60.f 2) * qE X
          ≤ qE (Next60.Sr 2) * qE (Next60.zT 1) * (qE (Next60.Sr 1) * qE (Next60.zT 0) * (qE (Next60.Sr 0) * qE (Next60.z (1 + gd.pos.sh)) * (qE (Next60.zT 3) * (qE (Next60.Sr 3) * qE (Next60.zT 2))) +
              qE (Next60.Sr 3) * qE (Next60.zT 2) * (qE (Next60.z 15) * qE (Next60.pL 0) * qE X)) + qE (Next60.Sr 3) * qE (Next60.zT 2) * (qE (Next60.f 1) * qE X)) + qE (Next60.Sr 3) * qE (Next60.zT 2) * (qE (Next60.f 2) * qE X) := by
            refine add_le_add (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl s2q)) (le_mul_of_one_le_left' h1_le_M2))) (le_mul_of_one_le_left' h1_le_M2))) (le_mul_of_one_le_left' h1_le_M2)
        _ = _ := by ring
    · rw [if_neg hL, if_neg hL]
      refine le_trans ?_ le_self_add
      calc qE (Next60.Sr 2) * qE (Next60.zT 1) * (qE (Next60.zC 1) * (qE (Next60.z 15) * (qE (Next60.zT 3) * qE (Next60.sib 2) + qE X) + qE X)) + qE (Next60.f 2) * qE X
          ≤ qE (Next60.Sr 2) * qE (Next60.zT 1) * (qE (Next60.zC 1) * (qE (Next60.z 15) * (qE (Next60.zT 3) * (qE (Next60.Sr 3) * qE (Next60.zT 2)) + qE (Next60.Sr 3) * qE (Next60.zT 2) * qE X) + qE (Next60.Sr 3) * qE (Next60.zT 2) * qE X)) + qE (Next60.Sr 3) * qE (Next60.zT 2) * (qE (Next60.f 2) * qE X) := by
            refine add_le_add (mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl s2q) (le_mul_of_one_le_left' h1_le_M2))) (le_mul_of_one_le_left' h1_le_M2)))) (le_mul_of_one_le_left' h1_le_M2)
        _ = _ := by ring
  | none =>
    rw [getTreeS, bind_assoc]
    refine (V_tree60 C seed gd.pos (l := 2) (by decide) (fresh := True) (fun _ => hfr2 hcc2) _ _
      (if L0 = 0 then qE (Next60.Sr 2) * qE (Next60.zT 1) * (qE (Next60.Sr 1) * qE (Next60.zT 0) * (qE (Next60.Sr 0) * qE (Next60.z (1 + gd.pos.sh)) * qE (Next60.zT 3) + qE (Next60.z 15) * qE (Next60.pL 0) * qE X) + qE (Next60.f 1) * qE X) + qE (Next60.f 2) * qE X
       else qE (Next60.Sr 2) * qE (Next60.zT 1) * (qE (Next60.zC 1) * (qE (Next60.z 15) * (qE (Next60.zT 3) + qE X) + qE X)) + qE (Next60.f 2) * qE X) (qE X)
      (fun t2 c3 ht2 hd3 s3 => by dsimp only; exact (afterT2 t2 hd3 c3 s3).trans (by simp [ht2]))
      (fun c3 s3 => by dsimp only; rw [pure_bind]; exact hkf 3 _ _ c3 (by decide) (fun h => by omega) (fun h => by omega) (fun _ h => by cases h) (fun _ h => by cases h) s3) c0 (fun _ h _ => h)).trans ?_
    rw [if_pos trivial]
    by_cases hL : L0 = 0 <;> simp [hL]

end ShrincsGolfCandidate.S2769.BudU60
