import ShrincsGolfCandidate.S2795.BudVCost
import ShrincsGolfCandidate.S2795.BudVSearch

/-! # Signing moment: one layer and one attempt (`BudVLayer.lean`) -/

namespace ShrincsGolfCandidate.S2795.Budgets.SignV

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open scoped BigOperators ENNReal

/-! ### Counter calls of a position -/

/-- Counter calls of layer `l` for position `p`. -/
def cov (l : Nat) (p : HTPos) (q : Query) : Prop := ∃ c a b, c < 2 ^ 24 ∧ q = wireHWots l (htTree l p.nat) (p.leafAt l) c a b

theorem tag_cov {l : Nat} {p : HTPos} {q : Query} (h : cov l p q) : queryTag q = 4 := by
  obtain ⟨c, a, b, -, rfl⟩ := h; exact queryTag_wireHWots _ _ _ _ _ _

theorem tree_lt (l : Nat) (p : HTPos) : htTree l p.nat < 2 ^ 64 :=
  (Nat.div_le_self _ _).trans_lt (p.nat_lt.trans (by norm_num))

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
  have a := p.lt
  have b := p'.lt
  interval_cases l <;> simp only [htTree, htBitOffset, htHeight, HTPos.nat, HTPos.leafAt] at h1 h2 <;> omega

/-- During an attempt at `p`, up to layer `L`, only low calls and counter calls of `p` become known. -/
def Sub (c0 : RCache) (p : HTPos) (L : Nat) (c : RCache) : Prop := ∀ q, c0 q = none → ¬ (Low q ∨ ∃ l, l < L ∧ cov l p q) → c q = none

theorem Sub_mono {c0 : RCache} {p : HTPos} {L L' : Nat} {c : RCache} (hL : L ≤ L') (hs : Sub c0 p L c) : Sub c0 p L' c :=
  fun q h0 hn => hs q h0 fun hh => hn (hh.imp id fun ⟨l, hl, h⟩ => ⟨l, by omega, h⟩)

theorem Sub_run {α : Type} {oa : OracleComp HashSpec α} (hoa : OnlyQueries Low oa) {c0 : RCache} {p : HTPos} {L : Nat} {c : RCache}
    (hs : Sub c0 p L c) : ∀ x ∈ support (roRun oa c), Sub c0 p L x.2 :=
  fun x hx q h0 hn => roRun_preserves_fresh hoa (fun hq => hn (Or.inl hq)) c (hs q h0 hn) x hx

theorem Sub_cache {c0 : RCache} {p : HTPos} {L l : Nat} {c : RCache} (hs : Sub c0 p L c) {q0 : Query} (hl : l < L) (hq : cov l p q0) (u : BitVec 256) :
    Sub c0 p L (c.cacheQuery q0 u) := by
  intro q h0 hn
  rw [QueryCache.cacheQuery_of_ne]
  · exact hs q h0 hn
  · rintro rfl; exact hn (Or.inr ⟨l, hl, hq⟩)

/-! ### One layer -/

theorem strip_lt {l : Nat} (hl : l < 4) (x : Node) : (auth0Strip l x).2 < htCarryT l :=
  Nat.mod_lt _ (by interval_cases l <;> decide)

theorem ctr_lt {l : Nat} (hl : l < 4) : htMaxCtr l < 2 ^ 24 := by interval_cases l <;> decide

/-- Work `pre`, counter search, work `rest`. -/
theorem V_shape {A γ : Type} {l : Nat} (hl : l < 4) (p : HTPos) (msg : Node × Node) (c0 : RCache) (L0 : Nat) (hfr : L0 ≤ l → ∀ q, cov l p q → c0 q = none)
    (pre : OracleComp HashSpec A) (nd : A → Node) (rest : A → Nat → List Nat → OracleComp HashSpec LayerOut)
    (hp : OnlyQueries Low pre ∧ ∀ h, compBlocks h pre ≤ sibC l)
    (hr : ∀ a ctr ds, WotsOK l ds → OnlyQueries Low (rest a ctr ds) ∧ ∀ h, compBlocks h (rest a ctr ds) ≤ restC l)
    (k : Option LayerOut → OracleComp HashSpec γ) (Xs Xf : ℚ) (hXs : 0 ≤ Xs) (hXf : 0 ≤ Xf)
    (hks : ∀ o c, Sub c0 p (l + 1) c → V zSign (k (some o)) c ≤ qE Xs) (hkf : ∀ c, Sub c0 p (l + 1) c → V zSign (k none) c ≤ qE Xf)
    (c : RCache) (hsub : Sub c0 p l c) :
    V zSign (pre >>= fun a => searchSkipM (fun ctr => wireHWots l (htTree l p.nat) (p.leafAt l) ctr msg.1 msg.2)
      (decodeHWotsTarget l (auth0Strip l (nd a)).2) (skipOK l) (htMaxCtr l) 0 SKIP_K >>= fun r => match r with
        | none => k none
        | some x => rest a x.1 x.2 >>= fun o => k (some o)) c ≤ qE (hbRec L0 l Xs Xf) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := sib_nn l hl
  have hcov : ∀ s, s < htMaxCtr l → cov l p (wireHWots l (htTree l p.nat) (p.leafAt l) s msg.1 msg.2) :=
    fun s hs => ⟨s, _, _, hs.trans (ctr_lt hl), rfl⟩
  have hR : ∀ c' s u, s < htMaxCtr l → Sub c0 p (l + 1) c' → Sub c0 p (l + 1) (c'.cacheQuery (wireHWots l (htTree l p.nat) (p.leafAt l) s msg.1 msg.2) u) :=
    fun c' s u hs hc => Sub_cache hc (Nat.lt_succ_self l) (hcov s hs) u
  have hinj : ∀ s s', s < htMaxCtr l → s' < htMaxCtr l → wireHWots l (htTree l p.nat) (p.leafAt l) s msg.1 msg.2 =
      wireHWots l (htTree l p.nat) (p.leafAt l) s' msg.1 msg.2 → s = s' := fun s s' hs hs' e =>
    (wireHWots_inj (by omega) (by omega) (tree_lt l p) (tree_lt l p) (leafAt_lt' p hl) (leafAt_lt' p hl) (hs.trans (ctr_lt hl)) (hs'.trans (ctr_lt hl)) e).2.2.2.1
  have hVp : V zSign pre c ≤ zSign ^ sibC l := V_of_compBlocks_le zSign one_le_zSign pre _ hp.2 c
  have hgs : ∀ a c' ctr ds u, Sub c0 p (l + 1) c' → decodeHWotsTarget l (auth0Strip l (nd a)).2 u = some ds →
      V zSign (rest a ctr ds >>= fun o => k (some o)) c' ≤ zSign ^ restC l * qE Xs := by
    intro a c' ctr ds u hc hd
    obtain ⟨r1, r2⟩ := hr a ctr ds (target_ok hl hd)
    exact (V_bind_le zSign (rest a ctr ds) (fun o => k (some o)) c' (qE Xs) fun x hx => hks x.1 x.2 (Sub_run r1 hc x hx)).trans
      (mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ r2 c') le_rfl)
  by_cases hL : L0 ≤ l
  · refine (V_bind_le zSign pre _ c (qE (Sheet.Sr l) * (zSign ^ restC l * qE Xs) +
      ((zSign * qE (1 - hit l)) ^ htMaxCtr l + zSign ^ htMaxCtr l * qE (skq l) ^ (SKIP_K + 1)) * qE Xf) fun x hx => ?_).trans ?_
    · have hs1 := Sub_run hp.1 hsub x hx
      refine V_search_cont zSign (qE (Sheet.Sr l)) (qE (skq l)) one_le_zSign (fun ctr => wireHWots l (htTree l p.nat) (p.leafAt l) ctr msg.1 msg.2)
        (decodeHWotsTarget l (auth0Strip l (nd x.1)).2) (skipOK l) (htMaxCtr l) (fun _ _ => blocks_wireHWots _ _ _ _ _ _) hinj
        (fun r => match r with
          | none => k none
          | some y => rest x.1 y.1 y.2 >>= fun o => k (some o)) (zSign ^ restC l * qE Xs) (qE Xf) (Sub c0 p (l + 1)) hR
        (fun c' ctr v u hc hd _ => hgs x.1 c' ctr v u hc hd) hkf _ _ (pr_good hl (strip_lt hl _)) (pr_miss hl (strip_lt hl _)) (search_ok hl)
        (pr_skip hl (strip_lt hl _)) (htMaxCtr l) 0 SKIP_K (by omega) x.2 (Sub_mono (by omega) hs1) fun s _ hs => ?_
      refine hs1 _ (hfr hL _ (hcov s hs)) ?_
      rintro (ht | ⟨l', hl', hc'⟩)
      · have := tag_cov (hcov s hs); rw [Low] at ht; omega
      · have := (cov_inj hl (by omega) (hcov s hs) hc').1; omega
    · refine (mul_le_mul' hVp le_rfl).trans ?_
      rw [hbRec, if_pos hL, qE_add (by positivity) (by positivity), qE_mul (by positivity), qE_mul s4, qE_mul s5]
      calc _ = qE (Sheet.Sr l) * zSign ^ (sibC l + restC l) * qE Xs +
            (zSign ^ sibC l * ((zSign * qE (1 - hit l)) ^ htMaxCtr l + zSign ^ htMaxCtr l * qE (skq l) ^ (SKIP_K + 1))) * qE Xf := by
            rw [pow_add]; ring
        _ ≤ _ := add_le_add (mul_le_mul' (mul_le_mul' le_rfl (tree_le hl)) le_rfl) (mul_le_mul' (fail_le hl) le_rfl)
  · refine (V_bind_le zSign pre _ c (zSign ^ htMaxCtr l * (zSign ^ restC l * qE Xs + qE Xf)) fun x hx => ?_).trans ?_
    · have hs1 := Sub_run hp.1 hsub x hx
      exact V_search_crude zSign one_le_zSign (fun ctr => wireHWots l (htTree l p.nat) (p.leafAt l) ctr msg.1 msg.2)
        (decodeHWotsTarget l (auth0Strip l (nd x.1)).2) (skipOK l) (htMaxCtr l) (fun _ _ => blocks_wireHWots _ _ _ _ _ _)
        (fun r => match r with
          | none => k none
          | some y => rest x.1 y.1 y.2 >>= fun o => k (some o)) (zSign ^ restC l * qE Xs + qE Xf) (Sub c0 p (l + 1)) hR
        (fun c' ctr v u hc hd _ => (hgs x.1 c' ctr v u hc hd).trans le_self_add) (fun c' hc => (hkf c' hc).trans le_add_self)
        (htMaxCtr l) 0 SKIP_K (by omega) x.2 (Sub_mono (by omega) hs1)
    · refine (mul_le_mul' hVp le_rfl).trans ?_
      rw [hbRec, if_neg hL, qE_mul s3, qE_add (by positivity) (by positivity), qE_mul s2, qE_mul s1]
      calc _ = zSign ^ htMaxCtr l * (zSign ^ (sibC l + restC l) * qE Xs + zSign ^ sibC l * qE Xf) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul' (ctr_le hl) (add_le_add (mul_le_mul' (tree_le hl) le_rfl) (mul_le_mul' (sib_le hl) le_rfl))

theorem xor_lt {n k : Nat} (hn : n % 2 = 0) (hk : k < n) : k ^^^ 1 < n := by
  have e : (k ^^^ 1) / 2 = k / 2 := by rw [Nat.xor_div_two]; simp
  omega

theorem V_layer (seed : BitVec 128) (lv3 : List (List Node)) (p : HTPos) {l : Nat} (hl : l < 4) (msg : Node × Node) (c0 : RCache) (L0 : Nat)
    (hfr : L0 ≤ l → ∀ q, cov l p q → c0 q = none) {γ : Type} (k : Option LayerOut → OracleComp HashSpec γ) (Xs Xf : ℚ) (hXs : 0 ≤ Xs) (hXf : 0 ≤ Xf)
    (hks : ∀ o c, Sub c0 p (l + 1) c → V zSign (k (some o)) c ≤ qE Xs) (hkf : ∀ c, Sub c0 p (l + 1) c → V zSign (k none) c ≤ qE Xf)
    (c : RCache) (hsub : Sub c0 p l c) : V zSign (signLayerM seed lv3 p l msg >>= k) c ≤ qE (hbRec L0 l Xs Xf) := by
  by_cases h3 : l = 3
  · subst h3
    have key := V_shape hl p msg c0 L0 hfr (pure ()) (fun _ => (authPath lv3 3 (p.leafAt 3)).getD 0 0)
      (fun _ ctr ds => (do let co ← coefsM seed 3 0 (p.leafAt 3 / 4)
                           seqM (fun c => htChainM 3 0 (p.leafAt 3) c 0 (htW 3 - 1 - ds.getD c 0) (startOf co (p.leafAt 3) c)) (htL 3) 0) >>= fun chains =>
        pure ⟨ctr, (auth0Strip 3 ((authPath lv3 3 (p.leafAt 3)).getD 0 0)).1, chains, authPath lv3 3 (p.leafAt 3), (0, 0)⟩)
      ⟨onlyQueries_pure _ _, fun h => Nat.zero_le _⟩
      (fun _ ctr ds hd => ⟨onlyQueries_bind (onlyQueries_bind (low_coefs _ _ _ _) fun _ => low_seq (fun _ => low_htChain _ _ _ _ _ _ _) _ _) fun _ =>
        onlyQueries_pure _ _, fun h => by rw [compBlocks_bind, compBlocks_pure, Nat.add_zero]; exact cost_open h seed _ ds hd⟩)
      k Xs Xf hXs hXf hks hkf c hsub
    refine le_trans (le_of_eq ?_) key
    congr 1
    rw [signLayerM, if_pos rfl, pure_bind]
    dsimp only
    rw [bind_assoc]
    refine congrArg _ (funext fun r => ?_)
    cases r with
    | none => rw [pure_bind]
    | some x => simp only [bind_assoc, pure_bind]
  · have hl3 : l < 3 := by omega
    have hlf := leafAt_lt p hl
    have hev : htN l % 2 = 0 := by interval_cases l <;> decide
    have key := V_shape hl p msg c0 L0 hfr
      (do let co ← coefsM seed l (htTree l p.nat) (p.leafAt l / 4); let x ← htLeafM l (htTree l p.nat) (p.leafAt l ^^^ 1) co []; pure (co, x.1))
      Prod.snd
      (fun a ctr ds => htTreeM seed l (htTree l p.nat) (some ⟨p.leafAt l ^^^ 1, a.1, a.2⟩) ds >>= fun y =>
        pure ⟨ctr, (auth0Strip l a.2).1, y.2.getD (p.leafAt l) [], authPath y.1 l (p.leafAt l), topPair y.1 l⟩)
      ⟨onlyQueries_bind (low_coefs _ _ _ _) fun _ => onlyQueries_bind (low_leaf _ _ _ _ _) fun _ => onlyQueries_pure _ _,
        fun h => (cost_sib h seed hl3 _ hlf _).le⟩
      (fun a ctr ds hd => ⟨onlyQueries_bind (low_tree _ _ _ _ _) fun _ => onlyQueries_pure _ _, fun h => by
        rw [compBlocks_bind, compBlocks_pure, Nat.add_zero]
        refine (cost_tree h seed hl3 _ _ ds (xor_lt hev hlf) fun c => ?_).le
        by_cases hc : c < ds.length
        · have := hd.2.1 _ (List.getElem_mem hc)
          rw [← List.getElem_eq_getD (h := hc)]; omega
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _⟩)
      k Xs Xf hXs hXf hks hkf c hsub
    refine le_trans (le_of_eq ?_) key
    congr 1
    rw [signLayerM, if_neg h3]
    simp only [bind_assoc, pure_bind]
    refine congrArg _ (funext fun co => congrArg _ (funext fun x => congrArg _ (funext fun r => ?_)))
    cases r with
    | none => simp only [pure_bind]
    | some x => simp only [bind_assoc, pure_bind]

/-! ### One attempt -/

attribute [local irreducible] signLayerM ftsSignM

theorem V_attempt (seed : BitVec 128) (lv3 : List (List Node)) (r : RVal) (gd : GoodDigest) (c0 : RCache) (L0 : Nat)
    (hfr : ∀ l, L0 ≤ l → l < 4 → ∀ q, cov l gd.pos q → c0 q = none) {γ : Type} (k : Nat ⊕ Sig → OracleComp HashSpec γ) (X : ℚ) (hX : 0 ≤ X)
    (hkf : ∀ l c, l < 4 → Sub c0 gd.pos (l + 1) c → V zSign (k (.inl l)) c ≤ qE X) (hks : ∀ s c, V zSign (k (.inr s)) c ≤ 1) :
    V zSign (signAttemptM seed lv3 r gd >>= k) c0 ≤ qE (Sheet.z (1 + gd.pos.sh)) * qE (hb4 L0 X) := by
  have h3 : 0 ≤ hbRec L0 3 1 X := hbRec_nn (by decide) zero_le_one hX
  have h2 := hbRec_nn (L0 := L0) (l := 2) (by decide) h3 hX
  have h1 := hbRec_nn (L0 := L0) (l := 1) (by decide) h2 hX
  rw [signAttemptM, bind_assoc]
  refine (V_bind_le zSign _ _ c0 (qE (hb4 L0 X)) fun y hy => ?_).trans (mul_le_mul'
    ((V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => (cost_ftsSign h seed gd).le) c0).trans (fts_le (sh_lt gd.pos))) le_rfl)
  have s0 : Sub c0 gd.pos 0 y.2 := Sub_run (low_ftsSign seed gd) (fun _ h _ => h) y hy
  obtain ⟨⟨m0, guard, eds, fpath⟩, c1⟩ := y
  dsimp only at s0 ⊢
  rw [bind_assoc]
  refine V_layer seed lv3 gd.pos (l := 0) (by decide) m0 c0 L0 (fun h => hfr 0 h (by decide)) _ _ X h1 hX (fun o0 c2 s1 => ?_)
    (fun c hc => by dsimp only; rw [pure_bind]; exact hkf 0 c (by decide) hc) c1 s0
  dsimp only
  rw [bind_assoc]
  refine V_layer seed lv3 gd.pos (l := 1) (by decide) _ c0 L0 (fun h => hfr 1 h (by decide)) _ _ X h2 hX (fun o1 c3 s2 => ?_)
    (fun c hc => by dsimp only; rw [pure_bind]; exact hkf 1 c (by decide) hc) c2 s1
  dsimp only
  rw [bind_assoc]
  refine V_layer seed lv3 gd.pos (l := 2) (by decide) _ c0 L0 (fun h => hfr 2 h (by decide)) _ _ X h3 hX (fun o2 c4 s3 => ?_)
    (fun c hc => by dsimp only; rw [pure_bind]; exact hkf 2 c (by decide) hc) c3 s2
  dsimp only
  rw [bind_assoc]
  refine V_layer seed lv3 gd.pos (l := 3) (by decide) _ c0 L0 (fun h => hfr 3 h (by decide)) _ 1 X zero_le_one hX (fun o3 c5 _ => ?_)
    (fun c hc => by dsimp only; rw [pure_bind]; exact hkf 3 c (by decide) hc) c4 s3
  dsimp only
  rw [pure_bind, qE_one]; exact hks _ _

end ShrincsGolfCandidate.S2795.Budgets.SignV
