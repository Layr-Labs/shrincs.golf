import ShrincsGolfCandidate.Match.UnsentBudGen

/-!
# Signing moment with unsent counters: one attempt (`UnsentBudLayer.lean`)

`V_fts`: the few-time part with the joint search of the few-time top and the message calls of leaf 0. `V_tree`: one tree with the message calls of the leaf above. `V_attempt`: all
together. `L0 = 2` stands for a position below an old leaf of layer 1: the few-time part and tree 0 may then meet old answers and pay their hard caps.
-/

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono V V_pure V_bind_le V_of_compBlocks_le RCache roRun
  roRun_preserves_fresh zSign one_le_zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_pow qE_one qE_nat qE_div zSign_le one_sub_pow_le pr_unif two256 V_search_cont V_search_crude)
open ShrincsGolfCandidate.S2795.Sheet (FS slot ZR)
open Match2769 (tree npos Z Z1 Z3 acc)
open scoped BigOperators ENNReal

/-! ### Calls of a position -/

/-- Counter calls of layer `l` for position `p`. -/
def cov (l : Nat) (p : HTPos) (q : Query) : Prop := ∃ c a b, c < 2 ^ 24 ∧ q = wireHWots l (htTree l p.nat) (p.leafAt l) c a b

theorem tag_cov {l : Nat} {p : HTPos} {q : Query} (h : cov l p q) : queryTag q = 4 := by
  obtain ⟨c, a, b, -, rfl⟩ := h; exact queryTag_wireHWots _ _ _ _ _ _
theorem pos_lt (p : HTPos) : p.lf0.val < 512 ∧ p.lf1.val < 960 ∧ p.lf2.val < 512 ∧ p.lf3.val < 416 := ⟨p.lf0.isLt, p.lf1.isLt, p.lf2.isLt, p.lf3.isLt⟩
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

/-- What an attempt at `p` may ask up to the counters of the layers below `L` and the trees of the layers below `T`. -/
def Mine (p : HTPos) (L T : Nat) (q : Query) : Prop :=
  Plain q ∨ FQ p.nat q ∨ (∃ l, l < L ∧ cov l p q) ∨ ∃ l, l < T ∧ l < 3 ∧ TQ l (htTree l p.nat) q
def Sub (c0 : RCache) (p : HTPos) (L T : Nat) (c : RCache) : Prop := ∀ q, c0 q = none → ¬ Mine p L T q → c q = none

theorem Mine_mono {p : HTPos} {L L' T T' : Nat} (hL : L ≤ L') (hT : T ≤ T') {q : Query} (h : Mine p L T q) : Mine p L' T' q :=
  h.imp id (Or.imp id (Or.imp (fun ⟨l, hl, h⟩ => ⟨l, by omega, h⟩) fun ⟨l, hl, h⟩ => ⟨l, by omega, h⟩))
theorem Sub_mono {c0 : RCache} {p : HTPos} {L L' T T' : Nat} {c : RCache} (hL : L ≤ L') (hT : T ≤ T') (hs : Sub c0 p L T c) : Sub c0 p L' T' c :=
  fun q h0 hn => hs q h0 fun h => hn (Mine_mono hL hT h)
theorem Sub_run {α : Type} {oa : OracleComp HashSpec α} {c0 : RCache} {p : HTPos} {L T : Nat} (hoa : OnlyQueries (Mine p L T) oa) {c : RCache}
    (hs : Sub c0 p L T c) : ∀ x ∈ support (roRun oa c), Sub c0 p L T x.2 :=
  fun x hx q h0 hn => roRun_preserves_fresh hoa hn c (hs q h0 hn) x hx
theorem Sub_cache {c0 : RCache} {p : HTPos} {L T : Nat} {c : RCache} (hs : Sub c0 p L T c) {q0 : Query} (hq : Mine p L T q0) (u : BitVec 256) :
    Sub c0 p L T (c.cacheQuery q0 u) := by
  intro q h0 hn
  rw [QueryCache.cacheQuery_of_ne]
  · exact hs q h0 hn
  · rintro rfl; exact hn hq

theorem cov_mine {l : Nat} {p : HTPos} {q : Query} (hl : l < 4) (h : cov l p q) {L T : Nat} (hL : L ≤ l) : ¬ Mine p L T q := by
  have ht := tag_cov h
  rintro (h' | h' | ⟨l', hl', h'⟩ | ⟨l', -, hl', h'⟩)
  · have := h'.1; omega
  · have := tag_FQ h'; omega
  · have := (cov_inj hl (by omega) h h').1; omega
  · have := tag_TQ (by omega) h'; omega
theorem tq_mine {l : Nat} {p : HTPos} {q : Query} (hl : l < 3) (h : TQ l (htTree l p.nat) q) {L T : Nat} (hT : T ≤ l) : ¬ Mine p L T q := by
  have ht := tag_TQ (by omega) h
  rintro (h' | h' | ⟨l', hl', h'⟩ | ⟨l', h1, hl', h'⟩)
  · exact not_plain_TQ (by omega) h h'
  · exact not_TQ_FQ (by omega) h h'
  · have := tag_cov h'; omega
  · have a := h.1; have b := h'.1; omega

theorem strip_lt {l : Nat} (hl : l < 4) (x : Node) : (auth0Strip l x).2 < htCarryT l := Nat.mod_lt _ (by interval_cases l <;> decide)

theorem xor_lt {n k : Nat} (hn : n % 2 = 0) (hk : k < n) : k ^^^ 1 < n := by
  have e : (k ^^^ 1) / 2 = k / 2 := by rw [Nat.xor_div_two]; simp
  omega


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

variable {S : SearchFn} {U UF : WordFn} {N : Nums} {γ : Type}

/-! ### One tree -/

/-- Work in front of everything else, with plain calls only. -/
theorem V_pre {A : Type} {C L T : Nat} {pre : OracleComp HashSpec A} (hp : OnlyQueries Plain pre) (hC : ∀ h, compBlocks h pre ≤ C) {p : HTPos} {c0 c : RCache} (hs : Sub c0 p L T c)
    (k : A → OracleComp HashSpec γ) (B : ℝ≥0∞) (hk : ∀ a, a ∈ Prod.fst '' support (roRun pre c) → ∀ c, Sub c0 p L T c → V zSign (k a) c ≤ B) : V zSign (pre >>= k) c ≤ zSign ^ C * B :=
  (V_bind_le zSign pre k c B fun x hx => hk _ ⟨x, hx, rfl⟩ _ (Sub_run (onlyQueries_mono (fun _ h => .inl h) hp) hs x hx)).trans
    (mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ hC c) le_rfl)

theorem pl_sib (seed : BitVec 128) (t3 : Top) (p : HTPos) (l : Nat) : OnlyQueries Plain (sibM seed t3 p l) := by
  unfold sibM; split_ifs
  · exact onlyQueries_pure _ _
  · exact onlyQueries_bind (pl_coefs _ _ _ _) fun _ => onlyQueries_bind (pl_leaf _ _ _ _ _) fun _ => onlyQueries_pure _ _
theorem cost_sibM (h : Hash) (seed : BitVec 128) (t3 : Top) (p : HTPos) {l : Nat} (hl : l < 4) : compBlocks h (sibM seed t3 p l) ≤ sibC l := by
  unfold sibM; split_ifs with h3
  · exact Nat.zero_le _
  · have := cost_sib h seed (by omega : l < 3) (htTree l p.nat) (leafAt_lt p hl) (p.leafAt l ^^^ 1)
    simp only [compBlocks_bind, compBlocks_pure] at this ⊢
    exact this.le
theorem sib_lf (seed : BitVec 128) (t3 : Top) (p : HTPos) {l : Nat} (hl : l < 4) (c : RCache) {a : Pre} (ha : a ∈ Prod.fst '' support (roRun (sibM seed t3 p l) c)) : a.lf < htN l := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨h, -, e⟩ := (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support (sibM seed t3 p l) c x.1).mpr ⟨x.2, hx⟩
  have hev : htN l % 2 = 0 := by interval_cases l <;> decide
  have : x.1.lf = p.leafAt l ^^^ 1 := by
    rw [← e]; unfold sibM; split_ifs with h3
    · subst h3; rfl
    · simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [this]; exact xor_lt hev (leafAt_lt p hl)

/-- A call of the joint search of tree `l`: a message call of the leaf above, or a call of the tree. -/
theorem up_ask {l : Nat} (hl : l < 3) (p : HTPos) (nds : List Node) (k i n : Nat) (a b : Node) :
    cov (l + 1) p ((upOf p l nds).ask k i n a b) ∨ TQ l (htTree l p.nat) ((upOf p l nds).ask k i n a b) := by
  by_cases hk : k = htHeight l
  · exact .inl ⟨0, a, b, by norm_num, if_pos hk⟩
  · refine .inr ?_
    rw [show (upOf p l nds).ask k i n a b = (htCtx l (htTree l p.nat) nds).ask k i n a b from if_neg hk]
    exact tq_ask (by omega) (tree_lt l p) nds k i n a b
theorem up_mine {l : Nat} (hl : l < 3) {p : HTPos} {q : Query} (h : cov (l + 1) p q ∨ TQ l (htTree l p.nat) q) : Mine p (l + 2) (l + 1) q :=
  h.elim (fun h => .inr (.inr (.inl ⟨l + 1, by omega, h⟩))) fun h => .inr (.inr (.inr ⟨l, by omega, hl, h⟩))

/-- **One tree**: the sibling leaf of layer `l + 1`, the other leaves of tree `l`, the joint search, and the extra call. -/
theorem V_tree (C : SearchCosts S U UF N) (R : Sheet N) (seed : BitVec 128) (t3 : Top) (p : HTPos) {l : Nat} (hl : l < 3) {c0 : RCache} {fresh : Prop} [Decidable fresh]
    (hfr : fresh → ∀ q, cov (l + 1) p q ∨ TQ l (htTree l p.nat) q → c0 q = none) (ctr : Nat) (pre : Pre) (ds : List Nat) (hp : pre.lf < htN l) (hd : Dig l ds)
    (k : Pre → Nat ⊕ (LayerOut × List Nat) → OracleComp HashSpec γ) (Bs Bf : ℝ≥0∞)
    (hs : ∀ up o ds c, up.lf < htN (l + 1) → Dig (l + 1) ds → Sub c0 p (l + 2) (l + 1) c → V zSign (k up (.inr (o, ds))) c ≤ Bs)
    (hf : ∀ up c, Sub c0 p (l + 2) (l + 1) c → V zSign (k up (.inl (l + 1))) c ≤ Bf) (c : RCache) (hsub : Sub c0 p (l + 1) l c) :
    V zSign (sibM seed t3 p (l + 1) >>= fun up => signTreeS U seed p l ctr pre up ds >>= k up) c ≤
      if fresh then qE (R.tr l) * Bs + qE (R.hd l * N.φ l) * Bf else qE (R.hd l) * (Bs + Bf) := by
  obtain ⟨t1, h1, p1, -⟩ := R.one' l hl
  -- search, extra call, continuation
  obtain ⟨B, hB, hU⟩ : ∃ B : ℝ≥0∞, zSign ^ (sibC (l + 1) + lvsC l) * B ≤ (if fresh then qE (R.tr l) * Bs + qE (R.hd l * N.φ l) * Bf else qE (R.hd l) * (Bs + Bf)) ∧
      ∀ nds cr c (K : Option ((VT × VT) × BitVec 256) → OracleComp HashSpec γ), cr < htCarryT (l + 1) → Sub c0 p (l + 1) l c →
        (∀ q c, Sub c0 p (l + 2) (l + 1) c → V zSign (K (some q)) c ≤ Bs) → (∀ c, Sub c0 p (l + 2) (l + 1) c → V zSign (K none) c ≤ Bf) →
        V zSign (U (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l) >>= K) c ≤ B := by
    have sub : ∀ nds cr c, Sub c0 p (l + 1) l c → ∀ x ∈ support (roRun (U (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)) c), Sub c0 p (l + 2) (l + 1) x.2 :=
      fun nds cr c hc x hx => Sub_run (onlyQueries_mono (fun _ => up_mine hl) (C.onlyU (up_ask hl p nds) _ _ _)) (Sub_mono (by omega) (by omega) hc) x hx
    by_cases h : fresh
    · refine ⟨zSign ^ ((htN l - 2) + N.Y l + 1) * Bs + zSign ^ (capU l + 1) * qE (N.φ l) * Bf, ?_, fun nds cr c K hcr hc ks kf => ?_⟩
      · rw [if_pos h, mul_add]
        refine add_le_add ?_ ?_
        · refine le_trans (le_of_eq ?_) (mul_le_mul' (R.tr_le l hl) le_rfl)
          rw [← Nat.add_assoc, pow_add _ (sibC (l + 1) + lvsC l)]; ring
        · rw [qE_mul (zero_le_one.trans h1)]
          refine le_trans (le_of_eq ?_) (mul_le_mul' (mul_le_mul' (R.hd_le l hl) le_rfl) le_rfl)
          rw [← Nat.add_assoc, pow_add _ (sibC (l + 1) + lvsC l)]; ring
      · have h0 : ∀ k i n a b, c ((upOf p l nds).ask k i n a b) = none := fun k i n a b => by
          have g := up_ask hl p nds k i n a b
          exact hc _ (hfr h _ g) (g.elim (fun g => cov_mine (by omega) g le_rfl) fun g => tq_mine hl g le_rfl)
        refine (V_two one_le_zSign _ K c (fun h => C.hardU h l hl p nds _) (C.fail l hl p nds cr hcr c h0) (fun q x hx _ => ks q _ (sub nds cr c hc x hx))
          fun x hx _ => kf _ (sub nds cr c hc x hx)).trans ?_
        exact add_le_add (mul_le_mul' (C.joint l hl p nds cr hcr c h0) le_rfl) le_rfl
    · refine ⟨zSign ^ (capU l + 1) * (Bs + Bf), ?_, fun nds cr c K _ hc ks kf => ?_⟩
      · rw [if_neg h, ← mul_assoc, ← pow_add, Nat.add_assoc]; exact mul_le_mul' (R.hd_le l hl) le_rfl
      · refine (V_bind_le zSign _ K c (Bs + Bf) fun x hx => ?_).trans ?_
        · obtain ⟨o, c1⟩ := x
          cases o with
          | none => exact (kf _ (sub nds cr c hc _ hx)).trans le_add_self
          | some q => exact (ks q _ (sub nds cr c hc _ hx)).trans le_self_add
        · exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => C.hardU h l hl p nds _) c) le_rfl
  refine le_trans ?_ hB
  rw [pow_add, mul_assoc]
  refine V_pre (pl_sib _ _ _ _) (fun h => cost_sibM h seed t3 p (by omega)) hsub _ _ fun up hup c1 s1 => ?_
  have hlf := sib_lf seed t3 p (by omega) c hup
  unfold signTreeS htTreeU
  simp only [bind_assoc, pure_bind]
  refine V_pre (pl_leaves _ _ _ _ _) (fun h => (cost_rest h seed hl _ pre ds hp hd).le) s1 _ _ fun lv _ c2 s2 => ?_
  refine hU (lv.map Prod.fst) _ c2 _ (strip_lt (by omega) _) s2 (fun q c3 s3 => ?_) fun c3 s3 => ?_
  · dsimp only; rw [pure_bind]; exact hs _ _ _ _ hlf (dig_of (by omega)) s3
  · dsimp only; rw [pure_bind]; exact hf _ _ s3

/-! ### One attempt -/

theorem pl_top (seed : BitVec 128) (t3 : Top) (p : HTPos) (ds : List Nat) : OnlyQueries Plain (signTopM seed t3 p ds) :=
  onlyQueries_bind (pl_coefs _ _ _ _) fun _ => onlyQueries_bind (pl_leaf _ _ _ _ _) fun _ => onlyQueries_pure _ _
theorem cost_top (h : Hash) (seed : BitVec 128) (t3 : Top) (p : HTPos) {ds : List Nat} (hd : Dig 3 ds) : compBlocks h (signTopM seed t3 p ds) ≤ opC := by
  have g5 : grpCalls 3 (p.leafAt 3 / 4) ≤ 5 := by unfold grpCalls grpLeaves; omega
  unfold signTopM
  rw [compBlocks_bind, compBlocks_bind, cost_coefs, cost_leaf _ _ _ _ _ _ hd]
  simp only [compBlocks_pure, leafC, htL, htW, opC]; omega

/-- A call of the joint search of the few-time top: a message call of leaf 0, or a few-time call. -/
theorem fts_up_ask (p : HTPos) (tops : List (Node × Node)) (k i n : Nat) (a b : Node) :
    cov 0 p ((ftsUp p tops).ask k i n a b) ∨ FQ p.nat ((ftsUp p tops).ask k i n a b) := by
  by_cases hk : k = p.uLog
  · exact .inl ⟨0, a, b, by norm_num, if_pos hk⟩
  · refine .inr ?_
    rw [show (ftsUp p tops).ask k i n a b = (ftsCtx p.nat tops).ask k i n a b from if_neg hk]
    exact fq_ask (nat_lt p) tops k i n a b
theorem fts_mine {p : HTPos} {q : Query} (h : cov 0 p q ∨ FQ p.nat q) : Mine p 1 0 q :=
  h.elim (fun h => .inr (.inr (.inl ⟨0, Nat.one_pos, h⟩))) fun h => .inr (.inl h)
theorem not_plain_cov {l : Nat} {p : HTPos} {q : Query} (h : cov l p q) : ¬ Plain q := fun h' => by
  have := tag_cov h; have := h'.1; omega

/-- **The few-time part**: the rounds, then the joint search of the few-time top with the message calls of leaf 0. New (`fresh`): moment and chance of failure; otherwise the
hard cap. -/
theorem V_fts (C : SearchCosts S U UF N) (R : Sheet N) (seed : BitVec 128) (gd : GoodDigest) (up : Pre) {c0 : RCache} {fresh : Prop} [Decidable fresh]
    (k : Option (FtsOut × List Nat) → OracleComp HashSpec γ) (Bs Bf : ℝ≥0∞)
    (hs : ∀ f ds c, Dig 0 ds → Sub c0 gd.pos 1 0 c → V zSign (k (some (f, ds))) c ≤ Bs)
    (hf : ∀ c, Sub c0 gd.pos 1 0 c → V zSign (k none) c ≤ Bf) (c : RCache) (hsub : Sub c0 gd.pos 0 0 c)
    (hfr : fresh → ∀ q, cov 0 gd.pos q ∨ FQ gd.pos.nat q → c q = none) :
    V zSign (ftsSignS UF seed gd up >>= k) c ≤
      if fresh then qE (R.fs gd.pos.sh) * Bs + qE (R.fh gd.pos.sh * N.ψ) * Bf else qE (R.fh gd.pos.sh) * (Bs + Bf) := by
  have hs3 := sh_lt gd.pos
  obtain ⟨n1, -⟩ := fts_nums _ hs3
  obtain ⟨-, -, -, -, fh1⟩ := R.one' _ hs3
  have hu : gd.pos.uLog = 4 + gd.pos.sh := rfl
  have e1 : zSign ^ (rdC gd.pos.sh + ((2 * 2 ^ gd.pos.uLog - 2) + N.F gd.pos.sh)) ≤ qE (R.fs gd.pos.sh) :=
    (pow_le_pow_right₀ one_le_zSign (by rw [hu]; omega)).trans (R.fs_le _ hs3)
  have e2 : zSign ^ (rdC gd.pos.sh + capF gd.pos.sh) ≤ qE (R.fh gd.pos.sh) := (pow_le_pow_right₀ one_le_zSign (by omega)).trans (R.fh_le _ hs3)
  obtain ⟨B, hB, hU⟩ : ∃ B : ℝ≥0∞, zSign ^ rdC gd.pos.sh * B ≤
      (if fresh then qE (R.fs gd.pos.sh) * Bs + qE (R.fh gd.pos.sh * N.ψ) * Bf else qE (R.fh gd.pos.sh) * (Bs + Bf)) ∧
      ∀ tops cr c (K : Option ((VT × VT) × BitVec 256) → OracleComp HashSpec γ), cr < htCarryT 0 → Sub c0 gd.pos 0 0 c →
        (fresh → ∀ q, cov 0 gd.pos q ∨ FQ gd.pos.nat q → c q = none) →
        (∀ q c, Sub c0 gd.pos 1 0 c → V zSign (K (some q)) c ≤ Bs) → (∀ c, Sub c0 gd.pos 1 0 c → V zSign (K none) c ≤ Bf) →
        V zSign (UF (ftsUp gd.pos tops) (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) gd.pos.uLog >>= K) c ≤ B := by
    have sub : ∀ tops cr c, Sub c0 gd.pos 0 0 c →
        ∀ x ∈ support (roRun (UF (ftsUp gd.pos tops) (accU (skipOK 0) 0 cr) (ftsShape gd.pos.uLog) gd.pos.uLog) c), Sub c0 gd.pos 1 0 x.2 :=
      fun tops cr c hc x hx => Sub_run (onlyQueries_mono (fun _ => fts_mine) (C.onlyF (fts_up_ask gd.pos tops) _ _ _)) (Sub_mono (by omega) le_rfl hc) x hx
    by_cases h : fresh
    · refine ⟨zSign ^ ((2 * 2 ^ gd.pos.uLog - 2) + N.F gd.pos.sh) * Bs + zSign ^ capF gd.pos.sh * qE N.ψ * Bf, ?_,
        fun tops cr c K hcr hc hc' ks kf => ?_⟩
      · rw [if_pos h, mul_add]
        refine add_le_add ?_ ?_
        · refine le_trans (le_of_eq ?_) (mul_le_mul' e1 le_rfl)
          rw [pow_add]; ring
        · rw [qE_mul (zero_le_one.trans fh1)]
          refine le_trans (le_of_eq ?_) (mul_le_mul' (mul_le_mul' e2 le_rfl) le_rfl)
          rw [pow_add]; ring
      · have h0 : ∀ k i n a b, c ((ftsUp gd.pos tops).ask k i n a b) = none := fun k i n a b => hc' h _ (fts_up_ask gd.pos tops k i n a b)
        refine (V_two one_le_zSign _ K c (fun h => C.hardF h gd.pos tops _) (C.failF gd.pos tops cr hcr c h0) (fun q x hx _ => ks q _ (sub tops cr c hc x hx))
          fun x hx _ => kf _ (sub tops cr c hc x hx)).trans ?_
        exact add_le_add (mul_le_mul' (C.fts gd.pos tops cr hcr c h0) le_rfl) le_rfl
    · refine ⟨zSign ^ capF gd.pos.sh * (Bs + Bf), ?_, fun tops cr c K _ hc _ ks kf => ?_⟩
      · rw [if_neg h, ← mul_assoc, ← pow_add]
        exact mul_le_mul' e2 le_rfl
      · refine (V_bind_le zSign _ K c (Bs + Bf) fun x hx => ?_).trans ?_
        · obtain ⟨o, c1⟩ := x
          cases o with
          | none => exact (kf _ (sub tops cr c hc _ hx)).trans le_add_self
          | some q => exact (ks q _ (sub tops cr c hc _ hx)).trans le_self_add
        · exact mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => C.hardF h gd.pos tops _) c) le_rfl
  refine le_trans ?_ hB
  rw [ftsSignS, bind_assoc]
  refine (V_bind_le zSign _ _ c B fun x hx => ?_).trans
    (mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => (cost_allRounds h seed gd).le) c) le_rfl)
  have s1 : Sub c0 gd.pos 0 0 x.2 := Sub_run (onlyQueries_mono (fun _ h => .inl h) (pl_rounds _ _ _ _)) hsub x hx
  have f1 : fresh → ∀ q, cov 0 gd.pos q ∨ FQ gd.pos.nat q → x.2 q = none := fun h q hq =>
    roRun_preserves_fresh (pl_rounds _ _ _ _) (hq.elim not_plain_cov not_plain_FQ) c (hfr h q hq) x hx
  obtain ⟨⟨tops, g, eds⟩, c1⟩ := x
  dsimp only at s1 f1 ⊢
  rw [bind_assoc]
  refine hU tops _ c1 _ (strip_lt (by decide) _) s1 f1 (fun q c3 s3 => ?_) fun c3 s3 => ?_
  · obtain ⟨q, a⟩ := q
    dsimp only; rw [pure_bind]; exact hs _ _ _ (dig_of (by decide)) s3
  · dsimp only; rw [pure_bind]; exact hf _ s3

/-- Bound for one attempt, with `X` after a failure: below a new leaf of layer 0 (`L0 = 0`) or an old leaf of layer 1. -/
def Sheet.att (R : Sheet N) (L0 s : Nat) (X : ℚ) : ℚ :=
  if L0 = 0 then R.fs s * (R.k 0 + R.k 1 * X) + R.fh s * (R.sb * N.ψ) * X else R.fh 2 * (R.k 2 + R.k 3 * X)

/-- Trees 1 and 2 and the opening, with `X` after a failure. They are always new. -/
def Sheet.up2 (R : Sheet N) (X : ℚ) : ℚ := R.tr 2 * R.op + R.hd 2 * N.φ 2 * X
def Sheet.up1 (R : Sheet N) (X : ℚ) : ℚ := R.tr 1 * R.up2 X + R.hd 1 * N.φ 1 * X

theorem att_le (R : Sheet N) (L0 : Nat) {s : Nat} (hs : s < 3) {X : ℚ} (hX : 0 ≤ X) : 0 ≤ R.up2 X ∧ 0 ≤ R.up1 X ∧
    qE R.sb * (if L0 = 0 then qE (R.fs s) * (if L0 = 0 then qE (R.tr 0) * qE (R.up1 X) + qE (R.hd 0 * N.φ 0) * qE X else qE (R.hd 0) * (qE (R.up1 X) + qE X)) +
        qE (R.fh s * N.ψ) * qE X
      else qE (R.fh s) * ((if L0 = 0 then qE (R.tr 0) * qE (R.up1 X) + qE (R.hd 0 * N.φ 0) * qE X else qE (R.hd 0) * (qE (R.up1 X) + qE X)) + qE X)) ≤
      qE (R.att L0 s X) := by
  obtain ⟨o1, o2, -, o4⟩ := R.one
  obtain ⟨a1, a2, a3, -⟩ := R.one' 0 (by decide)
  obtain ⟨b1, b2, b3, -⟩ := R.one' 1 (by decide)
  obtain ⟨c1, c2, c3, -⟩ := R.one' 2 (by decide)
  obtain ⟨-, -, -, f1, g1⟩ := R.one' s hs
  have g2 := (R.one' 2 (by decide)).2.2.2.2
  have u2 : 0 ≤ R.up2 X := by unfold Sheet.up2; positivity
  have u1 : 0 ≤ R.up1 X := by unfold Sheet.up1; positivity
  refine ⟨u2, u1, ?_⟩
  unfold Sheet.att
  by_cases h : L0 = 0
  · simp only [if_pos h]
    have e : qE (R.sb * (R.fs s * (R.tr 0 * R.up1 X + R.hd 0 * N.φ 0 * X) + R.fh s * N.ψ * X)) =
        qE R.sb * (qE (R.fs s) * (qE (R.tr 0) * qE (R.up1 X) + qE (R.hd 0 * N.φ 0) * qE X) + qE (R.fh s * N.ψ) * qE X) := by
      rw [qE_mul (by positivity), qE_add (by positivity) (by positivity), qE_mul (by positivity), qE_mul (by positivity), qE_add (by positivity) (by positivity),
        qE_mul (by positivity), qE_mul (by positivity)]
    rw [← e]
    refine qE_mono ?_
    calc R.sb * (R.fs s * (R.tr 0 * R.up1 X + R.hd 0 * N.φ 0 * X) + R.fh s * N.ψ * X)
        = R.fs s * (R.sb * (R.tr 0 * (R.tr 1 * (R.tr 2 * R.op))) + R.sb * (R.tr 0 * (R.tr 1 * (R.hd 2 * N.φ 2) + R.hd 1 * N.φ 1) + R.hd 0 * N.φ 0) * X) +
          R.fh s * (R.sb * N.ψ) * X := by unfold Sheet.up1 Sheet.up2; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add R.k0 (mul_le_mul_of_nonneg_right R.k1 hX)) (by positivity)) le_rfl
  · simp only [if_neg h]
    have e : qE (R.sb * (R.fh s * (R.hd 0 * (R.up1 X + X) + X))) = qE R.sb * (qE (R.fh s) * (qE (R.hd 0) * (qE (R.up1 X) + qE X) + qE X)) := by
      rw [qE_mul (by positivity), qE_mul (by positivity), qE_add (by positivity) (by positivity), qE_mul (by positivity), qE_add (by positivity) (by positivity)]
    rw [← e]
    refine qE_mono ?_
    calc R.sb * (R.fh s * (R.hd 0 * (R.up1 X + X) + X))
        = R.fh s * (R.sb * (R.hd 0 * (R.tr 1 * (R.tr 2 * R.op))) + R.sb * (R.hd 0 * (R.tr 1 * (R.hd 2 * N.φ 2) + R.hd 1 * N.φ 1 + 1) + 1) * X) := by
          unfold Sheet.up1 Sheet.up2; ring
      _ ≤ _ := mul_le_mul (R.fh_le2 s hs) (add_le_add R.k2 (mul_le_mul_of_nonneg_right R.k3 hX)) (by positivity) (by positivity)

attribute [local irreducible] signTreeS ftsSignS sibM signTopM

theorem V_attempt (C : SearchCosts S U UF N) (R : Sheet N) (seed : BitVec 128) (t3 : Top) (r : RVal) (gd : GoodDigest) (c0 : RCache) (L0 : Nat)
    (hfr : ∀ l, L0 ≤ l → l < 4 → ∀ q, cov l gd.pos q → c0 q = none) (hL : L0 ≤ 2) (hft : ∀ l, l < 3 → L0 = 0 ∨ 1 ≤ l → ∀ q, TQ l (htTree l gd.pos.nat) q → c0 q = none)
    (hf : L0 = 0 → ∀ q, FQ gd.pos.nat q → c0 q = none) (k : Nat ⊕ Sig → OracleComp HashSpec γ) (X : ℚ) (hX : 0 ≤ X)
    (hkf : ∀ l c, l < 4 → Sub c0 gd.pos (l + 1) l c → V zSign (k (.inl l)) c ≤ qE X) (hks : ∀ s c, V zSign (k (.inr s)) c ≤ 1) :
    V zSign (signAttemptS S U UF seed t3 r gd >>= k) c0 ≤ qE (R.att L0 gd.pos.sh X) := by
  obtain ⟨u2, u1, hA⟩ := att_le R L0 (sh_lt gd.pos) hX
  obtain ⟨o1, o2, -, -⟩ := R.one
  obtain ⟨b1, b2, b3, -⟩ := R.one' 1 (by decide)
  obtain ⟨c1, c2, c3, -⟩ := R.one' 2 (by decide)
  rw [signAttemptS_flat, bind_assoc]
  refine le_trans ?_ hA
  refine (V_bind_le zSign _ _ c0 (if L0 = 0 then qE (R.fs gd.pos.sh) * (if L0 = 0 then qE (R.tr 0) * qE (R.up1 X) + qE (R.hd 0 * N.φ 0) * qE X
      else qE (R.hd 0) * (qE (R.up1 X) + qE X)) + qE (R.fh gd.pos.sh * N.ψ) * qE X
      else qE (R.fh gd.pos.sh) * ((if L0 = 0 then qE (R.tr 0) * qE (R.up1 X) + qE (R.hd 0 * N.φ 0) * qE X else qE (R.hd 0) * (qE (R.up1 X) + qE X)) + qE X))
    fun x hx => ?_).trans
    (mul_le_mul' ((V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => cost_sibM h seed t3 gd.pos (by decide)) c0).trans R.sb_le) le_rfl)
  have s0 : Sub c0 gd.pos 0 0 x.2 := Sub_run (onlyQueries_mono (fun _ h => .inl h) (pl_sib _ _ _ _)) (fun _ h _ => h) x hx
  have l0 := sib_lf seed t3 gd.pos (by decide) c0 ⟨x, hx, rfl⟩
  have f0 : L0 = 0 → ∀ q, cov 0 gd.pos q ∨ FQ gd.pos.nat q → x.2 q = none := fun h q hq =>
    roRun_preserves_fresh (pl_sib _ _ _ _) (hq.elim not_plain_cov not_plain_FQ) c0 (hq.elim (hfr 0 h.le (by decide) q) (hf h q)) x hx
  obtain ⟨p0, c1⟩ := x
  dsimp only at s0 f0 l0 ⊢
  rw [bind_assoc]
  refine V_fts C R seed gd p0 (fresh := L0 = 0) _ _ (qE X) ?_ (fun c hc => by dsimp only; rw [pure_bind]; exact hkf 0 c (by decide) hc) c1 s0 f0
  intro f d0 c3 hd0 s2
  dsimp only
  simp only [bind_assoc]
  refine V_tree C R seed t3 gd.pos (l := 0) (by decide) (fresh := L0 = 0) (fun h q hq => hq.elim (hfr 1 (by omega) (by decide) q) (hft 0 (by decide) (.inl h) q)) 0 p0 d0 l0 hd0
    _ _ _ ?_ (fun _ c hc => by dsimp only; rw [pure_bind]; exact hkf 1 c (by decide) hc) c3 s2
  intro p1 o0 d1 c4 l1 hd1 s3
  dsimp only
  simp only [bind_assoc]
  refine (V_tree C R seed t3 gd.pos (l := 1) (by decide) (fresh := True) (fun _ q hq => hq.elim (hfr 2 hL (by decide) q) (hft 1 (by decide) (.inr le_rfl) q)) 0 p1 d1 l1 hd1
    _ (qE (R.up2 X)) (qE X) ?_ (fun _ c hc => by dsimp only; rw [pure_bind]; exact hkf 2 c (by decide) hc) c4 s3).trans (le_of_eq ?_)
  swap
  · rw [if_pos trivial, ← qE_mul (by positivity), ← qE_mul (by positivity), ← qE_add (by positivity) (by positivity)]; rfl
  intro p2 o1 d2 c5 l2 hd2 s4
  dsimp only
  simp only [bind_assoc]
  refine (V_tree C R seed t3 gd.pos (l := 2) (by decide) (fresh := True) (fun _ q hq => hq.elim (hfr 3 (by omega) (by decide) q) (hft 2 (by decide) (.inr (by decide)) q)) 0 p2 d2 l2 hd2
    _ (qE R.op) (qE X) ?_ (fun _ c hc => by dsimp only; rw [pure_bind]; exact hkf 3 c (by decide) hc) c5 s4).trans (le_of_eq ?_)
  swap
  · rw [if_pos trivial, ← qE_mul (by positivity), ← qE_mul (by positivity), ← qE_add (by positivity) (by positivity)]; rfl
  intro p3 o2 d3 c6 l3 hd3 s5
  dsimp only
  simp only [bind_assoc]
  refine (V_pre (pl_top _ _ _ _) (fun h => cost_top h seed t3 gd.pos hd3) s5 _ 1 fun o _ c7 _ => ?_).trans (by rw [mul_one]; exact R.op_le)
  rw [pure_bind]; exact hks _ _

end ShrincsGolfCandidate.S2769.BudU
