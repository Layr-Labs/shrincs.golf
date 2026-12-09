import ShrincsGolfCandidate.Match.UnsentBudGen

/-!
# Signing moment with unsent counters: one attempt (`UnsentBudLayer.lean`)

`V_ctr`: the counter search of layer 0. `V_tree`: one tree with the message calls of the leaf above. `V_attempt`: all together. `L0 = 2` stands for a position below an old leaf of
layer 1: the few-time part, the counter search and tree 0 may then meet old answers and pay their hard caps.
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

/-! ### Skipped words -/

theorem pr_skip {l t sk : Nat} (hl : l < 4) (ht : t < htCarryT l) (hs : (N_HTX l - N_SKIP l) * 10 ^ 7 ≤ sk * N_HTX l) :
    Pr[fun u => ¬ decodeHWotsTarget l t u = none ∧ ¬ (∃ v, decodeHWotsTarget l t u = some v ∧ skipOK l v = true) |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] ≤
      qE ((sk : ℚ) / 10 ^ 7) * Pr[fun u => ¬ decodeHWotsTarget l t u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  classical
  have e1 : Pr[fun u => ¬ decodeHWotsTarget l t u = none ∧ ¬ (∃ v, decodeHWotsTarget l t u = some v ∧ skipOK l v = true) |
        ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((K_HIT_144 * (N_HTX l - N_SKIP l) : Nat) : ℝ≥0∞) / 2 ^ 144 := by
    rw [← two256]
    have h := card_target hl ht (fun v => ¬ skipOK l v = true)
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (N_HTX l)) (fun r => skipOK l (unrankWots l r) = true)
    rw [ranks_skip hl, Finset.card_range] at h2
    rw [show ((Finset.range (N_HTX l)).filter fun r => ¬ skipOK l (unrankWots l r) = true).card = N_HTX l - N_SKIP l by omega] at h
    rw [← h, ← pr_unif]
    refine probEvent_ext fun u _ => ?_
    cases decodeHWotsTarget l t u <;> simp
  have e2 : Pr[fun u => ¬ decodeHWotsTarget l t u = none | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = ((K_HIT_144 * N_HTX l : Nat) : ℝ≥0∞) / 2 ^ 144 := by
    rw [← two256]
    have h := card_target hl ht (fun _ => True)
    rw [Finset.filter_true, Finset.card_range] at h
    rw [← h, ← pr_unif]
    refine probEvent_ext fun u _ => ?_
    cases decodeHWotsTarget l t u <;> simp
  have e3 : qE ((sk : ℚ) / 10 ^ 7) = (sk : ℝ≥0∞) / ((10 ^ 7 : Nat) : ℝ≥0∞) := by
    rw [← qE_div _ (by norm_num)]; push_cast; rfl
  have hn : K_HIT_144 * (N_HTX l - N_SKIP l) * 10 ^ 7 ≤ sk * (K_HIT_144 * N_HTX l) := by
    have := Nat.mul_le_mul_left K_HIT_144 (hs)
    calc _ = K_HIT_144 * ((N_HTX l - N_SKIP l) * 10 ^ 7) := Nat.mul_assoc _ _ _
      _ ≤ K_HIT_144 * (sk * N_HTX l) := this
      _ = _ := Nat.mul_left_comm _ _ _
  rw [e1, e2, e3, ← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast hn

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

variable {S : SearchFn} {U : WordFn} {N : Nums} {γ : Type}

/-! ### The counter search of layer 0 -/

/-- Weight of a failed counter search. -/
def Sheet.f (R : Sheet N) : ℚ := R.ct * (1 / 2 ^ htB 0 + ((R.sk : ℚ) / 10 ^ 7) ^ (SKIP_K + 1))
theorem Sheet.ct_nn (R : Sheet N) : 0 ≤ R.ct := zero_le_one.trans R.one.2.1
theorem Sheet.f_nn (R : Sheet N) : 0 ≤ R.f := mul_nonneg R.ct_nn (by positivity)

theorem search_ok (R : Sheet N) : zSign * (qE (hit 0) + qE (1 - hit 0) * qE R.sr) ≤ qE R.sr := by
  have hS : 0 ≤ R.sr := zero_le_one.trans R.one.2.2.2.1
  have h1 := sub_nonneg.mpr (hit_le (l := 0) (by decide))
  have hZ : (0 : ℚ) ≤ ZR := by decide +kernel
  refine (mul_le_mul' zSign_le le_rfl).trans ?_
  rw [← qE_mul h1, ← qE_add (hit_nn 0) (mul_nonneg h1 hS), ← qE_mul hZ]
  exact qE_mono R.sr_ok

theorem miss_num {B m b : Nat} (hl : ((B : Nat) : ℚ) / 2 ^ 144 ≤ 1) (h : 2 * b * 6931471808 * (2 ^ 144) ^ 2 ≤ (2 * B * 2 ^ 144 + B ^ 2) * m * 10000000000) :
    qE (1 - ((B : Nat) : ℚ) / 2 ^ 144) ^ m ≤ qE (1 / 2 ^ b) := by
  rw [← qE_pow (sub_nonneg.mpr hl)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : (B : ℝ) / 2 ^ 144 ≤ 1 := by have := (Rat.cast_le (K := ℝ)).2 hl; push_cast at this; exact this
  push_cast
  rw [← one_div_pow]
  refine one_sub_pow_le (by positivity) h1 ?_
  have hR : 2 * (b : ℝ) * 6931471808 * ((2 : ℝ) ^ 144) ^ 2 ≤ (2 * (B : ℝ) * 2 ^ 144 + (B : ℝ) ^ 2) * (m : ℝ) * 10000000000 := by exact_mod_cast h
  have hA : (0 : ℝ) < 2 ^ 144 := by positivity
  generalize (2 : ℝ) ^ 144 = A at hR hA ⊢
  have e2 : ((B : ℝ) / A + ((B : ℝ) / A) ^ 2 / 2) * m = ((2 * B * A + B ^ 2) * m) / (2 * A ^ 2) := by field_simp
  rw [e2, le_div_iff₀ (by positivity)]
  nlinarith
theorem miss_pow (R : Sheet N) : qE (1 - hit 0) ^ htMaxCtr 0 ≤ qE (1 / 2 ^ htB 0) := miss_num (hit_le (l := 0) (by decide)) R.miss

theorem fail_le (R : Sheet N) : (zSign * qE (1 - hit 0)) ^ htMaxCtr 0 + zSign ^ htMaxCtr 0 * qE ((R.sk : ℚ) / 10 ^ 7) ^ (SKIP_K + 1) ≤ qE R.f := by
  have hq : (0 : ℚ) ≤ (R.sk : ℚ) / 10 ^ 7 := by positivity
  rw [Sheet.f, qE_mul R.ct_nn, qE_add (by positivity) (pow_nonneg hq _), qE_pow hq, mul_pow, ← mul_add]
  exact mul_le_mul' R.ct_le (add_le_add (miss_pow R) le_rfl)

theorem ctr_lt : htMaxCtr 0 < 2 ^ 24 := by decide

theorem V_ctr (R : Sheet N) (p : HTPos) (sib : Node) (msg : Node × Node) {c0 : RCache} {L0 : Nat} (hfr : L0 = 0 → ∀ q, cov 0 p q → c0 q = none)
    (g : Option (Nat × List Nat) → OracleComp HashSpec γ) (Bs Bf : ℝ≥0∞) (hs : ∀ ctr ds c, Dig 0 ds → Sub c0 p 1 0 c → V zSign (g (some (ctr, ds))) c ≤ Bs)
    (hf : ∀ c, Sub c0 p 1 0 c → V zSign (g none) c ≤ Bf) (c : RCache) (hsub : Sub c0 p 0 0 c) :
    V zSign (ctrM p sib msg >>= g) c ≤ if L0 = 0 then qE R.sr * Bs + qE R.f * Bf else qE R.ct * (Bs + Bf) := by
  have hl : 0 < 4 := by decide
  have hcov : ∀ s, s < htMaxCtr 0 → cov 0 p (wireHWots 0 (htTree 0 p.nat) (p.leafAt 0) s msg.1 msg.2) := fun s hs => ⟨s, _, _, hs.trans ctr_lt, rfl⟩
  have hR : ∀ c' s u, s < htMaxCtr 0 → Sub c0 p 1 0 c' → Sub c0 p 1 0 (c'.cacheQuery (wireHWots 0 (htTree 0 p.nat) (p.leafAt 0) s msg.1 msg.2) u) :=
    fun c' s u hs hc => Sub_cache hc (.inr (.inr (.inl ⟨0, Nat.one_pos, hcov s hs⟩))) u
  have hinj : ∀ s s', s < htMaxCtr 0 → s' < htMaxCtr 0 → wireHWots 0 (htTree 0 p.nat) (p.leafAt 0) s msg.1 msg.2 =
      wireHWots 0 (htTree 0 p.nat) (p.leafAt 0) s' msg.1 msg.2 → s = s' := fun s s' hs hs' e =>
    (wireHWots_inj (by omega) (by omega) (tree_lt 0 p) (tree_lt 0 p) (leafAt_lt' p hl) (leafAt_lt' p hl) (hs.trans ctr_lt) (hs'.trans ctr_lt) e).2.2.2.1
  have hgs : ∀ c' ctr v u, Sub c0 p 1 0 c' → decodeHWotsTarget 0 (auth0Strip 0 sib).2 u = some v → skipOK 0 v = true → V zSign (g (some (ctr, v))) c' ≤ Bs :=
    fun c' ctr v u hc hd _ => hs ctr v c' (by have := dig_of hl (t := (auth0Strip 0 sib).2) (u := u); rwa [hd] at this) hc
  unfold ctrM
  by_cases h0 : L0 = 0
  · rw [if_pos h0]
    refine (V_search_cont zSign (qE R.sr) (qE ((R.sk : ℚ) / 10 ^ 7)) one_le_zSign _ _ _ (htMaxCtr 0) (fun _ _ => blocks_wireHWots _ _ _ _ _ _) hinj g Bs Bf (Sub c0 p 1 0) hR hgs hf
      _ _ (pr_good hl (strip_lt hl _)) (pr_miss hl (strip_lt hl _)) (search_ok R) (pr_skip hl (strip_lt hl _) R.sk_ok) (htMaxCtr 0) 0 SKIP_K (by omega) c
      (Sub_mono (by omega) le_rfl hsub) fun s _ hs => ?_).trans (add_le_add le_rfl (mul_le_mul' (fail_le R) le_rfl))
    exact hsub _ (hfr h0 _ (hcov s hs)) (cov_mine hl (hcov s hs) le_rfl)
  · rw [if_neg h0]
    exact (V_search_crude zSign one_le_zSign _ _ _ (htMaxCtr 0) (fun _ _ => blocks_wireHWots _ _ _ _ _ _) g (Bs + Bf) (Sub c0 p 1 0) hR
      (fun c' ctr v u hc hd ho => (hgs c' ctr v u hc hd ho).trans le_self_add) (fun c' hc => (hf c' hc).trans le_add_self)
      (htMaxCtr 0) 0 SKIP_K (by omega) c (Sub_mono (by omega) le_rfl hsub)).trans (mul_le_mul' R.ct_le le_rfl)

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
theorem V_tree (C : SearchCosts S U N) (R : Sheet N) (seed : BitVec 128) (t3 : Top) (p : HTPos) {l : Nat} (hl : l < 3) {c0 : RCache} {fresh : Prop} [Decidable fresh]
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

/-- Few-time part: the rounds and the search of the top. -/
def Sheet.zP (R : Sheet N) (L0 s : Nat) : ℚ := if L0 = 0 then R.fs s else R.fo

theorem V_fts (C : SearchCosts S U N) (R : Sheet N) (seed : BitVec 128) (gd : GoodDigest) (c0 : RCache) (L0 : Nat) (hf : L0 = 0 → ∀ q, FQ gd.pos.nat q → c0 q = none)
    (k : Option FtsOut → OracleComp HashSpec γ) (B : ℝ≥0∞) (hk : ∀ o c, Sub c0 gd.pos 0 0 c → V zSign (k o) c ≤ B) :
    V zSign (ftsSignS S seed gd >>= k) c0 ≤ qE (R.zP L0 gd.pos.sh) * B := by
  have hs := sh_lt gd.pos
  have hP := nat_lt gd.pos
  have hask := fun tops k i n a b => fq_ask hP tops k i n a b
  have hn := fts_nums _ hs
  obtain ⟨n, hS, hb⟩ : ∃ n, zSign ^ (rdC gd.pos.sh + n) ≤ qE (R.zP L0 gd.pos.sh) ∧ ∀ tops c, Sub c0 gd.pos 0 0 c → (∀ q, FQ gd.pos.nat q → c0 q = none → c q = none) →
      V zSign (S (ftsCtx gd.pos.nat tops) (ftsShape gd.pos.uLog) gd.pos.uLog) c ≤ zSign ^ n := by
    by_cases h0 : L0 = 0
    · refine ⟨(2 * 2 ^ (4 + gd.pos.sh) - 2) + N.F gd.pos.sh, ?_, fun tops c _ hc => C.fts _ hs _ hP tops c fun k' i n a b =>
        hc _ (hask tops k' i n a b) (hf h0 _ (hask tops k' i n a b))⟩
      rw [Sheet.zP, if_pos h0]
      exact (pow_le_pow_right₀ one_le_zSign (by omega)).trans (R.fs_le _ hs)
    · refine ⟨R.HF, ?_, fun tops c _ _ => V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => (C.hard h _ hs _ _).trans (R.HF_ok _ hs)) c⟩
      rw [Sheet.zP, if_neg h0]
      exact (pow_le_pow_right₀ one_le_zSign (by omega)).trans R.fo_le
  refine le_trans ?_ (mul_le_mul' hS le_rfl)
  rw [pow_add, mul_assoc, ftsSignS, bind_assoc]
  refine (V_bind_le zSign _ _ c0 (zSign ^ n * B) fun x hx => ?_).trans
    (mul_le_mul' (V_of_compBlocks_le zSign one_le_zSign _ _ (fun h => (cost_allRounds h seed gd).le) c0) le_rfl)
  have s1 : Sub c0 gd.pos 0 0 x.2 := Sub_run (onlyQueries_mono (fun _ h => .inl h) (pl_rounds _ _ _ _)) (fun _ h _ => h) x hx
  obtain ⟨⟨tops, g, eds⟩, c1⟩ := x
  dsimp only at s1 ⊢
  rw [bind_assoc]
  refine (V_bind_le zSign _ _ c1 B fun y hy => ?_).trans (mul_le_mul' (hb _ _ s1 fun q hq h0 =>
    roRun_preserves_fresh (pl_rounds _ _ _ _) (not_plain_FQ hq) c0 h0 _ hx) le_rfl)
  rw [pure_bind]
  exact hk _ _ (Sub_run (onlyQueries_mono (fun q hq => .inr (.inl hq)) (C.only (hask _) _ _)) s1 y hy)

/-- Bound for one attempt after the few-time part, with `X` after a failure. -/
def Sheet.att (R : Sheet N) (L0 : Nat) (X : ℚ) : ℚ := if L0 = 0 then R.k 0 + R.k 1 * X else R.k 2 + R.k 3 * X

/-- Trees 1 and 2 and the opening, with `X` after a failure. They are always new. -/
def Sheet.up2 (R : Sheet N) (X : ℚ) : ℚ := R.tr 2 * R.op + R.hd 2 * N.φ 2 * X
def Sheet.up1 (R : Sheet N) (X : ℚ) : ℚ := R.tr 1 * R.up2 X + R.hd 1 * N.φ 1 * X

theorem att_le (R : Sheet N) (L0 : Nat) {X : ℚ} (hX : 0 ≤ X) : 0 ≤ R.up2 X ∧ 0 ≤ R.up1 X ∧ 1 ≤ R.att L0 X ∧
    qE R.sb * (if L0 = 0 then qE R.sr * (qE (R.tr 0) * qE (R.up1 X) + qE (R.hd 0 * N.φ 0) * qE X) + qE R.f * qE X
      else qE R.ct * (qE (R.hd 0) * (qE (R.up1 X) + qE X) + qE X)) ≤ qE (R.att L0 X) := by
  obtain ⟨o1, o2, o3, o4, -⟩ := R.one
  obtain ⟨a1, a2, a3, -⟩ := R.one' 0 (by decide)
  obtain ⟨b1, b2, b3, -⟩ := R.one' 1 (by decide)
  obtain ⟨c1, c2, c3, -⟩ := R.one' 2 (by decide)
  have f0 := R.f_nn
  have mu : ∀ {a b : ℚ}, 1 ≤ a → 1 ≤ b → 1 ≤ a * b := fun ha hb => one_le_mul_of_one_le_of_one_le ha hb
  have u2 : 0 ≤ R.up2 X := by unfold Sheet.up2; positivity
  have u1 : 0 ≤ R.up1 X := by unfold Sheet.up1; positivity
  have k0 := R.k0
  have k1 := mul_le_mul_of_nonneg_right R.k1 hX
  have k2 := R.k2
  have k3 := mul_le_mul_of_nonneg_right R.k3 hX
  have n1 := mul_nonneg (R.k_nn 1 (by decide)) hX
  have n3 := mul_nonneg (R.k_nn 3 (by decide)) hX
  have p0 : 1 ≤ R.k 0 := (mu o1 (mu o4 (mu a1 (mu b1 (mu c1 o3))))).trans k0
  have p2 : 1 ≤ R.k 2 := (mu o1 (mu o2 (mu a2 (mu b1 (mu c1 o3))))).trans k2
  refine ⟨u2, u1, ?_, ?_⟩
  · unfold Sheet.att; split_ifs <;> linarith
  · unfold Sheet.att
    by_cases h : L0 = 0
    · rw [if_pos h, if_pos h, ← qE_mul (by positivity), ← qE_mul (by positivity), ← qE_add (by positivity) (by positivity), ← qE_mul (by positivity), ← qE_mul (by positivity),
        ← qE_add (by positivity) (by positivity), ← qE_mul (by positivity)]
      refine qE_mono (le_trans (le_of_eq ?_) (add_le_add k0 k1))
      unfold Sheet.up1 Sheet.up2 Sheet.f; ring
    · rw [if_neg h, if_neg h, ← qE_add (by positivity) (by positivity), ← qE_mul (by positivity), ← qE_add (by positivity) (by positivity), ← qE_mul (by positivity), ← qE_mul (by positivity)]
      refine qE_mono (le_trans (le_of_eq ?_) (add_le_add k2 k3))
      unfold Sheet.up1 Sheet.up2; ring

attribute [local irreducible] signTreeS ftsSignS sibM ctrM signTopM

theorem V_attempt (C : SearchCosts S U N) (R : Sheet N) (seed : BitVec 128) (t3 : Top) (r : RVal) (gd : GoodDigest) (c0 : RCache) (L0 : Nat)
    (hfr : ∀ l, L0 ≤ l → l < 4 → ∀ q, cov l gd.pos q → c0 q = none) (hL : L0 ≤ 2) (hft : ∀ l, l < 3 → L0 = 0 ∨ 1 ≤ l → ∀ q, TQ l (htTree l gd.pos.nat) q → c0 q = none)
    (hf : L0 = 0 → ∀ q, FQ gd.pos.nat q → c0 q = none) (k : Nat ⊕ Sig → OracleComp HashSpec γ) (X : ℚ) (hX : 0 ≤ X)
    (hkf : ∀ l c, l < 4 → Sub c0 gd.pos (l + 1) l c → V zSign (k (.inl l)) c ≤ qE X) (hk4 : ∀ c, V zSign (k (.inl 4)) c ≤ 1)
    (hks : ∀ s c, V zSign (k (.inr s)) c ≤ 1) :
    V zSign (signAttemptS S U seed t3 r gd >>= k) c0 ≤ qE (R.zP L0 gd.pos.sh) * qE (R.att L0 X) := by
  obtain ⟨u2, u1, h1, hA⟩ := att_le R L0 hX
  obtain ⟨o1, o2, o3, o4, -⟩ := R.one
  obtain ⟨b1, b2, b3, -⟩ := R.one' 1 (by decide)
  obtain ⟨c1, c2, c3, -⟩ := R.one' 2 (by decide)
  rw [signAttemptS_flat, bind_assoc]
  refine V_fts C R seed gd c0 L0 hf _ _ fun f c1 s0 => ?_
  cases f with
  | none => dsimp only; rw [pure_bind]; exact (hk4 c1).trans (by rw [← qE_one]; exact qE_mono h1)
  | some f =>
  refine le_trans ?_ ((mul_le_mul' R.sb_le le_rfl).trans hA)
  dsimp only
  rw [bind_assoc]
  refine V_pre (pl_sib _ _ _ _) (fun h => cost_sibM h seed t3 gd.pos (by decide)) s0 _ _ fun p0 hp0 c2 s1 => ?_
  have l0 := sib_lf seed t3 gd.pos (by decide) _ hp0
  rw [bind_assoc]
  have key := V_ctr R gd.pos p0.nd f.top (c0 := c0) (L0 := L0) (fun h => hfr 0 h.le (by decide)) (fun o => (match o with
      | none => pure (.inl 0)
      | some (ctr, d0) => do
        let s1 ← sibM seed t3 gd.pos 1
        match ← signTreeS U seed gd.pos 0 ctr p0 s1 d0 with
        | .inl c => pure (.inl c)
        | .inr (o0, d1) => do
          let s2 ← sibM seed t3 gd.pos 2
          match ← signTreeS U seed gd.pos 1 0 s1 s2 d1 with
          | .inl c => pure (.inl c)
          | .inr (o1, d2) => do
            let s3 ← sibM seed t3 gd.pos 3
            match ← signTreeS U seed gd.pos 2 0 s2 s3 d2 with
            | .inl c => pure (.inl c)
            | .inr (o2, d3) => do
              let o3 ← signTopM seed t3 gd.pos d3
              pure (.inr (encodeSig (mkSig r gd.pos f fun l => [o0, o1, o2, o3].getD l o3))) : OracleComp HashSpec (Nat ⊕ Sig)) >>= k)
    (if L0 = 0 then qE (R.tr 0) * qE (R.up1 X) + qE (R.hd 0 * N.φ 0) * qE X else qE (R.hd 0) * (qE (R.up1 X) + qE X)) (qE X) ?_
    (fun c hc => by dsimp only; rw [pure_bind]; exact hkf 0 c (by decide) hc) c2 s1
  · refine le_trans key (le_of_eq ?_)
    by_cases h : L0 = 0
    · simp only [if_pos h]
    · simp only [if_neg h]
  intro ctr d0 c3 hd0 s2
  dsimp only
  simp only [bind_assoc]
  refine V_tree C R seed t3 gd.pos (l := 0) (by decide) (fresh := L0 = 0) (fun h q hq => hq.elim (hfr 1 (by omega) (by decide) q) (hft 0 (by decide) (.inl h) q)) ctr p0 d0 l0 hd0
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
