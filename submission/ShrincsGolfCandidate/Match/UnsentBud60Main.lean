import ShrincsGolfCandidate.Match.UnsentBud60Sign
import ShrincsGolfCandidate.Match.Unsent60Cost

/-!
# Both compression budgets of 2,760 (`UnsentBud60Main.lean`)

The tables of `UnsentBud60Gen.lean` from lane B's costs (`Unsent60Cost.lean`): `tables60_of` for a program's searches (`Like S`, `ProgU60 U`, the joint search asking the
accepted pair again, `againU U`), `tables60_askU` for the scheme. `V_sign_again60`, `V_signS60`, `V_keygenS60`: the budgets of such searches; `V_sign60`, `V_keygen60`: of the scheme.
-/

namespace ShrincsGolfCandidate.S2769.BudU60

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Budgets (zSign one_le_zSign V V_pure V_bind_le V_of_compBlocks_le RCache OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks hQuery compBlocks_bind compBlocks_pure compBlocks_hQuery)
open ShrincsGolfCandidate.S2769.BudU (SearchCostS LinkS link_searchM zr zr_eq mean_acc hit up_inj one_up upOf)
open ShrincsGolfCandidate.Match.Cost (Tt)
open scoped ENNReal BigOperators

/-! ### Shapes and numbers of lane B -/

theorem shp_ht : ∀ l < 4, Signer.shp (htShape l) = Next60.tr l := by
  intro l hl; interval_cases l <;> rfl
theorem shp_fts : ∀ s < 3, Signer.shp (ftsShape (4 + s)) = Next60.tr (4 + s) := by
  intro s hs; interval_cases s <;> rfl

/-- Lane B's indices: trees `0, 1, 2` offer to layers `1, 2, 3`, the few-time tops `4, 5, 6` to layer 0. -/
theorem lane_nums : (∀ l < 3, Next60.Cost.lay l = l + 1 ∧ Next60.Cost.nodes l = htN l - 2 ∧ Next60.Cost.hc60 l = Next60.HB l + Next60.mT l) ∧
    (∀ s < 3, Next60.Cost.lay (4 + s) = 0 ∧ Next60.Cost.nodes (4 + s) = 2 * 2 ^ (4 + s) - 2 ∧ Next60.Cost.hc60 (4 + s) = Next60.HB 3 + Next60.mF) ∧
    Next60.Cost.nodes 3 = htN 3 - 2 ∧ (∀ j < 4, Next60.KH * Next60.NS j = K_HIT_144 * N_SKIP j) := by decide +kernel

theorem mem_tree {l : Nat} (hl : l < 3) : l ∈ [0, 1, 2, 4, 5, 6] := by interval_cases l <;> decide
theorem mem_fts {s : Nat} (hs : s < 3) : 4 + s ∈ [0, 1, 2, 4, 5, 6] := by interval_cases s <;> decide

theorem mean60 {j cr : Nat} (hj : j < 4) (hcr : cr < htCarryT j) :
    (𝔼 v : BitVec 256, if accU (skipOK j) j cr v then (1 : ℝ) else 0) = ((Next60.KH * Next60.NS j : ℕ) : ℝ) / Tt := by
  rw [mean_acc hj hcr, hit, Tt, lane_nums.2.2.2 j hj]
  generalize K_HIT_144 * N_SKIP j = B
  norm_num

/-! ### What a program's joint search must satisfy -/

/-- **A joint search for the program**, in the few-time top (`upF`) and in trees 0 to 2 (`upOf`): the result of `askU fullU`, own calls only, at most the calls of
`fullU` on a good hash, and at most the hard caps of the sheet without the second hash. -/
structure ProgU60 (U : WordFn) : Prop where
  sameF : ∀ h p tops A, evalWithAnswerFn h (U (upF p tops) A (ftsShape p.uLog) p.uLog) = evalWithAnswerFn h (askU fullU (upF p tops) A (ftsShape p.uLog) p.uLog)
  same : ∀ h, ∀ l < 3, ∀ p nds A, evalWithAnswerFn h (U (upOf p l nds) A (htShape l) (htHeight l)) = evalWithAnswerFn h (askU fullU (upOf p l nds) A (htShape l) (htHeight l))
  only : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ A t k, OnlyQueries P (U c A t k)
  goodF : ∀ h p tops A, Gd h (upF p tops) (ftsShape p.uLog) p.uLog 0 →
    compBlocks h (U (upF p tops) A (ftsShape p.uLog) p.uLog) ≤ compBlocks h (fullU (upF p tops) A (ftsShape p.uLog) p.uLog)
  good : ∀ h, ∀ l < 3, ∀ p nds A, Gd h (upOf p l nds) (htShape l) (htHeight l) 0 →
    compBlocks h (U (upOf p l nds) A (htShape l) (htHeight l)) ≤ compBlocks h (fullU (upOf p l nds) A (htShape l) (htHeight l))
  capF : ∀ h p tops A, compBlocks h (U (upF p tops) A (ftsShape p.uLog) p.uLog) ≤ Next60.HB 3 + Next60.mF
  cap : ∀ h, ∀ l < 3, ∀ p nds A, compBlocks h (U (upOf p l nds) A (htShape l) (htHeight l)) ≤ Next60.HB l + Next60.mT l

theorem eval_again60 (h : Hash) (U : WordFn) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) : evalWithAnswerFn h (againU U c A t k) = evalWithAnswerFn h (U c A t k) := by
  unfold againU
  rw [evalWithAnswerFn_bind]
  rcases evalWithAnswerFn h (U c A t k) with _ | ⟨q, a⟩ <;> rfl

theorem only_again {U : WordFn} (hU : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ A t k, OnlyQueries P (U c A t k)) {P : Query → Prop} {c : Ctx}
    (hc : ∀ k i n a b, P (c.ask k i n a b)) (A : Judge) (t : Tr) (k : Nat) : OnlyQueries P (againU U c A t k) :=
  onlyQueries_bind (hU hc A t k) fun o => by
    rcases o with _ | ⟨q, a⟩
    · exact onlyQueries_pure _ _
    · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc ..)) fun _ => onlyQueries_pure _ _

theorem hard_again {U : WordFn} {c : Ctx} (h1 : Bud.One c) (h : Hash) (A : Judge) (t : Tr) (k C : Nat) (hc : compBlocks h (U c A t k) ≤ C) :
    compBlocks h (againU U c A t k) ≤ C + 1 := by
  unfold againU
  rw [compBlocks_bind]
  refine Nat.add_le_add hc ?_
  rcases evalWithAnswerFn h (U c A t k) with _ | ⟨q, a⟩
  · exact Nat.zero_le _
  · dsimp only
    rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
    exact (h1 ..).le

/-- The program's joint search, asking the accepted pair again, satisfies `LinkU60`. -/
theorem link_again60 {U : WordFn} (hU : ProgU60 U) : LinkU60 (againU U) where
  sameF h p tops A := (eval_again60 h U _ _ _ _).trans (hU.sameF h p tops A)
  same h l hl p nds A := (eval_again60 h U _ _ _ _).trans (hU.same h l hl p nds A)
  only hc A t k := only_again hU.only hc A t k
  hardF h p tops A := hard_again (one_upF p tops) h A _ _ _ (hU.capF h p tops A)
  hard h l hl p nds A := hard_again (one_up p l nds) h A _ _ _ (hU.cap h l hl p nds A)

/-! ### The tables -/

/-- The joint search on its own, as lane B's `joint60`: `Sr * z^(nodes + X - 1)`. -/
theorem fts_cost {β : Type} (p : HTPos) (tops : List (Node × Node)) {cr : Nat} (hcr : cr < htCarryT 0) (P : OracleComp HashSpec β)
    (hP : ∀ h, Gd h (upF p tops) (ftsShape p.uLog) p.uLog 0 → compBlocks h P ≤ compBlocks h (fullU (upF p tops) (accU (skipOK 0) 0 cr) (ftsShape p.uLog) p.uLog))
    (hh : ∀ h, compBlocks h P ≤ Next60.HB 3 + Next60.mF) (ch : RCache) (h0 : ∀ k i n a b, ch ((upF p tops).ask k i n a b) = none) :
    V zSign P ch * zSign ≤ sr 0 * zSign ^ ((2 * 2 ^ p.uLog - 2) + Next60.X (4 + p.sh)) := by
  have hs := BudU.sh_lt p
  obtain ⟨g0, g1, g2⟩ := lane_nums.2.1 p.sh hs
  obtain ⟨f1, f2, f3, _⟩ := okb_sound (ok_fts (4 + p.sh) (by omega) (by omega)).1
  have j := Next60.Cost.joint60 (mem_fts hs) (shp_fts p.sh hs) (upF_inj p tops) f1 f2 f3 (one_upF p tops) _ (by rw [g0]; exact mean60 (by decide) hcr) P hP
    (fun h => (hh h).trans g2.ge) ch h0
  have pos := (Next60.Cost.pays _ (mem_fts hs)).2.1
  rw [g0, g1] at j
  rw [g1] at pos
  refine (mul_le_mul' j le_rfl).trans (le_of_eq ?_)
  rw [mul_assoc, ← pow_succ, sr]
  congr 2
  unfold HTPos.uLog; omega

theorem tree_cost {β : Type} {l : Nat} (hl : l < 3) (p : HTPos) (nds : List Node) {cr : Nat} (hcr : cr < htCarryT (l + 1)) (P : OracleComp HashSpec β)
    (hP : ∀ h, Gd h (upOf p l nds) (htShape l) (htHeight l) 0 → compBlocks h P ≤ compBlocks h (fullU (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)))
    (hh : ∀ h, compBlocks h P ≤ Next60.HB l + Next60.mT l) (ch : RCache) (h0 : ∀ k i n a b, ch ((upOf p l nds).ask k i n a b) = none) :
    V zSign P ch * zSign ≤ sr (l + 1) * zSign ^ ((htN l - 2) + Next60.X l) := by
  obtain ⟨g0, g1, g2⟩ := lane_nums.1 l hl
  obtain ⟨f1, f2, f3, _⟩ := okb_sound (ok_ht l (by omega)).1
  have j := Next60.Cost.joint60 (mem_tree hl) (shp_ht l (by omega)) (up_inj p hl nds) f1 f2 f3 (one_up p l nds) _ (by rw [g0]; exact mean60 (by omega) hcr) P hP
    (fun h => (hh h).trans g2.ge) ch h0
  have pos := (Next60.Cost.pays _ (mem_tree hl)).2.1
  rw [g0, g1] at j
  rw [g1] at pos
  refine (mul_le_mul' j le_rfl).trans (le_of_eq ?_)
  rw [mul_assoc, ← pow_succ, sr]
  congr 2
  omega

/-- The second call of `againU` or `askU`: one block, or none. -/
theorem V_second {U : WordFn} {c : Ctx} (h1 : Bud.One c) (A : Judge) (t : Tr) (k : Nat) (ch : RCache) :
    V zSign (againU U c A t k) ch ≤ V zSign (U c A t k) ch * zSign := by
  refine V_bind_le zSign _ _ ch zSign fun x _ => ?_
  obtain ⟨o, c'⟩ := x
  rcases o with _ | ⟨q, a⟩
  · dsimp only; rw [V_pure]; exact one_le_zSign
  · refine (V_of_compBlocks_le zSign one_le_zSign _ 1 (fun h => ?_) _).trans (pow_one _).le
    rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
    exact (h1 ..).le

theorem V_secondAsk {c : Ctx} (h1 : Bud.One c) (A : Judge) (t : Tr) (k : Nat) (ch : RCache) :
    V zSign (askU fullU c A t k) ch ≤ V zSign (fullU c A t k) ch * zSign := by
  refine V_bind_le zSign _ _ ch zSign fun x _ => ?_
  obtain ⟨o, c'⟩ := x
  rcases o with _ | q
  · dsimp only; rw [V_pure]; exact one_le_zSign
  · refine (V_of_compBlocks_le zSign one_le_zSign _ 1 (fun h => ?_) _).trans (pow_one _).le
    rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
    exact (h1 ..).le

/-- **The top tree at the signing rate**, for every search `Like` `searchM`. -/
theorem top_of {S : SearchFn} (hS : Like S) (nds : List Node) : SearchCostS S zSign (htCtx 3 0 nds) (htShape 3) (htHeight 3) ((htN 3 - 2) + Next60.X 3) := by
  obtain ⟨_, f2, f3, _⟩ := okb_sound (ok_ht 3 (by norm_num)).1
  have g := ask_ht 3 0 (by norm_num) (by norm_num) nds
  have t := Next60.Cost.top60 hS (shp_ht 3 (by decide)) g.1 g.2 f2 f3 (one_ht' _ _ _)
  rw [lane_nums.2.2.1] at t
  intro ch h0
  rw [zr_eq.trans (congrArg ENNReal.ofReal Next60.Cost.zr_zR')]
  exact t ch h0

/-- **The tables of a program**: `Like S`, and the joint search `U` asking the accepted pair again. -/
theorem tables60_of {S : SearchFn} {U : WordFn} (hS : Like S) (hU : ProgU60 U) : Tables60 S (againU U) where
  top := top_of hS
  fts p tops cr hcr ch h0 := (V_second (one_upF p tops) _ _ _ ch).trans
    (fts_cost p tops hcr _ (fun h => hU.goodF h p tops _) (fun h => hU.capF h p tops _) ch h0)
  joint l hl p nds cr hcr ch h0 := (V_second (one_up p l nds) _ _ _ ch).trans
    (tree_cost hl p nds hcr _ (fun h => hU.good h l hl p nds _) (fun h => hU.cap h l hl p nds _) ch h0)

/-- **The tables of the scheme**: `searchM`, and `fullU` with the accepted pair asked again. -/
theorem tables60_askU : Tables60 searchM (askU fullU) where
  top := top_of like_searchM
  fts p tops cr hcr ch h0 := (V_secondAsk (one_upF p tops) _ _ _ ch).trans
    (fts_cost p tops hcr _ (fun _ _ => le_rfl) (fun h => (full_hardF h p tops _)) ch h0)
  joint l hl p nds cr hcr ch h0 := (V_secondAsk (one_up p l nds) _ _ _ ch).trans
    (tree_cost hl p nds hcr _ (fun _ _ => le_rfl) (fun h => full_hardU h hl p nds _) ch h0)

theorem key60_of {S : SearchFn} (hS : Like S) : KeyTable60 S := by
  have hz : Match2769.zKey = ENNReal.ofReal (zR 395263) := by
    rw [Match2769.zKey, zR, ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
    norm_num [COMPRESSION_TAIL_PARAMETER, BUDGET_KEYGEN]
  intro nds
  obtain ⟨_, f2, f3, _⟩ := okb_sound (ok_ht 3 (by norm_num)).1
  have g := ask_ht 3 0 (by norm_num) (by norm_num) nds
  have t := Next60.Cost.key60 hS (shp_ht 3 (by decide)) g.1 g.2 f2 f3 (one_ht' _ _ _)
  rw [lane_nums.2.2.1] at t
  intro ch h0
  rw [hz]
  exact t ch h0

/-! ### The budgets -/

/-- **Signing budget of a program** whose joint search asks the accepted pair again. -/
theorem V_sign_again60 {S : SearchFn} {U : WordFn} (hL : LinkS S) (hS : Like S) (hU : ProgU60 U) (sk : SecretKey) (msg : Message) :
    V zSign (signIdealS S (againU U) sk msg) ∅ ≤ 2 ^ 16 :=
  V_signIdealS60_le (costs60_of hL (link_again60 hU) (tables60_of hS hU)) sk msg

/-- The joint search on its own, without the second hash. -/
theorem link60_plain {U : WordFn} (hU : ProgU60 U) : LinkU60 U where
  sameF := hU.sameF
  same := hU.same
  only := hU.only
  hardF h p tops A := (hU.capF h p tops A).trans (Nat.le_succ _)
  hard h l hl p nds A := (hU.cap h l hl p nds A).trans (Nat.le_succ _)

theorem tables60_plain {S : SearchFn} {U : WordFn} (hS : Like S) (hU : ProgU60 U) : Tables60 S U where
  top := top_of hS
  fts p tops cr hcr ch h0 := (le_mul_of_one_le_right' one_le_zSign).trans
    (fts_cost p tops hcr _ (fun h => hU.goodF h p tops _) (fun h => hU.capF h p tops _) ch h0)
  joint l hl p nds cr hcr ch h0 := (le_mul_of_one_le_right' one_le_zSign).trans
    (tree_cost hl p nds hcr _ (fun h => hU.good h l hl p nds _) (fun h => hU.cap h l hl p nds _) ch h0)

/-- **Signing budget of a program** whose joint search does not ask again. -/
theorem V_signS60 {S : SearchFn} {U : WordFn} (hL : LinkS S) (hS : Like S) (hU : ProgU60 U) (sk : SecretKey) (msg : Message) :
    V zSign (signIdealS S U sk msg) ∅ ≤ 2 ^ 16 :=
  V_signIdealS60_le (costs60_of hL (link60_plain hU) (tables60_plain hS hU)) sk msg

/-- **Keygen budget of a program.** -/
theorem V_keygenS60 {S : SearchFn} (hS : Like S) (sk : SecretKey) : V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16 := V_keygenIdealS60_le (key60_of hS) sk

/-- **Signing budget of the scheme.** -/
theorem V_sign60 (sk : SecretKey) (msg : Message) : V zSign (signIdeal sk msg) ∅ ≤ 2 ^ 16 := by
  rw [← signIdealS_self]; exact V_signIdealS60_le (costs60_of link_searchM link60_askU tables60_askU) sk msg

/-- **Keygen budget of the scheme.** -/
theorem V_keygen60 (sk : SecretKey) : V Match2769.zKey (keygenIdeal sk) ∅ ≤ 2 ^ 16 := by
  rw [← keygenIdealS_searchM]; exact V_keygenS60 like_searchM sk

end ShrincsGolfCandidate.S2769.BudU60
