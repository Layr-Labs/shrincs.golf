import ShrincsGolfCandidate.Match.UnsentBudGen
import ShrincsGolfCandidate.Match.UnsentBud60Sheet
import ShrincsGolfCandidate.Match.Unsent0Law

/-!
# Signing of 2,760: what the budget assumes (`UnsentBud60Gen.lean`)

The signer is `Bud.signIdealS S U` (`BudGen.lean`): `S` searches the top tree, `U` the few-time top (offers to the message hash of leaf `lf0`, context `upF`) and
trees 0 to 2 (context `upOf`), and returns the answer of the accepted pair. With `searchM` and `askU fullU` it is the scheme (`signIdealS_self`).
**All hypotheses are here.** `Tables60`: the moments of the searches, in the form of `Unsent60Cost.lean` (`ask60`, `top60`): `Sr * z^(nodes + X)` with the offers
in the factor `Sr` of the sheet. `SearchCosts60`: also own calls only, hard caps (rows 8 to 11 of the sheet) and failure (`pL` of the sheet). `costs60_of`: the
failure follows from `LinkU60`, as for the scheme (`none_le` for trees 0 to 2, `none_fts` for the few-time top). The numbers are those of `Next60Num.lean`.
-/

namespace ShrincsGolfCandidate.S2769.BudU60

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.Unsent4 ShrincsGolfCandidate.S2769.Red.Leak ShrincsGolfCandidate.S2769.Red.PkB
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind)
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono V V_pure V_bind_le V_of_compBlocks_le RCache roRun zSign
  one_le_zSign)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_pow qE_one)
open ShrincsGolfCandidate.S2769.BudU (hit hit_nn hit_le rho_hit SearchCostS asked_only one_up full_hard LinkS link_searchM none_ask none_congr upOf none_le fail_at
  once_any inj_ask)
open ShrincsGolfCandidate.S2769.Signer.U0 (M0 top0 ok0 times0)
open scoped ENNReal

/-! ### The few-time top -/

/-- Context of the search of the few-time top of `p`: its root call is the message hash of leaf `lf0` of layer 0. -/
abbrev upF (p : HTPos) (tops : List (Node × Node)) : Ctx := upCtx (ftsCtx p.nat tops) p.uLog 0 (htTree 0 p.nat) (p.leafAt 0)

theorem posULog_nat (p : HTPos) : posULog p.nat = p.uLog := by
  obtain ⟨h0, h1, h2, h3⟩ := HTPos.lt p
  have e1 : htLeaf 1 p.nat = p.lf1.val := by
    change (p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28) / 2 ^ 9 % 2 ^ 10 = _; omega
  have e3 : htLeaf 3 p.nat = p.lf3.val := by
    change (p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28) / 2 ^ 28 % 2 ^ 9 = _; omega
  unfold posULog; rw [e1, e3]; rfl

/-- The few-time tops are those of `Unsent0Law` (`UnsentLeak5.fts_top0`, not imported here). -/
theorem fts_eq_top0 : ∀ u < 7, 4 ≤ u → ftsShape u = top0 u := by decide +kernel

theorem uLog_range (p : HTPos) : 4 ≤ p.uLog ∧ p.uLog < 7 := by
  have := BudU.sh_lt p; unfold HTPos.uLog; omega

/-- The few-time top of 16, 32 or 64 owners is `top0`, with `M0 = mTop 4` offers. -/
theorem fts_join (p : HTPos) : ∃ b tl tr, ftsShape p.uLog = .join b M0 tl tr := by
  obtain ⟨h4, h7⟩ := uLog_range p
  have h := Leak0.top_join (wotsLeafAt 0 p) rfl
  rw [SignU.sub_zero p] at h
  change 4 ≤ posULog p.nat ∧ posULog p.nat < 7 ∧ ∃ b tl tr, top0 (posULog p.nat) = .join b M0 tl tr ∧ _ at h
  rw [posULog_nat] at h
  obtain ⟨-, -, b, tl, tr, hj, -⟩ := h
  exact ⟨b, tl, tr, (fts_eq_top0 _ h7 h4).trans hj⟩

theorem upF_eq (p : HTPos) (tops : List (Node × Node)) : upF p tops = ctxU (wotsLeafAt 0 p) (ftsCtx p.nat tops) := by
  have eh : (wotsLeafAt 0 p).sub.height = p.uLog := by rw [SignU.sub_zero p]; exact posULog_nat p
  unfold upF upCtx ctxU
  rw [eh]
  rfl

theorem fts_ask (p : HTPos) (tops : List (Node × Node)) : (ftsCtx p.nat tops).ask = (wotsLeafAt 0 p).sub.ask := by
  rw [SignU.sub_zero p]; rfl

/-- **Failure of the search of the few-time top**, from any cache that knows no call of the top and no message call of leaf `lf0`. -/
theorem none_fts (p : HTPos) (tops : List (Node × Node)) {cr : Nat} {c0 : RCache} (h0 : ∀ k i n a b, c0 ((upF p tops).ask k i n a b) = none)
    (hq : ∀ h, ∀ q ∈ asked h (fullU (upF p tops) (accU (skipOK 0) 0 cr) (ftsShape p.uLog) p.uLog), c0 q = none) :
    Pr[fun x => x.1 = none | roRun (fullU (upF p tops) (accU (skipOK 0) 0 cr) (ftsShape p.uLog) p.uLog) c0] ≤
      ENNReal.ofReal (Match.errG (1 / 2 ^ 126) (shp (ftsShape p.uLog))) + (rho (accU (skipOK 0) 0 cr) ^ M0 + many (accU (skipOK 0) 0 cr) M0) := by
  generalize accU (skipOK 0) 0 cr = A at hq ⊢
  set w := wotsLeafAt 0 p with hw
  have eh : w.sub.height = p.uLog := by rw [hw, SignU.sub_zero p]; exact posULog_nat p
  have es : w.sub.shape = ftsShape p.uLog := by
    rw [hw, SignU.sub_zero p]; change ftsShape (posULog p.nat) = _; rw [posULog_nat]
  obtain ⟨h4, h7⟩ := uLog_range p
  have hk : 0 < p.uLog := by omega
  have nd := once_any w (fts_ask p tops) A
  rw [es, eh, ← upF_eq p tops] at nd
  have hM : ∀ a b, isMsg w ((upF p tops).ask p.uLog 0 0 a b) = true := fun a b => by
    rw [upF_eq p tops, ← eh, ask_root _ 0]; exact decide_eq_true ⟨a, b, rfl⟩
  have hN : ∀ j < p.uLog, ∀ i n a b, isMsg w ((upF p tops).ask j i n a b) = false := fun j hj i n a b => by
    refine decide_eq_false fun ⟨a', b', e⟩ => node_ne_msg ⟨w.sub, j, i, n, a, b⟩ w a' b' (Eq.trans ?_ e)
    change _ = if j = p.uLog then _ else (ftsCtx p.nat tops).ask j i n a b
    rw [if_neg hj.ne, fts_ask p tops]; rfl
  have hi : AskInjAt (upF p tops) (ftsShape p.uLog) p.uLog 0 := by
    have h := Leak0.inj0 w rfl
    rw [eh, ← fts_eq_top0 _ h7 h4] at h
    refine inj_ask ?_ h
    rw [upF_eq p tops]
    funext k i n a b
    change (if k = w.sub.height then _ else (ctxOf v0 w.sub).ask k i n a b) = if k = w.sub.height then _ else (ftsCtx p.nat tops).ask k i n a b
    rw [hw, SignU.sub_zero p]; rfl
  obtain ⟨f1, f2, f3, _⟩ := okb_sound (ok0 _ h7 h4)
  have hT := times0 _ h7 h4
  rw [← fts_eq_top0 _ h7 h4] at f1 f2 f3 hT
  obtain ⟨b, tl, tr, hj⟩ := fts_join p
  rw [hj] at nd hi f1 f2 f3 hT hq ⊢
  exact fail_at hk hM hN nd hT hi f1 f2 f3 h0 hq

/-- The search of the few-time top asks no call twice. -/
theorem upF_inj (p : HTPos) (tops : List (Node × Node)) : AskInjAt (upF p tops) (ftsShape p.uLog) p.uLog 0 := by
  set w := wotsLeafAt 0 p with hw
  have eh : w.sub.height = p.uLog := by rw [hw, SignU.sub_zero p]; exact posULog_nat p
  obtain ⟨h4, h7⟩ := uLog_range p
  have h := Leak0.inj0 w rfl
  rw [eh, ← fts_eq_top0 _ h7 h4] at h
  refine inj_ask ?_ h
  rw [upF_eq p tops]
  funext k i n a b
  change (if k = w.sub.height then _ else (ctxOf v0 w.sub).ask k i n a b) = if k = w.sub.height then _ else (ftsCtx p.nat tops).ask k i n a b
  rw [hw, SignU.sub_zero p]; rfl

/-- `SKIP_K + 1` refused words among `M0` offers, for any carry. -/
theorem many_fts {cr : Nat} (hc : cr < htCarryT 0) : many (accU (skipOK 0) 0 cr) M0 ≤ ENNReal.ofReal (1 / 2 ^ 78) := by
  have h1 : 1 + sig (accU (skipOK 0) 0 cr).bad * 256 ≤ ENNReal.ofReal (1 + 1 / 2 ^ 16) := by
    refine (add_le_add_right (mul_le_mul_left (sig_le (by omega) hc) 256) 1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 256, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  have h2 : ((1 : ℝ) + 1 / 2 ^ 16) ^ 2 ^ 16 ≤ 2.7182818286 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _).trans ?_
    rw [← Real.exp_nat_mul, show ((2 ^ 16 : ℕ) : ℝ) * (1 / 2 ^ 16) = 1 by norm_num]
    exact Real.exp_one_lt_d9.le
  have h3 : ((1 : ℝ) + 1 / 2 ^ 16) ^ M0 ≤ 2.7182818286 ^ 22 :=
    (pow_le_pow_right₀ (by norm_num) (show M0 ≤ 2 ^ 16 * 22 by decide)).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h2 22)
  unfold many
  refine (ENNReal.div_le_div_right (pow_le_pow_left₀ bot_le h1 _) _).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 256, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right h3 (by positivity)).trans ?_)
  norm_num [SKIP_K]

/-- The sheet's failure chance `pL l` is `Tail.pR l`. -/
theorem pL_eq : ∀ l < 4, Next60.pL l = 1 / 2 ^ S2769.Sheet.B l + (S2769.Sheet.q l / 10 ^ 7) ^ 14 := by decide +kernel
theorem qE_pL {l : Nat} (hl : l < 4) : qE (Next60.pL l) = CapU.pF l := by
  rw [qE, pL_eq l hl, S2769.Tail.pR_eq l]; rfl

/-- **The few-time top fails with chance at most `pL 0`**: twins, short lists, refused words, and `M0` rejected offers. -/
theorem failF_le {u cr : Nat} (h4 : 4 ≤ u) (h7 : u < 7) (hc : cr < htCarryT 0) :
    ENNReal.ofReal (Match.errG (1 / 2 ^ 126) (shp (ftsShape u))) + (rho (accU (skipOK 0) 0 cr) ^ M0 + many (accU (skipOK 0) 0 cr) M0) ≤ qE (Next60.pL 0) := by
  have hm : Match2769.CR 0 + 100 = M0 := by decide
  have hr0 : qE (1 - CapU.hit 0) ≤ ENNReal.ofReal (56999 / 57000) := by rw [← CapU.rho_hit (by decide)]; exact Leak0.rho0.2
  have h1 : rho (accU (skipOK 0) 0 cr) ^ M0 ≤ ENNReal.ofReal (1 / 2 ^ htB 0 * (599 / 600)) := by
    rw [rho_hit (by decide) hc, ← hm, pow_add, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' ?_ ?_
    · refine (CapU.miss_pow (by decide)).trans (le_of_eq (congrArg ENNReal.ofReal ?_))
      push_cast; rfl
    · refine (pow_le_pow_left₀ bot_le hr0 100).trans ?_
      rw [← ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  have er : Match.errG (1 / 2 ^ 126) (shp (ftsShape u)) ≤ 1 / 2 ^ 31 + 1 / 2 ^ 85 := by
    rw [fts_eq_top0 _ h7 h4]; exact Leak0.errG0 h4 h7
  refine (add_le_add (ENNReal.ofReal_le_ofReal er) (add_le_add h1 (many_fts hc))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), qE]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : ((Next60.pL 0 : ℚ) : ℝ) = 1 / 2 ^ 19 + ((4000 : ℝ) / 10 ^ 7) ^ 14 := by
    rw [show Next60.pL 0 = 1 / 2 ^ 19 + ((4000 : ℚ) / 10 ^ 7) ^ 14 by decide +kernel]; push_cast; rfl
  rw [e]
  norm_num [htB]

/-! ### Hypotheses -/

/-- Offers to the message hash of layer `l`: the factor `Sr l` of the sheet, as `Unsent60Cost.ask60` writes it. -/
noncomputable def sr (l : Nat) : ℝ≥0∞ := ENNReal.ofReal (Next60.SrN l / 10 ^ 10)
theorem sr_eq (l : Nat) : sr l = qE (Next60.Sr l) := by
  rw [sr, qE, Next60.Sr]; push_cast; rfl

/-- **Moments of the searches of the signer**: the top tree (`Unsent60Cost.top60`), the few-time top and trees 0 to 2 with their offers (`Unsent60Cost.ask60`). -/
structure Tables60 (S : SearchFn) (U : WordFn) : Prop where
  top : ∀ nds, SearchCostS S zSign (htCtx 3 0 nds) (htShape 3) (htHeight 3) ((htN 3 - 2) + Next60.X 3)
  fts : ∀ p tops, ∀ cr < htCarryT 0, ∀ ch : RCache, (∀ k i n a b, ch ((upF p tops).ask k i n a b) = none) →
    V zSign (U (upF p tops) (accU (skipOK 0) 0 cr) (ftsShape p.uLog) p.uLog) ch ≤ sr 0 * zSign ^ ((2 * 2 ^ p.uLog - 2) + Next60.X (4 + p.sh))
  joint : ∀ l < 3, ∀ p nds, ∀ cr < htCarryT (l + 1), ∀ ch : RCache, (∀ k i n a b, ch ((upOf p l nds).ask k i n a b) = none) →
    V zSign (U (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)) ch ≤ sr (l + 1) * zSign ^ ((htN l - 2) + Next60.X l)

/-- **Everything that the signer needs of its searches**: moments, own calls only, hard caps (rows 8 to 11 without the leaves), failure. -/
structure SearchCosts60 (S : SearchFn) (U : WordFn) : Prop extends Tables60 S U where
  only : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ t k, OnlyQueries P (S c t k)
  onlyU : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ A t k, OnlyQueries P (U c A t k)
  hardF : ∀ h p tops A, compBlocks h (U (upF p tops) A (ftsShape p.uLog) p.uLog) ≤ Next60.HB 3 + Next60.mF + 1
  hardU : ∀ h, ∀ l < 3, ∀ p nds A, compBlocks h (U (upOf p l nds) A (htShape l) (htHeight l)) ≤ Next60.HB l + Next60.mT l + 1
  failF : ∀ p tops, ∀ cr < htCarryT 0, ∀ ch : RCache, (∀ k i n a b, ch ((upF p tops).ask k i n a b) = none) →
    Pr[fun x => x.1 = none | roRun (U (upF p tops) (accU (skipOK 0) 0 cr) (ftsShape p.uLog) p.uLog) ch] ≤ qE (Next60.pL 0)
  fail : ∀ l < 3, ∀ p nds, ∀ cr < htCarryT (l + 1), ∀ ch : RCache, (∀ k i n a b, ch ((upOf p l nds).ask k i n a b) = none) →
    Pr[fun x => x.1 = none | roRun (U (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)) ch] ≤ qE (Next60.pL (l + 1))

/-- **What a joint search must satisfy** to replace `fullU` in the few-time top and in trees 0 to 2: the result of `fullU` with the answer of the accepted pair, only
calls of its context, the hard caps of the sheet. -/
structure LinkU60 (U : WordFn) : Prop where
  sameF : ∀ h p tops A, evalWithAnswerFn h (U (upF p tops) A (ftsShape p.uLog) p.uLog) = evalWithAnswerFn h (askU fullU (upF p tops) A (ftsShape p.uLog) p.uLog)
  same : ∀ h, ∀ l < 3, ∀ p nds A, evalWithAnswerFn h (U (upOf p l nds) A (htShape l) (htHeight l)) = evalWithAnswerFn h (askU fullU (upOf p l nds) A (htShape l) (htHeight l))
  only : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ A t k, OnlyQueries P (U c A t k)
  hardF : ∀ h p tops A, compBlocks h (U (upF p tops) A (ftsShape p.uLog) p.uLog) ≤ Next60.HB 3 + Next60.mF + 1
  hard : ∀ h, ∀ l < 3, ∀ p nds A, compBlocks h (U (upOf p l nds) A (htShape l) (htHeight l)) ≤ Next60.HB l + Next60.mT l + 1

theorem one_upF (p : HTPos) (tops : List (Node × Node)) : Bud.One (upF p tops) := fun k i n a b => by
  change Query.blocks (if k = p.uLog then _ else _) = 1
  split_ifs
  · exact ShrincsGolfCandidate.S2795.Wire.blocks_wireHWots _ _ _ _ _ _
  · exact Bud.one_fts _ tops k i n a b

/-- The hard caps of the sheet are those of the shapes. -/
theorem hard_nums : (∀ l < 3, mTop l + (htShape l).hard ≤ Next60.HB l + Next60.mT l) ∧ ∀ u < 7, 4 ≤ u → mTop 4 + (ftsShape u).hard ≤ Next60.HB 3 + Next60.mF := by
  decide +kernel

theorem full_hardF (h : Hash) (p : HTPos) (tops : List (Node × Node)) (A : Judge) :
    compBlocks h (fullU (upF p tops) A (ftsShape p.uLog) p.uLog) ≤ Next60.HB 3 + Next60.mF := by
  have e : compBlocks h (fullU (upF p tops) A (ftsShape p.uLog) p.uLog) = (asked h (fullU (upF p tops) A (ftsShape p.uLog) p.uLog)).length := by
    rw [Signer.compBlocks_asked, List.map_congr_left (g := fun _ => 1) (asked_only h _ (BudU.only_full (P := fun q => q.blocks = 1) (one_upF p tops) A _ _))]
    simp
  obtain ⟨h4, h7⟩ := uLog_range p
  rw [e]
  obtain ⟨b, tl, tr, hj⟩ := fts_join p
  have hn : M0 = mTop 4 := rfl
  have h2 := hard_nums.2 _ h7 h4
  rw [hj] at h2 ⊢
  exact (Signer.fullU_calls h _ A b M0 tl tr _).trans h2

theorem full_hardU (h : Hash) {l : Nat} (hl : l < 3) (p : HTPos) (nds : List Node) (A : Judge) :
    compBlocks h (fullU (upOf p l nds) A (htShape l) (htHeight l)) ≤ Next60.HB l + Next60.mT l :=
  (full_hard h hl p nds A).trans (hard_nums.1 l hl)

theorem ask_hard {c : Ctx} (h1 : Bud.One c) (h : Hash) (A : Judge) (t : Tr) (k C : Nat) (hc : compBlocks h (fullU c A t k) ≤ C) :
    compBlocks h (askU fullU c A t k) ≤ C + 1 := by
  unfold askU
  rw [compBlocks_bind]
  refine Nat.add_le_add hc ?_
  cases evalWithAnswerFn h (fullU c A t k) with
  | none => exact Nat.zero_le _
  | some q =>
    dsimp only
    rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
    exact (h1 ..).le

theorem ask_only {P : Query → Prop} {c : Ctx} (hc : ∀ k i n a b, P (c.ask k i n a b)) (A : Judge) (t : Tr) (k : Nat) : OnlyQueries P (askU fullU c A t k) :=
  onlyQueries_bind (BudU.only_full hc A t k) fun o => by
    cases o with
    | none => exact onlyQueries_pure _ _
    | some q => exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc ..)) fun _ => onlyQueries_pure _ _

/-- The scheme's joint search satisfies `LinkU60`. -/
theorem link60_askU : LinkU60 (askU fullU) where
  sameF _ _ _ _ := rfl
  same _ _ _ _ _ _ := rfl
  only hc A t k := ask_only hc A t k
  hardF h p tops A := ask_hard (one_upF p tops) h A _ _ _ (full_hardF h p tops A)
  hard h l hl p nds A := ask_hard (one_up p l nds) h A _ _ _ (full_hardU h hl p nds A)

/-- The tree searches fail with chance at most `pL (l + 1)`. -/
theorem phi60 {l cr : Nat} (hl : l < 3) (hc : cr < htCarryT (l + 1)) :
    ENNReal.ofReal (Signer.eU l) + rho (accU (skipOK (l + 1)) (l + 1) cr) ^ mTop l ≤ qE (Next60.pL (l + 1)) := by
  have h := CapU.law_le hl
  rw [CapU.rho_hit (by omega)] at h
  rw [rho_hit (by omega) hc, qE_pL (by omega)]
  exact h

/-- **The moments are enough.** -/
theorem costs60_of {S : SearchFn} {U : WordFn} (hS : LinkS S) (hU : LinkU60 U) (T : Tables60 S U) : SearchCosts60 S U where
  toTables60 := T
  only := hS.only
  onlyU := hU.only
  hardF := hU.hardF
  hardU := hU.hard
  failF p tops cr hcr ch h0 := by
    rw [none_congr (p' := fullU (upF p tops) (accU (skipOK 0) 0 cr) (ftsShape p.uLog) p.uLog) (fun h => by rw [hU.sameF h]; exact none_ask h _ _ _ _) ch]
    obtain ⟨h4, h7⟩ := uLog_range p
    exact (none_fts p tops h0 fun h => asked_only h _ (BudU.only_full h0 _ _ _)).trans (failF_le h4 h7 hcr)
  fail l hl p nds cr hcr ch h0 := by
    have := none_le p hl nds hcr h0 fun h => asked_only h _ (BudU.only_full h0 _ _ _)
    rw [none_congr (p' := fullU (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)) (fun h => by rw [hU.same h l hl]; exact none_ask h _ _ _ _) ch]
    exact this.trans (phi60 hl hcr)

end ShrincsGolfCandidate.S2769.BudU60
