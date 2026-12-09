import ShrincsGolfCandidate.Match.CostSearch
import ShrincsGolfCandidate.Match.UnsentTab2
import ShrincsGolfCandidate.Match.UnsentBudSheet

/-!
# Both compression budgets of 2,762 (`UnsentBudMain.lean`)

`joint_ok`: the joint searches of trees 0 to 2. `tables_of`, `key_of`: the cost tables hold for every search `Like` `searchM` and every joint search with `ProgU`. `V_signS`, `V_keygenS`: the
two budgets for such searches. `V_sign`, `V_keygen`: for the scheme, without hypotheses.
-/

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Budgets (zSign one_le_zSign V V_pure V_bind_le V_of_compBlocks_le RCache)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks compBlocks_bind compBlocks_pure compBlocks_hQuery)
open ShrincsGolfCandidate.Match.Cost (S Mon)

theorem zr_zR : zr = zR 3744996 := by rw [zr, zR]; norm_num
theorem zr_hi : zr * S ≤ (18446798701602677395 : ℕ) := zr_zR ▸ zS_rate.1
theorem zr_lo : ((18446798701602677371 : ℕ) : ℝ) ≤ zr * S := zr_zR ▸ zS_rate.2

theorem F_mon (k : ℕ) : Mon (Next62.Cost.F k) := by
  rcases Next62.Cost.F_tb zr_one zr_hi k with h | h
  · exact h.1
  · rw [h]; intro i hi; simp at hi

/-- Root bits, kinds of the two halves, sizes. -/
theorem fit_ht : top Next62.Cost.L 6 7 7 8113 (htShape 0) = true ∧ top Next62.Cost.L 6 13 17 8233 (htShape 1) = true ∧ top Next62.Cost.L 5 21 21 7226 (htShape 2) = true := by decide +kernel
theorem J_num : ∀ l < 3, (Next62.Cost.J l).B = K_HIT_144 * N_SKIP (l + 1) ∧ 2 ^ 42 ≤ Next62.Cost.M := by decide +kernel

theorem joint_one {l b i j C : Nat} (hl : l < 3) (ht : top Next62.Cost.L b i j C (htShape l) = true) (hb : b = (Next62.Cost.J l).b) (hC : C = (Next62.Cost.J l).C)
    (h : Match.Cost.rtU 18446798701602677371 18446798701602677395 (Next62.Cost.J l) (Next62.Cost.F i) (Next62.Cost.F j) = true) {Y : Nat} (hx : (htN l - 2) + Y < 2 ^ 17)
    (hn : Nat.ble ((Next62.Cost.J l).R + Next62.Cost.M) (Match.Cost.pwL 18446798701602677371 17 ((htN l - 2) + Y)) = true) (p : HTPos) (nds : List Node) (cr : Nat) (hcr : cr < htCarryT (l + 1))
    {β : Type} (P : OracleComp HashSpec β) (hP : ∀ h, Gd h (upOf p l nds) (htShape l) (htHeight l) 0 →
      compBlocks h P ≤ compBlocks h (fullU (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)))
    (hh : ∀ h, compBlocks h P ≤ capU l) (ch : RCache) (h0 : ∀ k i n a b, ch ((upOf p l nds).ask k i n a b) = none) : V zSign P ch ≤ zSign ^ ((htN l - 2) + Y) := by
  obtain ⟨n, x, y, hj, h1, h2, h3, h4, -, -⟩ := top_ok ht
  obtain ⟨_, _, f3, _⟩ := okb_sound (ok_ht l (by omega)).1
  rw [hj] at f3
  have k := fun s k => Next62.Cost.kind_ok (π := merkleNodeOf) (res := rsd) zr_one Next62.Cost.F rfl F_mon Next62.Cost.L (Next62.Cost.L_ok zr_one zr_hi) s k
  subst hb hC
  exact joint_tab hl zr_lo zr_hi h (J_num l hl).1 hj h3 h4 (F_mon i) (F_mon j) (k _ _ f3.bal.2.1 h1) (k _ _ f3.bal.2.2 h2) (J_num l hl).2 hx hn p nds cr hcr P hP hh ch h0

/-- **The joint searches**, for every program `P` with at most the calls of `fullU` on a good hash, and never more than `capU l`. -/
theorem joint_ok (l : Nat) (hl : l < 3) (p : HTPos) (nds : List Node) (cr : Nat) (hcr : cr < htCarryT (l + 1)) {β : Type} (P : OracleComp HashSpec β)
    (hP : ∀ h, Gd h (upOf p l nds) (htShape l) (htHeight l) 0 → compBlocks h P ≤ compBlocks h (fullU (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)))
    (hh : ∀ h, compBlocks h P ≤ capU l) (ch : RCache) (h0 : ∀ k i n a b, ch ((upOf p l nds).ask k i n a b) = none) : V zSign P ch ≤ zSign ^ ((htN l - 2) + nums.Y l) := by
  obtain ⟨t0, t1, t2⟩ := fit_ht
  interval_cases l
  · exact joint_one (by decide) t0 rfl rfl Next62.Cost.j0 (by decide) Next62.Cost.y0 p nds cr hcr P hP hh ch h0
  · exact joint_one (by decide) t1 rfl rfl Next62.Cost.j1 (by decide) Next62.Cost.y1 p nds cr hcr P hP hh ch h0
  · exact joint_one (by decide) t2 rfl rfl Next62.Cost.j2 (by decide) Next62.Cost.y2 p nds cr hcr P hP hh ch h0

/-- **A joint search for the program**: `LinkU`, at most the calls of `fullU` on a good hash, and the hard cap without an extra call. -/
structure ProgU (U : WordFn) : Prop extends LinkU U where
  good : ∀ h, ∀ l < 3, ∀ p nds A, Gd h (upOf p l nds) (htShape l) (htHeight l) 0 →
    compBlocks h (U (upOf p l nds) A (htShape l) (htHeight l)) ≤ compBlocks h (fullU (upOf p l nds) A (htShape l) (htHeight l))
  cap : ∀ h, ∀ l < 3, ∀ p nds A, compBlocks h (U (upOf p l nds) A (htShape l) (htHeight l)) ≤ capU l

theorem tables_of {S : SearchFn} {U : WordFn} (hS : Like S) (hU : ProgU U) : Tables S U nums where
  top nds := by rw [zr_eq, zr_zR]; exact cost_ht3 hS nds
  fts s hs pos _ tops := by rw [zr_eq, zr_zR]; exact cost_fts hS s hs pos tops
  joint l hl p nds cr hcr ch h0 := (joint_ok l hl p nds cr hcr _ (fun h => hU.good h l hl p nds _) (fun h => hU.cap h l hl p nds _) ch h0).trans
    (pow_le_pow_right₀ one_le_zSign (Nat.le_succ _))

/-- The scheme: `fullU`, and the message call of the accepted pair once more. -/
theorem tables_askU : Tables searchM (askU fullU) nums where
  top nds := by rw [zr_eq, zr_zR]; exact cost_ht3 like_searchM nds
  fts s hs pos _ tops := by rw [zr_eq, zr_zR]; exact cost_fts like_searchM s hs pos tops
  joint l hl p nds cr hcr ch h0 := by
    refine (V_bind_le zSign _ _ ch zSign fun x _ => ?_).trans ((mul_le_mul' (joint_ok l hl p nds cr hcr _ (fun _ _ => le_rfl) (fun h => full_hard h hl p nds _) ch h0) le_rfl).trans (pow_succ _ _).ge)
    obtain ⟨o, c⟩ := x
    cases o with
    | none => dsimp only; rw [V_pure]; exact one_le_zSign
    | some q =>
      refine (V_of_compBlocks_le zSign one_le_zSign _ 1 (fun h => ?_) _).trans (pow_one _).le
      rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
      exact (one_up p l nds ..).le

theorem key_of {S : SearchFn} (hS : Like S) : KeyTable S nums := by
  have hz : Match2769.zKey = ENNReal.ofReal (zR 395263) := by
    rw [Match2769.zKey, zR, ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
    norm_num [COMPRESSION_TAIL_PARAMETER, BUDGET_KEYGEN]
  intro nds; rw [hz]; exact cost_key hS nds

/-- **Signing budget with the program's searches.** -/
theorem V_signS {S : SearchFn} {U : WordFn} (hL : LinkS S) (hS : Like S) (hU : ProgU U) (sk : SecretKey) (msg : Message) : V zSign (signIdealS S U sk msg) ∅ ≤ 2 ^ 16 :=
  sign_of hL hU.toLinkU (tables_of hS hU) sk msg
/-- **Keygen budget with the program's search.** -/
theorem V_keygenS {S : SearchFn} (hS : Like S) (sk : SecretKey) : V Match2769.zKey (keygenIdealS S sk) ∅ ≤ 2 ^ 16 := V_keygenIdealS_le (key_of hS) (by decide +kernel) sk

/-- **Signing budget of the scheme.** -/
theorem V_sign (sk : SecretKey) (msg : Message) : V zSign (signIdeal sk msg) ∅ ≤ 2 ^ 16 := by
  rw [← signIdealS_self]; exact sign_of link_searchM link_askU tables_askU sk msg
/-- **Keygen budget of the scheme.** -/
theorem V_keygen (sk : SecretKey) : V Match2769.zKey (keygenIdeal sk) ∅ ≤ 2 ^ 16 := by
  rw [← keygenIdealS_searchM]; exact V_keygenS like_searchM sk

end ShrincsGolfCandidate.S2769.BudU
