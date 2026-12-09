import ShrincsGolfCandidate.Match.UnsentLeak3
import ShrincsGolfCandidate.Match.UnsentSignBase

/-!
# A failed search in the signing budget (`UnsentBudFail.lean`)
`V_two`: a program followed by one of two continuations costs its moment times the first, plus hard cap times failure chance times the second. `none_le`: from any cache without
calls of the tree, the search below a leaf of layers 1 to 3 fails with chance at most `eU l + ρ ^ mTop`, whatever the values of its leaves and the carry.
-/

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.Unsent4 ShrincsGolfCandidate.S2769.Red.Leak ShrincsGolfCandidate.S2769.Red.PkB
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks)
open ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Red.PkI (New Agr stream_law)
open ShrincsGolfCandidate.S2769.Red.SignU (sub_succ sub_zero posULog_nat)
open ShrincsGolfCandidate.Match.Shp (Inp)
open scoped ENNReal

/-! ### Two continuations -/

theorem count_le {α : Type} {p : OracleComp HashSpec α} {c : RCache} {C : Nat} (hC : ∀ h : Hash, compBlocks h p ≤ C) {x : (α × Nat) × RCache}
    (hx : x ∈ support (roRun (countBlocks p) c)) : x.1.2 ≤ C := by
  obtain ⟨h, _, hh⟩ := (exists_agreesWithFn_evalWithAnswerFn_eq_iff_mem_support (countBlocks p) c x.1).mpr ⟨x.2, hx⟩
  rw [← hh, evalWithAnswerFn_countBlocks]
  exact hC h

open Classical in
theorem V_two {z : ℝ≥0∞} (hz : 1 ≤ z) {β γ : Type} (p : OracleComp HashSpec (Option β)) (K : Option β → OracleComp HashSpec γ) (c : RCache) {C : Nat} (hC : ∀ h : Hash, compBlocks h p ≤ C)
    {f Bs Bf : ℝ≥0∞} (hf : Pr[fun x => x.1 = none | roRun p c] ≤ f) (hs : ∀ q, ∀ x ∈ support (roRun p c), x.1 = some q → V z (K (some q)) x.2 ≤ Bs)
    (hn : ∀ x ∈ support (roRun p c), x.1 = none → V z (K none) x.2 ≤ Bf) : V z (p >>= K) c ≤ V z p c * Bs + z ^ C * f * Bf := by
  have e1 : expectedValue (roRun (countBlocks p) c) (fun x => if x.1.1 = none then (1 : ℝ≥0∞) else 0) ≤ f := by
    refine le_trans (le_of_eq ?_) hf
    set Q := footprint (countBlocks p) ∪ footprint p
    rw [ev_run (countBlocks p) Q Finset.subset_union_left c fun r => if r.1 = none then 1 else 0]
    simp only [evalWithAnswerFn_countBlocks]
    rw [← ev_run p Q Finset.subset_union_right c fun r => if r = none then 1 else 0, probEvent_eq_tsum_ite]
    unfold expectedValue
    exact tsum_congr fun x => by by_cases hx : x.1 = none <;> simp only [hx, if_true, if_false, mul_one, mul_zero]
  rw [V_bind_eq]
  refine (expectedValue_mono_of_support (h := fun x : (Option β × Nat) × RCache => z ^ x.1.2 * Bs + z ^ C * Bf * if x.1.1 = none then 1 else 0) fun x hx => ?_).trans ?_
  · have hm : (x.1.1, x.2) ∈ support (roRun p c) := mem_support_roRun_of_count _ p c x hx
    have hc : x.1.2 ≤ C := count_le hC hx
    rcases h : x.1.1 with _ | q
    · rw [if_pos rfl, mul_one]
      exact (mul_le_mul' (pow_le_pow_right₀ hz hc) (hn _ hm h)).trans le_add_self
    · exact (mul_le_mul' le_rfl (hs q _ hm h)).trans le_self_add
  · rw [expectedValue_add, expectedValue_mul_const, ev_const_mul]
    refine add_le_add le_rfl ?_
    rw [mul_right_comm (z ^ C) f]
    exact mul_le_mul' le_rfl e1

/-! ### Failure from any cache -/

/-- `CostSearch.fresh_of`, for a file without cost tables. -/
theorem fresh_at {c : Ctx} {ch : RCache} (h : ∀ k' i n a b, ch (c.ask k' i n a b) = none) (t : Tr) (k : Nat) : Fresh c t k ch := by
  have hi : ∀ (t : Tr) (k i : Nat) (x : Inp Node (shp t)), ch (iq c t k i x) = none := fun t k i x => by
    cases t <;> exact h _ _ _ _ _
  have hq : ∀ (t : Tr) (k i : Nat) (x : Cel (shp t)), ch (cq c t k i x) = none := by
    intro t
    induction t with
    | tip r => exact fun _ _ x => x.elim
    | join b n l r hl hr =>
      intro k i x
      rcases x with (x | x) | (x | x)
      exacts [hl _ _ x, hi _ _ _ x, hr _ _ x, hi _ _ _ x]
  exact hq t k 0

section
variable {α : Type}

theorem new_at {p : OracleComp HashSpec α} {c0 : RCache} (hn : ∀ h, (asked h p).Nodup) (h0 : ∀ h, ∀ q ∈ asked h p, c0 q = none) : New c0 (lgP p) :=
  fun g _ => by rw [asked_lgP]; exact ⟨hn g, h0 g⟩

open Classical in
/-- `Leak.law` from any cache that knows no call of `p`. -/
theorem law_at {p : OracleComp HashSpec α} {c0 : RCache} (hn : ∀ h, (asked h p).Nodup) (h0 : ∀ h, ∀ q ∈ asked h p, c0 q = none) (hl : ∀ h, (asked h p).length ≤ TIMES)
    (E : α × Lg → Prop) (Q : Finset Query) (hQ : footprint (lgP p) ⊆ Q) : Pr[fun f => E ((runS (stream f) p 0).1, lo (stream f) p 0) | $ᵗ (TimeN → Rs)] =
      expectedValue (tableDraw Q) fun g => if E (evalWithAnswerFn (extend Q c0 g) (lgP p)) then 1 else 0 := by
  have l := stream_law (lgP p) c0 0 (new_at hn h0) fun h _ => by rw [Nat.zero_add, asked_lgP]; exact hl h
  have e2 : Pr[fun f => E ((runS (stream f) p 0).1, lo (stream f) p 0) | $ᵗ (TimeN → Rs)] = Pr[E | (fun f => (runS (stream f) (lgP p) 0).1) <$> ($ᵗ (TimeN → Rs))] := by
    rw [probEvent_map]; exact congrArg (fun P => Pr[P | $ᵗ (TimeN → Rs)]) (funext fun f => by simp only [Function.comp, run_lgP])
  have e3 : Pr[E | (fun f => (runS (stream f) (lgP p) 0).1) <$> ($ᵗ (TimeN → Rs))] = Pr[E | (simulateQ HashSpec.randomOracle (lgP p)).run' c0] :=
    probEvent_congr' (fun _ _ => Iff.rfl) (by rw [l, map_eq_bind_pure_comp]; rfl)
  have e4 : Pr[E | (simulateQ HashSpec.randomOracle (lgP p)).run' c0] = Pr[fun x => E x.1 | roRun (lgP p) c0] := by
    rw [StateT.run'_eq, probEvent_map]; rfl
  have e5 : Pr[fun x => E x.1 | roRun (lgP p) c0] = expectedValue (roRun (lgP p) c0) (fun x => if E x.1 then 1 else 0) := by
    rw [probEvent_eq_tsum_ite]; unfold expectedValue
    exact tsum_congr fun x => by by_cases hx : E x.1 <;> simp only [hx, if_true, if_false, mul_one, mul_zero]
  rw [e2, e3, e4, e5, ev_run (lgP p) Q hQ c0 fun r => if E r then 1 else 0]
end

section
variable {c : Ctx} {A : Judge} {M : Query → Bool} {b n : Nat} {tl tr : Tr} {k : Nat} (hk : 0 < k) (hM : ∀ a b, M (c.ask k 0 0 a b) = true)
  (hN : ∀ j < k, ∀ i n a b, M (c.ask j i n a b) = false) (nd : ∀ h, (asked h (fullU c A (.join b n tl tr) k)).Nodup) (hT : n + (Tr.join b n tl tr).hard ≤ TIMES)
include hk hM hN nd hT

open Classical in
/-- **Failure law from a cache**: a twin or a short list, `n` rejected offers, or `SKIP_K + 1` refused words. -/
theorem fail_at (hc : AskInjAt c (.join b n tl tr) k 0) (hf : Signer.Fits (.join b n tl tr) k) (hw : WFt (.join b n tl tr)) (hb : Bits (.join b n tl tr)) {c0 : RCache}
    (h0 : ∀ k' i n a b, c0 (c.ask k' i n a b) = none) (hq : ∀ h, ∀ q ∈ asked h (fullU c A (.join b n tl tr) k), c0 q = none) :
    Pr[fun x => x.1 = none | roRun (fullU c A (.join b n tl tr) k) c0] ≤ ENNReal.ofReal (Match.errG (1 / 2 ^ 126) (shp (.join b n tl tr))) + (rho A ^ n + many A n) := by
  set p := fullU c A (.join b n tl tr) k with hp
  set t := Tr.join b n tl tr with ht
  have hl : ∀ h, (asked h p).length ≤ TIMES := fun h => (full_log h c A M hM hk hN).2.1.trans hT
  set Q := footprint (lgP p) ∪ footprint p ∪ Finset.univ.image (cq c t k 0)
  have hQ : footprint (lgP p) ⊆ Q := Finset.subset_union_left.trans Finset.subset_union_left
  have l1 : Pr[fun x => x.1 = none | roRun p c0] = expectedValue (tableDraw Q) fun g => if evalWithAnswerFn (extend Q c0 g) p = none then 1 else 0 := by
    rw [← ev_run p Q (Finset.subset_union_right.trans Finset.subset_union_left) c0 fun r => if r = none then 1 else 0, probEvent_eq_tsum_ite]
    unfold expectedValue
    exact tsum_congr fun x => by by_cases hx : x.1 = none <;> simp only [hx, if_true, if_false, mul_one, mul_zero]
  have l2 := law_at nd hq hl (fun x => Lost A M n x.2) Q hQ
  have b2 := lost_le hk hM hN nd hT
  rw [l2] at b2
  have b1 := (ev_orc c hc hf (fresh_at h0 t k) Q (fun x => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      (fun o => if ¬ Match.Goodn merkleNodeOf rsd (shp t) o then (1 : ℝ) else 0) fun o => by split_ifs <;> norm_num).le.trans
      (ENNReal.ofReal_le_ofReal ((le_of_eq (Finset.expect_congr rfl fun o _ => by congr)).trans (Match.good_fail merkleNodeOf rsd (1 / 2 ^ 126) share_merkle (shp t) hw.shp hb.bal)))
  refine l1.le.trans (le_trans ?_ (add_le_add b1 b2))
  rw [← expectedValue_add]
  refine expectedValue_mono _ fun g => ?_
  set h := extend Q c0 g
  simp only [eval_lgP]
  by_cases e : evalWithAnswerFn h p = none
  swap
  · rw [if_neg e]; exact bot_le
  rw [if_pos e]
  by_cases hF : Match.Goodn merkleNodeOf rsd (shp t) (orcT h c t k 0).1
  · rw [if_neg (not_not.2 hF), if_pos (lost_of hk hM hN h hw ((Gd_iff h c t k 0).2 hF) e)]; simp
  · rw [if_pos hF]; simp
end

/-! ### The trees of the signer -/

/-- **No call twice**, for any leaf values and any acceptance. -/
theorem once_any (w : WotsLeaf) {c : Ctx} (hc : c.ask = w.sub.ask) (A : Judge) (h : Hash) : (asked h (fullU (ctxU w c) A w.sub.shape w.sub.height)).Nodup := by
  rw [← run_of h _ 0 (fun j => h ((asked h (fullU (ctxU w c) A w.sub.shape w.sub.height)).getD j ⟨0, 0⟩)) fun j q hj => by
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, hj]; rfl]
  generalize (fun j => h ((asked h (fullU (ctxU w c) A w.sub.shape w.sub.height)).getD j ⟨0, 0⟩)) = f
  obtain ⟨b, n, tl, tr, hs, gl, gr⟩ := geo_top w.sub
  obtain ⟨l, r, N, G, h1, u⟩ := full_spec (ctxU w c) A b n tl tr w.sub.height f 0
  rw [hs]
  have rt : ∀ a b, (ctxU w c).ask w.sub.height 0 0 a b = msgQ w a b := fun a b => if_pos rfl
  have nod : ∀ {z : Rec}, (z.call w.sub).Ok → (ctxU w c).ask z.k z.i z.n z.a z.b = (z.call w.sub).q := fun {z} o => by
    have : z.k < w.sub.height := (hasNode_le o.1).1
    change (if z.k = w.sub.height then _ else _) = _
    rw [if_neg this.ne, hc]; rfl
  have ok : ∀ z ∈ recs (ctxU w c) tl (w.sub.height - 1) 0 l ++ recs (ctxU w c) tr (w.sub.height - 1) 1 r, (z.call w.sub).Ok := fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    exacts [(recs_ok _ gl u.wl z hz).1, (recs_ok _ gr u.wr z hz).1]
  have hn := two_apart (i := 0) gl gr u.wl u.wr (recs_nodup (ctxU w c) gl u.wl) (recs_nodup (ctxU w c) gr u.wr)
  have hq := u.node.map Prod.fst
  simp only [outs] at hq
  rw [← List.map_append, List.map_map, List.map_map] at hq
  have hp := h1.map Prod.fst
  rw [lr_fst, List.map_append] at hp
  refine hp.nodup_iff.2 (List.nodup_append.2 ⟨?_, ?_, ?_⟩)
  · refine hq.nodup_iff.1 (List.Nodup.map_on (fun x hx y hy h => ?_) (List.Nodup.of_map _ hn))
    change (ctxU w c).ask _ _ _ _ _ = (ctxU w c).ask _ _ _ _ _ at h
    rw [nod (ok x hx), nod (ok y hy)] at h
    obtain ⟨a1, a2, a3, a4, a5⟩ := ask_inj (ok x hx) (ok y hy) h
    exact List.inj_on_of_nodup_map hn hx hy (by simp only [Rec.addr, a1, a2, a3, a4, a5])
  · have : (G.map (mOut (ctxU w c) w.sub.height)).map Prod.fst = (G.map Prod.fst).map fun p => msgQ w p.1 p.2 := by
      rw [List.map_map, List.map_map]; exact List.map_congr_left fun g _ => rt _ _
    rw [this]
    exact u.once.map fun p p' h => by obtain ⟨-, h1, h2⟩ := msgQ_inj h; exact Prod.ext h1 h2
  · rintro q hq1 _ hq' rfl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hq.mem_iff.2 hq1)
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hq'
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hy
    exact node_ne_msg _ _ _ _ ((nod (ok x hx)).symm.trans (e.symm.trans (rt _ _)))

/-- The context of the search in tree `l` of position `p`. -/
abbrev upOf (p : HTPos) (l : Nat) (nds : List Node) : Ctx :=
  upCtx (htCtx l (htTree l p.nat) nds) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1))

theorem inj_ask {c c' : Ctx} (h : c.ask = c'.ask) {t : Tr} {k i : Nat} (hc : AskInjAt c t k i) : AskInjAt c' t k i := by
  obtain ⟨a, v⟩ := c; obtain ⟨a', v'⟩ := c'; cases h; exact hc

theorem up_eq (p : HTPos) {l : Nat} (hl : l < 3) (nds : List Node) : upOf p l nds = ctxU (wotsLeafAt ⟨l + 1, by omega⟩ p) (htCtx l (htTree l p.nat) nds) := by
  unfold ctxU; rw [sub_succ p hl]; rfl
theorem sub_ask (p : HTPos) {l : Nat} (hl : l < 3) (nds : List Node) : (htCtx l (htTree l p.nat) nds).ask = (wotsLeafAt ⟨l + 1, by omega⟩ p).sub.ask := by
  rw [sub_succ p hl]; rfl
theorem up_inj (p : HTPos) {l : Nat} (hl : l < 3) (nds : List Node) : AskInjAt (upOf p l nds) (htShape l) (htHeight l) 0 := by
  rw [up_eq p hl]
  refine inj_ask ?_ (inj_up (wotsLeafAt ⟨l + 1, by omega⟩ p) (sub_succ p hl))
  funext k i n a b
  change (if _ then _ else (ctxOf v0 _).ask k i n a b) = if _ then _ else (htCtx l (htTree l p.nat) nds).ask k i n a b
  rw [PkB.ctx_ask, sub_ask p hl nds]

/-- **Failure of one search of the signer**, from any cache that knows no call of the tree and no message call of the leaf above. -/
theorem none_le (p : HTPos) {l : Nat} (hl : l < 3) (nds : List Node) {cr : Nat} (hcr : cr < htCarryT (l + 1)) {c0 : RCache} (h0 : ∀ k i n a b, c0 ((upOf p l nds).ask k i n a b) = none)
    (hq : ∀ h, ∀ q ∈ asked h (fullU (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)), c0 q = none) :
    Pr[fun x => x.1 = none | roRun (fullU (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)) c0] ≤
      ENNReal.ofReal (Signer.eU l) + rho (accU (skipOK (l + 1)) (l + 1) cr) ^ mTop l := by
  refine le_trans ?_ (err_all hl hcr _)
  generalize accU (skipOK (l + 1)) (l + 1) cr = A at hq ⊢
  set w := wotsLeafAt ⟨l + 1, by omega⟩ p with hw
  have hs : w.sub = _ := sub_succ p hl
  have e1 : w.sub.shape = htShape l := by rw [hs]; rfl
  have e2 : w.sub.height = htHeight l := by rw [hs]; rfl
  have hk : 0 < htHeight l := by unfold htHeight; split <;> norm_num
  have nd := once_any w (sub_ask p hl nds) A
  rw [e1, e2, ← up_eq p hl] at nd
  have hM : ∀ a b, isMsg w ((upOf p l nds).ask (htHeight l) 0 0 a b) = true := fun a b => by
    rw [up_eq p hl]; exact decide_eq_true ⟨a, b, if_pos e2.symm⟩
  have hN : ∀ j < htHeight l, ∀ i n a b, isMsg w ((upOf p l nds).ask j i n a b) = false := fun j hj i n a b => by
    refine decide_eq_false fun ⟨a', b', e⟩ => node_ne_msg ⟨w.sub, j, i, n, a, b⟩ w a' b' (Eq.trans ?_ e)
    change _ = if j = htHeight l then _ else (htCtx l (htTree l p.nat) nds).ask j i n a b
    rw [if_neg hj.ne, sub_ask p hl nds]; rfl
  obtain ⟨f1, f2, f3, _⟩ := okb_sound (ok_ht l (by omega)).1
  have hi := up_inj p hl nds
  have hT := times_ok l hl
  obtain ⟨b, tl, tr, hj⟩ := shape_eq l hl
  rw [hj] at nd hi f1 f2 f3 hT hq ⊢
  exact fail_at hk hM hN nd hT hi f1 f2 f3 h0 hq

/-! ### The few-time top -/

/-- The context of the joint search of the few-time top of `p` with the message calls of leaf 0. -/
abbrev ftsUp (p : HTPos) (tops : List (Node × Node)) : Ctx := upCtx (ftsCtx p.nat tops) p.uLog 0 (htTree 0 p.nat) (p.leafAt 0)

theorem uLog_lt (p : HTPos) : 4 ≤ p.uLog ∧ p.uLog < 7 := by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> omega
theorem fts_shape : ∀ u < 7, 4 ≤ u → ∃ b tl tr, ftsShape u = .join b (mTop 4) tl tr := fun u h7 h4 => by
  interval_cases u <;> exact ⟨_, _, _, rfl⟩
theorem fts_times : ∀ u < 7, 4 ≤ u → mTop 4 + (ftsShape u).hard ≤ TIMES := by decide +kernel

theorem fts_height (p : HTPos) : (wotsLeafAt 0 p).sub.height = p.uLog := by rw [sub_zero p]; exact posULog_nat p
theorem fts_ask (p : HTPos) (tops : List (Node × Node)) : (ftsCtx p.nat tops).ask = (wotsLeafAt 0 p).sub.ask := by rw [sub_zero p]; rfl
theorem fts_eq (p : HTPos) (tops : List (Node × Node)) : ftsUp p tops = ctxU (wotsLeafAt 0 p) (ftsCtx p.nat tops) := by
  unfold ctxU; rw [fts_height p]; rfl
theorem fts_inj (p : HTPos) (tops : List (Node × Node)) : AskInjAt (ftsUp p tops) (ftsShape p.uLog) p.uLog 0 := by
  have h := inj_fts (wotsLeafAt 0 p) (sub_zero p)
  rw [show (posFin p).val = p.nat from rfl, posULog_nat] at h
  rw [fts_eq p tops]
  refine inj_ask ?_ h
  funext k i n a b
  change (if _ then _ else (ctxOf v0 _).ask k i n a b) = if _ then _ else (ftsCtx p.nat tops).ask k i n a b
  rw [PkB.ctx_ask, fts_ask p tops]

/-- **`SKIP_K + 1` refused words** among the offers of a few-time top. -/
theorem many_fts {cr : Nat} (hc : cr < htCarryT 0) : many (accU (skipOK 0) 0 cr) (mTop 4) ≤ ENNReal.ofReal (1 / 2 ^ 56) :=
  many_gen (by norm_num) hc (by decide)

/-- Twins, short lists and refused words of a few-time top together. -/
theorem err_fts_all {u cr : Nat} (h4 : 4 ≤ u) (h7 : u < 7) (hc : cr < htCarryT 0) (x : ℝ≥0∞) :
    ENNReal.ofReal (Match.errG (1 / 2 ^ 126) (shp (ftsShape u))) + (x + many (accU (skipOK 0) 0 cr) (mTop 4)) ≤ ENNReal.ofReal eF + x := by
  refine (add_le_add (ENNReal.ofReal_le_ofReal (errG_fts h4 h7)) (add_le_add_right (many_fts hc) x)).trans (le_of_eq_of_le ?_ (add_le_add_left
    (ENNReal.ofReal_le_ofReal (show wFts + 1 / 2 ^ 85 + 1 / 2 ^ 56 ≤ eF by unfold eF; linarith [show (1 : ℝ) / 2 ^ 85 + 1 / 2 ^ 56 ≤ 1 / 2 ^ 55 by norm_num])) x))
  rw [ENNReal.ofReal_add (add_nonneg (by unfold wFts; positivity) (by positivity)) (by positivity)]; ring

/-- **Failure of the joint search of a few-time top**, from any cache that knows no call of the top and no message call of leaf 0. -/
theorem none_fts (p : HTPos) (tops : List (Node × Node)) {cr : Nat} (hcr : cr < htCarryT 0) {c0 : RCache} (h0 : ∀ k i n a b, c0 ((ftsUp p tops).ask k i n a b) = none)
    (hq : ∀ h, ∀ q ∈ asked h (fullU (ftsUp p tops) (accU (skipOK 0) 0 cr) (ftsShape p.uLog) p.uLog), c0 q = none) :
    Pr[fun x => x.1 = none | roRun (fullU (ftsUp p tops) (accU (skipOK 0) 0 cr) (ftsShape p.uLog) p.uLog) c0] ≤
      ENNReal.ofReal eF + rho (accU (skipOK 0) 0 cr) ^ mTop 4 := by
  obtain ⟨u4, u7⟩ := uLog_lt p
  refine le_trans ?_ (err_fts_all u4 u7 hcr _)
  generalize accU (skipOK 0) 0 cr = A at hq ⊢
  set w := wotsLeafAt 0 p with hw
  have e1 : w.sub.shape = ftsShape p.uLog := by rw [sub_zero p]; exact congrArg ftsShape (posULog_nat p)
  have e2 : w.sub.height = p.uLog := fts_height p
  have hk : 0 < p.uLog := by omega
  have nd := once_any w (fts_ask p tops) A
  rw [e1, e2, ← fts_eq p tops] at nd
  have hM : ∀ a b, isMsg w ((ftsUp p tops).ask p.uLog 0 0 a b) = true := fun a b => by
    rw [fts_eq p tops]; exact decide_eq_true ⟨a, b, if_pos e2.symm⟩
  have hN : ∀ j < p.uLog, ∀ i n a b, isMsg w ((ftsUp p tops).ask j i n a b) = false := fun j hj i n a b => by
    refine decide_eq_false fun ⟨a', b', e⟩ => node_ne_msg ⟨w.sub, j, i, n, a, b⟩ w a' b' (Eq.trans ?_ e)
    change _ = if j = p.uLog then _ else (ftsCtx p.nat tops).ask j i n a b
    rw [if_neg hj.ne, fts_ask p tops]; rfl
  obtain ⟨f1, f2, f3, _⟩ := okb_sound (ok_fts _ u7 u4).1
  have hi := fts_inj p tops
  have hT := fts_times _ u7 u4
  obtain ⟨b, tl, tr, hj⟩ := fts_shape _ u7 u4
  rw [hj] at nd hi f1 f2 f3 hT hq ⊢
  exact fail_at hk hM hN nd hT hi f1 f2 f3 h0 hq

end ShrincsGolfCandidate.S2769.BudU
