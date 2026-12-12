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
open ShrincsGolfCandidate.S2769.Red.SignU (sub_succ)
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

theorem recs_ok_any (c : Ctx) : ∀ {t : STree} {tr : Tr} {k i : Nat} {s : St}, Geo t tr k i → W 3 tr s →
    ∀ r ∈ recs c tr k i s, (r.call v0 t).Ok ∧ r.k ≤ k ∧ r.i / 2 ^ (k - r.k) = i ∧
      (t.isHtTip r.k r.i = true → r.a = (c.lv r.k r.i).1 ∧ r.b = (c.lv r.k r.i).2)
  | t, .tip r', k, i, .tip es, hg, hw, z, hz => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hz
    obtain ⟨g1, g2, u, hu, _, hti⟩ := hg
    have h1 := (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hm)).1
    have hw' : es.length ≤ r' := hw
    have hn : m.2 < 128 := by omega
    have hne : t.inputs k i ≠ none := by rw [hu]; simp
    refine ⟨?_, le_rfl, by simp, fun _ => ⟨rfl, rfl⟩⟩
    unfold Rec.call
    cases htip : t.isHtTip k i with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨g1, hn, fun h' => absurd h' hne, fun _ => rfl⟩
    | true =>
      obtain ⟨u2, hu2, _, _⟩ := hti htip
      simp only [↓reduceIte, hu, hu2]
      exact ⟨g1, hn, fun h' => absurd h' hne, fun hf' => by rw [htip] at hf'; cases hf'⟩
  | t, .tip _, _, _, .join .., _, hw, _, _ => hw.elim
  | t, .join .., _, _, .tip _, _, hw, _, _ => hw.elim
  | t, .join b n tl tr, k, i, .join seen l r xs ys q, hg, hw, z, hz => by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
    obtain ⟨w1, w2, w3, w4⟩ := hw
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz
      refine ⟨?_, le_rfl, by simp, fun ht => by rw [g3] at ht; cases ht⟩
      unfold Rec.call
      rw [g3]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨g1, show 0 < 128 by decide, fun _ => rfl, fun _ => rfl⟩
    · rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨o1, o2, o3, o4⟩ := recs_ok_any c g5 w3 z hz
        refine ⟨o1, by omega, ?_, o4⟩
        rw [show k - z.k = (k - 1 - z.k) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, o3]; omega
      · obtain ⟨o1, o2, o3, o4⟩ := recs_ok_any c g6 w4 z hz
        refine ⟨o1, by omega, ?_, o4⟩
        rw [show k - z.k = (k - 1 - z.k) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, o3]; omega

theorem recs_nodup_any (c : Ctx) : ∀ {t : STree} {tr : Tr} {k i : Nat} {s : St}, Geo t tr k i → W 3 tr s → ((recs c tr k i s).map Rec.addr).Nodup
  | t, .tip r', k, i, .tip es, _, _ => by
    have : (recs c (.tip r') k i (.tip es)).map Rec.addr = (es.zipIdx.map Prod.snd).map fun n => (k, i, n, (c.lv k i).1, (c.lv k i).2) := by
      rw [recs, List.map_map, List.map_map]; rfl
    rw [this, List.zipIdx_map_snd]
    exact (List.nodup_range' (step := 1) (by decide)).map fun a b h => by simpa using h
  | t, .tip _, _, _, .join .., _, hw => hw.elim
  | t, .join .., _, _, .tip _, _, hw => hw.elim
  | t, .join b n tl tr, k, i, .join seen l r xs ys q, hg, hw => by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hg
    obtain ⟨_, wnd, w3, w4⟩ := hw
    have h2 : ((recs c tl (k - 1) (2 * i) l ++ recs c tr (k - 1) (2 * i + 1) r).map Rec.addr).Nodup := by
      rw [List.map_append]
      refine List.nodup_append.2 ⟨recs_nodup_any c g5 w3, recs_nodup_any c g6 w4, ?_⟩
      rintro a ha _ hb rfl
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hb
      have a3 := (recs_ok_any c g5 w3 x hx).2.2.1
      have b3 := (recs_ok_any c g6 w4 y hy).2.2.1
      simp only [Rec.addr, Prod.mk.injEq] at e
      rw [e.1, e.2.1] at b3; omega
    rw [recs, List.map_append]
    refine List.nodup_append.2 ⟨?_, h2, ?_⟩
    · have : (seen.map fun e => (⟨k, i, 0, e.1.1, e.1.2, e.2⟩ : Rec)).map Rec.addr = (seen.map Prod.fst).map fun e => (k, i, 0, e.1, e.2) := by
        rw [List.map_map, List.map_map]; rfl
      rw [this]
      exact wnd.map fun a b h => by simp only [Prod.mk.injEq, true_and] at h; exact Prod.ext h.1 h.2
    · rintro a ha _ hb rfl
      rw [List.map_map] at ha
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨y, hy, e'⟩ := List.mem_map.1 hb
      simp only [Function.comp, Rec.addr, Prod.mk.injEq] at e'
      rcases List.mem_append.1 hy with hy | hy
      · have := (recs_ok_any c g5 w3 y hy).2.1; omega
      · have := (recs_ok_any c g6 w4 y hy).2.1; omega

/-- **No call twice**, for any context whose calls are injective on `Rec.addr` below the root and never collide with `msgQ`. -/
theorem once_any_gen (w : WotsLeaf) {c : Ctx}
    (hinj : ∀ x y : Rec, (x.call v0 w.sub).Ok → (y.call v0 w.sub).Ok →
      (w.sub.isHtTip x.k x.i = true → x.a = (c.lv x.k x.i).1 ∧ x.b = (c.lv x.k x.i).2) →
      (w.sub.isHtTip y.k y.i = true → y.a = (c.lv y.k y.i).1 ∧ y.b = (c.lv y.k y.i).2) →
      c.ask x.k x.i x.n x.a x.b = c.ask y.k y.i y.n y.a y.b → x.addr = y.addr)
    (hnm : ∀ k i n a b a' b', c.ask k i n a b ≠ msgQ w a' b')
    (A : Judge) (h : Hash) : (asked h (fullU (ctxU w c) A w.sub.shape w.sub.height)).Nodup := by
  rw [← run_of h _ 0 (fun j => h ((asked h (fullU (ctxU w c) A w.sub.shape w.sub.height)).getD j ⟨0, 0⟩)) fun j q hj => by
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, hj]; rfl]
  generalize (fun j => h ((asked h (fullU (ctxU w c) A w.sub.shape w.sub.height)).getD j ⟨0, 0⟩)) = f
  obtain ⟨b, n, tl, tr, hs, gl, gr⟩ := geo_top w.sub
  obtain ⟨l, r, N, G, h1, u⟩ := full_spec (ctxU w c) A b n tl tr w.sub.height f 0
  rw [hs]
  have rt : ∀ a b, (ctxU w c).ask w.sub.height 0 0 a b = msgQ w a b := fun a b => if_pos rfl
  have nod : ∀ {z : Rec}, (z.call v0 w.sub).Ok → (ctxU w c).ask z.k z.i z.n z.a z.b = c.ask z.k z.i z.n z.a z.b := fun {z} o => by
    have : z.k < w.sub.height := by
      have hk := (Rec.call_kin v0 w.sub z).1; have ht := Rec.call_t v0 w.sub z
      have := hasNode_le o.1; rw [ht, hk] at this; exact this.1
    change (if z.k = w.sub.height then _ else _) = _
    rw [if_neg this.ne]
  have ok : ∀ z ∈ recs (ctxU w c) tl (w.sub.height - 1) 0 l ++ recs (ctxU w c) tr (w.sub.height - 1) 1 r,
      (z.call v0 w.sub).Ok ∧ (w.sub.isHtTip z.k z.i = true → z.a = (c.lv z.k z.i).1 ∧ z.b = (c.lv z.k z.i).2) := fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨o1, -, -, o4⟩ := recs_ok_any (ctxU w c) gl u.wl z hz; exact ⟨o1, o4⟩
    · obtain ⟨o1, -, -, o4⟩ := recs_ok_any (ctxU w c) gr u.wr z hz; exact ⟨o1, o4⟩
  have hn : ((recs (ctxU w c) tl (w.sub.height - 1) 0 l ++ recs (ctxU w c) tr (w.sub.height - 1) 1 r).map Rec.addr).Nodup := by
    rw [List.map_append]
    refine List.nodup_append.2 ⟨recs_nodup_any (ctxU w c) gl u.wl, recs_nodup_any (ctxU w c) gr u.wr, fun x hx y hy e => ?_⟩
    obtain ⟨z1, hz1, rfl⟩ := List.mem_map.1 hx
    obtain ⟨z2, hz2, e'⟩ := List.mem_map.1 hy
    have hk : z1.k = z2.k := by have := e.trans e'.symm; simp only [Rec.addr, Prod.mk.injEq] at this; exact this.1
    have hi : z1.i = z2.i := by have := e.trans e'.symm; simp only [Rec.addr, Prod.mk.injEq] at this; exact this.2.1
    have o1 := (recs_ok_any (ctxU w c) gl u.wl z1 hz1).2.2.1
    have o2 := (recs_ok_any (ctxU w c) gr u.wr z2 hz2).2.2.1
    rw [hk, hi] at o1; omega
  have hq := u.node.map Prod.fst
  simp only [outs] at hq
  rw [← List.map_append, List.map_map, List.map_map] at hq
  have hp := h1.map Prod.fst
  rw [lr_fst, List.map_append] at hp
  refine hp.nodup_iff.2 (List.nodup_append.2 ⟨?_, ?_, ?_⟩)
  · refine hq.nodup_iff.1 (List.Nodup.map_on (fun x hx y hy h => ?_) (List.Nodup.of_map _ hn))
    change (ctxU w c).ask _ _ _ _ _ = (ctxU w c).ask _ _ _ _ _ at h
    rw [nod (ok x hx).1, nod (ok y hy).1] at h
    exact List.inj_on_of_nodup_map hn hx hy (hinj x y (ok x hx).1 (ok y hy).1 (ok x hx).2 (ok y hy).2 h)
  · have : (G.map (mOut (ctxU w c) w.sub.height)).map Prod.fst = (G.map Prod.fst).map fun p => msgQ w p.1 p.2 := by
      rw [List.map_map, List.map_map]; exact List.map_congr_left fun g _ => rt _ _
    rw [this]
    exact u.once.map fun p p' h => by obtain ⟨-, h1, h2⟩ := msgQ_inj h; exact Prod.ext h1 h2
  · rintro q hq1 _ hq' rfl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hq.mem_iff.2 hq1)
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hq'
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hy
    exact hnm _ _ _ _ _ _ _ ((nod (ok x hx).1).symm.trans (e.symm.trans (rt _ _)))

/-- The context of the search in tree `l` of position `p`. -/
abbrev upOf (p : HTPos) (l : Nat) (tips : List (List Node)) : Ctx :=
  upCtx (htCtx l (htTree l p.nat) tips) (htHeight l) (l + 1) (htTree (l + 1) p.nat) (p.leafAt (l + 1))

theorem inj_ask {c c' : Ctx} (h : c.ask = c'.ask) {t : Tr} {k i : Nat} (hc : AskInjAt c t k i) : AskInjAt c' t k i := by
  obtain ⟨a, v⟩ := c; obtain ⟨a', v'⟩ := c'; cases h; exact hc

theorem up_eq (p : HTPos) {l : Nat} (hl : l < 3) (tips : List (List Node)) : upOf p l tips = ctxU (wotsLeafAt ⟨l + 1, by omega⟩ p) (htCtx l (htTree l p.nat) tips) := by
  unfold ctxU; rw [sub_succ p hl]; rfl

/-- **No call twice** for a few-time top (`w.l = 0`). -/
theorem once_any (w : WotsLeaf) {c : Ctx} (hw0 : w.l.val = 0) (hc : c.ask = w.sub.ask) (A : Judge) (h : Hash) :
    (asked h (fullU (ctxU w c) A w.sub.shape w.sub.height)).Nodup := by
  have hfts : ∃ pos, w.sub = .fts pos := ⟨_, dif_pos hw0⟩
  obtain ⟨pos, hsub⟩ := hfts
  refine once_any_gen w (fun x y ox oy _ _ e => ?_) (fun k i n a b a' b' e => ?_) A h
  · rw [hc] at e
    have hnt : ∀ z : Rec, z.call v0 w.sub = ⟨w.sub, z.k, z.i, z.n, z.a, z.b, 0⟩ := fun z => by
      simp only [Rec.call, hsub, STree.isHtTip, Bool.false_eq_true, ↓reduceIte]
    rw [hnt x] at ox; rw [hnt y] at oy
    have eqq : NodeCall.q ⟨w.sub, x.k, x.i, x.n, x.a, x.b, 0⟩ = NodeCall.q ⟨w.sub, y.k, y.i, y.n, y.a, y.b, 0⟩ := by
      simp only [NodeCall.q, hsub]
      simpa [hsub] using e
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := ask_inj ox oy eqq
    simp only [Rec.addr, a1, a2, a3, a4, a5]
  · rw [hc] at e
    have eqq : NodeCall.q ⟨w.sub, k, i, n, a, b, 0⟩ = msgQ w a' b' := by
      simp only [NodeCall.q, hsub]
      simpa [hsub] using e
    exact node_ne_msg _ w a' b' eqq

/-- **No call twice** for tree `l < 3` of position `p`. -/
theorem once_up_ht (p : HTPos) {l : Nat} (hl : l < 3) (tips : List (List Node)) (A : Judge) (h : Hash) :
    (asked h (fullU (upOf p l tips) A (htShape l) (htHeight l))).Nodup := by
  set w := wotsLeafAt ⟨l + 1, by omega⟩ p
  have hs : w.sub = .ht ⟨l, by omega⟩ ⟨htTree l p.nat, by
      have := HTPos.lt p; change htTree l p.nat < 2 ^ htTreeBits l
      interval_cases l <;> simp only [htTree, htBitOffset, htHeight, htTreeBits, HTPos.nat] <;> omega⟩ := sub_succ p hl
  have e1 : w.sub.shape = htShape l := by rw [hs]; rfl
  have e2 : w.sub.height = htHeight l := by rw [hs]; rfl
  rw [up_eq p hl, ← e1, ← e2]
  refine once_any_gen w (fun x y ox oy tx ty e => ?_) (fun k i n a b a' b' e => ?_) A h
  · let mk : Rec → NodeCall := fun z =>
      if isLeafTip l z.k z.i then
        let es := tips.getD (leafAtIdx l z.k z.i) []
        ⟨w.sub, z.k, z.i, z.n, es.getD 0 0, es.getD 1 0, es.getD 2 0⟩
      else ⟨w.sub, z.k, z.i, z.n, z.a, z.b, 0⟩
    have mk_ok : ∀ z : Rec, (z.call v0 w.sub).Ok → (mk z).Ok := fun z oz => by
      dsimp only [mk]
      have hz1 := oz.1; have hz2 := oz.2.1; have hz3 := oz.2.2.1
      rw [Rec.call_t, (Rec.call_kin v0 w.sub z).1, (Rec.call_kin v0 w.sub z).2.1] at hz1
      rw [(Rec.call_kin v0 w.sub z).2.2] at hz2
      rw [Rec.call_t, (Rec.call_kin v0 w.sub z).1, (Rec.call_kin v0 w.sub z).2.1, (Rec.call_kin v0 w.sub z).2.2] at hz3
      split_ifs with hlt
      · exact ⟨hz1, hz2, hz3, fun hf => by rw [hs] at hf; simp [STree.isHtTip, hlt] at hf⟩
      · exact ⟨hz1, hz2, hz3, fun _ => rfl⟩
    have mk_q : ∀ z : Rec, (mk z).q = (htCtx l (htTree l p.nat) tips).ask z.k z.i z.n z.a z.b := fun z => by
      dsimp only [mk, htCtx]
      split_ifs with hlt
      · simp only [NodeCall.q, hs, hlt, ↓reduceIte, Scheme.Fold.wireFoldLeafN,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      · simp only [NodeCall.q, hs, hlt, Bool.false_eq_true, ↓reduceIte]
    have hq : (mk x).q = (mk y).q := (mk_q x).trans (e.trans (mk_q y).symm)
    have hxy := nodeCall_inj (mk_ok x ox) (mk_ok y oy) hq
    have ek : x.k = y.k := by
      have := congrArg NodeCall.k hxy; dsimp only [mk] at this; split_ifs at this <;> exact this
    have ei : x.i = y.i := by
      have := congrArg NodeCall.i hxy; dsimp only [mk] at this; split_ifs at this <;> exact this
    have en : x.n = y.n := by
      have := congrArg NodeCall.n hxy; dsimp only [mk] at this; split_ifs at this <;> exact this
    by_cases hlt : isLeafTip l x.k x.i = true
    · have htx : w.sub.isHtTip x.k x.i = true := by rw [hs]; exact hlt
      have hty : w.sub.isHtTip y.k y.i = true := by rw [hs, ← ek, ← ei]; exact hlt
      obtain ⟨xa, xb⟩ := tx htx
      obtain ⟨ya, yb⟩ := ty hty
      simp only [Rec.addr, ek, ei, en, xa, xb, ya, yb, htCtx]
    · have hlt' : isLeafTip l y.k y.i = false := by rw [← ek, ← ei]; exact Bool.eq_false_iff.2 hlt
      have ea : x.a = y.a := by
        have := congrArg NodeCall.a hxy; dsimp only [mk] at this; rw [if_neg hlt, if_neg (by simp [hlt'])] at this; exact this
      have eb : x.b = y.b := by
        have := congrArg NodeCall.b hxy; dsimp only [mk] at this; rw [if_neg hlt, if_neg (by simp [hlt'])] at this; exact this
      simp only [Rec.addr, ek, ei, en, ea, eb]
  · have hq : S2795.Wire.queryTag ((htCtx l (htTree l p.nat) tips).ask k i n a b) = 0 := by
      unfold htCtx; dsimp only; split_ifs
      · exact S2795.Wire.queryTag_wireCircuit ..
      · exact S2795.Wire.queryTag_wireCircuit ..
    have hm : S2795.Wire.queryTag (msgQ w a' b') = 4 := S2795.Wire.queryTag_wireHWots ..
    rw [e] at hq; omega

theorem up_inj (p : HTPos) {l : Nat} (hl : l < 3) (tips : List (List Node)) : AskInjAt (upOf p l tips) (htShape l) (htHeight l) 0 := by
  have htr : htTree l p.nat < 2 ^ 64 := (Nat.div_le_self _ _).trans_lt (by have := HTPos.lt p; unfold HTPos.nat; omega)
  obtain ⟨a1, a2⟩ := ask_ht l (htTree l p.nat) (by omega) htr tips
  set w := wotsLeafAt ⟨l + 1, by omega⟩ p
  have node : ∀ {j i n : Nat} (a b : Node), j ≠ htHeight l → (upOf p l tips).ask j i n a b = (htCtx l (htTree l p.nat) tips).ask j i n a b := fun a b hj => if_neg hj
  have root : ∀ {i n : Nat} (a b : Node), (upOf p l tips).ask (htHeight l) i n a b = msgQ w a b := fun a b => if_pos rfl
  have ne_msg : ∀ j i n a b a' b', (htCtx l (htTree l p.nat) tips).ask j i n a b ≠ msgQ w a' b' := fun j i n a b a' b' e => by
    have hq : S2795.Wire.queryTag ((htCtx l (htTree l p.nat) tips).ask j i n a b) = 0 := by
      unfold htCtx; dsimp only; split_ifs
      · exact S2795.Wire.queryTag_wireCircuit ..
      · exact S2795.Wire.queryTag_wireCircuit ..
    have hm : S2795.Wire.queryTag (msgQ w a' b') = 4 := S2795.Wire.queryTag_wireHWots ..
    rw [e] at hq; omega
  have low : ∀ {t : Tr} {k i j i' n : Nat}, 0 < k → Signer.Fits t (k - 1) → At t (k - 1) i j i' n → j ≠ k := fun h0 hf g => by have := (g.anc hf).1; omega
  have top : ∀ {i n : Nat}, At (htShape l) (htHeight l) 0 (htHeight l) i n → i = 0 ∧ n = 0 := fun {i n} g => by
    obtain ⟨b, tl, tr, hj⟩ := shape_eq l hl
    rw [hj] at g a2
    rcases g with g | g | g
    · exact ⟨g.2.1, g.2.2⟩
    · exact absurd rfl (low a2.1 a2.2.1 g)
    · exact absurd rfl (low a2.1 a2.2.2 g)
  intro k1 k2 i1 i2 n1 n2 a1' a2' b1' b2' g1 g2 e
  change (if k1 = htHeight l then msgQ w a1' b1' else (htCtx l (htTree l p.nat) tips).ask k1 i1 n1 a1' b1') =
    (if k2 = htHeight l then msgQ w a2' b2' else (htCtx l (htTree l p.nat) tips).ask k2 i2 n2 a2' b2') at e
  by_cases h1 : k1 = htHeight l <;> by_cases h2 : k2 = htHeight l
  · subst h1; subst h2
    rw [if_pos rfl, if_pos rfl] at e
    obtain ⟨-, ea, eb⟩ := msgQ_inj e
    obtain ⟨r1, r2⟩ := top g1
    obtain ⟨s1, s2⟩ := top g2
    exact ⟨rfl, r1.trans s1.symm, r2.trans s2.symm, fun _ => ⟨ea, eb⟩⟩
  · subst h1; rw [if_pos rfl, if_neg h2] at e; exact absurd e.symm (ne_msg k2 i2 n2 a2' b2' a1' b1')
  · subst h2; rw [if_neg h1, if_pos rfl] at e; exact absurd e (ne_msg k1 i1 n1 a1' b1' a2' b2')
  · rw [if_neg h1, if_neg h2] at e; exact a1 _ _ _ _ _ _ _ _ _ _ g1 g2 e

/-- **Failure of one search of the signer**, from any cache that knows no call of the tree and no message call of the leaf above. -/
theorem none_le (p : HTPos) {l : Nat} (hl : l < 3) (tips : List (List Node)) {cr : Nat} (hcr : cr < htCarryT (l + 1)) {c0 : RCache} (h0 : ∀ k i n a b, c0 ((upOf p l tips).ask k i n a b) = none)
    (hq : ∀ h, ∀ q ∈ asked h (fullU (upOf p l tips) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)), c0 q = none) :
    Pr[fun x => x.1 = none | roRun (fullU (upOf p l tips) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)) c0] ≤
      ENNReal.ofReal (Signer.eU l) + rho (accU (skipOK (l + 1)) (l + 1) cr) ^ mTop l := by
  refine le_trans ?_ (err_all hl hcr _)
  generalize accU (skipOK (l + 1)) (l + 1) cr = A at hq ⊢
  set w := wotsLeafAt ⟨l + 1, by omega⟩ p with hw
  have hs : w.sub = _ := sub_succ p hl
  have e1 : w.sub.shape = htShape l := by rw [hs]; rfl
  have e2 : w.sub.height = htHeight l := by rw [hs]; rfl
  have hk : 0 < htHeight l := by unfold htHeight; split <;> norm_num
  have nd := once_up_ht p hl tips A
  have hM : ∀ a b, isMsg w ((upOf p l tips).ask (htHeight l) 0 0 a b) = true := fun a b => by
    rw [up_eq p hl]; exact decide_eq_true ⟨a, b, if_pos e2.symm⟩
  have hN : ∀ j < htHeight l, ∀ i n a b, isMsg w ((upOf p l tips).ask j i n a b) = false := fun j hj i n a b => by
    refine decide_eq_false fun ⟨a', b', e⟩ => ?_
    have hq' : S2795.Wire.queryTag ((htCtx l (htTree l p.nat) tips).ask j i n a b) = 0 := by
      unfold htCtx; dsimp only; split_ifs
      · exact S2795.Wire.queryTag_wireCircuit ..
      · exact S2795.Wire.queryTag_wireCircuit ..
    have hm : S2795.Wire.queryTag (msgQ w a' b') = 4 := S2795.Wire.queryTag_wireHWots ..
    change (if j = htHeight l then _ else (htCtx l (htTree l p.nat) tips).ask j i n a b) = _ at e
    rw [if_neg hj.ne] at e
    rw [e] at hq'; omega
  obtain ⟨f1, f2, f3, _⟩ := okb_sound (ok_ht l (by omega)).1
  have hi := up_inj p hl tips
  have hT := times_ok l hl
  obtain ⟨b, tl, tr, hj⟩ := shape_eq l hl
  rw [hj] at nd hi f1 f2 f3 hT hq ⊢
  exact fail_at hk hM hN nd hT hi f1 f2 f3 h0 hq

end ShrincsGolfCandidate.S2769.BudU
