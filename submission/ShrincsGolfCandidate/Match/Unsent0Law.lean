import ShrincsGolfCandidate.Match.Unsent0Num
import ShrincsGolfCandidate.Match.UnsentFail
import ShrincsGolfCandidate.Match.UnsentLeak4

/-!
# The search below a leaf of layer 0, if its counter is not sent (`Unsent0Law.lean`)

As `UnsentLeak3.lean`, for the few-time top `top0` of `Unsent0Num.lean`. `law0`: both bounds for a failure. `fail0`: it fails at most as often as today's counter search of layer 0 (`pF 0`),
so `CovTail.t0` needs no new numbers (`M0` is larger than today's cap plus 100, and `rho ≤ 1`). `alive0`: at least 1/2. `dead0`: at least `2 ^ -28` (layers 1 to 3: `2 ^ -60`). `dead_sq0`: room for a guess in a failed search.
-/

namespace ShrincsGolfCandidate.S2769.Red.Leak0

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Signer.U0
open ShrincsGolfCandidate.S2769.Red.Unsent4 ShrincsGolfCandidate.S2769.Red.PkB ShrincsGolfCandidate.S2769.Red.Leak
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2769.Security (cE)
open scoped ENNReal

/-! ### The search -/

theorem sub0 (w : WotsLeaf) (h0 : w.l.val = 0) : ∃ pos : PosN, w.sub = .fts pos := ⟨_, dif_pos h0⟩

/-- The search below `w` with its message calls, on a stream: result and calls. -/
noncomputable def pair0 (f : Nat → BitVec 256) (w : WotsLeaf) : Option (VT × VT) :=
  (runS f (fullU ⟨w.sub.ask, fun _ _ => 0⟩ (accU (skipOK w.l.val) w.l.val 0) (top0 w.sub.height) w.sub.height) 0).1
noncomputable def calls0 (v : CircuitVals) (f : Nat → BitVec 256) (w : WotsLeaf) : List Query :=
  (runS f (fullU (ctxU w (ctxOf v w.sub)) (accU (skipOK w.l.val) w.l.val 0) (top0 w.sub.height) w.sub.height) 0).2

theorem geo0 (pos : PosN) : ∀ m d i, m + d = posULog pos.val → 1 ≤ d → i < 2 ^ d → Geo (.fts pos) (shape0 m d) m i
  | 0, d, i, hd, _, hi => by
    have h : i < posU pos.val := by unfold posU; rw [← hd, Nat.zero_add]; exact hi
    have hd' := posULog_cases pos.val
    exact ⟨⟨by omega, h⟩, by decide, _, dif_pos ⟨rfl, h⟩, fun _ v => ownerTops_getD v pos h, fun hf => by cases hf⟩
  | m + 1, d, i, hd, h1, hi => by
    have hn : STree.HasNode (.fts pos) (m + 1) i := ⟨by omega, by rw [show posULog pos.val - (m + 1) = d by omega]; exact hi⟩
    unfold shape0
    exact ⟨hn, fts_inputs pos m i, rfl, Nat.succ_pos _, geo0 pos m (d + 1) (2 * i) (by omega) (by omega) (by rw [pow_succ']; omega),
      geo0 pos m (d + 1) (2 * i + 1) (by omega) (by omega) (by rw [pow_succ']; omega)⟩

/-- The shape as a join, with the places of both halves. -/
theorem top_join (w : WotsLeaf) (h0 : w.l.val = 0) : 4 ≤ w.sub.height ∧ w.sub.height < 7 ∧ ∃ b tl tr, top0 w.sub.height = .join b M0 tl tr ∧
    Geo w.sub tl (w.sub.height - 1) 0 ∧ Geo w.sub tr (w.sub.height - 1) 1 := by
  obtain ⟨pos, hs⟩ := sub0 w h0
  have hc := posULog_cases pos.val
  rw [hs]
  change 4 ≤ posULog pos.val ∧ posULog pos.val < 7 ∧ ∃ b tl tr, top0 (posULog pos.val) = .join b M0 tl tr ∧ Geo (.fts pos) tl (posULog pos.val - 1) 0 ∧ Geo (.fts pos) tr (posULog pos.val - 1) 1
  obtain ⟨m, hm⟩ : ∃ m, posULog pos.val = m + 1 := ⟨posULog pos.val - 1, by omega⟩
  refine ⟨by omega, by omega, _, shape0 m 1, shape0 m 1, by rw [hm]; rfl, ?_, ?_⟩
  · rw [hm]; exact geo0 pos m 1 0 (by omega) le_rfl (by decide)
  · rw [hm]; exact geo0 pos m 1 1 (by omega) le_rfl (by decide)

/-- `recsU` for layer 0. -/
theorem recs0 (v : CircuitVals) (f : Nat → BitVec 256) (w : WotsLeaf) (h0 : w.l.val = 0) : ∃ b tl tr l r N G, Geo w.sub tl (w.sub.height - 1) 0 ∧ Geo w.sub tr (w.sub.height - 1) 1 ∧
    (lr f 0 (calls0 v f w)).Perm (N ++ G.map (mOut (ctxU w (ctxOf v w.sub)) w.sub.height)) ∧
    UP (ctxU w (ctxOf v w.sub)) (accU (skipOK w.l.val) w.l.val 0) b tl tr w.sub.height (pair0 f w) l r N G := by
  obtain ⟨-, -, b, tl, tr, hs, gl, gr⟩ := top_join w h0
  obtain ⟨l, r, N, G, h1, h2⟩ := full_spec (ctxU w (ctxOf v w.sub)) (accU (skipOK w.l.val) w.l.val 0) b M0 tl tr w.sub.height f 0
  have e : pair0 f w = (runS f (fullU (ctxU w (ctxOf v w.sub)) (accU (skipOK w.l.val) w.l.val 0) (.join b M0 tl tr) w.sub.height) 0).1 := by
    unfold pair0; rw [hs]; exact (sim_full _ _ _ _ _ f 0).1
  rw [← e] at h2
  exact ⟨b, tl, tr, l, r, N, G, gl, gr, by unfold calls0; rw [hs]; exact h1, h2⟩

/-- **No input is hashed twice.** -/
theorem once0 (v : CircuitVals) (f : Nat → BitVec 256) (w : WotsLeaf) (h0 : w.l.val = 0) : (calls0 v f w).Nodup := by
  obtain ⟨b, tl, tr, l, r, N, G, gl, gr, hp, u⟩ := recs0 v f w h0
  have hp := hp.map Prod.fst
  rw [lr_fst, List.map_append] at hp
  refine hp.nodup_iff.2 (List.nodup_append.2 ⟨?_, ?_, ?_⟩)
  · have hn := two_apart (i := 0) gl gr u.wl u.wr (recs_nodup v gl u.wl) (recs_nodup v gr u.wr)
    have hq := u.node.map Prod.fst
    simp only [outs, recs_lv (show (ctxU w (ctxOf v w.sub)).lv = (ctxOf v w.sub).lv from rfl)] at hq
    rw [← List.map_append, List.map_map, List.map_map] at hq
    refine hq.nodup_iff.1 (List.Nodup.map_on (fun x hx y hy h => ?_) (List.Nodup.of_map _ hn))
    obtain ⟨pos, hs⟩ := sub0 w h0
    have ok' : ∀ z ∈ recs (ctxOf v w.sub) tl (w.sub.height - 1) 0 l ++ recs (ctxOf v w.sub) tr (w.sub.height - 1) 1 r,
        (z.call v w.sub).Ok ∧ (z.call v w.sub).q = (ctxOf v w.sub).ask z.k z.i z.n z.a z.b := fun z hz => by
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨o1, o2, -⟩ := recs_ok v gl u.wl z hz; exact ⟨o1, o2⟩
      · obtain ⟨o1, o2, -⟩ := recs_ok v gr u.wr z hz; exact ⟨o1, o2⟩
    obtain ⟨ox1, ox2⟩ := ok' x hx
    obtain ⟨oy1, oy2⟩ := ok' y hy
    change (ctxU w (ctxOf v w.sub)).ask _ _ _ _ _ = (ctxU w (ctxOf v w.sub)).ask _ _ _ _ _ at h
    rw [ask_rec ox1 ox2, ask_rec oy1 oy2] at h
    have hcx : x.call v w.sub = ⟨w.sub, x.k, x.i, x.n, x.a, x.b, 0⟩ := by simp [Rec.call, hs, STree.isHtTip]
    have hcy : y.call v w.sub = ⟨w.sub, y.k, y.i, y.n, y.a, y.b, 0⟩ := by simp [Rec.call, hs, STree.isHtTip]
    rw [hcx] at ox1 h; rw [hcy] at oy1 h
    obtain ⟨a1, a2, a3, a4, a5, -⟩ := ask_inj ox1 oy1 h
    exact List.inj_on_of_nodup_map hn hx hy (by simp only [Rec.addr, a1, a2, a3, a4, a5])
  · have : (G.map (mOut (ctxU w (ctxOf v w.sub)) w.sub.height)).map Prod.fst = (G.map Prod.fst).map fun p => msgQ w p.1 p.2 := by
      rw [List.map_map, List.map_map]; exact List.map_congr_left fun g _ => ask_root _ _ _ _ _
    rw [this]
    exact u.once.map fun p p' h => by obtain ⟨-, h1, h2⟩ := msgQ_inj h; exact Prod.ext h1 h2
  · rintro q hq _ hq' rfl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    obtain ⟨y, hy, e⟩ := List.mem_map.1 hq'
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨z, -, -, e', -⟩ := rec_of gl gr u hx
    exact node_ne_msg _ _ _ _ (e'.trans (e.symm.trans (ask_root _ _ _ _ _)))

/-- Calls at different places differ (`ask_fts`, for any shape with nonce nodes at height 0 only). -/
theorem ask_gen (pos u : Nat) {t : Tr} (hu : u < 7) (ht : okb 0 0 t u = true) (tops : List (Node × Node)) : AskInjAt (ftsCtx pos tops) t u 0 ∧ Signer.Fits t u := by
  obtain ⟨f1, _, _, f4⟩ := okb_sound ht
  refine ⟨fun j j' i i' n n' a a' b b' g g' e => ?_, f1⟩
  obtain ⟨_, u2, u3⟩ := f4 _ _ _ _ g
  obtain ⟨_, v2, v3⟩ := f4 _ _ _ _ g'
  obtain ⟨w1, w2⟩ := idx_lt f1 (by omega) g
  obtain ⟨x1, x2⟩ := idx_lt f1 (by omega) g'
  have bl : ∀ x y z, bgsWord1 x y z < 2 ^ 64 := fun x y z => by
    have := Nat.mod_lt x (show 0 < 2 ^ 40 by norm_num); have := Nat.mod_lt y (show 0 < 2 ^ 8 by norm_num); have := Nat.mod_lt z (show 0 < 2 ^ 16 by norm_num)
    unfold bgsWord1; omega
  simp only [ftsCtx, wireRootN, wireBgsMerkle] at e
  split_ifs at e with h1 h2 h2
  · obtain ⟨_, _, _, e0, _, _, rfl, e2⟩ := wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) (by decide) (by decide) (by decide) (by decide) u2 v2 (by rfl)
      (by simp) (by simp) e
    simp only [List.cons.injEq, and_true] at e2
    unfold bgsWord1 at e0
    exact ⟨by omega, by omega, rfl, fun _ => ⟨e2.1, e2.2⟩⟩
  · have := (wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) (by decide) x2 (by decide) (by omega) u2 (by decide) (by rfl) (by simp) (by simp) e).2.1
    exact absurd this (by decide)
  · have := (wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) w2 (by decide) (by omega) (by decide) (by decide) v2 (by rfl) (by simp) (by simp) e).2.1
    exact absurd this (by decide)
  · obtain ⟨_, _, _, _, rfl, e1, _, e2⟩ := wireCircuit_inj (by decide) (by decide) (by decide) (by decide) (bl ..) (bl ..) w2 x2 (by omega) (by omega) (by decide) (by decide) (by rfl)
      (by simp) (by simp) e
    simp only [List.cons.injEq, and_true] at e2
    exact ⟨by omega, rfl, by rw [u3 (by omega), v3 (by omega)], fun _ => ⟨e2.1, e2.2⟩⟩

theorem inj0 (w : WotsLeaf) (h0 : w.l.val = 0) : AskInjAt (ctxU w (ctxOf v0 w.sub)) (top0 w.sub.height) w.sub.height 0 := by
  obtain ⟨h4, h7, b, tl, tr, hj, -, -⟩ := top_join w h0
  obtain ⟨pos, hs⟩ := sub0 w h0
  obtain ⟨a1, a2⟩ := ask_gen pos.val _ h7 (ok0 _ h7 h4) (ownerTops v0 pos)
  obtain ⟨u, hu⟩ : ∃ u, u = w.sub.height := ⟨_, rfl⟩
  have node : ∀ {j i n : Nat} (a b : Node), j ≠ u → (ctxU w (ctxOf v0 w.sub)).ask j i n a b = (ftsCtx pos.val (ownerTops v0 pos)).ask j i n a b := fun {j i n} a b hj => by
    change (if j = w.sub.height then _ else _) = _
    rw [if_neg (by rw [← hu]; exact hj), hs]; rfl
  have root : ∀ {i n : Nat} (a b : Node), (ctxU w (ctxOf v0 w.sub)).ask u i n a b = msgQ w a b := fun a b => if_pos hu
  have call : ∀ j i n a b, (ftsCtx pos.val (ownerTops v0 pos)).ask j i n a b = NodeCall.q ⟨.fts pos, j, i, n, a, b, 0⟩ := fun _ _ _ _ _ => rfl
  rw [← hu] at a1 a2 hj ⊢
  rw [hj] at a1 a2 ⊢
  have top : ∀ {i n : Nat}, At (.join b M0 tl tr) u 0 u i n → i = 0 ∧ n = 0 := fun {i n} g => by
    have low : ∀ {t : Tr} {i j i' n : Nat}, Signer.Fits t (u - 1) → At t (u - 1) i j i' n → j ≠ u := fun hf g => by have := (g.anc hf).1; omega
    rcases g with g | g | g
    · exact ⟨g.2.1, g.2.2⟩
    · exact absurd rfl (low a2.2.1 g)
    · exact absurd rfl (low a2.2.2 g)
  intro j j' i i' n n' a a' b b' g g' e
  by_cases hj : j = u <;> by_cases hj' : j' = u
  · rw [hj] at g e; rw [hj'] at g' e
    rw [root, root] at e
    obtain ⟨-, e1, e2⟩ := msgQ_inj e
    obtain ⟨t1, t2⟩ := top g
    obtain ⟨s1, s2⟩ := top g'
    exact ⟨hj.trans hj'.symm, t1.trans s1.symm, t2.trans s2.symm, fun _ => ⟨e1, e2⟩⟩
  · rw [hj, root, node _ _ hj', call] at e; exact absurd e.symm (node_ne_msg _ _ _ _)
  · rw [hj', root, node _ _ hj, call] at e; exact absurd e (node_ne_msg _ _ _ _)
  · rw [node _ _ hj, node _ _ hj'] at e; exact a1 _ _ _ _ _ _ _ _ _ _ g g' e

/-! ### Failure -/

/-- Short lists, twins, 14 refused words. -/
noncomputable def e0 : ℝ := 1 / 2 ^ 41

theorem errG0 {u : Nat} (h4 : 4 ≤ u) (h7 : u < 7) : Match.errG (1 / 2 ^ 126) (shp (top0 u)) ≤ 1 / 2 ^ 42 + 1 / 2 ^ 85 := by
  have hs : ∀ u < 7, 4 ≤ u → sqU (shp (top0 u)) ≤ 2 ^ 40 := by decide +kernel
  have h1 : (sqU (shp (top0 u)) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hs u h7 h4
  have h2 : (sqU (shp (top0 u)) : ℝ) * (1 / 2 ^ 126) ≤ 2 ^ 40 * (1 / 2 ^ 126) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have e : (2 : ℝ) ^ 40 * (1 / 2 ^ 126) ≤ 1 / 2 ^ 85 := by norm_num
  linarith [errG_sq (κ := 1 / 2 ^ 126) (by positivity) (shp (top0 u)), err0 h4 h7]

theorem many0 : many (accU (skipOK 0) 0 0) M0 ≤ ENNReal.ofReal (1 / 2 ^ 55) := by
  have h1 : 1 + sig (accU (skipOK 0) 0 0).bad * 48 ≤ ENNReal.ofReal (1 + 1 / 80000) := by
    refine (add_le_add_right (mul_le_mul_left (sig_le (by omega) (by decide)) 48) 1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 48, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  have h2 : ((1 : ℝ) + 1 / 80000) ^ 80000 ≤ 2.7182818286 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _).trans ?_
    rw [← Real.exp_nat_mul, show ((80000 : ℕ) : ℝ) * (1 / 80000) = 1 by norm_num]
    exact Real.exp_one_lt_d9.le
  have h3 : ((1 : ℝ) + 1 / 80000) ^ M0 ≤ 2.7182818286 ^ 12 :=
    (pow_le_pow_right₀ (by norm_num) (show M0 ≤ 80000 * 12 by decide)).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h2 12)
  unfold many
  refine (ENNReal.div_le_div_right (pow_le_pow_left₀ bot_le h1 _) _).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 48, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right h3 (by positivity)).trans ?_)
  norm_num [SKIP_K]

/-- Both bounds for the failure of one search. -/
theorem law0 (w : WotsLeaf) (h0 : w.l.val = 0) :
    rho (accU (skipOK 0) 0 0) ^ M0 ≤ Pr[fun f : TimeN → Rs => pair0 (stream f) w = none | $ᵗ (TimeN → Rs)] ∧
    Pr[fun f : TimeN → Rs => pair0 (stream f) w = none | $ᵗ (TimeN → Rs)] ≤ ENNReal.ofReal e0 + rho (accU (skipOK 0) 0 0) ^ M0 := by
  obtain ⟨h4, h7, b, tl, tr, hj, -, -⟩ := top_join w h0
  have hi := inj0 w h0
  obtain ⟨f1, f2, f3, _⟩ := okb_sound (ok0 _ h7 h4)
  have hT := times0 _ h7 h4
  have er := errG0 h4 h7
  have hk : 0 < w.sub.height := by omega
  have nd : ∀ h : Hash, (asked h (fullU (ctxU w (ctxOf v0 w.sub)) (accU (skipOK 0) 0 0) (top0 w.sub.height) w.sub.height)).Nodup := fun h => by
    rw [← run_of h _ 0 (fun j => h ((asked h (fullU (ctxU w (ctxOf v0 w.sub)) (accU (skipOK 0) 0 0) (top0 w.sub.height) w.sub.height)).getD j ⟨0, 0⟩)) fun j q hj => by
      rw [Nat.zero_add, List.getD_eq_getElem?_getD, hj]; rfl]
    have := once0 v0 (fun j => h ((asked h (fullU (ctxU w (ctxOf v0 w.sub)) (accU (skipOK 0) 0 0) (top0 w.sub.height) w.sub.height)).getD j ⟨0, 0⟩)) w h0
    unfold calls0 at this; rw [h0] at this; exact this
  have e3 : ∀ f : TimeN → Rs, pair0 (stream f) w = (runS (stream f) (fullU (ctxU w (ctxOf v0 w.sub)) (accU (skipOK 0) 0 0) (.join b M0 tl tr) w.sub.height) 0).1 := fun f => by
    unfold pair0; rw [hj, h0]; exact (sim_full _ _ _ _ _ _ 0).1
  have hM : ∀ a b, isMsg w ((ctxU w (ctxOf v0 w.sub)).ask w.sub.height 0 0 a b) = true := fun a b => by
    rw [ask_root _ 0]; exact decide_eq_true ⟨a, b, rfl⟩
  obtain ⟨pos, hs⟩ := sub0 w h0
  have hN : ∀ j < w.sub.height, ∀ i n a b, isMsg w ((ctxU w (ctxOf v0 w.sub)).ask j i n a b) = false := fun j hj i n a b => by
    refine decide_eq_false fun ⟨a', b', e⟩ => node_ne_msg ⟨w.sub, j, i, n, a, b, 0⟩ w a' b' (Eq.trans ?_ e)
    change _ = if j = w.sub.height then _ else _
    rw [if_neg (by omega), hs]; rfl
  rw [hj] at nd hi f1 f2 f3 hT er
  simp only [e3]
  refine ⟨fail_ge hk hM hN nd hT, (fail_le hk hM hN nd hT hi f1 f2 f3).trans ?_⟩
  refine (add_le_add (ENNReal.ofReal_le_ofReal er) (add_le_add_right many0 _)).trans ?_
  rw [add_comm (rho _ ^ M0), ← add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add_left (ENNReal.ofReal_le_ofReal (by unfold e0; norm_num)) _

/-! ### Numbers -/

theorem count0 : K_HIT_144 * N_SKIP 0 * 2 ^ 112 * 45000 ≤ 2 ^ 256 ∧ 2 ^ 256 ≤ K_HIT_144 * N_SKIP 0 * 2 ^ 112 * 57000 := by decide +kernel

theorem rho0 : ENNReal.ofReal (44999 / 45000) ≤ rho (accU (skipOK 0) 0 0) ∧ rho (accU (skipOK 0) 0 0) ≤ ENNReal.ofReal (56999 / 57000) := by
  obtain ⟨h1, h2⟩ := count0
  rw [rho_eq (by decide)]
  obtain ⟨y, hy⟩ : ∃ y, y = K_HIT_144 * N_SKIP 0 * 2 ^ 112 := ⟨_, rfl⟩
  rw [← hy] at h1 h2 ⊢
  have h1 : (y : ℝ) * 45000 ≤ 2 ^ 256 := by exact_mod_cast h1
  have h2 : (2 : ℝ) ^ 256 ≤ y * 57000 := by exact_mod_cast h2
  have a1 : (y : ℝ) / 2 ^ 256 ≤ 1 / 45000 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have a2 : (1 : ℝ) / 57000 ≤ y / 2 ^ 256 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩

/-- **The search fails at most as often as today's counter search of layer 0.** The 100 offers more pay for short lists, twins and refused words. -/
theorem fail0 (w : WotsLeaf) (h0 : w.l.val = 0) : Pr[fun f : TimeN → Rs => pair0 (stream f) w = none | $ᵗ (TimeN → Rs)] ≤ CapU.pF 0 := by
  refine (law0 w h0).2.trans ?_
  have hm : Match2769.CR 0 + 100 ≤ M0 := by decide
  have hr : rho (accU (skipOK 0) 0 0) ≤ 1 := rho0.2.trans (ENNReal.ofReal_le_one.2 (by norm_num))
  have h1 : rho (accU (skipOK 0) 0 0) ^ M0 ≤ ENNReal.ofReal (1 / 2 ^ htB 0 * (599 / 600)) := by
    refine (pow_le_pow_right_of_le_one' hr hm).trans ?_
    rw [pow_add, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' ?_ ?_
    · rw [CapU.rho_hit (by decide)]
      refine (CapU.miss_pow (by decide)).trans (le_of_eq (congrArg ENNReal.ofReal ?_))
      push_cast; rfl
    · refine (pow_le_pow_left₀ bot_le rho0.2 100).trans ?_
      rw [← ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine (add_le_add le_rfl h1).trans ?_
  rw [← ENNReal.ofReal_add (by unfold e0; positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold S2769.Tail.pR
  rw [show S2769.Sheet.B 0 = htB 0 from (CapU.kn 0 (by decide)).2.2.1, ← one_div]
  have h3 : (0 : ℝ) ≤ ((Match2769.q 0 : ℝ) / 10 ^ 7) ^ 14 := by positivity
  have h5 : e0 + 1 / 2 ^ htB 0 * (599 / 600) ≤ 1 / 2 ^ htB 0 := by norm_num [e0, htB]
  linarith

/-- `dead` for layer 0. -/
theorem dead0 (w : WotsLeaf) (h0 : w.l.val = 0) : 1 / 2 ^ 44 ≤ Pr[fun f : TimeN → Rs => pair0 (stream f) w = none | $ᵗ (TimeN → Rs)] := by
  refine le_trans ?_ (law0 w h0).1
  refine le_trans ?_ (pow_le_pow_left₀ bot_le rho0.1 _)
  rw [← ENNReal.ofReal_pow (by norm_num)]
  have h1 : ((1 : ℝ) / 4) ^ 22 ≤ (44999 / 45000) ^ M0 :=
    (pow_le_pow_left₀ (by norm_num) real_lo 22).trans (by rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide))
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h1)
  rw [show ((1 : ℝ) / 4) ^ 22 = 1 / 2 ^ 44 by norm_num, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

theorem small0 (w : WotsLeaf) (h0 : w.l.val = 0) : Pr[fun f : TimeN → Rs => pair0 (stream f) w = none | $ᵗ (TimeN → Rs)] ≤ 1 / 2 := by
  refine (law0 w h0).2.trans ((add_le_add le_rfl (pow_le_pow_left₀ bot_le rho0.2 _)).trans ?_)
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_add (by unfold e0; positivity) (by positivity)]
  have h1 : ((56999 : ℝ) / 57000) ^ M0 ≤ (1 / 2) ^ 10 :=
    le_trans (by rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)) (pow_le_pow_left₀ (by positivity) real_hi 10)
  refine (ENNReal.ofReal_le_ofReal ((add_le_add le_rfl h1).trans (show e0 + (1 / 2) ^ 10 ≤ 1 / 2 by norm_num [e0]))).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- `alive` for layer 0. -/
theorem alive0 (w : WotsLeaf) (h0 : w.l.val = 0) : 1 / 2 ≤ Pr[fun f : TimeN → Rs => (pair0 (stream f) w).isSome | $ᵗ (TimeN → Rs)] := by
  have h1 := probEvent_compl ($ᵗ (TimeN → Rs)) fun f : TimeN → Rs => (pair0 (stream f) w).isSome = true
  have h2 : Pr[fun f : TimeN → Rs => ¬ (pair0 (stream f) w).isSome = true | $ᵗ (TimeN → Rs)] ≤ 1 / 2 :=
    le_trans (le_of_eq (congrArg (fun P => Pr[P | $ᵗ (TimeN → Rs)]) (funext fun f => by simp))) (small0 w h0)
  rw [probFailure_uniformSample, tsub_zero] at h1
  by_contra hc
  have := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) h2) (not_le.1 hc) h2
  rw [h1, ENNReal.add_halves] at this
  exact lt_irrefl _ this

/-- `dead_sq` for layer 0. -/
theorem dead_sq0 : 2 ^ 44 * mG ≤ cE := (mul_le_mul_left (pow_le_pow_right₀ one_le_two (by norm_num)) _).trans dead_sq

end ShrincsGolfCandidate.S2769.Red.Leak0
