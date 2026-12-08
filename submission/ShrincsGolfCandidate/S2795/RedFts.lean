import ShrincsGolfCandidate.S2795.RedDiscUse

/-!
# Few-time extraction (`RedFts.lean`)

A strike (`IsStrike`) is a call of the verifier that gives the honest value of a site although its inputs are not the honest ones, or are
honest but not all disclosed. `ftsVerify_extract`: if the few-time verifier ends in the honest top pair, then its run contains a strike at a
few-time site of this position, or the digest is covered and every sent few-time value is the honest one.

The verifier is read backwards, from the top pair down to the guard. Nothing here depends on how the hypertree signs.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.S2795.Security (covL)

/-! ### Calls of a run -/

/-- Hash calls of `p` under `h`, in order. -/
def asked {α : Type} (h : Hash) (p : OracleComp HashSpec α) : List Query :=
  OracleComp.construct (fun _ => []) (fun q _ next => q :: next (h q)) p

@[simp] theorem asked_pure (h : Hash) {α : Type} (a : α) : asked h (pure a : OracleComp HashSpec α) = [] := rfl
@[simp] theorem asked_hQuery (h : Hash) (q : Query) : asked h (hQuery q) = [q] := rfl
theorem asked_bind (h : Hash) {α β : Type} (p : OracleComp HashSpec α) (f : α → OracleComp HashSpec β) :
    asked h (p >>= f) = asked h p ++ asked h (f (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change q :: asked h (k (h q) >>= f) = q :: (asked h (k (h q)) ++ asked h (f (evalWithAnswerFn h (k (h q)))))
    rw [ih (h q)]

/-- Every call of `p` is in `Q`. -/
def Within (h : Hash) (Q : Query → Prop) {α : Type} (p : OracleComp HashSpec α) : Prop := ∀ q ∈ asked h p, Q q

theorem within_bind {h : Hash} {Q : Query → Prop} {α β : Type} {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} :
    Within h Q (p >>= f) ↔ Within h Q p ∧ Within h Q (f (evalWithAnswerFn h p)) := by
  unfold Within; rw [asked_bind]; simp only [List.mem_append, or_imp, forall_and]
theorem within_hQuery {h : Hash} {Q : Query → Prop} {q : Query} : Within h Q (hQuery q) ↔ Q q := by simp [Within]

theorem within_repStepsM {h : Hash} {Q : Query → Prop} {rep : Nat → BitVec 256 → Query} {x : BitVec 256} : ∀ {n j : Nat},
    Within h Q (repStepsM rep n j (repVal h rep j x)) → ∀ i < n, Q (rep (j + i) (repVal h rep (j + i) x))
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, j, hw, i, hi => by
    rw [repStepsM, within_bind, within_hQuery] at hw
    rcases i with _ | i
    · exact hw.1
    · have := within_repStepsM (x := x) (j := j + 1) hw.2 i (by omega)
      rwa [show j + 1 + i = j + (i + 1) by omega] at this

theorem within_repHashM {h : Hash} {Q : Query → Prop} {e : Nat} {q : Query} {rep : Nat → BitVec 256 → Query} (hw : Within h Q (repHashM e q rep)) :
    Q q ∧ ∀ i < e, Q (rep i (repVal h rep i (h q))) := by
  rw [repHashM, within_bind, within_hQuery] at hw
  refine ⟨hw.1, fun i hi => ?_⟩
  have := within_repStepsM (x := h q) (j := 0) hw.2 i hi
  rwa [Nat.zero_add] at this

/-! ### Strikes -/

/-- Position of a few-time site. -/
def ftsPos : Site → Option PosN
  | .bgsGuard pos .. | .bgsMerge pos .. | .bgsEdge pos .. | .bgsNode pos .. | .bgsMerkle pos .. => some pos
  | _ => none

theorem ne_topRoot_fts {s : Site} {pos : PosN} (hs : ftsPos s = some pos) : s ≠ topRootSite := by rintro rfl; cases hs

/-- The calls `Q` strike site `s` with the inputs `xs`: all calls of the site are in `Q` and end in its honest value, but `xs` are not the
honest inputs or not all disclosed. -/
structure IsStrike (h : Hash) (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (Q : Query → Prop) (s : Site) (xs : List Node) : Prop where
  len : xs.length = (parents s).length
  first : Q (siteQuery s xs)
  rep : ∀ i < siteExtra s, Q (siteRepQuery s i (repVal h (siteRepQuery s) i (h (siteQuery s xs))))
  hit : matchesSite v s (repVal h (siteRepQuery s) (siteExtra s) (h (siteQuery s xs)))
  bad : ¬ (xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed sd sw u)

/-- A strike at a few-time site of position `pos`. -/
def FtsStrike (h : Hash) (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (Q : Query → Prop) (pos : PosN) : Prop :=
  ∃ s xs, ftsPos s = some pos ∧ IsStrike h v sd sw Q s xs

theorem IsStrike.mono {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {Q Q' : Query → Prop} (hQ : ∀ q, Q q → Q' q) {s : Site}
    {xs : List Node} (a : IsStrike h v sd sw Q s xs) : IsStrike h v sd sw Q' s xs :=
  ⟨a.len, hQ _ a.first, fun i hi => hQ _ (a.rep i hi), a.hit, a.bad⟩
theorem FtsStrike.mono {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {Q Q' : Query → Prop} (hQ : ∀ q, Q q → Q' q) {pos : PosN}
    (a : FtsStrike h v sd sw Q pos) : FtsStrike h v sd sw Q' pos := by
  obtain ⟨s, xs, hs, a⟩ := a; exact ⟨s, xs, hs, a.mono hQ⟩

/-- `x` is the honest value of `u`, and `u` is disclosed. -/
def Ok (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (x : Node) (u : Label) : Prop := x = labelNode v u ∧ Disclosed sd sw u

section
variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {Q : Query → Prop} {pos : PosN}

/-- Without a strike, a call at a single-hash site that gives the honest value has honest, disclosed inputs. -/
theorem inputs_ok (hn : ¬ FtsStrike h v sd sw Q pos) {s : Site} (hs : ftsPos s = some pos) (h0 : siteExtra s = 0) {xs : List Node}
    (hl : xs.length = (parents s).length) (hq : Q (siteQuery s xs)) (hit : siteRed s (h (siteQuery s xs)) = labelNode v (.inr s)) :
    xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed sd sw u := by
  by_contra hb
  exact hn ⟨s, xs, hs, hl, hq, fun i hi => by omega, by rw [h0]; exact matchesSite_of_red (ne_topRoot_fts hs) hit, hb⟩

/-- Without a strike, the calls of a (possibly doubled) few-time site that end in its honest value have honest, disclosed inputs. -/
theorem inputs_ok_rep (hn : ¬ FtsStrike h v sd sw Q pos) {s : Site} (hs : ftsPos s = some pos) {xs : List Node}
    (hl : xs.length = (parents s).length) (hw : Within h Q (repHashM (siteExtra s) (siteQuery s xs) (siteRepQuery s)))
    (hit : siteRed s (evalWithAnswerFn h (repHashM (siteExtra s) (siteQuery s xs) (siteRepQuery s))) = labelNode v (.inr s)) :
    xs = (parents s).map (labelNode v) ∧ ∀ u ∈ parents s, Disclosed sd sw u := by
  by_contra hb
  rw [evalWithAnswerFn_repHashM] at hit
  obtain ⟨h1, h2⟩ := within_repHashM hw
  exact hn ⟨s, xs, hs, hl, h1, h2, matchesSite_of_red (ne_topRoot_fts hs) hit, hb⟩

theorem input_ok (hn : ¬ FtsStrike h v sd sw Q pos) {s : Site} (hs : ftsPos s = some pos) (h0 : siteExtra s = 0) {x : Node} {u : Label}
    (hp : parents s = [u]) (hq : Q (siteQuery s [x])) (hit : siteRed s (h (siteQuery s [x])) = labelNode v (.inr s)) : Ok v sd sw x u := by
  obtain ⟨e, hd⟩ := inputs_ok hn hs h0 (by rw [hp]; rfl) hq hit
  rw [hp] at e hd
  exact ⟨(List.cons.inj e).1, hd u List.mem_cons_self⟩

theorem pair_ok (hn : ¬ FtsStrike h v sd sw Q pos) {s : Site} (hs : ftsPos s = some pos) (h0 : siteExtra s = 0) {x y : Node} {u w : Label}
    (hp : parents s = [u, w]) (hq : Q (siteQuery s [x, y])) (hit : siteRed s (h (siteQuery s [x, y])) = labelNode v (.inr s)) :
    Ok v sd sw x u ∧ Ok v sd sw y w := by
  obtain ⟨e, hd⟩ := inputs_ok hn hs h0 (by rw [hp]; rfl) hq hit
  rw [hp] at e hd
  exact ⟨⟨(List.cons.inj e).1, hd u List.mem_cons_self⟩, (List.cons.inj (List.cons.inj e).2).1, hd w (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem pair_ok_rep (hn : ¬ FtsStrike h v sd sw Q pos) {s : Site} (hs : ftsPos s = some pos) {x y : Node} {u w : Label} (hp : parents s = [u, w])
    (hw : Within h Q (repHashM (siteExtra s) (siteQuery s [x, y]) (siteRepQuery s)))
    (hit : siteRed s (evalWithAnswerFn h (repHashM (siteExtra s) (siteQuery s [x, y]) (siteRepQuery s))) = labelNode v (.inr s)) :
    Ok v sd sw x u ∧ Ok v sd sw y w := by
  obtain ⟨e, hd⟩ := inputs_ok_rep hn hs (by rw [hp]; rfl) hw hit
  rw [hp] at e hd
  exact ⟨⟨(List.cons.inj e).1, hd u List.mem_cons_self⟩, (List.cons.inj (List.cons.inj e).2).1, hd w (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-! ### Chains -/

/-- A chain read backwards. `sites k` is step `k`, `lab k` the value after `k` steps. -/
theorem chain_back (hn : ¬ FtsStrike h v sd sw Q pos) {r ow d i N : Nat} (sites : (k : Nat) → k < N → Site) (lab : (k : Nat) → k ≤ N → Label)
    (h1 : ∀ k hk, lab (k + 1) hk = .inr (sites k hk)) (h2 : ∀ k hk, parents (sites k hk) = [lab k (Nat.le_of_lt hk)])
    (h3 : ∀ k hk x, siteQuery (sites k hk) [x] = wireBgsGuard pos.val r ow d i k x) (h4 : ∀ k hk a, siteRed (sites k hk) a = ftsRed r d k a)
    (h5 : ∀ k hk, ftsPos (sites k hk) = some pos) (h6 : ∀ k hk, siteExtra (sites k hk) = 0) : ∀ n st x m (hm : m ≤ N) (e : m = st + n),
      Within h Q (ftsChainM pos.val r ow d i st n x) → Ok v sd sw (evalWithAnswerFn h (ftsChainM pos.val r ow d i st n x)) (lab m hm) →
      ∀ hs : st ≤ N, Ok v sd sw x (lab st hs)
  | 0, st, x, m, hm, e, _, ho, hs => by obtain rfl : m = st := e; exact ho
  | n + 1, st, x, m, hm, e, hw, ho, hs => by
    have hst : st < N := by omega
    rw [ftsChainM, within_bind, within_hQuery] at hw
    rw [ftsChainM, evalWithAnswerFn_bind] at ho
    have a := chain_back hn sites lab h1 h2 h3 h4 h5 h6 n (st + 1) _ m hm (by omega) hw.2 ho hst
    rw [h1 st hst] at a
    refine input_ok hn (h5 st hst) (h6 st hst) (h2 st hst) (by rw [h3]; exact hw.1) ?_
    rw [h3, h4]; exact a.1

theorem edge_back (hn : ¬ FtsStrike h v sd sw Q pos) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i : Fin (2 ^ (d.val + 1)))
    {n st : Nat} {x : Node} (e : cap r.val d.val = st + n) (hw : Within h Q (ftsChainM pos.val r.val ow.val d.val i.val st n x))
    (ho : Ok v sd sw (evalWithAnswerFn h (ftsChainM pos.val r.val ow.val d.val i.val st n x)) (edgeEnd pos r ow d i)) :
    Ok v sd sw x (edgeLabel pos r ow d i st (by omega)) := by
  refine chain_back hn (N := cap r.val d.val) (fun k hk => .bgsEdge pos r ow d i ⟨k, hk⟩) (edgeLabel pos r ow d i) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun k hk a => siteRed_edge ..) (fun _ _ => rfl) (fun _ _ => rfl) n st x _ le_rfl e hw ?_ _
  rwa [edgeLabel_pos _ _ _ _ _ _ _ (cap_pos r.isLt d.isLt)]

theorem guard_back (hn : ¬ FtsStrike h v sd sw Q pos) (ow : Fin 512) (x : Fin 4) {n st : Nat} {y : Node} (e : 19 = st + n)
    (hw : Within h Q (ftsChainM pos.val 14 ow.val 2 x.val st n y))
    (ho : Ok v sd sw (evalWithAnswerFn h (ftsChainM pos.val 14 ow.val 2 x.val st n y)) (guardLabel pos ow x 19 le_rfl)) :
    Ok v sd sw y (guardLabel pos ow x st (by omega)) :=
  chain_back hn (N := 19) (fun k hk => .bgsGuard pos ow x ⟨k, hk⟩) (guardLabel pos ow x) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => siteRed_guard ..) (fun _ _ => rfl) (fun _ _ => rfl) n st y _ le_rfl e hw ho _

/-! ### One owner -/

/-- The children of `idx / 2` in their order are `idx` and its neighbour. -/
theorem order_back {f : Nat → Node → Prop} {idx : Nat} {a b : Node} (h0 : f (2 * (idx / 2)) (order idx a b).1)
    (h1 : f (2 * (idx / 2) + 1) (order idx a b).2) : f idx a ∧ f (idx ^^^ 1) b := by
  unfold order at h0 h1
  rw [xor_one_eq]
  split_ifs at h0 h1 ⊢ with e
  · rw [show 2 * (idx / 2) = idx by omega] at h0 h1; exact ⟨h0, h1⟩
  · rw [show 2 * (idx / 2) + 1 = idx by omega] at h1; rw [show 2 * (idx / 2) = idx - 1 by omega] at h0; exact ⟨h1, h0⟩

/-- Result of one owner: its root in round 0, else the two chain ends on top. -/
def TopOk (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (t : Node × Node) : Prop :=
  (∀ hr : r.val = 0, Ok v sd sw t.1 (.inr (.bgsNode pos r ow ⟨0, roundL_pos _⟩ ⟨0, Nat.one_pos⟩ (.inl hr)))) ∧
  (r.val ≠ 0 → Ok v sd sw t.1 (edgeEnd pos r ow ⟨0, roundL_pos _⟩ ⟨0, Nat.two_pos⟩) ∧
    Ok v sd sw t.2 (edgeEnd pos r ow ⟨0, roundL_pos _⟩ ⟨1, Nat.one_lt_two⟩))

/-- Chain end `i` of level `d`. -/
def EndOk (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (pos : PosN) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val))
    (i : Nat) (x : Node) : Prop := ∃ hi : i < 2 ^ (d.val + 1), Ok v sd sw x (edgeEnd pos r ow d ⟨i, hi⟩)

theorem node_back (hn : ¬ FtsStrike h v sd sw Q pos) (r : Fin 15) (ow : OwnerN pos.val r.val) (d : Fin (roundL r.val)) (i : Fin (2 ^ d.val))
    (hr : r.val = 0 ∨ d.val ≠ 0) {x y : Node} (hw : Within h Q (ftsNodeM pos.val r.val ow.val d.val i.val x y))
    (ho : evalWithAnswerFn h (ftsNodeM pos.val r.val ow.val d.val i.val x y) = labelNode v (.inr (.bgsNode pos r ow d i hr))) :
    EndOk v sd sw pos r ow d (2 * i.val) x ∧ EndOk v sd sw pos r ow d (2 * i.val + 1) y := by
  rw [ftsNodeM, within_bind] at hw
  have e : siteRed (.bgsNode pos r ow d i hr) (evalWithAnswerFn h (repHashM (siteExtra (.bgsNode pos r ow d i hr))
      (siteQuery (.bgsNode pos r ow d i hr) [x, y]) (siteRepQuery (.bgsNode pos r ow d i hr)))) = labelNode v (.inr (.bgsNode pos r ow d i hr)) := by
    rw [← ho, ftsNodeM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    change (if r.val = 0 ∧ d.val = 0 then merkleNodeOf (bgsNodeExtra pos.val r.val d.val) else chainNodeOf) _ = _
    split_ifs <;> rfl
  obtain ⟨a, b⟩ := pair_ok_rep hn (s := .bgsNode pos r ow d i hr) rfl rfl hw.1 e
  exact ⟨⟨_, a⟩, ⟨_, b⟩⟩

/-- **One owner read backwards**, from level 0 to level `d`. -/
theorem climb_back (hn : ¬ FtsStrike h v sd sw Q pos) (r : Fin 15) (ow : OwnerN pos.val r.val) (ds : List Nat) (eds : Nat → Node)
    (hds : ∀ d, ds.getD d 0 ≤ cap r.val d) : ∀ d (hd : d < roundL r.val) idx (hi : idx < 2 ^ (d + 1)) cur,
      Within h Q (ftsVerifyClimbM pos.val r.val ow.val ds eds (d + 1) idx cur) →
      TopOk v sd sw pos r ow (evalWithAnswerFn h (ftsVerifyClimbM pos.val r.val ow.val ds eds (d + 1) idx cur)) →
      Ok v sd sw cur (edgeLabel pos r ow ⟨d, hd⟩ ⟨idx, hi⟩ 0 (Nat.zero_le _)) ∧
      ∀ d' (hd' : d' < roundL r.val), d' ≤ d → ∀ j (hj : j < 2 ^ (d' + 1)), idx / 2 ^ (d - d') ^^^ 1 = j →
        Ok v sd sw (eds d') (edgeLabel pos r ow ⟨d', hd'⟩ ⟨j, hj⟩ (cap r.val d' - ds.getD d' 0) (Nat.sub_le _ _)) := by
  intro d
  induction d with
  | zero =>
    intro hd idx hi cur hw ho
    rw [ftsVerifyClimbM] at hw ho
    simp only [within_bind, evalWithAnswerFn_bind] at hw ho
    obtain ⟨hwa, hwb, hw⟩ := hw
    set a := evalWithAnswerFn h (ftsChainM pos.val r.val ow.val 0 idx 0 (cap r.val 0) cur) with ha
    set b := evalWithAnswerFn h (ftsChainM pos.val r.val ow.val 0 (idx ^^^ 1) (cap r.val 0 - ds.getD 0 0) (ds.getD 0 0) (eds 0)) with hb
    have key : EndOk v sd sw pos r ow ⟨0, hd⟩ (2 * (idx / 2)) (order idx a b).1 ∧ EndOk v sd sw pos r ow ⟨0, hd⟩ (2 * (idx / 2) + 1) (order idx a b).2 := by
      have h0 : idx / 2 = 0 := by omega
      by_cases h0r : r.val = 0
      · rw [if_neg (by omega), within_bind] at hw
        rw [if_neg (by omega), evalWithAnswerFn_bind] at ho
        have := (ho.1 h0r).1
        rw [ftsVerifyClimbM, evalWithAnswerFn_pure] at this
        have hw1 := hw.1
        rw [h0] at this hw1 ⊢
        exact node_back hn r ow ⟨0, hd⟩ ⟨0, Nat.one_pos⟩ (.inl h0r) hw1 this
      · rw [if_pos ⟨h0r, trivial⟩] at ho
        rw [h0]
        obtain ⟨x, y⟩ := ho.2 h0r
        exact ⟨⟨_, x⟩, ⟨_, y⟩⟩
    obtain ⟨⟨h1, k1⟩, ⟨h2, k2⟩⟩ := order_back (f := EndOk v sd sw pos r ow ⟨0, hd⟩) key.1 key.2
    refine ⟨edge_back hn r ow ⟨0, hd⟩ ⟨idx, hi⟩ (Nat.zero_add _).symm hwa k1, fun d' hd' hle j hj e => ?_⟩
    obtain rfl : d' = 0 := by omega
    rw [Nat.sub_self, pow_zero, Nat.div_one] at e
    subst e
    exact edge_back hn r ow ⟨0, hd⟩ ⟨idx ^^^ 1, hj⟩ (Nat.sub_add_cancel (hds 0)).symm hwb k2
  | succ d ih =>
    intro hd idx hi cur hw ho
    rw [ftsVerifyClimbM] at hw ho
    simp only [within_bind, evalWithAnswerFn_bind] at hw ho
    obtain ⟨hwa, hwb, hw⟩ := hw
    set a := evalWithAnswerFn h (ftsChainM pos.val r.val ow.val (d + 1) idx 0 (cap r.val (d + 1)) cur) with ha
    set b := evalWithAnswerFn h (ftsChainM pos.val r.val ow.val (d + 1) (idx ^^^ 1) (cap r.val (d + 1) - ds.getD (d + 1) 0) (ds.getD (d + 1) 0) (eds (d + 1))) with hb
    rw [if_neg (by omega), within_bind] at hw
    rw [if_neg (by omega), evalWithAnswerFn_bind] at ho
    have hi2 : idx / 2 < 2 ^ (d + 1) := by rw [pow_succ] at hi; omega
    obtain ⟨hnd, hrest⟩ := ih (by omega) (idx / 2) hi2 _ hw.2 ho
    have e0 : edgeLabel pos r ow ⟨d, by omega⟩ ⟨idx / 2, hi2⟩ 0 (Nat.zero_le _) = .inr (.bgsNode pos r ow ⟨d + 1, hd⟩ ⟨idx / 2, hi2⟩ (.inr (Nat.succ_ne_zero _))) := by
      unfold edgeLabel; exact dif_neg (by dsimp only; omega)
    rw [e0] at hnd
    have key := node_back hn r ow ⟨d + 1, hd⟩ ⟨idx / 2, hi2⟩ (.inr (Nat.succ_ne_zero _)) hw.1 hnd.1
    obtain ⟨⟨h1, k1⟩, ⟨h2, k2⟩⟩ := order_back (f := EndOk v sd sw pos r ow ⟨d + 1, hd⟩) key.1 key.2
    refine ⟨edge_back hn r ow ⟨d + 1, hd⟩ ⟨idx, hi⟩ (Nat.zero_add _).symm hwa k1, fun d' hd' hle j hj e => ?_⟩
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rw [Nat.sub_self, pow_zero, Nat.div_one] at e
      subst e
      exact edge_back hn r ow ⟨d + 1, hd⟩ ⟨idx ^^^ 1, hj⟩ (Nat.sub_add_cancel (hds _)).symm hwb k2
    · refine hrest d' hd' (by omega) j hj ?_
      rw [← e, show d + 1 - d' = d - d' + 1 by omega, pow_succ', Nat.div_div_eq_div_mul]

/-- **One whole owner read backwards**: its leaf `lf` and the sent value of every level. -/
theorem owner_back (hn : ¬ FtsStrike h v sd sw Q pos) (r : Fin 15) (ow : OwnerN pos.val r.val) (ds : List Nat) (eds : Nat → Node)
    (hds : ∀ d, ds.getD d 0 ≤ cap r.val d) {lf : Nat} (hlf : lf < 2 ^ roundL r.val) {cur : Node}
    (hw : Within h Q (ftsVerifyClimbM pos.val r.val ow.val ds eds (roundL r.val) lf cur))
    (ho : TopOk v sd sw pos r ow (evalWithAnswerFn h (ftsVerifyClimbM pos.val r.val ow.val ds eds (roundL r.val) lf cur))) :
    (∀ hi, Ok v sd sw cur (edgeLabel pos r ow ⟨roundL r.val - 1, Nat.sub_lt (roundL_pos _) Nat.one_pos⟩ ⟨lf, hi⟩ 0 (Nat.zero_le _))) ∧
    ∀ d : Fin (roundL r.val), Ok v sd sw (eds d.val) (edgeLabel pos r ow d ⟨lf / 2 ^ (roundL r.val - 1 - d.val) ^^^ 1, sib_lt d.isLt hlf⟩
      (cap r.val d.val - ds.getD d.val 0) (Nat.sub_le _ _)) := by
  have hL := roundL_pos r.val
  have e : roundL r.val - 1 + 1 = roundL r.val := Nat.sub_add_cancel hL
  obtain ⟨a, b⟩ := climb_back hn r ow ds eds hds (roundL r.val - 1) (by omega) lf (by rwa [e]) cur (by rwa [e]) (by rwa [e])
  exact ⟨fun _ => a, fun d => b d.val d.isLt (by have := d.isLt; omega) _ _ rfl⟩

/-! ### The tree over the round-0 owners -/

/-- Node `i` at height `k` is `x`, with or without being disclosed. -/
def OwnEq (v : CircuitVals) (pos : PosN) (k i : Nat) (x : Node) : Prop := ∃ hk hi, x = labelNode v (.inr (ownerNode pos k i hk hi))
def OwnOk (v : CircuitVals) (sd : List GoodDigest) (sw : Words) (pos : PosN) (k i : Nat) (x : Node) : Prop :=
  ∃ hk hi, Ok v sd sw x (.inr (ownerNode pos k i hk hi))

/-- **The owner tree read backwards.** The top value need not be disclosed: the call that makes it shows it. -/
theorem tree_back (hn : ¬ FtsStrike h v sd sw Q pos) (sib : Nat → Node) : ∀ n k idx cur, Within h Q (ftsVerifyTreeM pos.val sib n k idx cur) →
    OwnEq v pos (k + n) (idx / 2 ^ n) (evalWithAnswerFn h (ftsVerifyTreeM pos.val sib n k idx cur)) →
    OwnEq v pos k idx cur ∧ (0 < n → OwnOk v sd sw pos k idx cur) ∧ ∀ j < n, OwnOk v sd sw pos (k + j) (idx / 2 ^ j ^^^ 1) (sib (k + j)) := by
  intro n
  induction n with
  | zero =>
    intro k idx cur _ ho
    rw [pow_zero, Nat.div_one] at ho
    exact ⟨ho, fun h => absurd h (lt_irrefl 0), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro k idx cur hw ho
    rw [ftsVerifyTreeM, within_bind] at hw
    rw [ftsVerifyTreeM, evalWithAnswerFn_bind] at ho
    obtain ⟨⟨hk, hi, e⟩, _, hrest⟩ := ih (k + 1) (idx / 2) _ hw.2 (by
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + n = k + (n + 1) by omega]; exact ho)
    have hw1 := hw.1
    rw [ftsMerkleM, within_bind] at hw1
    rw [ftsMerkleM, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at e
    obtain ⟨a, b⟩ := pair_ok_rep (pos := pos) hn (s := ownerNode pos (k + 1) (idx / 2) hk hi) rfl rfl hw1.1 e
    obtain ⟨ka, kb⟩ := order_back (f := OwnOk v sd sw pos k) ⟨_, _, a⟩ ⟨_, _, b⟩
    refine ⟨?_, fun _ => ka, fun j hj => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := ka; exact ⟨h1, h2, h3.1⟩
    · rcases j with _ | j
      · rw [pow_zero, Nat.div_one]; exact kb
      · have := hrest j (by omega)
        rwa [Nat.div_div_eq_div_mul, ← pow_succ', show k + 1 + j = k + (j + 1) by omega] at this

end

/-! ### Rounds -/

section
variable {h : Hash} {v : CircuitVals} {sd : List GoodDigest} {sw : Words} {Q : Query → Prop}

/-- Leaf node of round `r`, from the guard (last round) or the top pair `t` of the next round. -/
def ftsLeafNodeM (g : GoodDigest) (p : ParsedSig) (r : Nat) (t : Node × Node) : OracleComp HashSpec Node :=
  if r = 14 then ftsChainM g.pos.nat 14 (g.owner 14) 2 (g.ch.leaf r) (cap 14 2 - (g.ch.digits r).getD 2 0) ((g.ch.digits r).getD 2 0) p.guard
  else hQuery (wireBgsMerge g.pos.nat r (g.owner r) (g.ch.leaf r) t.1 t.2) >>= fun ans => pure (chainNodeOf ans)

theorem ftsVerifyRoundsM_succ (g : GoodDigest) (p : ParsedSig) (r : Nat) (t : Node × Node) : ftsVerifyRoundsM g p (r + 1) t =
    (ftsLeafNodeM g p r t >>= fun nd => ftsVerifyClimbM g.pos.nat r (g.owner r) (g.ch.digits r) (fun d => p.chainLike (1 + ftsEdgeOff r + d))
      (roundL r) (g.ch.leaf r) nd >>= fun t' => ftsVerifyRoundsM g p r t') := by
  rw [ftsVerifyRoundsM, ftsLeafNodeM]; dsimp only; split_ifs <;> rfl

/-- **The rounds read backwards**, from the root of round 0 to the guard. -/
theorem rounds_back (g : GoodDigest) (p : ParsedSig) (hn : ¬ FtsStrike h v sd sw Q (posFin g.pos)) : ∀ n ≤ 15, ∀ t,
    Within h Q (ftsVerifyRoundsM g p n t) →
    TopOk v sd sw (posFin g.pos) 0 ⟨g.owner 0, gd_owner_lt g (by decide)⟩ (evalWithAnswerFn h (ftsVerifyRoundsM g p n t)) →
    (∀ hn : n < 15, TopOk v sd sw (posFin g.pos) ⟨n, hn⟩ ⟨g.owner n, gd_owner_lt g hn⟩ t) ∧ (n = 15 → Ok v sd sw p.guard (needGuard g)) ∧
      ∀ r : Fin 15, r.val < n → ∀ d, Ok v sd sw (p.chainLike (1 + ftsEdgeOff r.val + d.val)) (needEdge g r d) := by
  intro n
  induction n with
  | zero => intro _ t _ ho; exact ⟨fun _ => ho, fun h => absurd h (by decide), fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro hr t hw ho
    have hr' : r < 15 := hr
    rw [ftsVerifyRoundsM_succ, within_bind, within_bind] at hw
    rw [ftsVerifyRoundsM_succ, evalWithAnswerFn_bind, evalWithAnswerFn_bind] at ho
    obtain ⟨hwn, hwc, hwr⟩ := hw
    obtain ⟨htop, _, hed⟩ := ih (by omega) _ hwr ho
    have hlf := choice_leaf_lt g.ch hr'
    obtain ⟨hleaf, hlev⟩ := owner_back hn ⟨r, hr'⟩ ⟨g.owner r, gd_owner_lt g hr'⟩ (g.ch.digits r) _ (digit_le g.ch hr') hlf hwc (htop hr')
    have hlf' : g.ch.leaf r < 2 ^ (roundL r - 1 + 1) := by rw [Nat.sub_add_cancel (roundL_pos r)]; exact hlf
    have hleaf := hleaf hlf'
    unfold edgeLabel at hleaf
    rw [dif_pos (Nat.sub_add_cancel (roundL_pos r))] at hleaf
    refine ⟨fun h15 => ?_, fun h15 => ?_, fun r' hr1 d => ?_⟩
    · have h14 : ¬ r = 14 := by omega
      rw [dif_neg h14] at hleaf
      rw [ftsLeafNodeM, if_neg h14] at hwn hleaf
      rw [within_bind, within_hQuery] at hwn
      rw [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery, evalWithAnswerFn_pure] at hleaf
      obtain ⟨a, b⟩ := pair_ok hn (s := .bgsMerge (posFin g.pos) ⟨r, by omega⟩ ⟨g.owner r, gd_owner_lt g hr'⟩ ⟨g.ch.leaf r, hlf⟩) rfl rfl rfl hwn.1 hleaf.1
      have eo : child r (g.owner r) (g.ch.leaf r) = g.owner (r + 1) := (owner_succ _ _ hr').symm
      refine ⟨fun h0 => absurd h0 (Nat.succ_ne_zero r), fun _ => ?_⟩
      have key : ∀ o ho ho', o = g.owner (r + 1) → ∀ b x, Ok v sd sw x (edgeEnd (posFin g.pos) ⟨r + 1, h15⟩ ⟨o, ho⟩ ⟨0, roundL_pos _⟩ b) →
          Ok v sd sw x (edgeEnd (posFin g.pos) ⟨r + 1, h15⟩ ⟨g.owner (r + 1), ho'⟩ ⟨0, roundL_pos _⟩ b) := by
        rintro o ho ho' rfl b x hx; exact hx
      exact ⟨key _ _ _ eo _ _ a, key _ _ _ eo _ _ b⟩
    · obtain rfl : r = 14 := by omega
      rw [dif_pos rfl] at hleaf
      rw [ftsLeafNodeM, if_pos rfl] at hwn hleaf
      have hd : (g.ch.digits 14).getD 2 0 ≤ 19 := digit_le g.ch hr' 2
      exact guard_back hn ⟨g.owner 14, gd_owner_last g⟩ ⟨g.ch.leaf 14, hlf⟩ (Nat.sub_add_cancel hd).symm hwn hleaf
    · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hr1) with e | hlt
      · obtain ⟨r', hr2⟩ := r'
        obtain rfl : r' = r := e
        exact hlev d
      · exact hed r' hlt d

theorem ftsVerifyM_eq (g : GoodDigest) (p : ParsedSig) : ftsVerifyM g p = (ftsVerifyRoundsM g p 15 0 >>= fun t =>
    ftsVerifyTreeM g.pos.nat (ftsSib g.pos p) (g.pos.uLog - 1) 0 (g.owner 0) t.1 >>= fun nd =>
      pure (order (g.owner 0 / 2 ^ (g.pos.uLog - 1)) nd (ftsSib g.pos p (g.pos.uLog - 1)))) := rfl

/-- The root of a round-0 owner, as a result of the rounds. -/
theorem topOk_zero {pos : PosN} {o : Nat} (ho : o < nOwners (posU pos.val) (0 : Fin 15).val) {t : Node × Node} (h : OwnOk v sd sw pos 0 o t.1) :
    TopOk v sd sw pos 0 ⟨o, ho⟩ t := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨fun _ => h, fun h0 => absurd rfl h0⟩

theorem ownEq_iff {pos : PosN} {k i : Nat} {x : Node} (hk : k ≤ posULog pos.val - 1) (hi : i < 2 ^ (posULog pos.val - k)) :
    OwnEq v pos k i x ↔ x = ownerVal v pos k i := by
  unfold ownerVal; rw [dif_pos ⟨hk, hi⟩]; exact ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨hk, hi, e⟩⟩

/-- The whole few-time verifier read backwards. -/
theorem fts_back (g : GoodDigest) (p : ParsedSig) (hn : ¬ FtsStrike h v sd sw Q (posFin g.pos)) (hw : Within h Q (ftsVerifyM g p))
    (ho : evalWithAnswerFn h (ftsVerifyM g p) = msgPair v (wotsLeafAt 0 g.pos)) :
    Ok v sd sw p.guard (needGuard g) ∧ (∀ r d, Ok v sd sw (p.chainLike (1 + ftsEdgeOff r.val + d.val)) (needEdge g r d)) ∧
      ∀ j < g.pos.uLog, OwnEq v (posFin g.pos) j (g.owner 0 / 2 ^ j ^^^ 1) (ftsSib g.pos p j) := by
  have eL : posULog (posFin g.pos).val = g.pos.uLog := posULog_nat g.pos
  have h4 := posULog_ge (posFin g.pos).val
  have hlt := gd_owner_zero g
  rw [ftsVerifyM_eq, within_bind, within_bind] at hw
  rw [ftsVerifyM_eq, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure, msgPair_zero] at ho
  obtain ⟨hw1, hw2, _⟩ := hw
  generalize ht : evalWithAnswerFn h (ftsVerifyRoundsM g p 15 0) = t at hw2 ho
  rw [← eL] at ho hw2 ⊢
  generalize hL : posULog (posFin g.pos).val = L at ho hw2 hlt h4
  have hq2 : g.owner 0 / 2 ^ (L - 1) / 2 = 0 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]; exact Nat.div_eq_of_lt hlt
  have hpw : 2 ^ (L - (L - 1)) = 2 := by rw [show L - (L - 1) = 1 by omega]; rfl
  obtain ⟨ka, kb⟩ := order_back (f := OwnEq v (posFin g.pos) (L - 1)) (idx := g.owner 0 / 2 ^ (L - 1))
    ((ownEq_iff (by rw [hL]) (by rw [hL, hpw, hq2]; decide)).2 (by rw [hq2, Nat.mul_zero]; exact congrArg Prod.fst ho))
    ((ownEq_iff (by rw [hL]) (by rw [hL, hpw, hq2]; decide)).2 (by rw [hq2, Nat.mul_zero, Nat.zero_add]; exact congrArg Prod.snd ho))
  obtain ⟨_, t1, t2⟩ := tree_back (pos := posFin g.pos) hn (ftsSib g.pos p) (L - 1) 0 (g.owner 0) _ hw2 (by rw [Nat.zero_add]; exact ka)
  have t1 := t1 (by omega)
  rw [← ht] at t1
  obtain ⟨_, hg, he⟩ := rounds_back g p hn 15 le_rfl 0 hw1 (topOk_zero _ t1)
  refine ⟨hg rfl, fun r d => he r r.isLt d, fun j hj => ?_⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with rfl | hlt
  · exact kb
  · have t2 := t2 j hlt
    rw [Nat.zero_add] at t2
    obtain ⟨h1, h2, h3⟩ := t2
    exact ⟨h1, h2, h3.1⟩

/-- **Few-time extraction.** If the verifier's few-time part ends in the honest top pair, then one of its calls is a strike at a few-time site
of this position; or the signed digests cover `g`, and guard value, edges and path are the honest ones. -/
theorem ftsVerify_extract (g : GoodDigest) (p : ParsedSig) (ho : evalWithAnswerFn h (ftsVerifyM g p) = msgPair v (wotsLeafAt 0 g.pos)) :
    FtsStrike h v sd sw (· ∈ asked h (ftsVerifyM g p)) (posFin g.pos) ∨
    covL sd g ∧ p.guard = labelNode v (needGuard g) ∧ (∀ r d, p.chainLike (1 + ftsEdgeOff r.val + d.val) = labelNode v (needEdge g r d)) ∧
      ∀ j < g.pos.uLog, OwnEq v (posFin g.pos) j (g.owner 0 / 2 ^ j ^^^ 1) (ftsSib g.pos p j) := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  obtain ⟨hg, he, hp⟩ := fts_back g p hn (fun _ hq => hq) ho
  exact ⟨covL_of_disclosed g (fun r d => (he r d).2) hg.2, hg.1, fun r d => (he r d).1, hp⟩

end

end ShrincsGolfCandidate.S2795.Red
