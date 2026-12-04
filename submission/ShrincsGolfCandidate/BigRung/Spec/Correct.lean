/-
SPEC-B: functional correctness (`CorrectGivenSearches` of the skeleton): under every hash function, if
every search of the secret key succeeds, key generation returns a public key, signing returns a signature
and verification accepts it.

Generic part: the verifier recomputes what the signer built. A chain walked from its recorded value
reaches the chain end (`chain_record`); a one-time key's ends, hence its public key, are recomputed from
the one-time signature (`otsKey_verify`); a child's group-chain ends from the child signature
(`groupsFromSig_correct`); a Merkle root from a leaf and its path (`climb_climbAll`, `tree_climb`).
-/
import ShrincsGolfCandidate.BigRung.Spec.Counts
import Mathlib.Data.Nat.Bitwise

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf OracleComp OracleSpec

theorem getD_map_range {α : Type} (f : ℕ → α) (n k : ℕ) (d : α) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

section Generic

variable (hash : Hash)

/-! ### Chains -/

/-- The value a chain records with `some y`. -/
def chainRec (ws wc c : ℕ) (sk : SecretKey) (w y : ℕ) : BitVec 129 :=
  eval hash (walk wc c 0 (eval hash (chainStart ws c sk)) (w - 1 - y))

theorem chain_record (ws wc c : ℕ) (sk : SecretKey) (w y : ℕ) (hy : y ≤ w - 1) :
    (eval hash (chain ws wc c sk w (some y))).2 = some (chainRec hash ws wc c sk w y) ∧
      eval hash (walk wc c (w - 1 - y) (chainRec hash ws wc c sk w y) y) =
        (eval hash (chain ws wc c sk w none)).1 := by
  refine ⟨by simp [chain, chainRec], ?_⟩
  simp only [chain, eval_bind, eval_pure, chainRec]
  have := eval_walk_add hash wc c (w - 1 - y) y 0 (eval hash (chainStart ws c sk))
  rw [Nat.zero_add, show w - 1 - y + y = w - 1 by omega] at this
  rw [← this]

theorem chain_none_snd (ws wc c : ℕ) (sk : SecretKey) (w : ℕ) :
    (eval hash (chain ws wc c sk w none)).2 = none := by
  simp [chain]

theorem filterMap_snd_map_some {α β : Type} (l : List α) (f : α → β × Option β) (g : α → β)
    (h : ∀ x ∈ l, (f x).2 = some (g x)) : (l.map f).filterMap Prod.snd = l.map g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filterMap_cons, h x (List.mem_cons_self ..)]
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem filterMap_snd_map_none {α β : Type} (l : List α) (f : α → β × Option β)
    (h : ∀ x ∈ l, (f x).2 = none) : (l.map f).filterMap Prod.snd = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filterMap_cons, h x (List.mem_cons_self ..)]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

/-! ### One-time keys -/

/-- The one-time signature recorded by key `q` of layer `i` for digits `x`. -/
theorem otsKey_record (L : LayerP) (sk : SecretKey) (i q : ℕ) (x : List ℕ) (hx : DigitsOk L x) :
    (eval hash (otsKey L sk i q (some x))).2 = (List.range L.l).map fun c =>
      chainRec hash (wordAH 1 i 0 q) (wordAH 2 i 0 q) c sk (L.radix c) (x.getD c 0) := by
  simp only [otsKey, eval_bind, eval_pure, eval_mapM]
  apply filterMap_snd_map_some
  intro c hc
  simp only [Option.map_some]
  exact (chain_record hash _ _ _ _ _ _ (hx c (List.mem_range.mp hc))).1

/-- The verifier's chain walks on a one-time signature give the honest chain ends. -/
theorem otsKey_verify (L : LayerP) (sk : SecretKey) (i q : ℕ) (x : List ℕ) (hx : DigitsOk L x) :
    ((List.range L.l).map fun c => eval hash (walk (wordAH 2 i 0 q) c (L.radix c - 1 - x.getD c 0)
      (((eval hash (otsKey L sk i q (some x))).2).getD c 0) (x.getD c 0))) =
      (List.range L.l).map fun c =>
        (eval hash (chain (wordAH 1 i 0 q) (wordAH 2 i 0 q) c sk (L.radix c) none)).1 := by
  rw [otsKey_record hash L sk i q x hx]
  apply List.map_congr_left
  intro c hc
  have hc' := List.mem_range.mp hc
  rw [getD_map_range _ _ _ _ hc']
  exact (chain_record hash _ _ _ _ _ _ (hx c hc')).2

theorem otsKey_fst_none (L : LayerP) (sk : SecretKey) (i q : ℕ) :
    (eval hash (otsKey L sk i q none)).1 = T128 (hash (packQuery (wordAH 3 i 0 q)
      ((List.range L.l).map fun c =>
        (eval hash (chain (wordAH 1 i 0 q) (wordAH 2 i 0 q) c sk (L.radix c) none)).1))) := by
  simp [otsKey, List.map_map, Function.comp_def]

/-! ### Merkle paths -/

theorem eval_levelUp_getD (word : ℕ → ℕ) (level : List (BitVec 128)) (y : ℕ) (hy : y < level.length / 2) :
    (eval hash (levelUp word level)).getD y 0 =
      T128 (hash (nodeQuery (word y) (level.getD (2 * y) 0) (level.getD (2 * y + 1) 0))) := by
  simp only [levelUp, eval_mapM, eval_bind, eval_ask, eval_pure]
  rw [getD_map_range _ _ _ _ hy]

theorem eval_climbAll_succ (word : ℕ → ℕ → ℕ) (e n : ℕ) (level : List (BitVec 128)) :
    eval hash (climbAll word e (n + 1) level) =
      level :: eval hash (climbAll word (e + 1) n (eval hash (levelUp (word (e + 1)) level))) := by
  simp [climbAll]

theorem xor_one_cases (x : ℕ) :
    (x % 2 = 1 ∧ x ^^^ 1 = 2 * (x / 2) ∧ x = 2 * (x / 2) + 1) ∨
      (x % 2 = 0 ∧ x ^^^ 1 = 2 * (x / 2) + 1 ∧ x = 2 * (x / 2)) := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · right
    refine ⟨h, ?_, by omega⟩
    rw [Nat.xor_one_of_even (Nat.even_iff.mpr h)]; omega
  · left
    refine ⟨h, ?_, by omega⟩
    rw [Nat.xor_one_of_odd (Nat.odd_iff.mpr h)]; omega

/-- **Climb.** From leaf `sel` of a level of `2^n` nodes and the path read from the levels, the verifier's
climb reaches the top of the levels. -/
theorem climb_climbAll (word nw : ℕ → ℕ → ℕ) (P : ℕ) (path : List (BitVec 128)) :
    ∀ (n e : ℕ) (level : List (BitVec 128)) (sel : ℕ), level.length = 2 ^ n → sel < 2 ^ n →
      (∀ k < n, nw (e + k + 1) (P / 2 ^ (e + k + 1)) = word (e + k + 1) (sel / 2 ^ (k + 1))) →
      (∀ k < n, P / 2 ^ (e + k) % 2 = sel / 2 ^ k % 2) →
      (∀ k < n, path.getD (e + k) 0 =
        ((eval hash (climbAll word e n level)).getD k []).getD ((sel / 2 ^ k) ^^^ 1) 0) →
      eval hash (climb nw P path e (level.getD sel 0) n) =
        ((eval hash (climbAll word e n level)).getD n []).getD 0 0 := by
  intro n
  induction n with
  | zero =>
    intro e level sel _ hsel _ _ _
    have : sel = 0 := by simpa using hsel
    subst this
    simp [climb, climbAll]
  | succ n ih =>
    intro e level sel hlen hsel hw hp hpath
    rw [eval_climbAll_succ]
    simp only [climb, eval_bind, eval_ask]
    have hw0 := hw 0 (by omega)
    have hp0 := hp 0 (by omega)
    have hpath0 := hpath 0 (by omega)
    simp only [Nat.add_zero, Nat.zero_add, pow_zero, Nat.div_one, pow_one] at hw0 hp0 hpath0
    rw [eval_climbAll_succ] at hpath0
    simp only [List.getD_cons_zero] at hpath0
    have hy : sel / 2 < level.length / 2 := by
      rw [hlen, pow_succ]; omega
    have hnode : T128 (hash (if P / 2 ^ e % 2 = 1 then nodeQuery (nw (e + 1) (P / 2 ^ (e + 1)))
        (path.getD e 0) (level.getD sel 0) else nodeQuery (nw (e + 1) (P / 2 ^ (e + 1)))
        (level.getD sel 0) (path.getD e 0))) =
        (eval hash (levelUp (word (e + 1)) level)).getD (sel / 2) 0 := by
      rw [eval_levelUp_getD _ _ _ _ hy, hw0, hp0, hpath0]
      rcases xor_one_cases sel with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · rw [if_pos h1, h2, show level.getD sel 0 = level.getD (2 * (sel / 2) + 1) 0 from
          congrArg (level.getD · 0) h3]
      · rw [if_neg (by omega), h2, show level.getD sel 0 = level.getD (2 * (sel / 2)) 0 from
          congrArg (level.getD · 0) h3]
    rw [hnode]
    simp only [List.getD_cons_succ]
    apply ih
    · rw [eval_levelUp_length, hlen, pow_succ]; omega
    · rw [pow_succ] at hsel; omega
    · intro k hk
      have := hw (k + 1) (by omega)
      rw [show e + (k + 1) + 1 = e + 1 + k + 1 by omega, show sel / 2 ^ (k + 1 + 1) = sel / 2 / 2 ^ (k + 1) by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']] at this
      exact this
    · intro k hk
      have := hp (k + 1) (by omega)
      rw [show e + (k + 1) = e + 1 + k by omega, show sel / 2 ^ (k + 1) = sel / 2 / 2 ^ k by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']] at this
      exact this
    · intro k hk
      have := hpath (k + 1) (by omega)
      rw [eval_climbAll_succ] at this
      simp only [List.getD_cons_succ] at this
      rw [show e + (k + 1) = e + 1 + k by omega, show sel / 2 ^ (k + 1) = sel / 2 / 2 ^ k by
        rw [Nat.div_div_eq_div_mul, ← pow_succ']] at this
      exact this

/-- **Tree climb.** In tree `tau` (height `h`) whose node words come from a global word `nw`, the climb
from leaf `sel` with the recorded path reaches the root. -/
theorem tree_climb (leaf : ℕ → Prog (BitVec 128 × List (BitVec 129))) (h : ℕ) (word nw : ℕ → ℕ → ℕ)
    (tau sel : ℕ) (hsel : sel < 2 ^ h) (hnw : ∀ e y, e ≤ h → nw e (tau * 2 ^ h / 2 ^ e + y) = word e y) :
    eval hash (climb nw (tau * 2 ^ h + sel) (eval hash (tree leaf h word sel)).2.2 0
      (eval hash (leaf sel)).1 h) = (eval hash (tree leaf h word sel)).1 := by
  simp only [tree, eval_bind, eval_pure, eval_mapM]
  have hl : (eval hash (leaf sel)).1 = (((List.range (2 ^ h)).map fun y => eval hash (leaf y)).map
      Prod.fst).getD sel 0 := by
    rw [List.map_map, getD_map_range _ _ _ _ hsel]; rfl
  rw [hl]
  have hdvd : ∀ k, k ≤ h → 2 ^ k ∣ tau * 2 ^ h := fun k hk =>
    Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 hk) _
  apply climb_climbAll
  · simp
  · exact hsel
  · intro k hk
    rw [Nat.zero_add, Nat.add_div_of_dvd_right (hdvd _ (by omega)), hnw _ _ (by omega)]
  · intro k hk
    rw [Nat.zero_add, Nat.add_div_of_dvd_right (hdvd _ (by omega))]
    have : tau * 2 ^ h / 2 ^ k = tau * 2 ^ (h - k) := by
      rw [Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 (by omega)), Nat.pow_div (by omega) (by norm_num)]
    have h2 : 2 ∣ tau * 2 ^ (h - k) := Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) _
    obtain ⟨z, hz⟩ := h2
    rw [this, hz]; omega
  · intro k hk
    rw [Nat.zero_add, getD_map_range _ _ _ _ hk]

/-! ### Children and forest trees -/

theorem group_none_eval (ch : Cover.Params) (sk : SecretKey) (idx gc g : ℕ) :
    (eval hash (group ch sk idx gc g none)).1 = eval hash (walk (wordAF 9 gc g idx) 0 0
      (T129 (hash (packQuery (wordAF 8 gc g idx) ((List.range ch.s).map fun c =>
        (eval hash (chain (wordAF 6 gc g idx) (wordAF 7 gc g idx) c sk ch.w none)).1)))) (ch.w2 - 1)) := by
  simp [group, groupChain, GroupW.revealedDist, GroupW.hiddenDist, List.map_map, Function.comp_def]

theorem group_revealed_record (ch : Cover.Params) (sk : SecretKey) (idx gc g : ℕ) (a : List ℕ)
    (h : GwOk ch (some (.revealed a))) :
    (eval hash (group ch sk idx gc g (some (.revealed a)))).2 = (List.range ch.s).map fun c =>
      chainRec hash (wordAF 6 gc g idx) (wordAF 7 gc g idx) c sk ch.w (a.getD c 0) := by
  simp only [group, eval_bind, eval_pure, eval_mapM, GroupW.revealedDist, GroupW.hiddenDist, Option.map_some]
  rw [filterMap_snd_map_some _ _ _ fun c hc =>
    (chain_record hash _ _ _ _ _ _ (h c (List.mem_range.mp hc))).1]
  simp [groupChain]

theorem group_revealed_fst (ch : Cover.Params) (sk : SecretKey) (idx gc g : ℕ) (a : List ℕ)
    (h : GwOk ch (some (.revealed a))) :
    (eval hash (group ch sk idx gc g (some (.revealed a)))).1 = (eval hash (group ch sk idx gc g none)).1 :=
  group_fst hash _ _ _ _ _ _ h

theorem group_hidden_record (ch : Cover.Params) (sk : SecretKey) (idx gc g b : ℕ) :
    (eval hash (group ch sk idx gc g (some (.hidden b)))).2 =
      [eval hash (walk (wordAF 9 gc g idx) 0 0
        (T129 (hash (packQuery (wordAF 8 gc g idx) ((List.range ch.s).map fun c =>
          (eval hash (chain (wordAF 6 gc g idx) (wordAF 7 gc g idx) c sk ch.w none)).1)))) (ch.w2 - 1 - b))] := by
  simp only [group, eval_bind, eval_pure, eval_mapM, GroupW.revealedDist, GroupW.hiddenDist, Option.map_none]
  rw [filterMap_snd_map_none _ _ fun c _ => chain_none_snd hash _ _ _ _ _]
  simp [groupChain, List.map_map, Function.comp_def]

/-- The verifier recomputes the group-chain ends of a child from its signature. -/
theorem groupsFromSig_correct (ch : Cover.Params) (sk : SecretKey) (idx gc : ℕ) : ∀ (ws : List GroupW) (g : ℕ),
    (∀ u < ws.length, GwOk ch (some (ws.getD u default))) →
    eval hash (groupsFromSig ch idx gc g ws (((List.range ws.length).map fun u =>
      (eval hash (group ch sk idx gc (g + u) (some (ws.getD u default)))).2).flatten)) =
      (List.range ws.length).map fun u => (eval hash (group ch sk idx gc (g + u) none)).1 := by
  intro ws
  induction ws with
  | nil => intro g _; simp [groupsFromSig]
  | cons e rest ih =>
    intro g hok
    have hrest : ∀ u < rest.length, GwOk ch (some (rest.getD u default)) := fun u hu => by
      simpa using hok (u + 1) (by simp; omega)
    have ih' := ih (g + 1) hrest
    simp only [show ∀ u, g + 1 + u = g + (u + 1) from fun u => by omega] at ih'
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
      List.flatten_cons, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    have h0 := hok 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    cases e with
    | revealed a =>
      rw [group_revealed_record hash _ _ _ _ _ _ h0]
      simp only [groupsFromSig, eval_bind, eval_pure, eval_mapM, eval_ask]
      have hends : ∀ tl : List (BitVec 129), ((List.range ch.s).map fun c => eval hash (walk (wordAF 7 gc g idx) c
          (ch.w - 1 - a.getD c 0)
          ((((List.range ch.s).map fun c => chainRec hash (wordAF 6 gc g idx) (wordAF 7 gc g idx) c sk ch.w
            (a.getD c 0)) ++ tl).getD c 0) (a.getD c 0))) =
          (List.range ch.s).map fun c => (eval hash (chain (wordAF 6 gc g idx) (wordAF 7 gc g idx) c sk ch.w none)).1 := by
        intro tl
        apply List.map_congr_left
        intro c hc
        have hc' := List.mem_range.mp hc
        rw [List.getD_append _ _ _ _ (by simpa using hc'), getD_map_range _ _ _ _ hc']
        exact (chain_record hash _ _ _ _ _ _ (h0 c hc')).2
      rw [hends, List.drop_left' (by simp), ih']
      rw [group_none_eval]
    | hidden b =>
      rw [group_hidden_record]
      simp only [groupsFromSig, eval_bind, eval_pure, List.cons_append, List.headD_cons, List.tail_cons,
        List.nil_append, Nat.succ_eq_add_one]
      rw [ih', group_none_eval]
      congr 1
      have := eval_walk_add hash (wordAF 9 gc g idx) 0 (ch.w2 - 1 - b) b 0 (T129 (hash (packQuery (wordAF 8 gc g idx)
        ((List.range ch.s).map fun c =>
          (eval hash (chain (wordAF 6 gc g idx) (wordAF 7 gc g idx) c sk ch.w none)).1))))
      have hb : b ≤ ch.w2 - 1 := h0
      rw [Nat.zero_add, show ch.w2 - 1 - b + b = ch.w2 - 1 by omega] at this
      rw [this]

/-- The verifier recomputes a child public key from its signature. -/
theorem childFromSig_correct (ch : Cover.Params) (sk : SecretKey) (idx gc : ℕ) (word : List GroupW)
    (hlen : word.length = ch.k) (hok : WordOk ch word) :
    eval hash (childFromSig ch idx gc word (eval hash (childKey ch sk idx gc (some word))).2) =
      (eval hash (childKey ch sk idx gc none)).1 := by
  have hrec : (eval hash (childKey ch sk idx gc (some word))).2 = ((List.range word.length).map fun u =>
      (eval hash (group ch sk idx gc (0 + u) (some (word.getD u default)))).2).flatten := by
    simp [childKey, hlen, List.map_map, Function.comp_def]
  rw [hrec]
  simp only [childFromSig, eval_bind, eval_pure, eval_ask]
  rw [groupsFromSig_correct hash ch sk idx gc word 0 fun u _ => hok u, hlen]
  simp only [childKey, eval_bind, eval_mapM, eval_ask, eval_pure, List.map_map, Function.comp_def,
    Option.map_none]
  congr 4
  funext u
  rw [Nat.zero_add]

theorem tree_record (leaf : ℕ → Prog (BitVec 128 × List (BitVec 129))) (h : ℕ) (word : ℕ → ℕ → ℕ)
    (sel : ℕ) (hsel : sel < 2 ^ h) :
    (eval hash (tree leaf h word sel)).2.1 = (eval hash (leaf sel)).2 := by
  simp only [tree, eval_bind, eval_pure, eval_mapM]
  rw [getD_map_range _ _ _ _ hsel]

/-- The verifier recomputes the root of forest tree `t` from the child signature and path the signer
recorded for child `c`. -/
theorem verifyTree_correct (G : Gen) (sk : SecretKey) (idx t c : ℕ) (word : List GroupW)
    (hc : c < 2 ^ G.a) (hlen : word.length = G.child.k) (hok : WordOk G.child word) :
    eval hash (verifyTree G idx t c word (eval hash (forestTree G sk idx t c (some word))).2) =
      (eval hash (forestTree G sk idx t 0 none)).1 := by
  rw [← forestTree_fst hash G sk idx t c (some word) (fun w hw => by
    simp only [Option.mem_def, Option.some.injEq] at hw; subst hw; exact hok)]
  simp only [verifyTree, eval_bind]
  unfold forestTree
  rw [tree_record _ _ _ _ _ hc]
  simp only [if_pos rfl, if_true]
  rw [childFromSig_correct hash _ _ _ _ _ hlen hok, ← childKey_fst hash _ _ _ _ _ hok]
  have := tree_climb hash (fun c' => childKey G.child sk idx (t * G.n + c') (if c' = c then some word else none))
    G.a (fun e y => fnodeWord idx e (t * G.n / 2 ^ e + y)) (fnodeWord idx) t c hc (fun e y _ => rfl)
  simp only [if_pos rfl] at this
  exact this

/-! ### Hypertree layers -/

/-- The verifier recomputes the root of the tree of key `q` from the one-time signature and the path the
signer recorded. -/
theorem layer_verify (L : LayerP) (sk : SecretKey) (i q : ℕ) (x : List ℕ) (hx : DigitsOk L x) :
    eval hash (climb (onodeWord i) q (eval hash (otsTree L sk i (q / 2 ^ L.h) (q % 2 ^ L.h) (some x))).2.2 0
      (T128 (hash (packQuery (wordAH 3 i 0 q) ((List.range L.l).map fun c =>
        eval hash (walk (wordAH 2 i 0 q) c (L.radix c - 1 - x.getD c 0)
          ((eval hash (otsTree L sk i (q / 2 ^ L.h) (q % 2 ^ L.h) (some x))).2.1.getD c 0) (x.getD c 0))))))
      L.h) = (eval hash (otsTree L sk i (q / 2 ^ L.h) (q % 2 ^ L.h) (some x))).1 := by
  have hsel : q % 2 ^ L.h < 2 ^ L.h := Nat.mod_lt _ (by positivity)
  have hq : q / 2 ^ L.h * 2 ^ L.h + q % 2 ^ L.h = q := Nat.div_add_mod' q _
  unfold otsTree
  rw [tree_record _ _ _ _ _ hsel, if_pos rfl]
  rw [hq, otsKey_verify hash L sk i q x hx, ← otsKey_fst_none, ← otsKey_fst hash L sk i q x hx]
  have := tree_climb hash (fun y => otsKey L sk i (q / 2 ^ L.h * 2 ^ L.h + y)
    (if y = q % 2 ^ L.h then some x else none)) L.h (fun e y => onodeWord i e (q / 2 ^ L.h * 2 ^ L.h / 2 ^ e + y))
    (onodeWord i) (q / 2 ^ L.h) (q % 2 ^ L.h) hsel (fun e y _ => rfl)
  simp only [eq_self_iff_true, if_true, hq] at this
  exact this

theorem otsTree_record_length (L : LayerP) (sk : SecretKey) (i q : ℕ) (x : List ℕ) (hx : DigitsOk L x) :
    (eval hash (otsTree L sk i (q / 2 ^ L.h) (q % 2 ^ L.h) (some x))).2.1.length = L.l ∧
      (eval hash (otsTree L sk i (q / 2 ^ L.h) (q % 2 ^ L.h) (some x))).2.2.length = L.h := by
  have hsel : q % 2 ^ L.h < 2 ^ L.h := Nat.mod_lt _ (by positivity)
  refine ⟨?_, by simp [otsTree, tree]⟩
  unfold otsTree
  rw [tree_record _ _ _ _ _ hsel]
  simp only [eq_self_iff_true, if_true]
  rw [otsKey_record hash L sk i _ x hx]
  simp

/-- The honest message of layer `j` on the path of `idx`. -/
abbrev pathMessage (G : Gen) (sk : SecretKey) (idx j : ℕ) : BitVec 128 :=
  layerMessage G hash sk j (idx / 2 ^ G.off j)

/-- **Layers.** If every layer search on the path succeeds, the signer's layers return their parts, and
the verifier given those parts recomputes the message of the layer above the last one. -/
theorem layers_correct (G : Gen) (sk : SecretKey) (idx : ℕ)
    (hdig : ∀ j a x, j < G.d → decodeDigits (G.layer j) a = some x → DigitsOk (G.layer j) x) :
    ∀ (fuel i : ℕ), i + fuel ≤ G.d →
      (∀ k < fuel, eval hash (search (layerInput (i + k) (idx / 2 ^ G.off (i + k))
        (pathMessage hash G sk idx (i + k))) (decodeDigits (G.layer (i + k))) 0
          (2 ^ (G.layer (i + k)).ctrBits)) ≠ none) →
      ∃ ls, eval hash (layersSign G sk idx i (pathMessage hash G sk idx i) fuel) = some ls ∧
        ls.length = fuel ∧
        (∀ k < fuel, (ls.getD k default).1 < 2 ^ (G.layer (i + k)).ctrBits ∧
          (ls.getD k default).2.1.length = (G.layer (i + k)).l ∧
          (ls.getD k default).2.2.length = (G.layer (i + k)).h) ∧
        ∀ p : SigParts, (∀ k < fuel, p.ctrs.getD (i + k) 0 = (ls.getD k default).1 ∧
            p.lparts.getD (i + k) ([], []) = (ls.getD k default).2) →
          eval hash (verifyLayers G idx p i (pathMessage hash G sk idx i) fuel) =
            some (pathMessage hash G sk idx (i + fuel)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i _ _
    exact ⟨[], by simp [layersSign], rfl, fun k hk => absurd hk (Nat.not_lt_zero _),
      fun p _ => by simp [verifyLayers]⟩
  | succ fuel ih =>
    intro i hi hs
    have hs0 := hs 0 (by omega)
    simp only [Nat.add_zero] at hs0
    rcases search_cases hash (layerInput i (idx / 2 ^ G.off i) (pathMessage hash G sk idx i))
      (decodeDigits (G.layer i)) (fun _ => rfl) (2 ^ (G.layer i).ctrBits) 0 with
      ⟨h1, _, _⟩ | ⟨k, hk, x, h1, h2, _, _⟩
    · exact absurd h1 hs0
    rw [Nat.zero_add] at h1 h2
    have hx : DigitsOk (G.layer i) x := hdig i _ _ (by omega) h2
    set q := idx / 2 ^ G.off i with hqdef
    set r := eval hash (otsTree (G.layer i) sk i (q / 2 ^ (G.layer i).h) (q % 2 ^ (G.layer i).h) (some x))
      with hrdef
    have hroot : r.1 = pathMessage hash G sk idx (i + 1) := by
      rw [hrdef, otsTree_fst _ _ _ _ _ _ _ hx]
      simp only [pathMessage]
      rw [layerMessage_succ, G.off_succ i (by omega), pow_add, ← Nat.div_div_eq_div_mul]
    obtain ⟨ls', hls', hlen', hb', hv'⟩ := ih (i + 1) (by omega) (fun k hk => by
      have := hs (k + 1) (by omega)
      rwa [show i + (k + 1) = i + 1 + k by omega] at this)
    refine ⟨(k, r.2.1, r.2.2) :: ls', ?_, by simp [hlen'], ?_, ?_⟩
    · simp only [layersSign, eval_bind, eval_pure]
      rw [h1]
      simp only [eval_bind, eval_pure]
      rw [← hrdef, hroot, hls']
      rfl
    · intro k' hk'
      rcases k' with _ | k'
      · simp only [List.getD_cons_zero, Nat.add_zero]
        exact ⟨hk, otsTree_record_length hash _ _ _ _ _ hx⟩
      · simp only [List.getD_cons_succ]
        have := hb' k' (by omega)
        rwa [show i + 1 + k' = i + (k' + 1) by omega] at this
    · intro p hp
      have hp0 := hp 0 (by omega)
      simp only [List.getD_cons_zero, Nat.add_zero] at hp0
      simp only [verifyLayers, eval_bind, eval_ask]
      rw [hp0.1, ← hqdef]
      simp only [h2]
      simp only [eval_bind, eval_mapM, eval_ask]
      rw [hp0.2]
      simp only
      rw [layer_verify hash (G.layer i) sk i q x hx, hroot]
      rw [show i + (fuel + 1) = i + 1 + fuel by omega]
      apply hv'
      intro k' hk'
      have := hp (k' + 1) (by omega)
      simp only [List.getD_cons_succ] at this
      rwa [show i + (k' + 1) = i + 1 + k' by omega] at this

/-! ### Forest -/

/-- The verifier recomputes the few-time public key from the forest part of the signature. -/
theorem forest_correct (G : Gen) (sk : SecretKey) (idx : ℕ) (cs : List ℕ) (words : List (List GroupW))
    (hcs : ∀ t < G.kt, cs.getD t 0 < 2 ^ G.a) (hlen : ∀ t < G.kt, (words.getD t []).length = G.child.k)
    (hok : ∀ t, WordOk G.child (words.getD t [])) :
    T128 (hash (rootsQuery (wordAF 12 0 0 idx) ((List.range G.kt).map fun t =>
      eval hash (verifyTree G idx t (cs.getD t 0) (words.getD t [])
        ((eval hash (forest G sk idx cs (some words))).2.getD t ([], [])))))) =
      (eval hash (forest G sk idx cs (some words))).1 := by
  have hpart : ∀ t < G.kt, (eval hash (forest G sk idx cs (some words))).2.getD t ([], []) =
      (eval hash (forestTree G sk idx t (cs.getD t 0) (some (words.getD t [])))).2 := by
    intro t ht
    simp only [forest, eval_bind, eval_pure, eval_mapM, List.map_map, Function.comp_def, Option.map_some]
    rw [getD_map_range _ _ _ _ ht]
  have hmap : ((List.range G.kt).map fun t => eval hash (verifyTree G idx t (cs.getD t 0) (words.getD t [])
      ((eval hash (forest G sk idx cs (some words))).2.getD t ([], [])))) =
      (List.range G.kt).map fun t => (eval hash (forestTree G sk idx t (cs.getD t 0) (some (words.getD t [])))).1 := by
    apply List.map_congr_left
    intro t ht
    have ht' := List.mem_range.mp ht
    rw [hpart t ht', verifyTree_correct hash G sk idx t _ _ (hcs t ht') (hlen t ht') (hok t)]
    exact (forestTree_fst hash G sk idx t _ (some (words.getD t [])) (fun w hw => by
      simp only [Option.mem_def, Option.some.injEq] at hw; subst hw; exact hok t)).symm
  rw [hmap]
  simp only [forest, eval_bind, eval_pure, eval_mapM, eval_ask, List.map_map, Function.comp_def, Option.map_some]

end Generic

/-! ## The frozen set -/


/-- A signature content the layout can hold: counters within their widths, every part of its length. -/
def SigWellFormed (G : Gen) (p : SigParts) : Prop :=
  p.dctr < 2 ^ G.dctrBits ∧ p.ctrs.length = G.d ∧ (∀ i < G.d, p.ctrs.getD i 0 < 2 ^ (G.layer i).ctrBits) ∧
    p.fparts.length = G.kt ∧
    (∀ t < G.kt, (p.fparts.getD t ([], [])).1.length = G.nsig ∧ (p.fparts.getD t ([], [])).2.length = G.a) ∧
    p.lparts.length = G.d ∧
    (∀ i < G.d, (p.lparts.getD i ([], [])).1.length = (G.layer i).l ∧
      (p.lparts.getD i ([], [])).2.length = (G.layer i).h)

/-- The signature codec reads back what it wrote. -/
def SigRoundTrip (G : Gen) : Prop := ∀ p, SigWellFormed G p → decodeSig G (encodeSig G p) = some p

/-! ### The provisional signature codec reads back what it wrote -/

section RoundTrip

theorem slotsNat_lt (S : List ℕ) (hS : ∀ s ∈ S, s < 2 ^ 128) : slotsNat S < 2 ^ (128 * S.length) := by
  induction S with
  | nil => simp [slotsNat]
  | cons s r ih =>
    have h1 := hS s (List.mem_cons_self ..)
    have h2 := ih fun x hx => hS x (List.mem_cons_of_mem _ hx)
    simp only [slotsNat, List.length_cons]
    rw [show 128 * (r.length + 1) = 128 + 128 * r.length by ring, pow_add]
    nlinarith

theorem readSlots_slotsNat (S : List ℕ) (hS : ∀ s ∈ S, s < 2 ^ 128) (T : ℕ) :
    readSlots S.length (slotsNat S + 2 ^ (128 * S.length) * T) = S := by
  induction S with
  | nil => rfl
  | cons s r ih =>
    have h1 := hS s (List.mem_cons_self ..)
    simp only [List.length_cons, readSlots, slotsNat]
    have e : s + 2 ^ 128 * slotsNat r + 2 ^ (128 * (r.length + 1)) * T =
        s + 2 ^ 128 * (slotsNat r + 2 ^ (128 * r.length) * T) := by
      rw [show 128 * (r.length + 1) = 128 + 128 * r.length by ring, pow_add]; ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt h1, Nat.zero_add, ih fun x hx => hS x (List.mem_cons_of_mem _ hx)]

theorem fieldsNat_lt (F : List (ℕ × ℕ)) : fieldsNat F < 2 ^ ((F.map Prod.snd).sum) := by
  induction F with
  | nil => simp [fieldsNat]
  | cons x r ih =>
    obtain ⟨v, w⟩ := x
    simp only [fieldsNat, List.map_cons, List.sum_cons, pow_add]
    have := Nat.mod_lt v (show 0 < 2 ^ w by positivity)
    have h3 : 2 ^ w * (fieldsNat r + 1) ≤ 2 ^ w * 2 ^ (List.map Prod.snd r).sum := Nat.mul_le_mul_left _ ih
    rw [mul_add, mul_one] at h3
    linarith

theorem readFields_fieldsNat (F : List (ℕ × ℕ)) :
    readFields (F.map Prod.snd) (fieldsNat F) = F.map fun x => x.1 % 2 ^ x.2 := by
  induction F with
  | nil => rfl
  | cons x r ih =>
    obtain ⟨v, w⟩ := x
    simp only [List.map_cons, readFields, fieldsNat]
    have hv := Nat.mod_lt v (show 0 < 2 ^ w by positivity)
    rw [Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hv, Nat.zero_add, ih]

theorem lo128_lt (v : BitVec 129) : lo128 v < 2 ^ 128 := Nat.mod_lt _ (by positivity)

theorem hiBit_lt (v : BitVec 129) : hiBit v < 2 := by
  unfold hiBit
  have := v.isLt
  apply Nat.div_lt_of_lt_mul
  calc v.toNat < 2 ^ 129 := this
    _ = 2 ^ 128 * 2 := by norm_num

theorem mkVal_lo_hi (v : BitVec 129) : mkVal (lo128 v) (hiBit v) = v := by
  unfold mkVal lo128 hiBit
  rw [Nat.mod_add_div]
  simp

theorem parseBlocks_correct (ps : List (List (BitVec 129) × List (BitVec 128))) (X Y : List ℕ) :
    parseBlocks (ps.map fun x => (x.1.length, x.2.length))
      ((ps.map fun x => x.1.map lo128 ++ x.2.map BitVec.toNat).flatten ++ X)
      ((ps.map fun x => x.1.map hiBit).flatten ++ Y) = ps := by
  induction ps with
  | nil => rfl
  | cons x r ih =>
    obtain ⟨vs, ns⟩ := x
    simp only [List.map_cons, List.flatten_cons, parseBlocks, List.append_assoc]
    have h1 : (vs.map lo128 ++ (ns.map BitVec.toNat ++
        ((r.map fun x => x.1.map lo128 ++ x.2.map BitVec.toNat).flatten ++ X))).take vs.length = vs.map lo128 :=
      List.take_left' (by simp)
    have h2 : (vs.map hiBit ++ ((r.map fun x => x.1.map hiBit).flatten ++ Y)).take vs.length = vs.map hiBit :=
      List.take_left' (by simp)
    have h3 : (vs.map lo128 ++ (ns.map BitVec.toNat ++
        ((r.map fun x => x.1.map lo128 ++ x.2.map BitVec.toNat).flatten ++ X))).drop vs.length =
        ns.map BitVec.toNat ++ ((r.map fun x => x.1.map lo128 ++ x.2.map BitVec.toNat).flatten ++ X) :=
      List.drop_left' (by simp)
    have h4 : (vs.map hiBit ++ ((r.map fun x => x.1.map hiBit).flatten ++ Y)).drop vs.length =
        (r.map fun x => x.1.map hiBit).flatten ++ Y := List.drop_left' (by simp)
    rw [h1, h2, h3, h4, List.take_left' (by simp), List.drop_left' (by simp), ih]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [List.zipWith_map, mkVal_lo_hi, List.zipWith_self]
      exact List.map_id' vs
    · simp only [List.map_map]
      conv_rhs => rw [← List.map_id ns]
      apply List.map_congr_left
      intro v _
      simp

theorem flatten_map_replicate {α : Type} (xs : List α) (f : α → ℕ) (c : ℕ) :
    (xs.map fun x => List.replicate (f x) c).flatten = List.replicate (xs.map f).sum c := by
  induction xs with
  | nil => rfl
  | cons x r ih => simp only [List.map_cons, List.flatten_cons, List.sum_cons, ih, List.replicate_add]

theorem list_eq_range_getD {α : Type} (l : List α) (d : α) : l = (List.range l.length).map (l.getD · d) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem sum_range_layer (G : Gen) (f : LayerP → ℕ) :
    ((List.range G.d).map fun i => f (G.layer i)).sum = (G.layers.map f).sum := by
  conv_rhs => rw [list_eq_range_getD G.layers default]
  simp [Gen.d, Gen.layer, List.map_map, Function.comp_def]

/-- **Round trip** of the provisional codec, for any parameter set whose declared size holds the layout. -/
theorem roundTrip (G : Gen) (hS : 128 * G.nslots + G.tailBits ≤ 8 * G.S) : SigRoundTrip G := by
  intro p ⟨hd, hcl, hcb, hfl, hfb, hll, hlb⟩
  have hF : p.fparts.map (fun x => (x.1.length, x.2.length)) = List.replicate G.kt (G.nsig, G.a) := by
    apply List.ext_getElem
    · simp [hfl]
    · intro n h1 h2
      simp only [List.length_map] at h1
      have := hfb n (hfl ▸ h1)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
      simp [this.1, this.2]
  have hL : p.lparts.map (fun x => (x.1.length, x.2.length)) = G.layers.map fun L => (L.l, L.h) := by
    apply List.ext_getElem
    · simp [hll, Gen.d]
    · intro n h1 h2
      simp only [List.length_map] at h1
      have := hlb n (hll ▸ h1)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
      have h2' : n < G.layers.length := by simpa using h2
      simp [this.1, this.2, Gen.layer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2']
  -- lengths of the slot blocks
  have hFlen : ((p.fparts.map fun x => x.1.map lo128 ++ x.2.map BitVec.toNat).flatten).length =
      G.kt * (G.nsig + G.a) := by
    have : ((p.fparts.map fun x => x.1.map lo128 ++ x.2.map BitVec.toNat).map List.length) =
        (p.fparts.map (fun x => (x.1.length, x.2.length))).map fun y => y.1 + y.2 := by
      simp [List.map_map, Function.comp_def]
    rw [List.length_flatten, this, hF]
    simp
  have hLlen : ((p.lparts.map fun x => x.1.map lo128 ++ x.2.map BitVec.toNat).flatten).length =
      (G.layers.map fun L => L.l + L.h).sum := by
    have : ((p.lparts.map fun x => x.1.map lo128 ++ x.2.map BitVec.toNat).map List.length) =
        (p.lparts.map (fun x => (x.1.length, x.2.length))).map fun y => y.1 + y.2 := by
      simp [List.map_map, Function.comp_def]
    rw [List.length_flatten, this, hL]
    simp [List.map_map, Function.comp_def]
  have hslen : p.slots.length = G.nslots := by
    simp only [SigParts.slots, List.length_cons, List.length_append, hFlen, hLlen, Gen.nslots]
    omega
  have hslt : ∀ s ∈ p.slots, s < 2 ^ 128 := by
    intro s hs
    simp only [SigParts.slots, List.mem_cons, List.mem_append, List.mem_flatten, List.mem_map] at hs
    rcases hs with rfl | ⟨l, ⟨x, _, rfl⟩, hl⟩ | ⟨l, ⟨x, _, rfl⟩, hl⟩
    · exact BitVec.isLt _
    all_goals
      simp only [List.mem_append, List.mem_map] at hl
      rcases hl with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩
      · exact lo128_lt v
      · exact BitVec.isLt v
  -- widths of the tail
  have hfb1 : ((p.fparts.map fun x => x.1.map fun v => (hiBit v, 1)).flatten).map Prod.snd =
      List.replicate (G.kt * G.nsig) 1 := by
    rw [List.map_flatten]
    simp only [List.map_map, Function.comp_def, List.map_const']
    have : (p.fparts.map fun x => List.replicate x.1.length 1) =
        (p.fparts.map (fun x => (x.1.length, x.2.length))).map fun y => List.replicate y.1 1 := by
      simp [List.map_map, Function.comp_def]
    rw [this, hF]
    simp [List.flatten_replicate_replicate]
  have hlb1 : ((p.lparts.map fun x => x.1.map fun v => (hiBit v, 1)).flatten).map Prod.snd =
      List.replicate (G.layers.map LayerP.l).sum 1 := by
    rw [List.map_flatten]
    simp only [List.map_map, Function.comp_def, List.map_const']
    have : (p.lparts.map fun x => List.replicate x.1.length 1) =
        (p.lparts.map (fun x => (x.1.length, x.2.length))).map fun y => List.replicate y.1 1 := by
      simp [List.map_map, Function.comp_def]
    rw [this, hL, List.map_map]
    exact flatten_map_replicate _ _ _
  have hW : (p.fields G).map Prod.snd = G.fieldWidths := by
    simp only [SigParts.fields, List.map_cons, List.map_append, hfb1, hlb1, Gen.fieldWidths, List.map_map,
      Function.comp_def, List.replicate_add, List.cons_append, List.append_assoc]
  have hTB : ((p.fields G).map Prod.snd).sum = G.tailBits := by
    rw [hW]
    simp only [Gen.fieldWidths, List.sum_cons, List.sum_append, List.sum_replicate, smul_eq_mul, mul_one,
      Gen.tailBits, Gen.forestBit0]
    rw [sum_range_layer G LayerP.ctrBits]
    omega
  have hslt' := slotsNat_lt _ hslt
  rw [hslen] at hslt'
  have hflt := fieldsNat_lt (p.fields G)
  rw [hTB] at hflt
  have hN : slotsNat p.slots + 2 ^ (128 * G.nslots) * fieldsNat (p.fields G) < 2 ^ (8 * G.S) := by
    have h1 : 2 ^ (128 * G.nslots) * (fieldsNat (p.fields G) + 1) ≤ 2 ^ (128 * G.nslots) * 2 ^ G.tailBits :=
      Nat.mul_le_mul_left _ hflt
    have h2 : 2 ^ (128 * G.nslots) * 2 ^ G.tailBits ≤ 2 ^ (8 * G.S) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hS
    rw [mul_add, mul_one] at h1
    linarith
  have htail : (slotsNat p.slots + 2 ^ (128 * G.nslots) * fieldsNat (p.fields G)) / 2 ^ (128 * G.nslots) =
      fieldsNat (p.fields G) := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hslt', Nat.zero_add]
  unfold decodeSig encodeSig
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN, htail]
  rw [if_neg (by rw [Nat.div_eq_of_lt hflt]; simp), ← hslen, readSlots_slotsNat _ hslt, ← hW,
    readFields_fieldsNat]
  have hctr : ((List.range G.d).map fun i => (p.ctrs.getD i 0, (G.layer i).ctrBits)).map
      (fun x => x.1 % 2 ^ x.2) = p.ctrs := by
    rw [List.map_map]
    conv_rhs => rw [list_eq_range_getD p.ctrs 0, hcl]
    apply List.map_congr_left
    intro i hi
    exact Nat.mod_eq_of_lt (hcb i (List.mem_range.mp hi))
  have hbits : ∀ ps : List (List (BitVec 129) × List (BitVec 128)),
      ((ps.map fun x => x.1.map fun v => (hiBit v, 1)).flatten).map (fun x => x.1 % 2 ^ x.2) =
        (ps.map fun x => x.1.map hiBit).flatten := by
    intro ps
    rw [List.map_flatten]
    simp only [List.map_map, Function.comp_def, pow_one]
    congr 1
    apply List.map_congr_left
    intro x _
    apply List.map_congr_left
    intro v _
    exact Nat.mod_eq_of_lt (hiBit_lt v)
  have hV : (p.fields G).map (fun x => x.1 % 2 ^ x.2) = p.dctr :: (p.ctrs ++
      ((p.fparts.map fun x => x.1.map hiBit).flatten ++ (p.lparts.map fun x => x.1.map hiBit).flatten)) := by
    simp only [SigParts.fields, List.map_cons, List.map_append, hctr, hbits, Nat.mod_eq_of_lt hd,
      List.cons_append, List.append_assoc]
  have hfbl : ((p.fparts.map fun x => x.1.map hiBit).flatten).length = G.kt * G.nsig := by
    have := congrArg List.length hfb1
    simp only [List.length_map, List.length_replicate, List.length_flatten, List.map_map,
      Function.comp_def] at this ⊢
    exact this
  rw [hV]
  simp only [SigParts.slots, List.headD_cons, List.drop_one, List.tail_cons]
  rw [show 1 + G.d = G.d + 1 by omega, List.drop_succ_cons, List.drop_left' hcl,
    List.take_left' (by simpa using hcl), List.drop_left' hFlen, List.drop_left' hfbl, ← hF,
    parseBlocks_correct, ← hL]
  have := parseBlocks_correct p.lparts [] []
  simp only [List.append_nil] at this
  rw [this]
  simp

end RoundTrip

/-- Every child signature of the frozen set has `n_sig` values. -/
def ChildSigLength (G : Gen) : Prop :=
  ∀ (hash : Hash) (sk : SecretKey) (idx gc rho : ℕ),
    (eval hash (childKey G.child sk idx gc (some (G.unrankCodeword rho)))).2.length = G.nsig

/-- Values a codeword entry contributes to a child signature. -/
def rlen (ch : Cover.Params) : GroupW → ℕ
  | .revealed _ => ch.s
  | .hidden _ => 1

theorem group_record_length (hash : Hash) (ch : Cover.Params) (sk : SecretKey) (idx gc g : ℕ) (gw : GroupW) :
    (eval hash (group ch sk idx gc g (some gw))).2.length = rlen ch gw := by
  cases gw with
  | revealed a =>
    simp only [group, eval_bind, eval_pure, eval_mapM, GroupW.revealedDist, GroupW.hiddenDist, Option.map_some]
    rw [filterMap_snd_map_some _ _ (fun c => chainRec hash (wordAF 6 gc g idx) (wordAF 7 gc g idx) c sk ch.w
      (a.getD c 0)) fun c _ => by simp [chain, chainRec]]
    simp [groupChain, rlen]
  | hidden b => rw [group_hidden_record]; rfl

theorem childKey_record_length (hash : Hash) (ch : Cover.Params) (sk : SecretKey) (idx gc : ℕ)
    (word : List GroupW) (hlen : word.length = ch.k) :
    (eval hash (childKey ch sk idx gc (some word))).2.length = (word.map (rlen ch)).sum := by
  simp only [childKey, eval_bind, eval_pure, eval_mapM, List.map_map, Function.comp_def, Option.map_some,
    List.length_flatten]
  conv_rhs => rw [list_eq_range_getD word default, hlen]
  simp only [List.map_map, Function.comp_def, group_record_length]

theorem go_shape (G : Gen) : ∀ (fuel : ℕ) (rv : List ℕ) (as : List (List ℕ)) (bs : List ℕ),
    (Gen.unrankCodeword.go G fuel rv as bs).map (rlen G.child) =
      (Gen.unrankCodeword.go G fuel rv (as.map fun _ => []) []).map (rlen G.child) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _; rfl
  | succ fuel ih =>
    intro rv as bs
    rcases rv with _ | ⟨r, rv'⟩ <;> rcases as with _ | ⟨a0, as'⟩
    · simp only [Gen.unrankCodeword.go, List.map_nil, List.map_cons, rlen, List.tail_nil]
      exact congrArg _ (ih _ _ _)
    · simp only [Gen.unrankCodeword.go, List.map_cons, rlen, List.tail_nil]
      exact congrArg _ (ih _ _ _)
    · simp only [Gen.unrankCodeword.go, List.map_nil, List.map_cons, rlen, List.tail_nil]
      exact congrArg _ (ih _ _ _)
    · by_cases h : r = G.child.k - (fuel + 1)
      · simp only [Gen.unrankCodeword.go, List.map_cons, h, if_true, rlen]
        exact congrArg _ (ih _ _ _)
      · simp only [Gen.unrankCodeword.go, List.map_cons, h, if_false, rlen, List.tail_nil]
        exact congrArg _ (ih (r :: rv') (a0 :: as') bs.tail)

theorem frozen_shape : ∀ r < 21, ((Gen.unrankCodeword.go frozen 7 (unrankSubset 7 2 r) [[], []] []).map
    (rlen frozen.child)).sum = 11 := by decide

theorem frozen_childSigLength : ChildSigLength frozen := by
  intro hash sk idx gc rho
  rw [childKey_record_length hash _ _ _ _ _ (unrankCodeword_length frozen rho)]
  unfold Gen.unrankCodeword
  rw [go_shape]
  simp only [List.map_map, Function.comp_def, List.map_const', List.length_range, unrankSubset_length]
  have hn : frozen.nsets = 21 := frozen_ncode.1
  rw [hn]
  exact frozen_shape _ (Nat.mod_lt _ (by norm_num))

open Skeleton (CorrectGivenSearches FunctionalSuccess SearchSucceeds searchInput cutoff pathKey digestIndex
  acceptedCounter)

theorem parseDigest_facts (G : Gen) (d : BitVec 256) (f : Gen.DigestFields) (h : G.parseDigest d = some f) :
    f.idx < 2 ^ G.Htot ∧ f.cs.length = G.kt ∧ f.ranks.length = G.kt ∧ ∀ t < G.kt, f.cs.getD t 0 < 2 ^ G.a := by
  unfold Gen.parseDigest at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    refine ⟨BitVec.isLt _, by simp, by simp, fun t ht => ?_⟩
    rw [getD_map_range _ _ _ _ ht]
    exact BitVec.isLt _
  · simp at h

theorem layerSearch_frozen (hash : Hash) (sk : SecretKey) (d : BitVec 256) (j : ℕ) (hj : j < Skeleton.LAYERS) :
    search (layerInput j ((digestIndex d).toNat / 2 ^ frozen.off j)
        (layerMessage frozen hash sk j ((digestIndex d).toNat / 2 ^ frozen.off j)))
      (decodeDigits (frozen.layer j)) 0 (2 ^ (frozen.layer j).ctrBits) =
    search (searchInput hash sk (.inr (pathKey (digestIndex d) ⟨j, hj⟩)))
      (decodeDigits (frozen.layer j)) 0 (cutoff (.inr (pathKey (digestIndex d) ⟨j, hj⟩))) := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin Skeleton.LAYERS, i.val = j := ⟨⟨j, hj⟩, rfl⟩
  have hc : 2 ^ (frozen.layer i).ctrBits = cutoff (.inr (pathKey (digestIndex d) ⟨i, hj⟩)) := by
    rw [frozen_layer]; exact (Skeleton.layer_cutoff_eq _).symm
  rw [hc, frozen_off]
  rfl

theorem frozen_off_top : frozen.off frozen.d = Skeleton.HYPERTREE_BITS := by decide

/-- **Correctness given the searches**, from the two codec facts of the provisional layout. -/
theorem correct_of (hrt : SigRoundTrip frozen) (hcl : ChildSigLength frozen) : CorrectGivenSearches := by
  classical
  intro hash sk hs msg
  have hinp : digestInput (T128 (hash (randQuery sk msg))) msg = searchInput hash sk (.inl msg) := rfl
  obtain ⟨_, hN, _⟩ := search_skeleton hash sk (.inl msg) frozen.parseDigest frozen_parseDigest_isSome
  rcases search_cases hash (searchInput hash sk (.inl msg)) frozen.parseDigest (searchInput_blocks hash sk _)
    (cutoff (.inl msg)) 0 with ⟨h1, _, _⟩ | ⟨c, hc, f, h1, h2, _, _⟩
  · exact absurd (hN.mp h1) (not_not.mpr (hs _))
  rw [Nat.zero_add] at h1 h2
  obtain ⟨hidx, hcsl, hrl, hcs⟩ := parseDigest_facts frozen _ f h2
  have hidx' := frozen_parseDigest_idx _ f h2
  have hwgetD : ∀ t < frozen.kt, (f.ranks.map frozen.unrankCodeword).getD t [] =
      frozen.unrankCodeword (f.ranks.getD t 0) := by
    intro t ht
    rw [← hrl] at ht
    simp [List.getD_eq_getElem?_getD, ht]
  have hwok : ∀ t, WordOk frozen.child ((f.ranks.map frozen.unrankCodeword).getD t []) := by
    intro t
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases f.ranks[t]? with _ | r
    · exact wordOk_nil _
    · exact unrankCodeword_ok _ _
  have hwlen : ∀ t < frozen.kt, ((f.ranks.map frozen.unrankCodeword).getD t []).length = frozen.child.k := by
    intro t ht; rw [hwgetD t ht, unrankCodeword_length]
  have hM0 : (eval hash (forest frozen sk f.idx f.cs (some (f.ranks.map frozen.unrankCodeword)))).1 =
      pathMessage hash frozen sk f.idx 0 := by
    rw [forest_fst _ _ _ _ _ _ hwok, pathMessage, layerMessage_zero, Gen.off_zero, pow_zero, Nat.div_one]
  have hlay : ∀ k < frozen.d, eval hash (search (layerInput (0 + k) (f.idx / 2 ^ frozen.off (0 + k))
      (pathMessage hash frozen sk f.idx (0 + k))) (decodeDigits (frozen.layer (0 + k))) 0
        (2 ^ (frozen.layer (0 + k)).ctrBits)) ≠ none := by
    intro k hk
    rw [Nat.zero_add, pathMessage, hidx', layerSearch_frozen hash sk _ k hk]
    exact fun h => (search_skeleton hash sk (.inr (pathKey (digestIndex _) ⟨k, hk⟩))
      (decodeDigits (frozen.layer k)) (frozen_decode_isSome ⟨k, hk⟩)).2.1.mp h (hs _)
  obtain ⟨ls, hls, hlslen, hlsb, hver⟩ := layers_correct hash frozen sk f.idx
    (fun j a x hj h => frozen_digitsOk j a x hj h) frozen.d 0 (by simp) hlay
  rw [hM0.symm] at hls
  set fo := eval hash (forest frozen sk f.idx f.cs (some (f.ranks.map frozen.unrankCodeword))) with hfo
  set parts : SigParts := ⟨T128 (hash (randQuery sk msg)), c, ls.map Prod.fst, fo.2, ls.map Prod.snd⟩
    with hparts
  have hsign : eval hash (sign frozen sk msg) = some (encodeSig frozen parts) := by
    simp only [sign, eval_bind, eval_ask]
    rw [hinp, show 2 ^ frozen.dctrBits = cutoff (.inl msg) from rfl, h1]
    simp only [eval_bind, eval_pure]
    rw [← hfo, Nat.zero_add] at *
    rw [hls]
    rfl
  simp only [Nat.zero_add] at hlsb hver hlay
  have hd4 : frozen.d = 4 := rfl
  have hfo2 : ∀ t < frozen.kt, fo.2.getD t ([], []) = (eval hash (forestTree frozen sk f.idx t (f.cs.getD t 0)
      (some ((f.ranks.map frozen.unrankCodeword).getD t [])))).2 := by
    intro t ht
    rw [hfo]
    simp only [forest, eval_bind, eval_pure, eval_mapM, List.map_map, Function.comp_def, Option.map_some]
    rw [getD_map_range _ _ _ _ ht]
  have hwf : SigWellFormed frozen parts := by
    refine ⟨hc, by simp [hparts, hlslen], ?_, ?_, ?_, by simp [hparts, hlslen], ?_⟩
    · intro i hi
      simp only [hparts]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      have := (hlsb i hi).1
      rw [List.getD_eq_getElem?_getD] at this
      rcases h : ls[i]? with _ | e
      · simp
      · rw [h] at this; simpa using this
    · simp [hparts, hfo, forest]
    · intro t ht
      simp only [hparts]
      rw [hfo2 t ht]
      constructor
      · unfold forestTree
        rw [tree_record _ _ _ _ _ (hcs t ht), if_pos rfl, hwgetD t ht]
        exact hcl hash sk f.idx _ _
      · simp [forestTree, tree]
    · intro i hi
      simp only [hparts]
      have := hlsb i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_map]
      simp only [List.getD_eq_getElem?_getD] at this
      rcases h : ls[i]? with _ | e
      · rw [← hlslen] at hi; simp [List.getElem?_eq_getElem hi] at h
      · rw [h] at this; simpa using this.2
  refine ⟨eval hash (keygen frozen sk), encodeSig frozen parts, ?_, ?_, ?_⟩
  · show eval hash (keygen frozen sk >>= fun pk => pure (some pk)) = _
    simp
  · exact hsign
  · show eval hash (verify frozen msg (eval hash (keygen frozen sk)) (encodeSig frozen parts) >>=
      fun a => pure (if a then some () else none)) = some ()
    rw [eval_bind]
    suffices hv : eval hash (verify frozen msg (eval hash (keygen frozen sk)) (encodeSig frozen parts)) = true by
      rw [hv]; rfl
    unfold verify
    rw [hrt parts hwf]
    simp only [eval_bind, eval_ask]
    have hd : hash (digestInput parts.R msg parts.dctr) = hash (searchInput hash sk (.inl msg) c) := rfl
    rw [hd, h2]
    simp only [eval_bind, eval_mapM, eval_ask, eval_pure]
    have hroots : ((List.range frozen.kt).map fun t => eval hash (verifyTree frozen f.idx t (f.cs.getD t 0)
        (frozen.unrankCodeword (f.ranks.getD t 0)) (parts.fparts.getD t ([], [])))) =
        (List.range frozen.kt).map fun t => eval hash (verifyTree frozen f.idx t (f.cs.getD t 0)
          ((f.ranks.map frozen.unrankCodeword).getD t []) (fo.2.getD t ([], []))) := by
      apply List.map_congr_left
      intro t ht
      rw [hwgetD t (List.mem_range.mp ht)]
    rw [hroots, forest_correct hash frozen sk f.idx f.cs _ hcs hwlen hwok, ← hfo, hM0]
    rw [hver parts (fun k hk => by
      constructor
      · simp only [hparts]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
        rcases ls[k]? with _ | e <;> rfl
      · simp only [hparts]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
        rcases h : ls[k]? with _ | e
        · rw [← hlslen] at hk; simp [List.getElem?_eq_getElem hk] at h
        · rfl)]
    rw [eval_pure, beq_iff_eq]
    rw [pathMessage, show frozen.d = 3 + 1 from rfl, layerMessage_succ, ← show frozen.d = 3 + 1 from rfl,
      frozen_off_top, Nat.div_eq_of_lt (by rw [← frozen_Htot]; exact hidx)]
    simp [keygen]
    rfl

/-- **`CorrectGivenSearches`** for the real programs: under every hash function, if every search of the
secret key succeeds, key generation returns a public key, signing returns a signature and verification
accepts it. -/
theorem correct_given_searches : CorrectGivenSearches :=
  correct_of (roundTrip frozen (by decide)) frozen_childSigLength

end ShrincsGolfCandidate.BigRung.Spec

#print axioms ShrincsGolfCandidate.BigRung.Spec.correct_given_searches
