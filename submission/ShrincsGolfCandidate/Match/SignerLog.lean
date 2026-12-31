import ShrincsGolfCandidate.Match.SignerBatch
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Signer
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.Match (disc tauH prs lon disc_prefix mem_disc mem_prs)
def At : Tr → Nat → Nat → Nat → Nat → Nat → Prop
  | .tip r, k, i, j, i', n => j = k ∧ i' = i ∧ n < r
  | .join _ _ l r, k, i, j, i', n => (j = k ∧ i' = i ∧ n = 0) ∨ At l (k - 1) (2 * i) j i' n ∨ At r (k - 1) (2 * i + 1) j i' n
def Fits : Tr → Nat → Prop
  | .tip _, _ => True
  | .join _ _ l r, k => 0 < k ∧ Fits l (k - 1) ∧ Fits r (k - 1)
def JoinAt : Tr → Nat → Nat → Nat → Nat → Prop
  | .tip _, _, _, _, _ => False
  | .join _ _ l r, k, i, j, x => (j = k ∧ x = i) ∨ JoinAt l (k - 1) (2 * i) j x ∨ JoinAt r (k - 1) (2 * i + 1) j x
def AskInjAt (c : Ctx) (t : Tr) (k i : Nat) : Prop := ∀ j j' i1 i' n n' a a' b b', At t k i j i1 n → At t k i j' i' n' →
  c.ask j i1 n a b = c.ask j' i' n' a' b' → j = j' ∧ i1 = i' ∧ n = n' ∧ (JoinAt t k i j i1 → a = a' ∧ b = b')
theorem At.anc : ∀ {t : Tr} {k i j i' n : Nat}, Fits t k → At t k i j i' n → j ≤ k ∧ i' / 2 ^ (k - j) = i
  | .tip _, k, i, j, i', n, _, e => by
    obtain ⟨rfl, rfl, _⟩ := e
    exact ⟨le_rfl, by simp⟩
  | .join _ _ l r, k, i, j, i', n, hf, e => by
    obtain ⟨h0, hl, hr⟩ := hf
    rcases e with ⟨rfl, rfl, _⟩ | e | e
    · exact ⟨le_rfl, by simp⟩
    · obtain ⟨a1, a2⟩ := At.anc hl e
      refine ⟨by omega, ?_⟩
      rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, a2]
      omega
    · obtain ⟨a1, a2⟩ := At.anc hr e
      refine ⟨by omega, ?_⟩
      rw [show k - j = (k - 1 - j) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, a2]
      omega
def dnAt : VT → Nat → Nat → VT
  | v, 0, _ => v
  | .up _ l r _, d + 1, i' => dnAt (if i' / 2 ^ d % 2 = 1 then r else l) d i'
  | v, _ + 1, _ => v
section
variable (h : Hash) (c : Ctx)
def vs (k i : Nat) : Lt → List Node
  | .tip l => l.map (tv h c k i)
  | .join J _ _ => J.map (jv h c k i)
def Fit : Tr → Nat → Nat → Lt → Prop
  | .tip r, _, _, .tip l => l.Nodup ∧ l.length ≤ r ∧ ∀ n ∈ l, n < r
  | .join _ n tl tr, k, i, .join J a b => J.Nodup ∧ J.length ≤ 2 * n ∧ (∀ p ∈ J, p.1 ∈ vs h c (k - 1) (2 * i) a ∧ p.2 ∈ vs h c (k - 1) (2 * i + 1) b) ∧
      Fit tl (k - 1) (2 * i) a ∧ Fit tr (k - 1) (2 * i + 1) b
  | _, _, _, _ => False
theorem vs_Lz : ∀ {t : Tr} {k i m : Nat} {s : St}, Inv h c t k i m s → vs h c k i (Lz h c t k i m) = (E h c t k i).take m
  | .tip _, _, _, _, .tip _, e => by
    rw [E, ← List.map_take, List.take_range, min_eq_left e.1]; rfl
  | .join .., _, _, _, .join .., e => by
    rw [E, ← List.map_take, dl, List.take_take, min_eq_left e.1]; rfl
  | .tip _, _, _, _, .join .., e => e.elim
  | .join .., _, _, _, .tip _, e => e.elim
theorem fit_Lz : ∀ {t : Tr} {k i m : Nat} {s : St}, Inv h c t k i m s → Fit h c t k i (Lz h c t k i m)
  | .tip _, _, _, _, .tip _, e => ⟨List.nodup_range, by simpa using e.1, fun n hn => (List.mem_range.1 hn).trans_le e.1⟩
  | .join b n tl tr, k, i, m, .join .., e => by
    obtain ⟨e1, e2, _, e4, e⟩ := e
    refine ⟨e4.of_map, (List.length_take_le _ _).trans (by omega), fun p hp => ?_, fit_Lz e.l, fit_Lz e.r⟩
    rw [vs_Lz h c e.l, vs_Lz h c e.r]
    have hp : p ∈ (D h c b tl tr k i).take m := hp
    rw [D, take_disc _ _ _ (tauH_le _ _ _ _) (le_tauH _ _ _ e2)] at hp
    exact (mem_disc _ _ _ _ _ (List.mem_of_mem_take hp)).2
  | .tip _, _, _, _, .join .., e => e.elim
  | .join .., _, _, _, .tip _, e => e.elim
theorem sub_Lx : ∀ (t : Tr) (k i : Nat), (∀ x ∈ E h c t k i, x ∈ vs h c k i (Lx h c t k i)) ∧ ∀ x ∈ UV h c t k i, x ∈ vs h c k i (Lx h c t k i)
  | .tip _, _, _ => ⟨fun _ hx => hx, fun _ hx => List.mem_of_mem_filter hx⟩
  | .join .., k, i => by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      exact List.mem_map_of_mem (List.mem_dedup.2 (List.mem_append_left _ hp))
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_of_mem_filter hx)
      exact List.mem_map_of_mem (List.mem_dedup.2 (List.mem_append_right _ hp))
theorem fit_Lx : ∀ (t : Tr) (k i : Nat), Fit h c t k i (Lx h c t k i)
  | .tip _, _, _ => ⟨List.nodup_range, by simp, fun _ => List.mem_range.1⟩
  | .join b n tl tr, k, i => by
    refine ⟨List.nodup_dedup _, ?_, fun p hp => ?_, fit_Lx tl _ _, fit_Lx tr _ _⟩
    · refine (List.dedup_sublist _).length_le.trans ?_
      rw [List.length_append]
      have := List.length_take_le n (D h c b tl tr k i)
      have := List.length_take_le n (prs (agree b) (UV h c tl (k - 1) (2 * i)) (UV h c tr (k - 1) (2 * i + 1)))
      omega
    · rcases List.mem_append.1 (List.mem_dedup.1 hp) with hp | hp
      · obtain ⟨_, a, b⟩ := mem_disc _ _ _ _ _ (List.mem_of_mem_take hp)
        exact ⟨(sub_Lx h c tl _ _).1 _ (List.mem_of_mem_take a), (sub_Lx h c tr _ _).1 _ (List.mem_of_mem_take b)⟩
      · obtain ⟨a, b, _⟩ := (mem_prs _ _ _ _).1 (List.mem_of_mem_take hp)
        exact ⟨(sub_Lx h c tl _ _).2 _ a, (sub_Lx h c tr _ _).2 _ b⟩
theorem Fit.sz : ∀ {t : Tr} {k i : Nat} {L : Lt}, Fit h c t k i L → L.sz ≤ t.hardAt
  | .tip _, _, _, .tip _, e => e.2.1
  | .join .., _, _, .join .., e => by
    have := e.2.1; have := e.2.2.2.1.sz; have := e.2.2.2.2.sz
    simp only [Lt.sz, Tr.hardAt]; omega
  | .tip _, _, _, .join .., e => e.elim
  | .join .., _, _, .tip _, e => e.elim
theorem Fit.at : ∀ {t : Tr} {k i : Nat} {L : Lt}, Fit h c t k i L → ∀ q ∈ L.qs c k i, ∃ j i' n a b, At t k i j i' n ∧ q = c.ask j i' n a b
  | .tip _, k, i, .tip _, e, q, hq => by
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hq
    exact ⟨k, i, n, _, _, ⟨rfl, rfl, e.2.2 n hn⟩, rfl⟩
  | .join .., k, i, .join .., e, q, hq => by
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨p, _, rfl⟩ := List.mem_map.1 hq
      exact ⟨k, i, 0, _, _, .inl ⟨rfl, rfl, rfl⟩, rfl⟩
    · rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨j, i', n, a, b, g, e⟩ := e.2.2.2.1.at q hq
        exact ⟨j, i', n, a, b, .inr (.inl g), e⟩
      · obtain ⟨j, i', n, a, b, g, e⟩ := e.2.2.2.2.at q hq
        exact ⟨j, i', n, a, b, .inr (.inr g), e⟩
  | .tip _, _, _, .join .., e, _, _ => e.elim
  | .join .., _, _, .tip _, e, _, _ => e.elim
theorem AskInjAt.left {c : Ctx} {b n : Nat} {l r : Tr} {k i : Nat} (e : AskInjAt c (.join b n l r) k i) : AskInjAt c l (k - 1) (2 * i) :=
  fun _ _ _ _ _ _ _ _ _ _ h1 h2 he => by
    obtain ⟨hj, hi, hn, hp⟩ := e _ _ _ _ _ _ _ _ _ _ (.inr (.inl h1)) (.inr (.inl h2)) he
    exact ⟨hj, hi, hn, fun g => hp (.inr (.inl g))⟩
theorem AskInjAt.right {c : Ctx} {b n : Nat} {l r : Tr} {k i : Nat} (e : AskInjAt c (.join b n l r) k i) : AskInjAt c r (k - 1) (2 * i + 1) :=
  fun _ _ _ _ _ _ _ _ _ _ h1 h2 he => by
    obtain ⟨hj, hi, hn, hp⟩ := e _ _ _ _ _ _ _ _ _ _ (.inr (.inr h1)) (.inr (.inr h2)) he
    exact ⟨hj, hi, hn, fun g => hp (.inr (.inr g))⟩
theorem kids_disjoint {b n : Nat} {l r : Tr} {k i : Nat} (hi : AskInjAt c (.join b n l r) k i) (hf : Fits (.join b n l r) k) {La Lb : Lt}
    (ha : Fit h c l (k - 1) (2 * i) La) (hb : Fit h c r (k - 1) (2 * i + 1) Lb) : (La.qs c (k - 1) (2 * i)).Disjoint (Lb.qs c (k - 1) (2 * i + 1)) := by
  intro q q1 q2
  obtain ⟨j, i1, n1, a, b, g1, rfl⟩ := ha.at _ _ _ q1
  obtain ⟨j', i', n', a', b', g2, e⟩ := hb.at _ _ _ q2
  obtain ⟨rfl, rfl, _⟩ := hi _ _ _ _ _ _ _ _ _ _ (.inr (.inl g1)) (.inr (.inr g2)) e
  have := (g1.anc hf.2.1).2
  have := (g2.anc hf.2.2).2
  omega
theorem Fit.nodup : ∀ {t : Tr} {k i : Nat} {L : Lt}, AskInjAt c t k i → Fits t k → Fit h c t k i L → (L.qs c k i).Nodup
  | .tip _, _, _, .tip _, hi, _, e => e.1.map_on fun n hn n' hn' e' => (hi _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, e.2.2 n hn⟩ ⟨rfl, rfl, e.2.2 n' hn'⟩ e').2.2.1
  | .join .., k, i, .join .., hi, hf, e => by
    refine List.nodup_append'.2 ⟨e.1.map_on fun p _ p' _ e' => ?_, List.nodup_append'.2 ⟨e.2.2.2.1.nodup hi.left hf.2.1, e.2.2.2.2.nodup hi.right hf.2.2,
      kids_disjoint h c hi hf e.2.2.2.1 e.2.2.2.2⟩, ?_⟩
    · exact Prod.ext_iff.2 ((hi _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) (.inl ⟨rfl, rfl, rfl⟩) e').2.2.2 (.inl ⟨rfl, rfl⟩))
    · intro q q1 q2
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 q1
      have h0 := hf.1
      rcases List.mem_append.1 q2 with q2 | q2
      · obtain ⟨j, i1, n1, a, b, g1, e'⟩ := e.2.2.2.1.at _ _ _ q2
        have := (hi _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) (.inr (.inl g1)) e').1
        have := (g1.anc hf.2.1).1
        omega
      · obtain ⟨j, i1, n1, a, b, g1, e'⟩ := e.2.2.2.2.at _ _ _ q2
        have := (hi _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) (.inr (.inr g1)) e').1
        have := (g1.anc hf.2.2).1
        omega
  | .tip _, _, _, .join .., _, _, e => e.elim
  | .join .., _, _, .tip _, _, _, e => e.elim
theorem search2_log (plain : Plain c) (b n : Nat) (tl tr : Tr) (k : Nat) : ∃ La Lb : Lt,
    (asked h (searchM c (.join b n tl tr) k)).Perm (La.qs c (k - 1) 0 ++ Lb.qs c (k - 1) 1) ∧ Fit h c tl (k - 1) 0 La ∧ Fit h c tr (k - 1) 1 Lb ∧
    ∀ p, evalWithAnswerFn h (searchM c (.join b n tl tr) k) = some p → agree b p.1.val p.2.val = true ∧ Alone h c tl (k - 1) 0 La p.1 ∧ Alone h c tr (k - 1) 1 Lb p.2 := by
  obtain ⟨La, Lb, h1, h2, h3⟩ := search2_spec h c plain b n tl tr k
  refine ⟨La, Lb, h1, ?_, ?_, h2⟩ <;> rcases h3 with ⟨rfl, rfl, ⟨_, i1⟩, ⟨_, i2⟩, _⟩ | ⟨rfl, rfl, _⟩
  exacts [fit_Lz h c i1, fit_Lx h c _ _ _, fit_Lz h c i2, fit_Lx h c _ _ _]
theorem search2M_good (t : Tr) (k : Nat) (p : VT × VT) (e : evalWithAnswerFn h (searchM c t k) = some p)
    (plain : Plain c := by intro k i a; rfl) : PairGood h c t k p := by
  cases t with
  | tip r => cases e
  | join b n tl tr =>
    obtain ⟨_, _, _, _, _, h2⟩ := search2_log h c plain b n tl tr k
    obtain ⟨a1, a2, a3⟩ := h2 p e
    exact ⟨a1, a2.good, a3.good⟩
theorem search2_calls (plain : Plain c) (t : Tr) (k : Nat) : (asked h (searchM c t k)).length ≤ t.hard := by
  cases t with
  | tip r => exact Nat.zero_le _
  | join b n tl tr =>
    obtain ⟨_, _, h1, f1, f2, _⟩ := search2_log h c plain b n tl tr k
    rw [h1.length_eq, List.length_append, Lt.length_qs, Lt.length_qs]
    exact add_le_add f1.sz f2.sz
theorem search2_nodup (plain : Plain c) (t : Tr) (k : Nat) (hc : AskInjAt c t k 0) (ht : Fits t k) : (asked h (searchM c t k)).Nodup := by
  cases t with
  | tip r => exact List.nodup_nil
  | join b n tl tr =>
    obtain ⟨_, _, h1, f1, f2, _⟩ := search2_log h c plain b n tl tr k
    exact h1.nodup_iff.2 (List.nodup_append'.2 ⟨f1.nodup _ _ hc.left ht.2.1, f2.nodup _ _ hc.right ht.2.2, kids_disjoint h c hc ht f1 f2⟩)
end
end ShrincsGolfCandidate.S2769.Signer
