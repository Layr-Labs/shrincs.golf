import ShrincsGolfCandidate.Match.SignerBatch

/-! # Calls of the search (`SignerLog.lean`): hard cap, no repeats, sources, twin rule; for every hash -/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.Match (disc tauH prs lon disc_prefix mem_disc mem_prs)

/-- The tree `t` at node `(k, i)` has a node `(j, i')` that is hashed with nonce `n`; above the nonce nodes `n = 0`. -/
def At : Tr → Nat → Nat → Nat → Nat → Nat → Prop
  | .tip r, k, i, j, i', n => j = k ∧ i' = i ∧ n < r
  | .join _ _ l r, k, i, j, i', n => (j = k ∧ i' = i ∧ n = 0) ∨ At l (k - 1) (2 * i) j i' n ∨ At r (k - 1) (2 * i + 1) j i' n
/-- The tree is at most `k` high. -/
def Fits : Tr → Nat → Prop
  | .tip _, _ => True
  | .join _ _ l r, k => 0 < k ∧ Fits l (k - 1) ∧ Fits r (k - 1)
/-- `(j, i')` is an internal join node of `t` at `(k, i)`. -/
def AtJoin : Tr → Nat → Nat → Nat → Nat → Prop
  | .tip _, _, _, _, _ => False
  | .join _ _ l r, k, i, j, i' => (j = k ∧ i' = i) ∨ AtJoin l (k - 1) (2 * i) j i' ∨ AtJoin r (k - 1) (2 * i + 1) j i'
/-- Calls of the tree below `(k, i)` do not collide (pair inputs `a, b` only vary at join nodes). -/
def AskInjAt (c : Ctx) (t : Tr) (k i : Nat) : Prop := ∀ j j' i1 i' n n' a a' b b', At t k i j i1 n → At t k i j' i' n' →
  c.ask j i1 n a b = c.ask j' i' n' a' b' → j = j' ∧ i1 = i' ∧ n = n' ∧ (AtJoin t k i j i1 → a = a' ∧ b = b')

/-- Nodes lie below their root. -/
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

/-- Child of `v` on the way to the node `(j, i')`, `d` levels down. -/
def dnAt : VT → Nat → Nat → VT
  | v, 0, _ => v
  | .up _ l r, d + 1, i' => dnAt (if i' / 2 ^ d % 2 = 1 then r else l) d i'
  | v, _ + 1, _ => v

section
variable (h : Hash) (c : Ctx)

/-- Values of the examined inputs of a node. -/
def vs (k i : Nat) : Lt → List Node
  | .tip l => l.map (tv h c k i)
  | .join J _ _ => J.map (jv h c k i)

/-- A log of the tree: no input twice, at most `2 n` per node, and both children of an input are values of examined inputs of the two child nodes. -/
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
  fun _ _ _ _ _ _ _ _ _ _ h1 h2 eq =>
    let r := e _ _ _ _ _ _ _ _ _ _ (.inr (.inl h1)) (.inr (.inl h2)) eq
    ⟨r.1, r.2.1, r.2.2.1, fun hj => r.2.2.2 (.inr (.inl hj))⟩
theorem AskInjAt.right {c : Ctx} {b n : Nat} {l r : Tr} {k i : Nat} (e : AskInjAt c (.join b n l r) k i) : AskInjAt c r (k - 1) (2 * i + 1) :=
  fun _ _ _ _ _ _ _ _ _ _ h1 h2 eq =>
    let r := e _ _ _ _ _ _ _ _ _ _ (.inr (.inr h1)) (.inr (.inr h2)) eq
    ⟨r.1, r.2.1, r.2.2.1, fun hj => r.2.2.2 (.inr (.inr hj))⟩

/-- Calls below the two children differ. -/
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

/-- Only one examined input of a chosen node has the chosen value: the one it is made of. -/
theorem Alone.twin : ∀ {t : Tr} {k i : Nat} {L : Lt} {v : VT}, AskInjAt c t k i → Fits t k → Fit h c t k i L → Alone h c t k i L v →
    ∀ {j i' n n' : Nat} {a a' b b' : Node}, At t k i j i' n → At t k i j i' n' → c.ask j i' n a b ∈ L.qs c k i → c.ask j i' n' a' b' ∈ L.qs c k i →
      merkleNodeOf (h (c.ask j i' n a b)) = (dnAt v (k - j) i').val → merkleNodeOf (h (c.ask j i' n' a' b')) = (dnAt v (k - j) i').val →
      n = n' ∧ (AtJoin t k i j i' → a = a' ∧ b = b')
  | .tip r, k, i, .tip l, .low v n0, hi, _, hL, e, j, i', n, n', a, a', b, b', g, g', q, q', w, w' => by
    have g0 := g
    obtain ⟨rfl, rfl, _⟩ := g
    obtain ⟨m, hm, e1⟩ := List.mem_map.1 q
    obtain ⟨m', hm', e1'⟩ := List.mem_map.1 q'
    rw [Nat.sub_self] at w w'
    rw [← e1] at w
    rw [← e1'] at w'
    have u := e.2.2.2 m hm w
    have u' := e.2.2.2 m' hm' w'
    subst u u'
    obtain ⟨_, _, rfl, _⟩ := hi _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, hL.2.2 _ hm⟩ g0 e1
    obtain ⟨_, _, rfl, _⟩ := hi _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, hL.2.2 _ hm⟩ g' e1'
    exact ⟨rfl, fun h => h.elim⟩
  | .join b0 n0 tl tr, k, i, .join J La Lb, .up v x y, hi, hf, hL, e, j, i', n, n', a, a', b, b', g, g', q, q', w, w' => by
    have h0 := hf.1
    -- a call at node `(j, i')` lies in the part of the log where that node is
    have inJ : ∀ {n a b}, At (.join b0 n0 tl tr) k i k i n → c.ask k i n a b ∈ (Lt.join J La Lb).qs c k i → n = 0 ∧ (a, b) ∈ J := by
      intro n a b g q
      rcases List.mem_append.1 q with q | q
      · obtain ⟨p, hp, e⟩ := List.mem_map.1 q
        obtain ⟨_, _, rfl, hab⟩ := hi _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) g e
        obtain ⟨rfl, rfl⟩ := hab (.inl ⟨rfl, rfl⟩)
        exact ⟨rfl, hp⟩
      · exfalso
        rcases List.mem_append.1 q with q | q
        · obtain ⟨j, i1, n1, a, b, g1, e'⟩ := hL.2.2.2.1.at _ _ _ q
          have := (hi _ _ _ _ _ _ _ _ _ _ g (.inr (.inl g1)) e').1
          have := (g1.anc hf.2.1).1
          omega
        · obtain ⟨j, i1, n1, a, b, g1, e'⟩ := hL.2.2.2.2.at _ _ _ q
          have := (hi _ _ _ _ _ _ _ _ _ _ g (.inr (.inr g1)) e').1
          have := (g1.anc hf.2.2).1
          omega
    by_cases hj : j = k
    · subst hj
      have hii : i' = i := by have := (g.anc hf).2; simpa using this
      subst hii
      obtain ⟨rfl, m⟩ := inJ g q
      obtain ⟨rfl, m'⟩ := inJ g' q'
      rw [Nat.sub_self] at w w'
      have u := e.2.2.2.1 _ m w
      have u' := e.2.2.2.1 _ m' w'
      exact ⟨rfl, fun _ => Prod.ext_iff.1 (u.trans u'.symm)⟩
    · have hjk : j < k := lt_of_le_of_ne (g.anc hf).1 hj
      have hd : k - j = (k - 1 - j) + 1 := by omega
      have up : ∀ {n}, At (.join b0 n0 tl tr) k i j i' n → At tl (k - 1) (2 * i) j i' n ∨ At tr (k - 1) (2 * i + 1) j i' n := fun g => g.resolve_left fun g => hj g.1
      have down : ∀ {n a b}, At (.join b0 n0 tl tr) k i j i' n → c.ask j i' n a b ∈ (Lt.join J La Lb).qs c k i →
          (At tl (k - 1) (2 * i) j i' n ∧ c.ask j i' n a b ∈ La.qs c (k - 1) (2 * i)) ∨ (At tr (k - 1) (2 * i + 1) j i' n ∧ c.ask j i' n a b ∈ Lb.qs c (k - 1) (2 * i + 1)) := by
        intro n a b g q
        rcases List.mem_append.1 q with q | q
        · obtain ⟨p, hp, e⟩ := List.mem_map.1 q
          exact absurd (hi _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) g e).1.symm hj
        · rcases List.mem_append.1 q with q | q
          · obtain ⟨j1, i1, n1, a1, b1, g1, e'⟩ := hL.2.2.2.1.at _ _ _ q
            obtain ⟨rfl, rfl, rfl, _⟩ := hi _ _ _ _ _ _ _ _ _ _ g (.inr (.inl g1)) e'
            exact .inl ⟨g1, q⟩
          · obtain ⟨j1, i1, n1, a1, b1, g1, e'⟩ := hL.2.2.2.2.at _ _ _ q
            obtain ⟨rfl, rfl, rfl, _⟩ := hi _ _ _ _ _ _ _ _ _ _ g (.inr (.inr g1)) e'
            exact .inr ⟨g1, q⟩
      have atJ_anc : ∀ {t0 : Tr} {k0 i0 j0 i1}, Fits t0 k0 → AtJoin t0 k0 i0 j0 i1 → j0 ≤ k0 ∧ i1 / 2 ^ (k0 - j0) = i0 := by
        intro t0; induction t0 with
        | tip _ => intro _ _ _ _ _ h; exact h.elim
        | join _ _ l0 r0 ihl ihr =>
          intro k0 i0 j0 i1 hf0 h
          have hk0 := hf0.1
          rcases h with ⟨rfl, rfl⟩ | h | h
          · exact ⟨le_rfl, by simp⟩
          · obtain ⟨a1, a2⟩ := ihl hf0.2.1 h
            refine ⟨by omega, ?_⟩
            rw [show k0 - j0 = (k0 - 1 - j0) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, a2]; omega
          · obtain ⟨a1, a2⟩ := ihr hf0.2.2 h
            refine ⟨by omega, ?_⟩
            rw [show k0 - j0 = (k0 - 1 - j0) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, a2]; omega
      rw [hd, dnAt] at w w'
      rcases down g q with ⟨g1, q1⟩ | ⟨g1, q1⟩ <;> rcases down g' q' with ⟨g2, q2⟩ | ⟨g2, q2⟩
      · have s := (g1.anc hf.2.1).2
        rw [if_neg (by rw [s]; omega)] at w w'
        obtain ⟨hn, hab⟩ := Alone.twin hi.left hf.2.1 hL.2.2.2.1 e.2.2.2.2.1 g1 g2 q1 q2 w w'
        refine ⟨hn, fun hJ => ?_⟩
        rcases hJ with ⟨hje, _⟩ | hJ | hJ
        · exact absurd hje hj
        · exact hab hJ
        · have := (atJ_anc hf.2.2 hJ).2; omega
      · have := (g1.anc hf.2.1).2; have := (g2.anc hf.2.2).2; omega
      · have := (g1.anc hf.2.2).2; have := (g2.anc hf.2.1).2; omega
      · have s := (g1.anc hf.2.2).2
        rw [if_pos (by rw [s]; omega)] at w w'
        obtain ⟨hn, hab⟩ := Alone.twin hi.right hf.2.2 hL.2.2.2.2 e.2.2.2.2.2 g1 g2 q1 q2 w w'
        refine ⟨hn, fun hJ => ?_⟩
        rcases hJ with ⟨hje, _⟩ | hJ | hJ
        · exact absurd hje hj
        · have := (atJ_anc hf.2.1 hJ).2; omega
        · exact hab hJ
  | .tip _, _, _, .tip _, .up .., _, _, _, e, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => e.elim
  | .join .., _, _, .join .., .low .., _, _, _, e, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => e.elim
  | .tip _, _, _, .join .., _, _, _, hL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => hL.elim
  | .join .., _, _, .tip _, _, _, _, hL, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => hL.elim

/-! ### The search, for every hash -/

/-- Log of the search and its result. -/
theorem search2_log (b n : Nat) (tl tr : Tr) (k : Nat) : ∃ La Lb : Lt,
    (asked h (searchM c (.join b n tl tr) k)).Perm (La.qs c (k - 1) 0 ++ Lb.qs c (k - 1) 1) ∧ Fit h c tl (k - 1) 0 La ∧ Fit h c tr (k - 1) 1 Lb ∧
    ∀ p, evalWithAnswerFn h (searchM c (.join b n tl tr) k) = some p → agree b p.1.val p.2.val = true ∧ Alone h c tl (k - 1) 0 La p.1 ∧ Alone h c tr (k - 1) 1 Lb p.2 := by
  obtain ⟨La, Lb, h1, h2, h3⟩ := search2_spec h c b n tl tr k
  refine ⟨La, Lb, h1, ?_, ?_, h2⟩ <;> rcases h3 with ⟨rfl, rfl, ⟨_, i1⟩, ⟨_, i2⟩, _⟩ | ⟨rfl, rfl, _⟩
  exacts [fit_Lz h c i1, fit_Lx h c _ _ _, fit_Lz h c i2, fit_Lx h c _ _ _]

/-- **The returned tree matches and verifies.** -/
theorem search2M_good (t : Tr) (k : Nat) (p : VT × VT) (e : evalWithAnswerFn h (searchM c t k) = some p) : PairGood h c t k p := by
  cases t with
  | tip r => cases e
  | join b n tl tr =>
    obtain ⟨_, _, _, _, _, h2⟩ := search2_log h c b n tl tr k
    obtain ⟨a1, a2, a3⟩ := h2 p e
    exact ⟨a1, a2.good, a3.good⟩

/-- **Hard cap**, for every hash. -/
theorem search2_calls (t : Tr) (k : Nat) : (asked h (searchM c t k)).length ≤ t.hard := by
  cases t with
  | tip r => exact Nat.zero_le _
  | join b n tl tr =>
    obtain ⟨_, _, h1, f1, f2, _⟩ := search2_log h c b n tl tr k
    rw [h1.length_eq, List.length_append, Lt.length_qs, Lt.length_qs]
    exact add_le_add f1.sz f2.sz

/-- **No input twice.** -/
theorem search2_nodup (t : Tr) (k : Nat) (hc : AskInjAt c t k 0) (ht : Fits t k) : (asked h (searchM c t k)).Nodup := by
  cases t with
  | tip r => exact List.nodup_nil
  | join b n tl tr =>
    obtain ⟨_, _, h1, f1, f2, _⟩ := search2_log h c b n tl tr k
    exact h1.nodup_iff.2 (List.nodup_append'.2 ⟨f1.nodup _ _ hc.left ht.2.1, f2.nodup _ _ hc.right ht.2.2, kids_disjoint h c hc ht f1 f2⟩)

/-- **A chosen node has no examined twin.** Node `(j, i)` is chosen below `p.2` if `i` has its top bit set, else below `p.1`. -/
theorem search2_twin (t : Tr) (k : Nat) (hc : AskInjAt c t k 0) (ht : Fits t k) (p : VT × VT) (e : evalWithAnswerFn h (searchM c t k) = some p)
    (j i n n' : Nat) (a a' b b' : Node) (hj : j < k) (hn : At t k 0 j i n) (hn' : At t k 0 j i n')
    (h1 : c.ask j i n a b ∈ asked h (searchM c t k)) (h2 : c.ask j i n' a' b' ∈ asked h (searchM c t k))
    (e1 : merkleNodeOf (h (c.ask j i n a b)) = (dnAt (if i / 2 ^ (k - 1 - j) % 2 = 1 then p.2 else p.1) (k - 1 - j) i).val)
    (e2 : merkleNodeOf (h (c.ask j i n' a' b')) = (dnAt (if i / 2 ^ (k - 1 - j) % 2 = 1 then p.2 else p.1) (k - 1 - j) i).val) :
    n = n' ∧ (AtJoin t k 0 j i → a = a' ∧ b = b') := by
  cases t with
  | tip r => cases e
  | join b0 n0 tl tr =>
    obtain ⟨La, Lb, q, f1, f2, g⟩ := search2_log h c b0 n0 tl tr k
    obtain ⟨_, g1, g2⟩ := g p e
    have down : ∀ {n a b}, At (.join b0 n0 tl tr) k 0 j i n → c.ask j i n a b ∈ asked h (searchM c (.join b0 n0 tl tr) k) →
        (At tl (k - 1) 0 j i n ∧ c.ask j i n a b ∈ La.qs c (k - 1) 0) ∨ (At tr (k - 1) 1 j i n ∧ c.ask j i n a b ∈ Lb.qs c (k - 1) 1) := by
      intro n a b g m
      rcases List.mem_append.1 (q.mem_iff.1 m) with m | m
      · obtain ⟨j1, i1, n1, a1, b1, g1, e'⟩ := f1.at _ _ _ m
        obtain ⟨rfl, rfl, rfl, _⟩ := hc _ _ _ _ _ _ _ _ _ _ g (.inr (.inl g1)) e'
        exact .inl ⟨g1, m⟩
      · obtain ⟨j1, i1, n1, a1, b1, g1, e'⟩ := f2.at _ _ _ m
        obtain ⟨rfl, rfl, rfl, _⟩ := hc _ _ _ _ _ _ _ _ _ _ g (.inr (.inr g1)) e'
        exact .inr ⟨g1, m⟩
    have atJ_anc : ∀ {t0 : Tr} {k0 i0 j0 i1}, Fits t0 k0 → AtJoin t0 k0 i0 j0 i1 → j0 ≤ k0 ∧ i1 / 2 ^ (k0 - j0) = i0 := by
      intro t0; induction t0 with
      | tip _ => intro _ _ _ _ _ h; exact h.elim
      | join _ _ l0 r0 ihl ihr =>
        intro k0 i0 j0 i1 hf0 h
        have hk0 := hf0.1
        rcases h with ⟨rfl, rfl⟩ | h | h
        · exact ⟨le_rfl, by simp⟩
        · obtain ⟨a1, a2⟩ := ihl hf0.2.1 h
          refine ⟨by omega, ?_⟩
          rw [show k0 - j0 = (k0 - 1 - j0) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, a2]; omega
        · obtain ⟨a1, a2⟩ := ihr hf0.2.2 h
          refine ⟨by omega, ?_⟩
          rw [show k0 - j0 = (k0 - 1 - j0) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, a2]; omega
    rcases down hn h1 with ⟨t1, q1⟩ | ⟨t1, q1⟩ <;> rcases down hn' h2 with ⟨t2, q2⟩ | ⟨t2, q2⟩
    · rw [if_neg (by rw [(t1.anc ht.2.1).2]; omega)] at e1 e2
      obtain ⟨hnn, hab⟩ := Alone.twin h c hc.left ht.2.1 f1 g1 t1 t2 q1 q2 e1 e2
      refine ⟨hnn, fun hJ => ?_⟩
      rcases hJ with ⟨hje, _⟩ | hJ | hJ
      · omega
      · exact hab hJ
      · have := (t1.anc ht.2.1).2; have := (atJ_anc ht.2.2 hJ).2; omega
    · have := (t1.anc ht.2.1).2; have := (t2.anc ht.2.2).2; omega
    · have := (t1.anc ht.2.2).2; have := (t2.anc ht.2.1).2; omega
    · rw [if_pos (by rw [(t1.anc ht.2.2).2])] at e1 e2
      obtain ⟨hnn, hab⟩ := Alone.twin h c hc.right ht.2.2 f2 g2 t1 t2 q1 q2 e1 e2
      refine ⟨hnn, fun hJ => ?_⟩
      rcases hJ with ⟨hje, _⟩ | hJ | hJ
      · omega
      · have := (t1.anc ht.2.2).2; have := (atJ_anc ht.2.1 hJ).2; omega
      · exact hab hJ

end
end ShrincsGolfCandidate.S2769.Signer
