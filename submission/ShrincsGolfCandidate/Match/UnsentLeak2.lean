-- Modified 2026-12-18 by Kasimir. Apply the same list and refusal bounds to the paired HT0 predicate.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.UnsentLeak1
set_option debug.skipKernelTC true

/-! Resample a whole height of the search after fixing the keys
produced below it. Only the two lists of a join with modulus above one require
independent Merkle values. At modulus one only the twin bound is used. -/
namespace ShrincsGolfCandidate.S2769.Red.Offer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.S2795.Budgets (RCache roRun footprint tableDraw extend)
open ShrincsGolfCandidate.S2795.BudF (pr pr_le_one pr_or_le pr_mono pr_congr pr_false pr_le_ov ov ov_pos ov_neg)
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.Match (disc disc_nodup lt_tauH errG pT)
open Match2769.Offers (valid)
open ShrincsGolfCandidate.S2769.BiasedJoin (bound)
open scoped ENNReal BigOperators

attribute [local instance 10] Classical.propDecidable
noncomputable section

abbrev Table (Q : Finset Query) := Q → Ans
def read {Q : Finset Query} (g : Table Q) : Hash := extend Q ∅ g

variable {Q : Finset Query} {c : Ctx} {t : Tr} {k i : Nat} {R : Nat → Query → Prop}

theorem read_key (g : Table Q) (q : Q) : read g q.val = g q := by
  simp [read, extend, q.property]

def fresh (S : Query → Prop) (g g₀ : Table Q) : Table Q := ov (fun q => S q.val) g g₀

theorem read_fresh {q : Query} {S : Query → Prop} (hq : S q) (g g₀ : Table Q) :
    read (fresh S g g₀) q = read g q := by
  by_cases e : q ∈ Q
  · simp [read, extend, e, fresh, ov, hq]
  · simp [read, extend, e]

theorem read_old {q : Query} {S : Query → Prop} (hq : ¬ S q) (g g₀ : Table Q) :
    read (fresh S g g₀) q = read g₀ q := by
  by_cases e : q ∈ Q
  · simp [read, extend, e, fresh, ov, hq]
  · simp [read, extend, e]

theorem pr_real {α : Type} [Fintype α] [Nonempty α] (P : α → Prop) :
    pr P = ENNReal.ofReal (Match.pr P) := by
  rw [Match.pr_card, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]; rfl

theorem resample (S : Query → Prop) (P : Table Q → Prop) (x : ℝ)
    (h : ∀ g₀, Match.pr (fun g => P (fresh S g g₀)) ≤ x) : Match.pr P ≤ x := by
  rw [← Match.pr_fst (Ω' := Table Q) P, ← Match.pr_equiv (S2795.BudF.ovSwap (fun q : Q => S q.val))]
  exact Match.pr_prod_le _ x h

def RawAt (c : Ctx) (k i : Nat) (q : Query) : Prop := ∃ n a b, q = c.ask k i n a b

/-- Each layer includes the initial hash and all its guard addresses. -/
structure Stages (Q : Finset Query) (c : Ctx) (R : Nat → Query → Prop) : Prop where
  sep : ∀ {k j q}, R k q → R j q → k = j
  mem : ∀ {k q}, R k q → q ∈ Q
  stable : ∀ {k i q} {h h' : Hash}, RawAt c k i q → R k q →
    (∀ x, R k x → h x = h' x) → value h c k i q = value h' c k i q
  twin : ∀ {k i q r}, RawAt c k i q → RawAt c k i r → R k q → R k r → q ≠ r →
    Match.pr (fun g : Table Q => value (read g) c k i q = value (read g) c k i r) ≤ 4 / 2^126

def Hosts (c : Ctx) (R : Nat → Query → Prop) (t : Tr) (k i : Nat) : Prop :=
  ∀ {j x n}, At t k i j x n → ∀ a b, R j (c.ask j x n a b)

def Widths (c : Ctx) : Tr → Nat → Prop
  | .tip _, _ => True
  | .join b _ l r, k => (b = 1 ∨ ∀ h i q, value h c (k-1) i q = merkleNodeOf (h q)) ∧
    Widths c l (k-1) ∧ Widths c r (k-1)

variable {b n : Nat} {l r : Tr}
theorem Hosts.left (hs : Hosts c R (.join b n l r) k i) : Hosts c R l (k-1) (2*i) :=
  fun a => hs (.inr (.inl a))
theorem Hosts.right (hs : Hosts c R (.join b n l r) k i) : Hosts c R r (k-1) (2*i+1) :=
  fun a => hs (.inr (.inr a))

theorem Hosts.mem (hs : Hosts c R t k i) {h : Hash} {q : Query} (hq : q ∈ keys h c t k i) :
    RawAt c k i q ∧ R k q := by
  obtain ⟨u,a,b,ha,rfl⟩ := keys_at hq
  exact ⟨⟨u,a,b,rfl⟩, hs ha a b⟩

/-- Inputs and goodness depend only on layers strictly below the node. -/
theorem below (s : Stages Q c R) {h h' : Hash} :
    ∀ {t k i}, Hosts c R t k i → Fits t k →
    (∀ j < k, ∀ q, R j q → h q = h' q) →
    keys h c t k i = keys h' c t k i ∧ (Gd h c t k i ↔ Gd h' c t k i)
  | .tip _, _, _, _, _, _ => ⟨rfl, Iff.rfl⟩
  | .join b n l r, k, i, hs, hf, he => by
    have low : ∀ j < k-1, ∀ q, R j q → h q = h' q := fun j hj => he j (by omega)
    have el : ∀ {t' i'}, Hosts c R t' (k-1) i' →
        keys h c t' (k-1) i' = keys h' c t' (k-1) i' → E h c t' (k-1) i' = E h' c t' (k-1) i' := by
      intro t' i' ha e
      rw [entries, entries, e]
      refine List.map_congr_left fun q hq => s.stable (ha.mem hq).1 (ha.mem hq).2 ?_
      exact he _ (Nat.sub_lt hf.1 (by decide))
    obtain ⟨kl,gl⟩ := below s hs.left hf.2.1 low
    obtain ⟨kr,gr⟩ := below s hs.right hf.2.2 low
    simp only [keys, Gd, D, gl, gr, el hs.left kl, el hs.right kr, and_self]

theorem slice (s : Stages Q c R) (hs : Hosts c R t k i) (hf : Fits t k) (g g₀ : Table Q) :
    let h := read (fresh (R k) g g₀)
    (Gd h c t k i ↔ Gd (read g₀) c t k i) ∧
    E h c t k i = (keys (read g₀) c t k i).map (value (read g) c k i) ∧
    (keys h c t k i).map h = (keys (read g₀) c t k i).map (read g) := by
  intro h
  obtain ⟨ek,eg⟩ := below s (h := h) (h' := read g₀) hs hf
    (fun j hj _ hq => read_old (fun e => hj.ne (s.sep hq e)) _ _)
  rw [entries, ek]
  exact ⟨eg, List.map_congr_left fun q hq => s.stable (hs.mem hq).1 (hs.mem hq).2
    (fun _ hx => read_fresh hx _ _), List.map_congr_left fun q hq => read_fresh (hs.mem hq).2 _ _⟩

/-- A list of distinct raw keys. Indices in this list are private. -/
theorem indexList {xs : List Query} (hn : xs.Nodup) (hq : ∀ q ∈ xs, q ∈ Q)
    (he : xs.length = n) :
    ∃ f : Fin n → Q, Function.Injective f ∧ (∀ j, (f j).val ∈ xs) ∧
      ∀ F : Query → Node, xs.map F = List.ofFn fun j => F (f j).val := by
  subst n
  let f : Fin xs.length → Q := fun j => ⟨xs.get j, hq _ (List.get_mem ..)⟩
  refine ⟨f, fun i j e => hn.get_inj_iff.mp (congrArg Subtype.val e), fun j => List.get_mem .., fun F => ?_⟩
  exact (congrArg (List.map F) (List.ofFn_get xs)).symm.trans List.map_ofFn

/-- Each collision has one witness in increasing order. Counting both
orientations would overcharge the eight-step chain at the eighths. -/
private theorem pairs_le (n : Nat) :
    2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card ≤ n^2 := by
  let A := Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2
  let B := A.image Prod.swap
  have hd : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨y,hyA,rfl⟩ := Finset.mem_image.mp hy
    exact lt_asymm (show y.1 < y.2 from (Finset.mem_filter.mp hyA).2) (Finset.mem_filter.mp hx).2
  have hb : B.card = A.card := Finset.card_image_of_injective _ Prod.swap_injective
  have h := Finset.card_le_univ (A ∪ B)
  rw [Finset.card_union_of_disjoint hd, hb, ← two_mul, Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans_eq (pow_two _).symm

theorem twins (s : Stages Q c R) (hs : Hosts c R t k i) (hc : AskInjAt c t k i)
    {h : Hash} (hg : Gd h c t k i) :
    Match.pr (fun g : Table Q => ¬ ((keys h c t k i).map (value (read g) c k i)).Nodup) ≤
      (t.cap : ℝ)^2 * (2 / 2^126) := by
  obtain ⟨f, hi, hm, ef⟩ := indexList (keys_nodup hc hg) (fun _ e => s.mem (hs.mem e).2) (keys_len hg)
  let P := fun a : Fin t.cap × Fin t.cap => fun g : Table Q =>
    value (read g) c k i (f a.1) = value (read g) c k i (f a.2)
  refine (Match.pr_mono (Q := fun g => ∃ a ∈ (Finset.univ.filter fun p : Fin t.cap × Fin t.cap => p.1 < p.2), P a g) ?_).trans
    ((Match.pr_exists _ _ (4 / 2^126) ?_).trans ?_)
  · intro g e
    rw [ef, List.nodup_ofFn] at e
    by_contra ht
    exact e fun a b eq => by
      by_contra hab
      rcases lt_or_gt_of_ne hab with h | h
      · exact ht ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, eq⟩
      · exact ht ⟨(b,a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, eq.symm⟩
  · intro a ha
    obtain ⟨u,v⟩ := hs.mem (hm a.1)
    obtain ⟨w,z⟩ := hs.mem (hm a.2)
    exact s.twin u w v z fun e => (Finset.mem_filter.mp ha).2.ne (hi (Subtype.ext e))
  · have h := Nat.cast_le (α := ℝ) |>.mpr (pairs_le t.cap)
    push_cast at h
    linarith

/-- The order of matching at a unit-modulus join is independent of both lists. -/
theorem unit_length {m : Nat} (f g : Fin m → Node) (u : Nat) :
    (disc (agree 1) (List.ofFn f) (List.ofFn g) u).length =
    (disc (fun _ _ : Fin m ⊕ Fin m => true) ((List.finRange m).map Sum.inl)
      ((List.finRange m).map Sum.inr) u).length := by
  let F := Sum.elim f g
  have H := congrArg List.length (Match.disc_map F (agree 1) ((List.finRange m).map Sum.inl)
    ((List.finRange m).map Sum.inr) u)
  have he : (fun x y => agree 1 (F x) (F y)) = fun _ _ => true := by funext x y; simp [agree, Nat.mod_one]
  rw [List.length_map, he, List.map_map, List.map_map] at H
  simpa only [F, Function.comp_def, Sum.elim_inl, Sum.elim_inr, List.finRange, List.map_ofFn,
    id_eq] using H

theorem short {m : Nat} {xs ys : List Query} (a d : Nat)
    (hw : b = 1 ∨ ∀ h i q, value h c k i q = merkleNodeOf (h q)) (hb : 0 < b)
    (hdv : b ∣ MERKLE_RADIX) (hm : m+m ≤ 2^21)
    (hx : xs.Nodup) (hy : ys.Nodup) (hd : ∀ q ∈ xs, q ∉ ys)
    (hQx : ∀ q ∈ xs, q ∈ Q) (hQy : ∀ q ∈ ys, q ∈ Q)
    (ex : xs.length = m) (ey : ys.length = m) (n : Nat) :
    Match.pr (fun g : Table Q => (disc (agree b) (xs.map (value (read g) c k a))
       (ys.map (value (read g) c k d)) (m+m)).length < n) ≤ bound * pT (Fin b) m m n := by
  obtain ⟨f,fi,fm,fe⟩ := indexList hx hQx ex
  obtain ⟨g,gi,gm,ge⟩ := indexList hy hQy ey
  have hi : Function.Injective (Sum.elim f g) :=
    fi.sumElim gi fun i j e => hd _ (fm i) (by rw [e]; exact gm j)
  let P := fun u : Fin m ⊕ Fin m → Ans =>
    (disc (agree b) (List.ofFn fun i => merkleNodeOf (u (.inl i)))
      (List.ofFn fun i => merkleNodeOf (u (.inr i))) (m+m)).length < n
  have ep : Match.pr P ≤ bound * pT (Fin b) m m n := by
    unfold P
    simpa only [show (m+m+1)/2 = m by omega, show (m+m)/2 = m by omega] using
      pr_disc_modular hb hdv m (m+m) n le_rfl hm
  have pull := Match.ex_pull (V := Ans) id bal_id _ hi (fun u => @ite ℝ (P u) (Classical.propDecidable _) 1 0)
  refine le_trans ?_ ep
  rw [Match.pr, Match.pr, ← pull]
  apply le_of_eq; refine Finset.expect_congr rfl fun z _ => ?_
  have eq : ((disc (agree b) (xs.map (value (read z) c k a)) (ys.map (value (read z) c k d))
      (m+m)).length < n) ↔ P (fun i => id (z (Sum.elim f g i))) := by
    rw [fe, ge]
    simp only [P, id_eq, Sum.elim_inl, Sum.elim_inr]
    rcases hw with rfl | hw
    · rw [unit_length, unit_length]
    · simp only [hw, read_key]
  simp only [eq]; congr

theorem local_fail (s : Stages Q c R) (hs : Hosts c R (.join b n l r) k i)
    (hc : AskInjAt c (.join b n l r) k i) (hf : Fits (.join b n l r) k)
    (hw : WFt (.join b n l r)) (hb : valid (.join b n l r) = true) (hd : Widths c (.join b n l r) k) :
    Match.pr (fun g : Table Q =>
      (Gd (read g) c l (k-1) (2*i) ∧ Gd (read g) c r (k-1) (2*i+1)) ∧
        ¬ Gd (read g) c (.join b n l r) k i) ≤
      bound * (pT (Fin (Match.bins b)) l.cap l.cap n + ((2*l.cap : Nat) : ℝ)^2 * (1/2^126)) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨hp,hdiv,_,_,hm,_⟩,_⟩,_⟩ := hb
  rw [show Match.bins b = b by simp [Match.bins, hp.ne'], mul_add]
  refine resample (R (k-1)) _ _ fun g₀ => ?_
  let X := keys (read g₀) c l (k-1) (2*i)
  let Y := keys (read g₀) c r (k-1) (2*i+1)
  let L := fun g : Table Q => X.map (value (read g) c (k-1) (2*i))
  let U := fun g : Table Q => Y.map (value (read g) c (k-1) (2*i+1))

  have nn : 0 ≤ pT (Fin b) l.cap l.cap n := Match.pr_nonneg _
  have hbnd : (0 : ℝ) ≤ bound := by norm_num [bound]
  have sl := fun g => slice s hs.left hf.2.1 g g₀
  have sr := fun g => slice s hs.right hf.2.2 g g₀
  by_cases eg : Gd (read g₀) c l (k-1) (2*i) ∧ Gd (read g₀) c r (k-1) (2*i+1)
  swap
  · rw [Match.pr_congr (Q := fun _ => False) fun g => iff_false_intro fun e =>
      eg ⟨(sl g).1.mp e.1.1, (sr g).1.mp e.1.2⟩]
    simp only [Match.pr, if_false, Finset.expect_const, Finset.univ_nonempty]
    positivity
  have xl : X.length = l.cap := keys_len eg.1
  have yl : Y.length = l.cap := (keys_len eg.2).trans hw.2.2.1.symm
  have sep : ∀ q ∈ X, q ∉ Y := by
    intro q hx hy
    obtain ⟨u,a,a',h1,eq⟩ := keys_at hx
    obtain ⟨v,d,d',h2,eq'⟩ := keys_at hy
    have := (hc _ _ _ _ _ _ _ _ _ _ (.inr (.inl h1)) (.inr (.inr h2)) (eq.symm.trans eq')).2.1
    omega
  have small : Match.pr (fun g => (disc (agree b) (L g) (U g) (l.cap+l.cap)).length < n) ≤
      bound * pT (Fin b) l.cap l.cap n :=
    short (m := l.cap) _ _ hd.1 hp hdiv (by unfold Match2769.LMAX at hm; omega) (keys_nodup hc.left eg.1) (keys_nodup hc.right eg.2) sep
      (fun _ h => s.mem (Hosts.mem hs.left h).2) (fun _ h => s.mem (Hosts.mem hs.right h).2) xl yl n
  have tl := twins s hs.left hc.left eg.1
  have tr := twins s hs.right hc.right eg.2
  rw [← hw.2.2.1] at tr
  refine (Match.pr_mono (Q := fun g => (disc (agree b) (L g) (U g) (l.cap+l.cap)).length < n ∨
    ¬ (L g).Nodup ∨ ¬ (U g).Nodup) ?_).trans
    ((Match.pr_or _ _).trans (add_le_add small ((Match.pr_or _ _).trans
      ((add_le_add tl tr).trans (by
        refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (show 1 ≤ bound by norm_num [bound]))
        push_cast; ring_nf; exact le_rfl)))))
  intro g e
  by_contra ht
  push Not at ht
  apply e.2
  refine ⟨e.1, ?_⟩
  rw [D, (sl g).2.1, (sr g).2.1, List.length_map, List.length_map, xl, yl]
  exact ⟨ht.2.1, ht.2.2, ht.1⟩

theorem bad_lists (s : Stages Q c R) :
    ∀ {t k i}, Hosts c R t k i → AskInjAt c t k i → Fits t k → WFt t → valid t = true → Widths c t k →
      Match.pr (fun g : Table Q => ¬ Gd (read g) c t k i) ≤ bound * errG (1/2^126) (shp t)
  | .tip _, _, _, _, _, _, _, _, _ => by simp [Match.pr, Gd, shp, errG]
  | .join b n l r, k, i, hs, hc, hf, hw, hb, hd => by
    have hv := hb
    simp only [valid, Bool.and_eq_true] at hv
    have a := bad_lists s hs.left hc.left hf.2.1 hw.2.2.2.1 hv.1.2 hd.2.1
    have d := bad_lists s hs.right hc.right hf.2.2 hw.2.2.2.2 hv.2 hd.2.2
    rw [shp, errG, cap_shp, mul_add, mul_add]
    refine (Match.pr_mono ?_).trans ((Match.pr_or _ _).trans
      (add_le_add ((Match.pr_or _ _).trans (add_le_add a d)) (local_fail s hs hc hf hw hb hd)))
    intro g he
    by_cases h : Gd (read g) c l (k-1) (2*i) ∧ Gd (read g) c r (k-1) (2*i+1)
    · exact .inr ⟨h, he⟩
    · exact .inl (not_and_or.mp h)


open ShrincsGolfCandidate.S2795.Budgets (hashEager tableSampler)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE)

theorem table_event {α : Type} (p : OracleComp HashSpec α) (hq : footprint p ⊆ Q)
    (P : α → Prop) :
    Pr[fun x => P x.1 | roRun p ∅] = pr (fun g : Table Q => P (evalWithAnswerFn (read g) p)) := by
  have e : Pr[P | (simulateQ HashSpec.randomOracle p).run' ∅] =
      Pr[fun x => P x.1 | roRun p ∅] := by rw [StateT.run'_eq, probEvent_map]; rfl
  rw [← e]
  have he := hashEager p Q hq ∅
  let F := fun g : Table Q => evalWithAnswerFn (read g) p
  have hm : 𝒮[(simulateQ HashSpec.randomOracle p).run' ∅] = 𝒮[F <$> tableDraw Q] := by
    rw [map_eq_bind_pure_comp]; exact he
  rw [probEvent_congr' (fun _ _ => Iff.rfl) hm, probEvent_map]
  let _ : SampleableType (Q → BitVec 256) := tableSampler Q
  unfold tableDraw
  rw [probEvent_uniformSample]
  rfl

theorem lost_keys {u cr : Nat} (hu : u < 4) (hcr : cr < htCarryT u)
    (xs : List Query) (hx : xs.Nodup) (hq : ∀ q ∈ xs, q ∈ Q) :
    pr (fun g : Table Q => Lost (accU (skipOK u) u cr) SKIP_K (xs.map (read g))) ≤
      qE (1 - CapU.hit u) ^ xs.length + CapU.refused u cr xs.length := by
  let f : {x // x ∈ xs} → Q := fun x => ⟨x.val, hq _ x.property⟩
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun q : Q => q.val) e)
  have he : ∀ g : Table Q, (xs.attach.map f).map g = xs.map (read g) := by
    intro g
    rw [List.map_map, ← List.attach_map_val (f := read g)]
    refine List.map_congr_left fun x _ => ?_
    exact (read_key g (f x)).symm
  have h := lost_bound hu hcr _ (hx.attach.map hi)
  simp only [he, List.length_map, List.length_attach] at h
  exact h

theorem table_law {u cr : Nat} (hu : u < 4) (hcr : cr < htCarryT u)
    (s : Stages Q c R) (hs : Hosts c R (.join b n l r) k 0)
    (hc : AskInjAt c (.join b n l r) k 0) (hf : Fits (.join b n l r) k)
    (hw : WFt (.join b n l r)) (hb : valid (.join b n l r) = true) (hd : Widths c (.join b n l r) k)
    (hq : footprint (fullU c (accU (skipOK u) u cr) (.join b n l r) k) ⊆ Q) :
    CapU.OfferLaw u cr c (.join b n l r) k ∅ := by
  unfold CapU.OfferLaw
  rw [table_event _ hq (· = none)]
  let A := accU (skipOK u) u cr
  let t := Tr.join b n l r
  let P := fun g : Table Q => Gd (read g) c t k 0
  let B := fun g : Table Q => Lost A SKIP_K ((keys (read g) c t k 0).map (read g))
  refine (pr_mono (Q := fun g => ¬ P g ∨ (P g ∧ B g)) ?_).trans
    ((pr_or_le _ _).trans (add_le_add ?_ ?_))
  · intro g e
    by_cases h : P g
    · exact .inr ⟨h, full_lost _ _ _ hw h e⟩
    · exact .inl h
  · rw [pr_real]
    exact ENNReal.ofReal_le_ofReal (bad_lists s hs hc hf hw hb hd)
  · refine pr_le_ov (fun q : Q => R k q.val) _ _ fun g₀ => ?_
    have sl := fun g => slice s hs hf g g₀
    by_cases hp : P g₀
    · have h := lost_keys hu hcr _ (keys_nodup hc hp) (fun _ e => s.mem (hs.mem e).2)
      rw [keys_len hp] at h
      refine (pr_mono ?_).trans h
      intro g he
      rw [← (sl g).2.2]
      exact he.2
    · rw [pr_congr (Q := fun _ => False) fun g => iff_false_intro fun e => hp ((sl g).1.mp e.1),
        pr_false]
      exact bot_le

theorem paired_lost_keys {cr : Nat} (hcr : cr < htCarryT 0)
    (xs : List Query) (hx : xs.Nodup) (hq : ∀ q ∈ xs, q ∈ Q) :
    pr (fun g : Table Q => Lost (PairedVerify.choose0 cr) SKIP_K (xs.map (read g))) ≤
      qE (1 - CapU.hit 0) ^ xs.length + CapU.refused 0 cr xs.length := by
  let f : {x // x ∈ xs} → Q := fun x => ⟨x.val, hq _ x.property⟩
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun q : Q => q.val) e)
  have he : ∀ g : Table Q, (xs.attach.map f).map g = xs.map (read g) := by
    intro g
    rw [List.map_map, ← List.attach_map_val (f := read g)]
    refine List.map_congr_left fun x _ => ?_
    exact (read_key g (f x)).symm
  have h := paired_lost_bound hcr _ (hx.attach.map hi)
  simp only [he, List.length_map, List.length_attach] at h
  exact h

theorem paired_table_law {cr : Nat} (hcr : cr < htCarryT 0)
    (s : Stages Q c R) (hs : Hosts c R (.join b n l r) k 0)
    (hc : AskInjAt c (.join b n l r) k 0) (hf : Fits (.join b n l r) k)
    (hw : WFt (.join b n l r)) (hb : valid (.join b n l r) = true) (hd : Widths c (.join b n l r) k)
    (hq : footprint (fullU c (PairedVerify.choose0 cr) (.join b n l r) k) ⊆ Q) :
    CapU.pairedOfferLaw cr c (.join b n l r) k ∅ := by
  unfold CapU.pairedOfferLaw
  rw [table_event _ hq (· = none)]
  let A := PairedVerify.choose0 cr
  let t := Tr.join b n l r
  let P := fun g : Table Q => Gd (read g) c t k 0
  let B := fun g : Table Q => Lost A SKIP_K ((keys (read g) c t k 0).map (read g))
  refine (pr_mono (Q := fun g => ¬ P g ∨ (P g ∧ B g)) ?_).trans
    ((pr_or_le _ _).trans (add_le_add ?_ ?_))
  · intro g e
    by_cases h : P g
    · exact .inr ⟨h, full_lost _ _ _ hw h e⟩
    · exact .inl h
  · rw [pr_real]
    exact ENNReal.ofReal_le_ofReal (bad_lists s hs hc hf hw hb hd)
  · refine pr_le_ov (fun q : Q => R k q.val) _ _ fun g₀ => ?_
    have sl := fun g => slice s hs hf g g₀
    by_cases hp : P g₀
    · have h := paired_lost_keys hcr _ (keys_nodup hc hp) (fun _ e => s.mem (hs.mem e).2)
      rw [keys_len hp] at h
      refine (pr_mono ?_).trans h
      intro g he
      rw [← (sl g).2.2]
      exact he.2
    · rw [pr_congr (Q := fun _ => False) fun g => iff_false_intro fun e => hp ((sl g).1.mp e.1),
        pr_false]
      exact bot_le

end
end ShrincsGolfCandidate.S2769.Red.Offer
