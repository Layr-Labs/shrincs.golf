-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SearchShape

/-! Whole trees of any shape: failure of the second phase, chance that it is needed, cost of the lazy phase. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

open Shp

/-- A join stores its modulus. Remainder modulo zero returns the whole node. -/
def bins (b : ℕ) := if b = 0 then 2 ^ 129 else b

instance (b : ℕ) : NeZero (bins b) where
  out := by unfold bins; split <;> simp_all

section
variable {N V : Type} [Fintype N] [DecidableEq N] [Fintype V] [DecidableEq V] (π : V → N) (res : ∀ b, N → Fin (bins b))

/-! ### Lazy phase -/

/-- Inputs of a node in order of discovery, at most `cap`. -/
def lst : ∀ s : Shp, Orc N V s → List (Inp N s)
  | tip r, _ => List.finRange r
  | join b n l r, o =>
    let xs := (lst l o.1.1).map fun i => π (o.1.2 i)
    let ys := (lst r o.2.1).map fun i => π (o.2.2 i)
    (disc (eqr (res b)) xs ys (xs.length + ys.length)).take n

/-- Node values in order of discovery. -/
def vls (s : Shp) (p : Orc N V s × (Inp N s → V)) : List N := (lst π res s p.1).map fun i => π (p.2 i)

/-- All lists are long enough, and no list below the node has two equal values. -/
def Goodn : ∀ s : Shp, Orc N V s → Prop
  | tip _, _ => True
  | join b n l r, o => (Goodn l o.1.1 ∧ Goodn r o.2.1) ∧ (vls π res l o.1).Nodup ∧ (vls π res r o.2).Nodup ∧
    n ≤ (disc (eqr (res b)) (vls π res l o.1) (vls π res r o.2)
      ((vls π res l o.1).length + (vls π res r o.2).length)).length

/-- Hash calls below a node that must deliver `T` inputs. -/
def lzy : ∀ s : Shp, ℕ → Orc N V s → ℕ
  | tip _, _, _ => 0
  | join b _ l r, T, o =>
    let τ := tauH (eqr (res b)) (vls π res l o.1) (vls π res r o.2) T
    τ + lzy l ((τ + 1) / 2) o.1.1 + lzy r (τ / 2) o.2.1

lemma Goodn.len : ∀ {s : Shp} {o : Orc N V s}, Goodn π res s o → (lst π res s o).length = s.cap
  | tip _, _, _ => List.length_finRange
  | join _ _ _ _, _, h => List.length_take.trans (min_eq_left h.2.2.2)

lemma Goodn.nodup : ∀ {s : Shp} {o : Orc N V s}, Goodn π res s o → (lst π res s o).Nodup
  | tip _, _, _ => List.nodup_finRange _
  | join _ _ _ _, _, h => (disc_nodup _ _ _ h.2.1 h.2.2.1 _).sublist (List.take_sublist _ _)

lemma lst_le : ∀ (s : Shp) (o : Orc N V s), (lst π res s o).length ≤ s.cap
  | tip _, _ => List.length_finRange.le
  | join _ _ _ _, _ => List.length_take_le _ _

/-! ### Second phase -/

/-- Matched pairs of child values; both children are free of twins among the examined inputs `U`. -/
def cndP (b : ℕ) (l r : Shp) (I U : Finset (Inp N l)) (I' U' : Finset (Inp N r)) (h : Inp N l → V)
    (h' : Inp N r → V) : Finset (N × N) :=
  ((I ×ˢ I').filter fun p : Inp N l × Inp N r => Uniq U (fun x => π (h x)) p.1 ∧ Uniq U' (fun x => π (h' x)) p.2 ∧
    res b (π (h p.1)) = res b (π (h' p.2))).image fun p : Inp N l × Inp N r => (π (h p.1), π (h' p.2))

/-- A second phase: `I` are the used and `U` the examined inputs of a node. Both depend only on the functions
below the node; values with a twin in `U` are dropped. -/
structure Scan where
  I : ∀ s, Orc N V s → Finset (Inp N s)
  U : ∀ s, Orc N V s → Finset (Inp N s)
  sub : ∀ s o, I s o ⊆ U s o
  cardU : ∀ s o, #(U s o) ≤ 2 * s.cap
  tip : ∀ r o, r ≤ #(I (tip r) o)
  mem : ∀ b n l r (o : Orc N V (join b n l r)),
    I (join b n l r) o ⊆ cndP π res b l r (I l o.1.1) (U l o.1.1) (I r o.2.1) (U r o.2.1) o.1.2 o.2.2
  enough : ∀ b n l r (o : Orc N V (join b n l r)),
    n ≤ #(cndP π res b l r (I l o.1.1) (U l o.1.1) (I r o.2.1) (U r o.2.1) o.1.2 o.2.2) → n ≤ #(I (join b n l r) o)

variable {π res} (A : Scan π res)

/-- Matched twin-free pairs of a node. -/
def cnd (b n : ℕ) (l r : Shp) (o : Orc N V (join b n l r)) : Finset (N × N) :=
  cndP π res b l r (A.I l o.1.1) (A.U l o.1.1) (A.I r o.2.1) (A.U r o.2.1) o.1.2 o.2.2

/-- The second phase succeeds at and below the node. -/
def Fulln : ∀ s : Shp, Orc N V s → Prop
  | .tip _, _ => True
  | .join b n l r, o => Fulln l o.1.1 ∧ Fulln r o.2.1 ∧ n ≤ #(cnd A b n l r o)

lemma Fulln.card : ∀ {s : Shp} {o : Orc N V s}, Fulln A s o → s.cap ≤ #(A.I s o)
  | .tip r, o, _ => A.tip r o
  | .join b n l r, o, h => A.enough b n l r o h.2.2

/-- A complete tree below input `x`: matched children, and none has a twin among all examined inputs. -/
def Tree : ∀ s : Shp, Orc N V s → Inp N s → Prop
  | .tip _, _, _ => True
  | .join b _ l r, o, x => ∃ i ∈ A.I l o.1.1, ∃ j ∈ A.I r o.2.1,
    Uniq (A.U l o.1.1) (fun x => π (o.1.2 x)) i ∧ Uniq (A.U r o.2.1) (fun x => π (o.2.2 x)) j ∧
    res b (π (o.1.2 i)) = res b (π (o.2.2 j)) ∧ x = (π (o.1.2 i), π (o.2.2 j)) ∧ Tree l o.1.1 i ∧ Tree r o.2.1 j

lemma tree_of_mem : ∀ (s : Shp) (o : Orc N V s), ∀ x ∈ A.I s o, Tree A s o x
  | .tip _, _, _, _ => trivial
  | .join b n l r, o, x, hx => by
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (A.mem b n l r o hx)
    simp only [mem_filter, mem_product] at hp
    exact ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2.1, hp.2.2.1, hp.2.2.2, rfl, tree_of_mem l _ _ hp.1.1,
      tree_of_mem r _ _ hp.1.2⟩

theorem Fulln.tree {s : Shp} {o : Orc N V s} (h : Fulln A s o) (hs : 0 < s.cap) : ∃ x, Tree A s o x := by
  obtain ⟨x, hx⟩ := card_pos.1 (hs.trans_le (Fulln.card A h))
  exact ⟨x, tree_of_mem A s o x hx⟩

/-- Each join has exactly uniform residues. -/
def BalAt (π : V → N) (res : ∀ b, N → Fin (bins b)) : Shp → Prop
  | .tip _ => True
  | .join b _ l r => Bal (fun v => res b (π v)) ∧ BalAt π res l ∧ BalAt π res r

/-! ### Failure -/

/-- Worst tail after one coincidence among two lists of `m`. -/
noncomputable def pE (b m n : ℕ) : ℝ :=
  max (pT (Fin (bins b)) (m - 2) m n) (max (pT (Fin (bins b)) (m - 1) (m - 1) n) (pT (Fin (bins b)) m (m - 2) n))

/-- Failure bound: a sum over all joins. No value has more than a share `κ` of the answers. -/
noncomputable def errF (κ : ℝ) : Shp → ℝ
  | tip _ => 0
  | join b n l r => errF κ l + errF κ r + (pT (Fin (bins b)) l.cap l.cap n
      + ((4 * l.cap : ℕ) : ℝ) ^ 2 * (κ * pE b l.cap n) + ((4 * l.cap : ℕ) : ℝ) ^ 4 * κ ^ 2)

lemma cnd_ge (b n : ℕ) (l r : Shp) (o : Orc N V (join b n l r)) :
    cntU (res b) ((A.U l o.1.1).disjSum (A.U r o.2.1)) ((A.I l o.1.1).map .inl)
      ((A.I r o.2.1).map .inr) (fun x => π (Sum.elim o.1.2 o.2.2 x)) ≤ #(cnd A b n l r o) := by
  unfold cnd cndP
  rw [card_image_of_injOn]
  · refine card_le_card_of_surjOn (fun p => (Sum.inl p.1, Sum.inr p.2)) ?_
    intro q hq
    simp only [coe_filter, mem_product, mem_map, Set.mem_setOf_eq, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hq
    obtain ⟨q1, q2⟩ := q
    obtain ⟨⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩, u1, u2, e⟩ := hq
    refine ⟨(i, j), ?_, rfl⟩
    simp only [coe_filter, mem_product, Set.mem_setOf_eq]
    refine ⟨⟨hi, hj⟩, fun y hy hne => ?_, fun y hy hne => ?_, e⟩
    · exact u1 (Sum.inl y) (inl_mem_disjSum.2 hy) (by simpa using hne)
    · exact u2 (Sum.inr y) (inr_mem_disjSum.2 hy) (by simpa using hne)
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq he
    simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hp hq
    simp only [Prod.mk.injEq] at he ⊢
    constructor
    · by_contra hne; exact hq.2.1 a (A.sub _ _ hp.1.1) hne he.1
    · by_contra hne; exact hq.2.2.1 b (A.sub _ _ hp.1.2) hne he.2

/-- Union bound over the joins of a tree, for any event per join that is rare given the functions below. -/
lemma pr_join [Nonempty V] (b n : ℕ) (l r : Shp) (Gl : Orc N V l → Prop) (Gr : Orc N V r → Prop)
    (Q : Orc N V (join b n l r) → Prop) (x y e : ℝ) (hl : pr (fun o => ¬ Gl o) ≤ x)
    (hr : pr (fun o => ¬ Gr o) ≤ y) (he0 : 0 ≤ e)
    (he : ∀ s : Orc N V l × Orc N V r, Gl s.1 → Gr s.2 → pr (fun h => ¬ Q (spl N V b n l r (s, h))) ≤ e) :
    pr (fun o : Orc N V (join b n l r) => ¬ ((Gl o.1.1 ∧ Gr o.2.1) ∧ Q o)) ≤ x + y + e := by
  classical
  have h1 : pr (fun o : Orc N V (join b n l r) => ¬ Gl o.1.1) ≤ x :=
    (le_of_eq ((pr_fst (Ω := Orc N V l × (Inp N l → V)) (Ω' := Orc N V r × (Inp N r → V))
      fun p => ¬ Gl p.1).trans (pr_fst fun s => ¬ Gl s))).trans hl
  have h2 : pr (fun o : Orc N V (join b n l r) => ¬ Gr o.2.1) ≤ y :=
    (le_of_eq ((pr_snd (Ω := Orc N V l × (Inp N l → V)) (Ω' := Orc N V r × (Inp N r → V))
      fun p => ¬ Gr p.1).trans (pr_fst fun s => ¬ Gr s))).trans hr
  have h3 : pr (fun o : Orc N V (join b n l r) => (Gl o.1.1 ∧ Gr o.2.1) ∧ ¬ Q o) ≤ e := by
    rw [← pr_equiv (spl N V b n l r)]
    refine pr_prod_le _ _ fun s => ?_
    by_cases hg : Gl s.1 ∧ Gr s.2
    · exact (pr_mono fun h hh => hh.2).trans (he s hg.1 hg.2)
    · refine le_trans (le_of_eq ?_) he0
      rw [pr_congr (Q := fun _ => False) fun h => ⟨fun hh => hg hh.1, False.elim⟩]
      simp [pr]
  refine (pr_mono (Q := fun o : Orc N V (join b n l r) =>
    (¬ Gl o.1.1 ∨ ¬ Gr o.2.1) ∨ ((Gl o.1.1 ∧ Gr o.2.1) ∧ ¬ Q o)) fun o ho => by tauto).trans ?_
  exact (pr_or _ _).trans (add_le_add ((pr_or _ _).trans (add_le_add h1 h2)) h3)

/-- The probability of a short list after fixing earlier answers, for any
two disjoint sets of inputs. The same factor works after losing twins. -/
def TailAt (π : V → N) (res : ∀ b, N → Fin (bins b)) (ρ : ℝ) : Shp → Prop
  | tip _ => True
  | join b n l r =>
    (∀ (γ : Type) [Fintype γ] [DecidableEq γ] (X Y : Finset γ), Disjoint X Y →
      ∀ {i j : ℕ}, i ≤ #X → j ≤ #Y → i ≤ l.cap → j ≤ l.cap →
        pr (fun h => cntS (fun v => res b (π v)) X Y h < n) ≤ ρ * pT (Fin (bins b)) i j n) ∧
    TailAt π res ρ l ∧ TailAt π res ρ r

omit A in
theorem BalAt.tail [Nonempty V] : ∀ {s}, BalAt π res s → TailAt π res 1 s
  | tip _, _ => trivial
  | join .., h => by
    refine ⟨?_, h.2.1.tail, h.2.2.tail⟩
    intro γ _ _ X Y hd i j hi hj _ _
    rw [one_mul]
    exact pr_cntS_le _ h.1 X Y hd hi hj

/-- **Failure of the whole search.** -/
theorem full_fail_of_tail [Nonempty V] (κ : ℝ) (hκ : ∀ y, (#{v | π v = y} : ℝ) ≤ κ * Fintype.card V)
    (ρ : ℝ) (hρ : 1 ≤ ρ) : ∀ s : Shp, s.WF → TailAt π res ρ s →
    pr (fun o : Orc N V s => ¬ Fulln A s o) ≤ ρ * errF κ s
  | tip _, _, _ => by
    refine le_of_eq ?_
    rw [pr_congr (Q := fun _ => False) fun o => by simp [Fulln]]
    simp [pr, errF]
  | join b n l r, hw, hb => by
    obtain ⟨_, _, hc, hl, hr⟩ := hw
    have pn : ∀ i j, 0 ≤ pT (Fin (bins b)) i j n := fun _ _ => pr_nonneg _
    have κ0 : 0 ≤ κ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg (α := ℝ) _).trans
      (hκ (π (Classical.arbitrary V)))) (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V))
    have pe : 0 ≤ pE b l.cap n := (pn _ _).trans (le_max_left _ _)
    rw [pr_congr (Q := fun o : Orc N V (join b n l r) =>
      ¬ ((Fulln A l o.1.1 ∧ Fulln A r o.2.1) ∧ n ≤ #(cnd A b n l r o)))
      fun o => by simp only [Fulln]; tauto]
    rw [errF, mul_add, mul_add ρ (errF κ l)]
    have h0 := zero_le_one.trans hρ
    refine pr_join b n l r _ _ _ _ _ _ (full_fail_of_tail κ hκ ρ hρ l hl hb.2.1) (full_fail_of_tail κ hκ ρ hρ r hr hb.2.2) ?_ fun s h1 h2 => ?_
    · have := pn l.cap l.cap
      positivity
    · have c1 := Fulln.card A h1
      have c2 := Fulln.card A h2
      refine le_trans (pr_mono fun h hh => ?_) ((node_raw_of_tail (V := V) π κ hκ (res b)
        ((A.U l s.1).disjSum (A.U r s.2)) ((A.I l s.1).map .inl)
        ((A.I r s.2).map .inr) ?_ ?_ ?_ (n := l.cap) (M := 4 * l.cap) (T := n) ?_ ?_ ?_ ρ (pE b l.cap n) h0 (hb.1 _ )
        (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))).trans ?_)
      · have := cnd_ge A b n l r (spl N V b n l r (s, h))
        have e2 : Sum.elim (spl N V b n l r (s, h)).1.2 (spl N V b n l r (s, h)).2.2 = h := Sum.elim_comp_inl_inr h
        rw [e2] at this
        exact this.trans_lt (not_le.1 hh)
      · rw [disjoint_left]; simp
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
        exact inl_mem_disjSum.2 (A.sub _ _ hi)
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := mem_map.1 hx
        exact inr_mem_disjSum.2 (A.sub _ _ hi)
      · rw [card_map]; exact c1
      · rw [card_map, hc]; exact c2
      · rw [card_disjSum]
        have := A.cardU l s.1
        have := A.cardU r s.2
        omega

      · rw [mul_add ρ, mul_add ρ]
        refine add_le_add (le_of_eq (by ring)) (le_mul_of_one_le_left (by positivity) hρ)

theorem full_fail [Nonempty V] (κ : ℝ) (hκ : ∀ y, (#{v | π v = y} : ℝ) ≤ κ * Fintype.card V)
    (s : Shp) (hw : s.WF) (hb : BalAt π res s) :
    pr (fun o : Orc N V s => ¬ Fulln A s o) ≤ errF κ s := by
  simpa only [one_mul] using full_fail_of_tail A κ hκ 1 le_rfl s hw hb.tail

/-! ### Lazy phase: law of the entries, chance of a repeat, cost -/

variable (π res)
omit A

/-- Over good subtrees the entries of both lists are independent and uniform. -/
lemma ex_vals [Nonempty V] (b n : ℕ) (l r : Shp) (hc : l.cap = r.cap) (s : Orc N V l × Orc N V r)
    (h1 : Goodn π res l s.1) (h2 : Goodn π res r s.2) (F : List N → List N → ℝ) :
    𝔼 h : Inp N l ⊕ Inp N r → V, F (vls π res l (spl N V b n l r (s, h)).1)
        (vls π res r (spl N V b n l r (s, h)).2)
      = 𝔼 h : Fin l.cap ⊕ Fin l.cap → V, F (List.ofFn fun i => π (h (Sum.inl i)))
          (List.ofFn fun i => π (h (Sum.inr i))) := by
  have l1 := Goodn.len π res h1
  have l2 := (Goodn.len π res h2).trans hc.symm
  set e1 : Fin l.cap → Inp N l := fun i => (lst π res l s.1)[i.1]'(by rw [l1]; exact i.2)
  set e2 : Fin l.cap → Inp N r := fun i => (lst π res r s.2)[i.1]'(by rw [l2]; exact i.2)
  have i1 : Function.Injective e1 := fun i j h =>
    Fin.ext ((List.Nodup.getElem_inj_iff (Goodn.nodup π res h1)).1 h)
  have i2 : Function.Injective e2 := fun i j h =>
    Fin.ext ((List.Nodup.getElem_inj_iff (Goodn.nodup π res h2)).1 h)
  have he : Function.Injective (Sum.elim (Sum.inl ∘ e1) (Sum.inr ∘ e2) :
      Fin l.cap ⊕ Fin l.cap → Inp N l ⊕ Inp N r) :=
    (Sum.inl_injective.comp i1).sumElim (Sum.inr_injective.comp i2) fun a b h => by simp at h
  have key := ex_pull (V := V) (id : V → V) (fun v => by simp [filter_eq']) _ he
    (fun f => F (List.ofFn fun i => π (f (Sum.inl i))) (List.ofFn fun i => π (f (Sum.inr i))))
  rw [← key]
  refine expect_congr rfl fun h _ => ?_
  have a1 : vls π res l (spl N V b n l r (s, h)).1 = List.ofFn fun i => π (h (Sum.inl (e1 i))) := by
    have : vls π res l (spl N V b n l r (s, h)).1 = (lst π res l s.1).map fun i => π (h (Sum.inl i)) := rfl
    rw [this]
    exact List.ext_getElem (by simp [l1]) fun i hi hi' => by simp [e1]
  have a2 : vls π res r (spl N V b n l r (s, h)).2 = List.ofFn fun i => π (h (Sum.inr (e2 i))) := by
    have : vls π res r (spl N V b n l r (s, h)).2 = (lst π res r s.2).map fun i => π (h (Sum.inr i)) := rfl
    rw [this]
    exact List.ext_getElem (by simp [l2]) fun i hi hi' => by simp [e2]
  rw [a1, a2]; rfl

/-- Bound for the chance that the lazy phase meets a twin or a short list. -/
noncomputable def errG (κ : ℝ) : Shp → ℝ
  | tip _ => 0
  | join b n l r => errG κ l + errG κ r + (pT (Fin (bins b)) l.cap l.cap n + ((2 * l.cap : ℕ) : ℝ) ^ 2 * κ)

theorem good_fail_of_tail [Nonempty V] (κ : ℝ) (hκ : ∀ y, (#{v | π v = y} : ℝ) ≤ κ * Fintype.card V)
    (ρ : ℝ) (hρ : 1 ≤ ρ) : ∀ s : Shp, s.WF → TailAt π res ρ s →
    pr (fun o : Orc N V s => ¬ Goodn π res s o) ≤ ρ * errG κ s
  | tip _, _, _ => by
    refine le_of_eq ?_
    rw [pr_congr (Q := fun _ => False) fun o => by simp [Goodn]]
    simp [pr, errG]
  | join b n l r, hw, hb => by
    classical
    obtain ⟨_, _, hc, hl, hr⟩ := hw
    have p0 : 0 ≤ pT (Fin (bins b)) l.cap l.cap n := pr_nonneg _
    have κ0 : 0 ≤ κ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg (α := ℝ) _).trans
      (hκ (π (Classical.arbitrary V)))) (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V))
    have h0 := zero_le_one.trans hρ
    rw [errG, mul_add, mul_add ρ (errG κ l)]
    refine pr_join b n l r _ _ (fun o => (vls π res l o.1).Nodup ∧ (vls π res r o.2).Nodup ∧
      n ≤ (disc (eqr (res b)) (vls π res l o.1) (vls π res r o.2)
        ((vls π res l o.1).length + (vls π res r o.2).length)).length) _ _ _ (good_fail_of_tail κ hκ ρ hρ l hl hb.2.1) (good_fail_of_tail κ hκ ρ hρ r hr hb.2.2)
      (by positivity) fun s h1 h2 => ?_
    have key := ex_vals π res b n l r hc s h1 h2 (fun xs ys => if ¬ (xs.Nodup ∧ ys.Nodup ∧
      n ≤ (disc (eqr (res b)) xs ys (xs.length + ys.length)).length) then (1 : ℝ) else 0)
    refine le_trans (le_of_eq ?_) (le_trans (le_of_eq key) ?_)
    · exact expect_congr rfl fun h _ => by congr
    · refine le_trans (le_of_eq (b := pr fun h : Fin l.cap ⊕ Fin l.cap → V =>
        ¬ ((List.ofFn fun i => π (h (Sum.inl i))).Nodup ∧ (List.ofFn fun i => π (h (Sum.inr i))).Nodup ∧
          n ≤ (disc (eqr (res b)) (List.ofFn fun i => π (h (Sum.inl i))) (List.ofFn fun i => π (h (Sum.inr i)))
            ((List.ofFn fun i => π (h (Sum.inl i))).length + (List.ofFn fun i => π (h (Sum.inr i))).length)).length)) ?_) ?_
      · exact expect_congr rfl fun h _ => by congr
      · rw [mul_add]
        refine le_trans (pr_mono (Q := fun h : Fin l.cap ⊕ Fin l.cap → V =>
          (disc (eqr (res b)) (List.ofFn fun i => π (h (Sum.inl i))) (List.ofFn fun i => π (h (Sum.inr i)))
            (l.cap + l.cap)).length < n ∨ ∃ a ∈ (univ : Finset (Fin l.cap ⊕ Fin l.cap)).offDiag, π (h a.1) = π (h a.2))
          fun h hh => ?_) ((pr_or _ _).trans (add_le_add ?_ ?_))
        · by_contra hcon
          push Not at hcon
          obtain ⟨h3, h4⟩ := hcon
          refine hh ⟨List.nodup_ofFn.2 fun i j e => ?_, List.nodup_ofFn.2 fun i j e => ?_, by simpa using h3⟩
          · by_contra hne
            exact h4 (Sum.inl i, Sum.inl j) (by simpa using hne) e
          · by_contra hne
            exact h4 (Sum.inr i, Sum.inr j) (by simpa using hne) e
        · refine (pr_disc_of_tail π (res b) l.cap (l.cap + l.cap) n le_rfl ρ
            (fun I J h hi hj => hb.1 _ I J h hi hj (by omega) (by omega))).trans (le_of_eq ?_)
          rw [show (l.cap + l.cap + 1) / 2 = l.cap by omega, show (l.cap + l.cap) / 2 = l.cap by omega]
        · refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hρ)
          refine (pr_exists _ _ κ fun a ha => ?_).trans
            (mul_le_mul_of_nonneg_right ?_ κ0)
          · obtain ⟨_, _, hne⟩ := mem_offDiag.1 ha
            have := pr_coord_le π κ hκ a.1 (fun h => π (h a.2)) (fun _ => True)
              (fun h v => by simp [Function.update_of_ne hne.symm]) (fun _ _ => Iff.rfl)
            simp only [and_true] at this
            exact this.trans (mul_le_of_le_one_right κ0 (pr_le_one _))
          · have : #(univ : Finset (Fin l.cap ⊕ Fin l.cap)).offDiag ≤ (2 * l.cap) ^ 2 := by
              rw [offDiag_card, card_univ, Fintype.card_sum, Fintype.card_fin, sq, two_mul]
              exact Nat.sub_le _ _
            exact_mod_cast this

theorem good_fail [Nonempty V] (κ : ℝ) (hκ : ∀ y, (#{v | π v = y} : ℝ) ≤ κ * Fintype.card V)
    (s : Shp) (hw : s.WF) (hb : BalAt π res s) :
    pr (fun o : Orc N V s => ¬ Goodn π res s o) ≤ errG κ s := by
  simpa only [one_mul] using good_fail_of_tail π res κ hκ 1 le_rfl s hw hb.tail

open Classical in
/-- Moment of the calls of the lazy phase below a node that must deliver `T` inputs, on good trees. -/
noncomputable def Mo (z : ℝ) (s : Shp) (T : ℕ) : ℝ :=
  𝔼 o : Orc N V s, if Goodn π res s o then z ^ lzy π res s T o else 0

lemma Mo_tip (z : ℝ) (r T : ℕ) : Mo π res z (tip r) T = 1 := by
  classical
  have h : ∀ o : Orc N V (tip r), (if Goodn π res (tip r) o then z ^ lzy π res (tip r) T o else 0) = 1 := by
    intro o
    rw [if_pos (show Goodn π res (tip r) o from trivial)]
    exact pow_zero z
  have : Nonempty (Orc N V (tip r)) := ⟨()⟩
  unfold Mo
  rw [← Fintype.expect_const (ι := Orc N V (tip r)) (1 : ℝ)]
  exact expect_congr rfl fun o _ => by rw [← h o]

/-- **Cost recursion.** `A`, `B` bound the moments of the children, `q s` the chance of fewer than `T` pairs
after `s` half-steps. -/
private theorem Mo_join_using [Nonempty V] (z : ℝ) (hz : 1 ≤ z) (b n T : ℕ) (l r : Shp)
    (hc : l.cap = r.cap) (A B : ℕ → ℝ) (hA : ∀ j ≤ l.cap, Mo π res z l j ≤ A j)
    (hB : ∀ j ≤ l.cap, Mo π res z r j ≤ B j) (q : ℕ → ℝ)
    (hq : ∀ s < l.cap + l.cap, pr (fun h : Fin l.cap ⊕ Fin l.cap → V =>
      (disc (eqr (res b)) (List.ofFn fun i => π (h (Sum.inl i)))
        (List.ofFn fun i => π (h (Sum.inr i))) s).length < T) ≤ q s)
    (hG : ∀ s < l.cap + l.cap, z ^ s * (A ((s + 1) / 2) * B (s / 2))
      ≤ z ^ (s + 1) * (A ((s + 1 + 1) / 2) * B ((s + 1) / 2))) :
    Mo π res z (join b n l r) T ≤ A 0 * B 0 + ∑ s ∈ range (l.cap + l.cap), q s *
      (z ^ (s + 1) * (A ((s + 1 + 1) / 2) * B ((s + 1) / 2)) - z ^ s * (A ((s + 1) / 2) * B (s / 2))) := by
  classical
  have z0 : 0 < z := by linarith
  set G : ℕ → ℝ := fun s => z ^ s * (A ((s + 1) / 2) * B (s / 2))
  set gl : ℕ → Orc N V l → ℝ := fun j o => if Goodn π res l o then z ^ lzy π res l j o else 0
  set gr : ℕ → Orc N V r → ℝ := fun j o => if Goodn π res r o then z ^ lzy π res r j o else 0
  have l0 : ∀ j o, 0 ≤ gl j o := fun j o => by simp only [gl]; split_ifs <;> positivity
  have r0 : ∀ j o, 0 ≤ gr j o := fun j o => by simp only [gr]; split_ifs <;> positivity
  set τ : List N → List N → ℕ := fun xs ys => tauH (eqr (res b)) xs ys T
  set X : (Fin l.cap ⊕ Fin l.cap → V) → List N := fun h => List.ofFn fun i => π (h (Sum.inl i))
  set Y : (Fin l.cap ⊕ Fin l.cap → V) → List N := fun h => List.ofFn fun i => π (h (Sum.inr i))
  have hτ : ∀ h, τ (X h) (Y h) ≤ l.cap + l.cap := fun h =>
    (card_filter_le _ _).trans (by simp [X, Y])
  calc Mo π res z (join b n l r) T
      = 𝔼 s : Orc N V l × Orc N V r, 𝔼 h : Inp N l ⊕ Inp N r → V,
          if Goodn π res (join b n l r) (spl N V b n l r (s, h))
          then z ^ lzy π res (join b n l r) T (spl N V b n l r (s, h)) else 0 := by
        rw [Mo, ← ex_equiv (spl N V b n l r), ex_prod]
    _ ≤ 𝔼 s : Orc N V l × Orc N V r, 𝔼 h : Fin l.cap ⊕ Fin l.cap → V,
          z ^ τ (X h) (Y h) * (gl ((τ (X h) (Y h) + 1) / 2) s.1 * gr (τ (X h) (Y h) / 2) s.2) := by
        refine ex_le_ex fun s => ?_
        by_cases hg : Goodn π res l s.1 ∧ Goodn π res r s.2
        · rw [← ex_vals π res b n l r hc s hg.1 hg.2 (fun xs ys =>
            z ^ τ xs ys * (gl ((τ xs ys + 1) / 2) s.1 * gr (τ xs ys / 2) s.2))]
          refine ex_le_ex fun h => ?_
          simp only [gl, gr, hg.1, hg.2, if_true]
          rw [← pow_add, ← pow_add]
          split_ifs
          · refine le_of_eq (congrArg (z ^ ·) ?_)
            simp only [lzy]
            rw [add_assoc]; rfl
          · positivity
        · have nz : ∀ h, ¬ Goodn π res (join b n l r) (spl N V b n l r (s, h)) := fun h hh => hg hh.1
          simp only [nz, if_false]
          rw [Finset.expect_const_zero]
          exact expect_nonneg fun h _ => mul_nonneg (by positivity) (mul_nonneg (l0 _ _) (r0 _ _))
    _ = 𝔼 h : Fin l.cap ⊕ Fin l.cap → V, z ^ τ (X h) (Y h) *
          (Mo π res z l ((τ (X h) (Y h) + 1) / 2) * Mo π res z r (τ (X h) (Y h) / 2)) := by
        rw [expect_comm]
        refine expect_congr rfl fun h _ => ?_
        rw [← mul_expect, ex_prod]
        congr 1
        simp only [← mul_expect, ← expect_mul]
        rfl
    _ ≤ 𝔼 h : Fin l.cap ⊕ Fin l.cap → V, G (τ (X h) (Y h)) := by
        refine ex_le_ex fun h => ?_
        have := hτ h
        have a1 := hA ((τ (X h) (Y h) + 1) / 2) (by omega)
        have a2 := hB (τ (X h) (Y h) / 2) (by omega)
        have m1 : 0 ≤ Mo π res z l ((τ (X h) (Y h) + 1) / 2) := expect_nonneg fun o _ => l0 _ o
        have m2 : 0 ≤ Mo π res z r (τ (X h) (Y h) / 2) := expect_nonneg fun o _ => r0 _ o
        exact mul_le_mul_of_nonneg_left (mul_le_mul a1 a2 m2 (m1.trans a1)) (by positivity)
    _ = G 0 + ∑ s ∈ range (l.cap + l.cap), pr (fun h => s < τ (X h) (Y h)) * (G (s + 1) - G s) := by
        rw [expect_congr rfl fun h _ => abel G _ _ (hτ h), expect_add_distrib, Fintype.expect_const,
          expect_sum_comm]
        congr 1
        refine sum_congr rfl fun s _ => ?_
        rw [← expect_mul]
        congr 1
        exact expect_congr rfl fun h _ => by congr
    _ ≤ G 0 + ∑ s ∈ range (l.cap + l.cap), q s * (G (s + 1) - G s) := by
        refine add_le_add_right (sum_le_sum fun s hs => ?_) _
        rw [mem_range] at hs
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (hq s hs)) (sub_nonneg.2 (hG s hs))
        exact pr_mono fun h hh => ((lt_tauH _ _ _ _ _).1 hh).2
    _ = _ := by simp [G]

/-- A stopped cost can use a separate residue comparison for each demand. -/
theorem Mo_join_of_tail [Nonempty V]
    (z : ℝ) (hz : 1 ≤ z) (b n T : ℕ) (l r : Shp) (ρ : ℝ)
    (hb : ∀ s < l.cap + l.cap, pr (fun h : Fin l.cap ⊕ Fin l.cap → V =>
      (disc (eqr (res b)) (List.ofFn fun i => π (h (Sum.inl i)))
        (List.ofFn fun i => π (h (Sum.inr i))) s).length < T) ≤
      ρ * pT (Fin (bins b)) ((s+1)/2) (s/2) T)
    (hc : l.cap = r.cap) (A B : ℕ → ℝ) (hA : ∀ j ≤ l.cap, Mo π res z l j ≤ A j)
    (hB : ∀ j ≤ l.cap, Mo π res z r j ≤ B j)
    (hG : ∀ s < l.cap + l.cap, z ^ s * (A ((s + 1) / 2) * B (s / 2))
      ≤ z ^ (s + 1) * (A ((s + 1 + 1) / 2) * B ((s + 1) / 2))) :
    Mo π res z (Shp.join b n l r) T ≤ A 0 * B 0 + ∑ s ∈ Finset.range (l.cap + l.cap),
      ρ * pT (Fin (bins b)) ((s+1)/2) (s/2) T *
      (z ^ (s + 1) * (A ((s + 1 + 1) / 2) * B ((s + 1) / 2)) - z ^ s * (A ((s + 1) / 2) * B (s / 2))) := by
  exact Mo_join_using π res z hz b n T l r hc A B hA hB
    (fun s => ρ * pT (Fin (bins b)) ((s+1)/2) (s/2) T) hb hG

theorem Mo_join [Nonempty V] (z : ℝ) (hz : 1 ≤ z) (b n T : ℕ) (l r : Shp)
    (hb : Bal fun v => res b (π v))
    (hc : l.cap = r.cap) (A B : ℕ → ℝ) (hA : ∀ j ≤ l.cap, Mo π res z l j ≤ A j)
    (hB : ∀ j ≤ l.cap, Mo π res z r j ≤ B j) (q : ℕ → ℝ)
    (hq : ∀ s < l.cap + l.cap, pT (Fin (bins b)) ((s + 1) / 2) (s / 2) T ≤ q s)
    (hG : ∀ s < l.cap + l.cap, z ^ s * (A ((s + 1) / 2) * B (s / 2))
      ≤ z ^ (s + 1) * (A ((s + 1 + 1) / 2) * B ((s + 1) / 2))) :
    Mo π res z (join b n l r) T ≤ A 0 * B 0 + ∑ s ∈ range (l.cap + l.cap), q s *
      (z ^ (s + 1) * (A ((s + 1 + 1) / 2) * B ((s + 1) / 2)) - z ^ s * (A ((s + 1) / 2) * B (s / 2))) := by
  exact Mo_join_using π res z hz b n T l r hc A B hA hB q
    (fun s hs => (pr_disc_le π (res b) hb l.cap s T hs.le).trans (hq s hs)) hG

/-- Calls of both phases: the lazy ones on a good tree, else at most the hard cap `C`. -/
theorem total_moment [Nonempty V] (z : ℝ) (hz : 1 ≤ z) (s : Shp) (C : ℕ) (Q : Orc N V s → ℕ)
    (hgood : ∀ o, Goodn π res s o → Q o ≤ lzy π res s 1 o) (hC : ∀ o, Q o ≤ C) :
    𝔼 o, z ^ Q o ≤ Mo π res z s 1 + pr (fun o : Orc N V s => ¬ Goodn π res s o) * z ^ C := by
  classical
  rw [Mo, pr, expect_mul, ← expect_add_distrib]
  refine ex_le_ex fun o => ?_
  by_cases h : Goodn π res s o
  · simp only [h, if_true, not_true, if_false, zero_mul, add_zero]
    exact pow_le_pow_right₀ hz (hgood o h)
  · simp only [h, if_false, not_false_iff, if_true, one_mul, zero_add]
    exact pow_le_pow_right₀ hz (hC o)

end

/-! ### One-sided Chebyshev bound for the pair count -/

/-- Second moment of a sum of independent centred terms. -/
lemma iid_sq {R : Type*} [Fintype R] [Nonempty R] (h : R → ℝ) (h0 : 𝔼 r, h r = 0) : ∀ n : ℕ,
    𝔼 f : Fin n → R, ∑ i, h (f i) = 0 ∧ 𝔼 f : Fin n → R, (∑ i, h (f i)) ^ 2 = n * 𝔼 r, h r ^ 2
  | 0 => by simp
  | n + 1 => by
    obtain ⟨a, b⟩ := iid_sq h h0 n
    have sp : ∀ F : ℝ → ℝ, 𝔼 f : Fin (n + 1) → R, F (∑ i, h (f i))
        = 𝔼 x : R, 𝔼 f : Fin n → R, F (h x + ∑ i, h (f i)) := by
      intro F
      rw [← ex_equiv (Fin.consEquiv fun _ : Fin (n + 1) => R), ex_prod]
      refine expect_congr rfl fun x _ => expect_congr rfl fun f _ => ?_
      rw [Fin.sum_univ_succ]; simp [Fin.consEquiv]
    constructor
    · have := sp id
      simp only [id] at this
      rw [this]
      simp only [expect_add_distrib, Fintype.expect_const, a, h0, add_zero]
    · rw [sp fun x => x ^ 2]
      have e : ∀ x : R, 𝔼 f : Fin n → R, (h x + ∑ i, h (f i)) ^ 2 = h x ^ 2 + n * 𝔼 r, h r ^ 2 := by
        intro x
        have : ∀ f : Fin n → R, (h x + ∑ i, h (f i)) ^ 2
            = h x ^ 2 + (2 * h x) * ∑ i, h (f i) + (∑ i, h (f i)) ^ 2 := fun f => by ring
        simp only [this]
        rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, ← mul_expect, a, b]; ring
      simp only [e]
      rw [expect_add_distrib, Fintype.expect_const]; push_cast; ring

lemma ex_hit {R : Type*} [Fintype R] [DecidableEq R] (r : R) :
    𝔼 x : R, (if x = r then (1 : ℝ) else 0) = 1 / Fintype.card R := by
  rw [Fintype.expect_eq_sum_div_card]; simp

/-- Variance of the number of pairs. -/
lemma cnt_var {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] (n m : ℕ) :
    𝔼 p : (Fin n → R) × (Fin m → R), ((cnt p.1 p.2 : ℝ) - n * m / Fintype.card R) = 0 ∧
    𝔼 p : (Fin n → R) × (Fin m → R), ((cnt p.1 p.2 : ℝ) - n * m / Fintype.card R) ^ 2
      = n * m / Fintype.card R * (1 - 1 / Fintype.card R) := by
  have hc : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set c : ℝ := (Fintype.card R : ℝ)
  set k : R → R → ℝ := fun r x => (if x = r then (1 : ℝ) else 0) - 1 / c
  have k0 : ∀ r, 𝔼 x, k r x = 0 := fun r => by
    simp only [k]; rw [expect_sub_distrib, ex_hit, Fintype.expect_const, sub_self]
  have k2 : ∀ r, 𝔼 x, k r x ^ 2 = 1 / c * (1 - 1 / c) := by
    intro r
    have : ∀ x, k r x ^ 2 = (1 - 2 / c) * (if x = r then (1 : ℝ) else 0) + 1 / c ^ 2 := by
      intro x; simp only [k]; split_ifs <;> field_simp <;> ring
    simp only [this]
    rw [expect_add_distrib, ← mul_expect, ex_hit, Fintype.expect_const]
    simp only [show (Fintype.card R : ℝ) = c from rfl]
    field_simp; ring
  have s0 : ∀ x, 𝔼 r, k r x = 0 := fun x => by
    have : ∀ r, k r x = k x r := fun r => by simp only [k, eq_comm]
    simp only [this]; exact k0 x
  have e : ∀ p : (Fin n → R) × (Fin m → R), (cnt p.1 p.2 : ℝ) - n * m / c = ∑ i, ∑ j, k (p.1 i) (p.2 j) := by
    intro p
    have : (cnt p.1 p.2 : ℝ) = ∑ i, ∑ j, if p.2 j = p.1 i then (1 : ℝ) else 0 := by
      rw [← Fintype.sum_prod_type' (f := fun i j => if p.2 j = p.1 i then (1 : ℝ) else 0), sum_boole]
      simp only [cnt, eq_comm]
    simp only [k, sum_sub_distrib, this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [e]
  have h0 : ∀ g : Fin m → R, 𝔼 r, ∑ j, k r (g j) = 0 := fun g => by
    rw [expect_sum_comm]; simp [s0]
  have sw : ∀ F : (Fin n → R) × (Fin m → R) → ℝ, 𝔼 p, F p = 𝔼 g, 𝔼 f, F (f, g) := fun F => by
    rw [ex_prod, expect_comm]
  constructor
  · rw [sw]
    have : ∀ g : Fin m → R, 𝔼 f : Fin n → R, ∑ i, ∑ j, k (f i) (g j) = 0 :=
      fun g => (iid_sq (fun r => ∑ j, k r (g j)) (h0 g) n).1
    simp only [this, Finset.expect_const_zero]
  · rw [sw]
    have : ∀ g : Fin m → R, 𝔼 f : Fin n → R, (∑ i, ∑ j, k (f i) (g j)) ^ 2
        = n * 𝔼 r, (∑ j, k r (g j)) ^ 2 := fun g => (iid_sq (fun r => ∑ j, k r (g j)) (h0 g) n).2
    simp only [this]
    rw [← mul_expect, expect_comm]
    have : ∀ r, 𝔼 g : Fin m → R, (∑ j, k r (g j)) ^ 2 = m * (1 / c * (1 - 1 / c)) := fun r => by
      rw [(iid_sq (k r) (k0 r) m).2, k2]
    simp only [this]
    rw [Fintype.expect_const]; ring

theorem cantelli {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] (n m T : ℕ) (μ v : ℝ)
    (hμ : μ = n * m / Fintype.card R) (hv : v = μ * (1 - 1 / Fintype.card R)) (hT : (T : ℝ) - 1 < μ) :
    pT R n m T ≤ v / (v + (μ - T + 1) ^ 2) := by
  classical
  obtain ⟨h1, h2⟩ := cnt_var (R := R) n m
  rw [← hμ] at h1 h2
  rw [← hv] at h2
  have ha : 0 < μ - T + 1 := by linarith
  set a := μ - T + 1
  have v0 : 0 ≤ v := by rw [← h2]; exact expect_nonneg fun _ _ => by positivity
  have au : 0 < a + v / a := by positivity
  have key : pT R n m T ≤ 𝔼 p : (Fin n → R) × (Fin m → R),
      ((v / a) ^ 2 - 2 * (v / a) * ((cnt p.1 p.2 : ℝ) - μ) + ((cnt p.1 p.2 : ℝ) - μ) ^ 2) / (a + v / a) ^ 2 := by
    refine ex_le_ex fun p => ?_
    have e : (v / a) ^ 2 - 2 * (v / a) * ((cnt p.1 p.2 : ℝ) - μ) + ((cnt p.1 p.2 : ℝ) - μ) ^ 2
        = (μ - cnt p.1 p.2 + v / a) ^ 2 := by ring
    rw [e]
    split_ifs with h
    · rw [le_div_iff₀ (by positivity), one_mul]
      have : (cnt p.1 p.2 : ℝ) + 1 ≤ T := by exact_mod_cast h
      exact pow_le_pow_left₀ au.le (by simp only [a]; linarith) 2
    · positivity
  refine key.trans (le_of_eq ?_)
  rw [← expect_div, expect_add_distrib, expect_sub_distrib, ← mul_expect, h1, h2, Fintype.expect_const]
  have : v + a ^ 2 ≠ 0 := by positivity
  field_simp
  ring

end ShrincsGolfCandidate.Match
