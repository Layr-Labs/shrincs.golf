import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGameR97Inv
import ShrincsGolfCandidate.Bgs4.Security.WaveD.R2925Fallback

/-!
# EXT-3 · Max-form `BlindBound` closure at 97-bit `R` (`BlindBoundMaxForm.lean`)

Assembles the r97 reduction of `DetachedGameR97` / `BlindGameR97` / `BlindGameR97Inv` into one bound
and exposes the hypothesis interfaces that EXT-1 and EXT-2 discharge.

**Main bound (`detGame_bad_le`, no hypotheses beyond the model):** for every adversary, budgets
`Q` (queries) and `L` (signatures), and every early-stream cap `N`,
```
Pr[detBad] ≤ Q · E_{t ← sampleList (L + N)}[max(c, Ycov t)] + π N + Σ_{k<N} π k · Pr[Xk_k]
```
whenever `π k` bounds `Pr[K > k]` uniformly over the tapes (`EarlyTailHyp`). The coverage
functional is evaluated at the **deterministic** load `L + N` (base `2^40` plus the early cap), so
EXT-1's max-form certificate applies verbatim at that load; the adaptive count `K` only enters
through its tail.

**`ideal_secure_maxform_r97`** packages it with the interfaces
* `MaxFormHyp` (EXT-1): `E_{t ← sampleList (L + N)}[max(c, Ycov t)] ≤ B`;
  `maxFormHyp_of_secondMoment` derives it from a second-moment (`ρ`) bound by the quadratic
  closure `max(c, y) ≤ c + y²/(4c)`;
* `EarlyTailHyp` (EXT-2): `Pr[k < K] ≤ π k` for every tape and `k ≤ N`, with `Σ_{k<N} π k ≤ μ'`
  and `π N ≤ τ` (Poisson((2 − p)Q/|G|) domination);
* `SelfCoverHyp`: one fresh digest is covered by an iid tape of length `L + N − 1` with
  probability `≤ η` (`XkT_prob_eq` reduces `Pr[Xk_k]` to exactly this).

Section 5 records the `bgs9l5-2883` (`S = 2,883 B`) per-tag table (`M_c = 138·2^121`,
`M_a = 138·2^120`, `M_1 = 150·2^121`, hit `474/2^136`, cap `c_2883 = (2^58 + 69)/(69·2^179)`) and
the `151·2^121` comparison.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase (evalSPMF_bind_const_of_probFailure_zero evalSPMF_bind_left)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-! ### 1. Generic stream laws for `sampleList` -/

theorem sampleList_length_of_mem (dist : ProbComp D) :
    ∀ (n : Nat) (l : List D), l ∈ support (sampleList dist n) → l.length = n := by
  intro n
  induction n with
  | zero => intro l hl; simp [sampleList] at hl; subst hl; rfl
  | succ n ih =>
    intro l hl
    simp only [sampleList, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hl
    obtain ⟨x, _, xs, hxs, rfl⟩ := hl
    simp [ih xs hxs]

theorem sampleList_append (dist : ProbComp D) : ∀ (L N : Nat),
    𝒮[sampleList dist L >>= fun a => sampleList dist N >>= fun b => pure (a ++ b)] =
      𝒮[sampleList dist (L + N)] := by
  intro L
  induction L with
  | zero => intro N; simp [sampleList]
  | succ L ih =>
    intro N
    rw [show L + 1 + N = (L + N) + 1 by omega]
    simp only [sampleList, bind_assoc, pure_bind, List.cons_append]
    apply evalSPMF_bind_congr'; intro x
    simpa only [bind_assoc, pure_bind] using
      evalSPMF_bind_left (ih N) (fun t => pure (x :: t))

/-- Exchangeable pick: entry `j < n` of an iid list, and the list without it, are an independent
    fresh draw and an iid list of length `n - 1`. -/
theorem sampleList_pick_law (dist : ProbComp D) : ∀ (j n : Nat), j < n →
    𝒮[sampleList dist n >>= fun t => pure (t[j]?, t.eraseIdx j)] =
      𝒮[dist >>= fun g => sampleList dist (n - 1) >>= fun t => pure (some g, t)] := by
  intro j
  induction j with
  | zero =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [sampleList]
  | succ j ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hjm : j < m := by omega
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [sampleList, bind_assoc, pure_bind, List.getElem?_cons_succ, List.eraseIdx_cons_succ,
      Nat.add_sub_cancel]
    have hstep : ∀ x : D,
        𝒮[dist >>= fun y => sampleList dist m' >>= fun ys =>
          pure (((y :: ys) : List D)[j]?, x :: (y :: ys).eraseIdx j)] =
        𝒮[dist >>= fun g => sampleList dist m' >>= fun t => pure (some g, x :: t)] := by
      intro x
      have h := evalSPMF_bind_left (ih (m' + 1) hjm) (fun p => pure (p.1, x :: p.2))
      simp only [sampleList, bind_assoc, pure_bind, Nat.add_sub_cancel] at h
      exact h
    rw [evalSPMF_bind_congr' _ hstep]
    rw [evalSPMF_bind_bind_swap]

/-! ### 2. Probability plumbing -/

private theorem probEvent_bind_eq_ev {α β : Type} (mx : ProbComp α) (my : α → ProbComp β)
    (q : β → Prop) : Pr[q | mx >>= my] = expectedValue mx (fun x => Pr[q | my x]) := by
  rw [probEvent_bind_eq_tsum]; rfl

private theorem probEvent_le_ev_ind {α : Type} (mx : ProbComp α) (q : α → Prop) (f : α → ℝ≥0∞)
    (h : ∀ x ∈ support mx, q x → 1 ≤ f x) : Pr[q | mx] ≤ expectedValue mx f := by
  classical
  rw [← expectedValue_ite_one]
  apply expectedValue_mono_of_support
  intro x hx
  split_ifs with hq
  · exact h x hx hq
  · exact bot_le

private theorem one_le_sum_of_mem {α : Type} {l : List α} {f : α → ℝ≥0∞} {a : α}
    (ha : a ∈ l) (h1 : 1 ≤ f a) : 1 ≤ (l.map f).sum := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1.trans le_self_add
    · exact (ih ha).trans le_add_self

private theorem expectedValue_finset_sum {α : Type} (mx : ProbComp α) (s : Finset Nat)
    (f : Nat → α → ℝ≥0∞) :
    expectedValue mx (fun x => ∑ k ∈ s, f k x) = ∑ k ∈ s, expectedValue mx (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold expectedValue; simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [expectedValue_add, ih]

private theorem probEvent_exists_range_le {α : Type} (mx : ProbComp α) (q : Nat → α → Prop) :
    ∀ N, Pr[fun x => ∃ k, k < N ∧ q k x | mx] ≤ ∑ k ∈ Finset.range N, Pr[q k | mx] := by
  intro N
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, nonpos_iff_eq_zero]
    rw [probEvent_eq_zero_iff]; intro x _ ⟨k, hk, _⟩; omega
  | succ N ih =>
    rw [Finset.sum_range_succ]
    calc Pr[fun x => ∃ k, k < N + 1 ∧ q k x | mx]
        ≤ Pr[fun x => (∃ k, k < N ∧ q k x) ∨ q N x | mx] := by
          apply probEvent_mono; intro x _ ⟨k, hk, hq⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
          · exact Or.inl ⟨k, hk, hq⟩
          · exact Or.inr hq
      _ ≤ _ := (probEvent_or_le _ _ _).trans (add_le_add ih le_rfl)

/-! ### 3. The main bound -/

/-- Unsigned-early-hit event read on the concatenated tape `t = base0 ++ early0` (`|base0| = L`). -/
def XkT (covered : List D → D → Prop) (L : Nat) (t : List D) (k : Nat) : Prop :=
  ∃ g, t[L + k]? = some g ∧ covered (t.eraseIdx (L + k)) g

theorem Xk_iff_XkT (covered : List D → D → Prop) {base0 early0 : List D} (k : Nat) :
    Xk covered base0 early0 k ↔ XkT covered base0.length (base0 ++ early0) k := by
  unfold Xk XkT
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- EXT-2 interface: the early-hit count `K` has tail `Pr[k < K] ≤ π k` for every tape and every
    `k ≤ N`. This is the adaptive Poisson((2 − p)Q/|G|) domination (`AdaptivePoissonDom`) read on
    the game, uniformly over the pre-sampled streams (the streams only steer the adversary). -/
def EarlyTailHyp (P : Prm G D) (adv : Adv G Msg D) (Q L N : Nat) (π : Nat → ℝ≥0∞) : Prop :=
  ∀ b ∈ support (sampleList P.dist L), ∀ e ∈ support (sampleList P.dist N), ∀ k, k ≤ N →
    Pr[fun s => k < s.core.early.length | run P adv Q L (initSt b e)] ≤ π k

/-- **Main r97 bound.** -/
theorem detGame_bad_le (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : Nat) (cc : ℝ≥0∞)
    (hoth : expectedValue P.oth (fun b => ind (b = true)) ≤ cc)
    (π : Nat → ℝ≥0∞) (htail : EarlyTailHyp P adv Q L N π) :
    Pr[detBad covered | detGame P adv Q L] ≤
      (Q : ℝ≥0∞) * expectedValue (sampleList P.dist (L + N)) (fun t => max cc (Ycov P covered t)) +
        π N + ∑ k ∈ Finset.range N, π k * Pr[fun t => XkT covered L t k | sampleList P.dist (L + N)] := by
  classical
  -- 1. the detached game is the blind game read through its core
  rw [probEvent_def, detGame_eq_blind P adv Q L N, ← probEvent_def]
  rw [probEvent_bind_eq_ev]
  -- the per-tape bound
  let F : List D → List D → ℝ≥0∞ := fun b e =>
    (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e)) + π N +
      ∑ k ∈ Finset.range N, π k * ind (XkT covered L (b ++ e) k)
  have hper : ∀ b ∈ support (sampleList P.dist L), ∀ e ∈ support (sampleList P.dist N),
      Pr[detBad covered | run P adv Q L (initSt b e) >>= fun s => pure s.core] ≤ F b e := by
    intro b hb e he
    have hbl : b.length = L := sampleList_length_of_mem P.dist L b hb
    have hel : e.length = N := sampleList_length_of_mem P.dist N e he
    rw [show (run P adv Q L (initSt b e) >>= fun s => pure s.core) =
      (fun s => s.core) <$> run P adv Q L (initSt b e) by rw [map_eq_bind_pure_comp]; rfl]
    rw [probEvent_map]
    let A : St G Msg D → Prop := fun s =>
      s.core.otherBad = true ∨ ∃ e' ∈ s.core.tag3, covered (b ++ e) e'.2.2
    let Bv : St G Msg D → Prop := fun s => N < s.core.early.length
    let Cv : St G Msg D → Prop := fun s => ∃ k, k < N ∧ (k < s.core.early.length ∧ XkT covered L (b ++ e) k)
    have hincl : ∀ s ∈ support (run P adv Q L (initSt b e)), (detBad covered ∘ fun s => s.core) s →
        (A s ∨ Bv s) ∨ Cv s := by
      intro s hs hbad
      obtain ⟨srem', hI⟩ := run_inv P b e adv Q L (initSt b e) (inv_init b e L (by omega)) s hs
      by_cases hK : s.core.early.length ≤ e.length
      · rcases detBad_imp covered hmono hI hK hbad with h1 | h1 | ⟨k, hk, hX⟩
        · exact Or.inl (Or.inl (Or.inl h1))
        · exact Or.inl (Or.inl (Or.inr h1))
        · refine Or.inr ⟨k, by omega, hk, ?_⟩
          rw [← hbl]; exact (Xk_iff_XkT covered k).mp hX
      · exact Or.inl (Or.inr (by simp only [Bv]; omega))
    calc Pr[detBad covered ∘ fun s => s.core | run P adv Q L (initSt b e)]
        ≤ Pr[fun s => (A s ∨ Bv s) ∨ Cv s | run P adv Q L (initSt b e)] := probEvent_mono hincl
      _ ≤ (Pr[A | run P adv Q L (initSt b e)] + Pr[Bv | run P adv Q L (initSt b e)]) +
            Pr[Cv | run P adv Q L (initSt b e)] :=
          (probEvent_or_le _ _ _).trans (add_le_add (probEvent_or_le _ _ _) le_rfl)
      _ ≤ ((Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e)) + π N) +
            ∑ k ∈ Finset.range N, π k * ind (XkT covered L (b ++ e) k) := by
          apply add_le_add (add_le_add ?_ ?_) ?_
          · -- potential
            calc Pr[A | run P adv Q L (initSt b e)]
                ≤ expectedValue (run P adv Q L (initSt b e)) (fun s => phi covered (b ++ e) s.core) := by
                  apply probEvent_le_ev_ind
                  intro s _ hA
                  unfold phi
                  rcases hA with h1 | ⟨e', he', hc⟩
                  · rw [ind_of h1]; exact le_self_add
                  · exact (one_le_sum_of_mem (f := fun x : G × Msg × D => ind (covered (b ++ e) x.2.2)) he'
                      (by simp only [ind_of hc, le_refl])).trans le_add_self
              _ ≤ phi covered (b ++ e) (initSt b e : St G Msg D).core +
                    (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e)) :=
                  run_phi_le covered (b ++ e) P cc hoth adv Q L (initSt b e)
              _ = (Q : ℝ≥0∞) * max cc (Ycov P covered (b ++ e)) := by
                  simp [phi, initSt, emptyCore, ind_of_not]
          · exact htail b hb e he N le_rfl
          · calc Pr[Cv | run P adv Q L (initSt b e)]
                ≤ ∑ k ∈ Finset.range N, Pr[fun s => k < s.core.early.length ∧ XkT covered L (b ++ e) k |
                    run P adv Q L (initSt b e)] :=
                  probEvent_exists_range_le _
                    (fun k (s : St G Msg D) => k < s.core.early.length ∧ XkT covered L (b ++ e) k) N
              _ ≤ ∑ k ∈ Finset.range N, π k * ind (XkT covered L (b ++ e) k) := by
                  apply Finset.sum_le_sum; intro k hk
                  by_cases hX : XkT covered L (b ++ e) k
                  · rw [ind_of hX, mul_one]
                    exact (probEvent_mono fun s _ h => h.1).trans
                      (htail b hb e he k (Finset.mem_range.mp hk).le)
                  · rw [ind_of_not hX, mul_zero, nonpos_iff_eq_zero, probEvent_eq_zero_iff]
                    intro s _ h; exact hX h.2
  -- 2. average the per-tape bound over the tapes
  have hstep : expectedValue (sampleList P.dist L) (fun b =>
      Pr[detBad covered | sampleList P.dist N >>= fun e => run P adv Q L (initSt b e) >>= fun s => pure s.core]) ≤
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => F b e)) := by
    apply expectedValue_mono_of_support; intro b hb
    rw [probEvent_bind_eq_ev]
    exact expectedValue_mono_of_support fun e he => hper b hb e he
  refine hstep.trans ?_
  -- 3. expectations over `(base0, early0)` are expectations over one tape of length `L + N`
  have hcat : ∀ f : List D → ℝ≥0∞,
      expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => f (b ++ e))) =
        expectedValue (sampleList P.dist (L + N)) f := by
    intro f
    have h1 : expectedValue (sampleList P.dist L >>= fun b => sampleList P.dist N >>= fun e => pure (b ++ e)) f =
        expectedValue (sampleList P.dist L) (fun b => expectedValue (sampleList P.dist N) (fun e => f (b ++ e))) := by
      simp only [expectedValue_bind, expectedValue_pure]
    rw [← h1]
    simp only [expectedValue_def]
    apply tsum_congr; intro t
    rw [← probOutput_evalSPMF, sampleList_append P.dist L N, probOutput_evalSPMF]
  dsimp only [F]
  rw [hcat (fun t => (Q : ℝ≥0∞) * max cc (Ycov P covered t) + π N +
    ∑ k ∈ Finset.range N, π k * ind (XkT covered L t k))]
  rw [expectedValue_add, expectedValue_add, expectedValue_finset_sum]
  apply add_le_add (add_le_add ?_ (expectedValue_le_of_le _ fun _ => le_rfl)) ?_
  · rw [show (fun t => (Q : ℝ≥0∞) * max cc (Ycov P covered t)) =
        (fun t => max cc (Ycov P covered t) * (Q : ℝ≥0∞)) by funext t; ring,
      expectedValue_mul_const, mul_comm]
  · apply Finset.sum_le_sum; intro k _
    rw [show (fun t => π k * ind (XkT covered L t k)) = (fun t => ind (XkT covered L t k) * π k) by
      funext t; ring, expectedValue_mul_const, mul_comm]
    apply mul_le_mul' le_rfl
    rw [← expectedValue_ite_one]
    apply le_of_eq; apply congrArg; funext t; unfold ind; rfl

/-- The unsigned-early-hit probability is the self-coverage of one fresh digest by an iid tape of
    length `L + N − 1` (exchangeability). -/
theorem XkT_prob_eq (P : Prm G D) (covered : List D → D → Prop) (L N k : Nat) (hk : k < N) :
    Pr[fun t => XkT covered L t k | sampleList P.dist (L + N)] =
      Pr[fun p => covered p.2 p.1 | P.dist >>= fun g => sampleList P.dist (L + N - 1) >>= fun t => pure (g, t)] := by
  have hpick := sampleList_pick_law P.dist (L + k) (L + N) (by omega)
  have h1 : Pr[fun t => XkT covered L t k | sampleList P.dist (L + N)] =
      Pr[fun o : Option D × List D => ∃ g, o.1 = some g ∧ covered o.2 g |
        sampleList P.dist (L + N) >>= fun t => pure (t[L + k]?, t.eraseIdx (L + k))] := by
    rw [show (sampleList P.dist (L + N) >>= fun t => pure (t[L + k]?, t.eraseIdx (L + k))) =
      (fun t : List D => (t[L + k]?, t.eraseIdx (L + k))) <$> sampleList P.dist (L + N) by
        rw [map_eq_bind_pure_comp]; rfl, probEvent_map]
    rfl
  rw [h1, probEvent_def, hpick, ← probEvent_def]
  rw [show (P.dist >>= fun g => sampleList P.dist (L + N - 1) >>= fun t => pure ((some g, t) : Option D × List D)) =
      (fun p : D × List D => ((some p.1, p.2) : Option D × List D)) <$>
        (P.dist >>= fun g => sampleList P.dist (L + N - 1) >>= fun t => pure (g, t)) by
      simp [map_eq_bind_pure_comp, bind_assoc], probEvent_map]
  congr 1
  funext p
  simp

/-! ### 4. Hypothesis interfaces and `ideal_secure_maxform_r97` -/

/-- EXT-1 interface (`MaxFormBound` at the capped load `L + N`). -/
def MaxFormHyp (P : Prm G D) (covered : List D → D → Prop) (L N : Nat) (cc B : ℝ≥0∞) : Prop :=
  expectedValue (sampleList P.dist (L + N)) (fun t => max cc (Ycov P covered t)) ≤ B

/-- EXT-1 interface (`BgsRhoCert`, second-moment form): `E[Ycov²] ≤ m₂` at load `L + N`. -/
def RhoHyp (P : Prm G D) (covered : List D → D → Prop) (L N : Nat) (m₂ : ℝ≥0∞) : Prop :=
  expectedValue (sampleList P.dist (L + N)) (fun t => Ycov P covered t ^ 2) ≤ m₂

/-- Self-coverage interface: one fresh digest against an iid tape of length `L + N − 1`. -/
def SelfCoverHyp (P : Prm G D) (covered : List D → D → Prop) (L N : Nat) (η : ℝ≥0∞) : Prop :=
  Pr[fun p => covered p.2 p.1 | P.dist >>= fun g => sampleList P.dist (L + N - 1) >>= fun t => pure (g, t)] ≤ η

/-- Pointwise quadratic max-form inequality `max(c, y) ≤ c + y²/(4c)` in `ℝ≥0∞`. -/
theorem max_le_quad_ennreal {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) (y : ℝ≥0∞) :
    max c y ≤ c + y ^ 2 / (4 * c) := by
  rcases le_total y c with hy | hy
  · rw [max_eq_left hy]; exact le_self_add
  rw [max_eq_right hy]
  rcases eq_or_ne y ⊤ with hyt | hyt
  · subst hyt
    have h4 : 4 * c ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hct
    simp [ENNReal.top_pow, ENNReal.top_div_of_ne_top h4]
  · have hcR := ENNReal.toReal_pos hc0 hct
    have hyR : c.toReal ≤ y.toReal := (ENNReal.toReal_le_toReal hct hyt).mpr hy
    have h4c : (4 * c) ≠ 0 := mul_ne_zero (by norm_num) hc0
    have h4ct : (4 * c) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hct
    have hrhs : c + y ^ 2 / (4 * c) = ENNReal.ofReal (c.toReal + y.toReal ^ 2 / (4 * c.toReal)) := by
      rw [ENNReal.ofReal_add hcR.le (by positivity), ENNReal.ofReal_toReal hct]
      congr 1
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hyt, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hct]
      norm_num
    have key : y.toReal ≤ c.toReal + y.toReal ^ 2 / (4 * c.toReal) := by
      rw [← sub_nonneg]
      have hexp : c.toReal + y.toReal ^ 2 / (4 * c.toReal) - y.toReal =
          (y.toReal - 2 * c.toReal) ^ 2 / (4 * c.toReal) := by
        field_simp; ring
      rw [hexp]; positivity
    rw [hrhs]
    calc y = ENNReal.ofReal y.toReal := (ENNReal.ofReal_toReal hyt).symm
      _ ≤ ENNReal.ofReal (c.toReal + y.toReal ^ 2 / (4 * c.toReal)) := ENNReal.ofReal_le_ofReal key

/-- EXT-1 fallback: a second-moment (`ρ`) certificate gives the max-form hypothesis through the
    quadratic closure `E[max(c, Y)] ≤ c + E[Y²]/(4c)` (cf. `WaveD.Kernel.M2_quad_closure`). -/
theorem maxFormHyp_of_rho (P : Prm G D) (covered : List D → D → Prop) (L N : Nat) {cc m₂ : ℝ≥0∞}
    (hc0 : cc ≠ 0) (hct : cc ≠ ⊤) (hρ : RhoHyp P covered L N m₂) :
    MaxFormHyp P covered L N cc (cc + m₂ / (4 * cc)) := by
  unfold MaxFormHyp
  calc expectedValue (sampleList P.dist (L + N)) (fun t => max cc (Ycov P covered t))
      ≤ expectedValue (sampleList P.dist (L + N)) (fun t => cc + Ycov P covered t ^ 2 / (4 * cc)) :=
        expectedValue_mono _ fun t => max_le_quad_ennreal hc0 hct _
    _ = expectedValue (sampleList P.dist (L + N)) (fun _ => cc) +
          expectedValue (sampleList P.dist (L + N)) (fun t => Ycov P covered t ^ 2 / (4 * cc)) :=
        expectedValue_add _ _ _
    _ ≤ cc + m₂ / (4 * cc) := by
        apply add_le_add (expectedValue_le_of_le _ fun _ => le_rfl)
        simp only [div_eq_mul_inv]
        rw [expectedValue_mul_const]
        exact mul_le_mul' hρ le_rfl

/-- **`ideal_secure_maxform_r97`** (abstract per-point `H_msg` game, variable `2^40 + K` tape,
    max-form closure). With EXT-1's `MaxFormHyp`, EXT-2's `EarlyTailHyp` summarized by
    `π N ≤ τ` and `Σ_{k<N} π k ≤ μ'`, and the self-coverage bound `η`:
    `Pr[detBad] ≤ Q·B + τ + μ'·η`. -/
theorem ideal_secure_maxform_r97 (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N : Nat) {cc B τ μ' η : ℝ≥0∞} (π : Nat → ℝ≥0∞)
    (hoth : expectedValue P.oth (fun b => ind (b = true)) ≤ cc)
    (hMF : MaxFormHyp P covered L N cc B)
    (hTail : EarlyTailHyp P adv Q L N π) (hτ : π N ≤ τ) (hμ : ∑ k ∈ Finset.range N, π k ≤ μ')
    (hη : SelfCoverHyp P covered L N η) :
    Pr[detBad covered | detGame P adv Q L] ≤ (Q : ℝ≥0∞) * B + τ + μ' * η := by
  refine (detGame_bad_le P covered hmono adv Q L N cc hoth π hTail).trans ?_
  apply add_le_add (add_le_add (mul_le_mul' le_rfl hMF) hτ)
  calc ∑ k ∈ Finset.range N, π k * Pr[fun t => XkT covered L t k | sampleList P.dist (L + N)]
      ≤ ∑ k ∈ Finset.range N, π k * η := by
        apply Finset.sum_le_sum; intro k hk
        rw [XkT_prob_eq P covered L N k (Finset.mem_range.mp hk)]
        exact mul_le_mul' le_rfl hη
    _ = (∑ k ∈ Finset.range N, π k) * η := (Finset.sum_mul _ _ _).symm
    _ ≤ μ' * η := mul_le_mul' hμ le_rfl

/-- Final arithmetic glue: once `Q·B + τ + μ'·η ≤ Q / 2^bits`, the r97 game is `bits`-secure. -/
theorem ideal_secure_maxform_r97_target (P : Prm G D) (covered : List D → D → Prop)
    (hmono : ∀ (l1 l2 : List D) (g : D), (∀ y ∈ l1, y ∈ l2) → covered l1 g → covered l2 g)
    (adv : Adv G Msg D) (Q L N bits : Nat) {cc B τ μ' η : ℝ≥0∞} (π : Nat → ℝ≥0∞)
    (hoth : expectedValue P.oth (fun b => ind (b = true)) ≤ cc)
    (hMF : MaxFormHyp P covered L N cc B)
    (hTail : EarlyTailHyp P adv Q L N π) (hτ : π N ≤ τ) (hμ : ∑ k ∈ Finset.range N, π k ≤ μ')
    (hη : SelfCoverHyp P covered L N η)
    (harith : (Q : ℝ≥0∞) * B + τ + μ' * η ≤ (Q : ℝ≥0∞) / 2 ^ bits) :
    Pr[detBad covered | detGame P adv Q L] ≤ (Q : ℝ≥0∞) / 2 ^ bits :=
  (ideal_secure_maxform_r97 P covered hmono adv Q L N π hoth hMF hTail hτ hμ hη).trans harith

end ShrincsGolfCandidate.Bgs4.Ext2899.R97

/-! ### 5. `bgs9l5-2883` (`S = 2,883 B`) per-tag table (`M_c = 138·2^121`, `M_a = 138·2^120`, `M_1 = 150·2^121`, hit `474/2^136`) -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97.Table2899

open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open ShrincsGolfCandidate.Bgs4.Security.WaveD.R2925 (cNum2883 cDen2883 w2883_stepCost_biased)
open scoped ENNReal

/-- `bgs9l5-2883` (`S = 2,883 B`) `wavedWidths` (`M_1 = 2^129`) snap-in:
    `M_c = 138·2^121`, `M_a = 138·2^120`, hit `474/2^(128+8)`. -/
def W2899 : Widths := wavedWidths (138 * 2 ^ 121) (138 * 2 ^ 120) 474 8

/-- Every non-`H_msg` tag of `W2899` costs at most `c = 1/M_a + 1/M_a² = (M_a + 1)/M_a²` (the
    Merkle row, `2^9/138 ≈ 3.7101u`; the `H_wots` row is `474/128 ≈ 3.7031u`). -/
theorem W2899_table :
    tableCheck W2899 (138 * 2 ^ 120 + 1) ((138 * 2 ^ 120) ^ 2) = true :=
  bgs9l5_waved_table

theorem W2899_stepCost (t : Tag) :
    tagCost W2899 t ≤ fr (138 * 2 ^ 120 + 1) ((138 * 2 ^ 120) ^ 2) :=
  bgs9l5_waved_stepCost t

/-- The `H_wots` row is strictly below the Merkle row at `138`, so `c` is the Merkle row. -/
theorem W2899_hwots_lt_merkle :
    (474 : ℝ) / 2 ^ 136 + 1 / 2 ^ 256 < 1 / (138 * 2 ^ 120) + 1 / (138 * 2 ^ 120) ^ 2 := by
  norm_num

/-- Comparison at `M_c = 151·2^121` with the same hit: there the `H_wots` row `474/2^136` dominates
    (`3.7031u > 2^9/151 ≈ 3.3907u`), so `c` must be the `H_wots` row `(474·2^120 + 1)/2^256`. -/
theorem W151_hit474_table :
    tableCheck (wavedWidths (151 * 2 ^ 121) (151 * 2 ^ 120) 474 8) (474 * 2 ^ 120 + 1) (2 ^ 256) = true := by
  decide

theorem W151_merkle_row_fails :
    tableCheck (wavedWidths (151 * 2 ^ 121) (151 * 2 ^ 120) 474 8)
      (151 * 2 ^ 120 + 1) ((151 * 2 ^ 120) ^ 2) = false := by
  decide

/-- At `|G| = 2^97` the adaptive early-hit charge `(2 − p)/|G| ≈ 2^-96` exceeds the `bgs9l5-2883`
    `wavedWidths` cap by about `2^31`: early hits cannot be a bad event (hence the variable tape). -/
theorem r97_hit_exceeds_c2899 :
    ((138 * 2 ^ 120 + 1 : ℕ) : ℝ) / ((138 * 2 ^ 120) ^ 2 : ℕ) < 2 / 2 ^ 97 := by
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_num

/-- Exact locked `bgs9l5-2883` (`S = 2,883 B`) widths: `M_c = 138·2^121`, `M_a = 138·2^120`,
    `M_1 = 150·2^121`, hit `474/2^136`. -/
def W2883 : Widths := widths2883

/-- Every non-`H_msg` tag of `bgs9l5-2883` costs at most `c_2883 − 2^-182 = (2^61 + 483)/(69·2^182)`. -/
theorem W2883_table :
    tableCheck W2883 (2 ^ 61 + 483) (69 * 2 ^ 182) = true :=
  bgs9l5_table

theorem W2883_stepCost (t : Tag) :
    tagCost W2883 t ≤ fr (2 ^ 61 + 483) (69 * 2 ^ 182) :=
  bgs9l5_stepCost t

/-- With the `2^-182` FRAC bias slack, every non-`H_msg` tag of `bgs9l5-2883` costs at most
    `c_2883 = (2^58 + 69)/(69·2^179)`. -/
theorem W2883_stepCost_biased (t : Tag) :
    tagCost W2883 t + fr 1 (2 ^ 182) ≤ fr cNum2883 cDen2883 :=
  w2883_stepCost_biased t

/-- At `|G| = 2^97` the adaptive early-hit charge `2/2^97` exceeds `c_2883 = (2^58 + 69)/(69·2^179)`. -/
theorem r97_hit_exceeds_c2883 :
    (cNum2883 : ℝ) / cDen2883 < 2 / 2 ^ 97 :=
  ShrincsGolfCandidate.Bgs4.Security.WaveD.R2925.r97_hit_exceeds_c2883

end ShrincsGolfCandidate.Bgs4.Ext2899.R97.Table2899
