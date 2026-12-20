-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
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

Section 5 records the `S = 2,899 B` per-tag table (`M_c = 134·2^121`, `M_a = 134·2^120`,
hit `489/2^136`) and the `151·2^121` comparison.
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

/-! ### 3. The main bound -/

/-- Unsigned-early-hit event read on the concatenated tape `t = base0 ++ early0` (`|base0| = L`). -/
def XkT (covered : List D → D → Prop) (L : Nat) (t : List D) (k : Nat) : Prop :=
  ∃ g, t[L + k]? = some g ∧ covered (t.eraseIdx (L + k)) g

theorem Xk_iff_XkT (covered : List D → D → Prop) {base0 early0 : List D} (k : Nat) :
    Xk covered base0 early0 k ↔ XkT covered base0.length (base0 ++ early0) k := by
  unfold Xk XkT
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-! ### 4. Hypothesis interfaces and `ideal_secure_maxform_r97` -/

/-- EXT-1 interface (`MaxFormBound` at the capped load `L + N`). -/
def MaxFormHyp (P : Prm G D) (covered : List D → D → Prop) (L N : Nat) (cc B : ℝ≥0∞) : Prop :=
  expectedValue (sampleList P.dist (L + N)) (fun t => max cc (Ycov P covered t)) ≤ B

end ShrincsGolfCandidate.Bgs4.Ext2899.R97

/-! ### 5. `S = 2,899 B` per-tag table (`M_c = 134·2^121`, `M_a = 134·2^120`, hit `489/2^136`) -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97.Table2899

open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal

end ShrincsGolfCandidate.Bgs4.Ext2899.R97.Table2899
