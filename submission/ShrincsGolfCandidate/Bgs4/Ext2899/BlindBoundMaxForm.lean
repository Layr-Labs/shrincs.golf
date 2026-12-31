import ShrincsGolfCandidate.Bgs4.Ext2899.BlindGameR97Inv
import ShrincsGolfCandidate.Bgs4.Security.WaveD.R2925Fallback
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97ProbBase (evalSPMF_bind_const_of_probFailure_zero evalSPMF_bind_left)
open scoped ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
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
def XkT (covered : List D → D → Prop) (L : Nat) (t : List D) (k : Nat) : Prop :=
  ∃ g, t[L + k]? = some g ∧ covered (t.eraseIdx (L + k)) g
theorem Xk_iff_XkT (covered : List D → D → Prop) {base0 early0 : List D} (k : Nat) :
    Xk covered base0 early0 k ↔ XkT covered base0.length (base0 ++ early0) k := by
  unfold Xk XkT
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
def EarlyTailHyp (P : Prm G D) (adv : Adv G Msg D) (Q L N : Nat) (π : Nat → ℝ≥0∞) : Prop :=
  ∀ b ∈ support (sampleList P.dist L), ∀ e ∈ support (sampleList P.dist N), ∀ k, k ≤ N →
    Pr[fun s => k < s.core.early.length | run P adv Q L (initSt b e)] ≤ π k
def MaxFormHyp (P : Prm G D) (covered : List D → D → Prop) (L N : Nat) (cc B : ℝ≥0∞) : Prop :=
  expectedValue (sampleList P.dist (L + N)) (fun t => max cc (Ycov P covered t)) ≤ B
def RhoHyp (P : Prm G D) (covered : List D → D → Prop) (L N : Nat) (m₂ : ℝ≥0∞) : Prop :=
  expectedValue (sampleList P.dist (L + N)) (fun t => Ycov P covered t ^ 2) ≤ m₂
def SelfCoverHyp (P : Prm G D) (covered : List D → D → Prop) (L N : Nat) (η : ℝ≥0∞) : Prop :=
  Pr[fun p => covered p.2 p.1 | P.dist >>= fun g => sampleList P.dist (L + N - 1) >>= fun t => pure (g, t)] ≤ η
end ShrincsGolfCandidate.Bgs4.Ext2899.R97
namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97.Table2899
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open scoped ENNReal
def W2899 : Widths := wavedWidths (134 * 2 ^ 121) (134 * 2 ^ 120) 489 8
end ShrincsGolfCandidate.Bgs4.Ext2899.R97.Table2899
