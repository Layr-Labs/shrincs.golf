import ShrincsGolfCandidate.Match.QueryFloor
import ShrincsGolfCandidate.Match.ProgramDefs
import ShrincsGolfCandidate.Match.SkelScheme
import ShrincsGolfCandidate.S2795.Transfer

/-!
# Keygen floor (`PkKFloor.lean`)

H2. The leaves alone make `412 * 22 * 42 = 380,688` calls, for every hash and whatever the search does.
-/

namespace ShrincsGolfCandidate.S2769.Scheme

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2769.Security (Q_KEYGEN)

theorem calls_seqM_ge {α : Type} (h : Hash) {f : Nat → OracleComp HashSpec α} {c : Nat} : ∀ n i, (∀ j < i + n, c ≤ calls h (f j)) → n * c ≤ calls h (seqM f n i)
  | 0, _, _ => by rw [Nat.zero_mul]; exact Nat.zero_le _
  | n + 1, i, hf => by
    rw [seqM, calls_bind, calls_bind]
    have h1 := hf i (by omega)
    have h2 := calls_seqM_ge h n (i + 1) fun j hj => hf j (by omega)
    rw [Nat.succ_mul]; omega

theorem calls_htChainM (h : Hash) (l tree lf ch : Nat) : ∀ n st nd, calls h (htChainM l tree lf ch st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by rw [htChainM, calls_bind, calls_hQuery, calls_htChainM h l tree lf ch n]; omega

theorem calls_foldChainM (h : Hash) (l tree lf ch : Nat) (es : List Node) : ∀ n st nd, calls h (Fold.foldChainM l tree lf ch es st n nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by rw [Fold.foldChainM, calls_bind, calls_hQuery, calls_foldChainM h l tree lf ch es n]; omega

/-- Saving the active path does not change the number of chain steps. -/
theorem calls_traceM (h : Hash) (run : Nat → Nat → Node → OracleComp HashSpec Node)
    (one : ∀ st nd, calls h (run st 1 nd) = 1) (save : Bool) :
    ∀ n st nd, calls h (traceM run save n st nd) = n
  | 0, _, _ => rfl
  | n + 1, st, nd => by
    rw [traceM, calls_bind, one, calls_bind, calls_traceM h run one save n, calls_pure]
    omega

theorem calls_htLeafM_ge (h : Hash) (l tree lf : Nat) (co : List Nat) (save : Bool) :
    htL l * (htW l - 1) ≤ calls h (htLeafM l tree lf co save) := by
  have e : S2769.Fold.foldA l + 3 = htL l := by unfold S2769.Fold.foldA htL; split <;> omega
  rw [htLeafM, calls_bind, calls_bind, ← e, Nat.add_mul, ← Nat.add_assoc]
  refine le_trans (Nat.add_le_add (calls_seqM_ge h _ _ fun c _ => ?_)
    (calls_seqM_ge h _ _ fun c _ => ?_)) (Nat.le_add_right _ _)
  · exact (calls_traceM h _ (calls_htChainM h _ _ _ _ 1) _ _ _ _).ge
  · exact (calls_traceM h _ (calls_foldChainM h _ _ _ _ _ 1) _ _ _ _).ge

/-- Count actual leaves, including a possibly short last coefficient group. -/
def groupCount (size : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i => size i + groupCount size n (i + 1)

theorem calls_seqM_groups_ge {α : Type} (h : Hash) (size : Nat → Nat) {f : Nat → OracleComp HashSpec α}
    {c : Nat} : ∀ n i, (∀ j, size j * c ≤ calls h (f j)) →
      groupCount size n i * c ≤ calls h (seqM f n i)
  | 0, _, _ => by simp [groupCount]
  | n + 1, i, hf => by
    rw [groupCount, Nat.add_mul, seqM, calls_bind, calls_bind]
    exact Nat.add_le_add (hf i) ((calls_seqM_groups_ge h size n (i + 1) hf).trans (Nat.le_add_right _ _))

theorem top_group_count : groupCount (grpLeaves 3) (nGrps 3) 0 = 412 := by decide +kernel

theorem top_group_count12 : groupCount (fun g => min 12 (htN 3 - 12*g)) ((htN 3 + 11)/12) 0 = 412 := by
  decide +kernel

theorem calls_htLeavesM_ge (h : Hash) (seed : BitVec 128) (tree : Nat) : 412 * (htL 3 * (htW 3 - 1)) ≤ calls h (htLeavesM seed 3 tree none) := by
  rw [htLeavesM, calls_bind]
  rw [← top_group_count]
  refine le_trans (calls_seqM_groups_ge h (grpLeaves 3) (nGrps 3) 0 fun g => ?_) (Nat.le_add_right _ _)
  rw [calls_bind]
  exact le_trans (calls_seqM_ge h _ _ fun j _ => calls_htLeafM_ge h 3 tree _ _ _) (Nat.le_add_left _ _)

theorem floor_num : Q_KEYGEN ≤ 412 * (htL 3 * (htW 3 - 1)) := by decide +kernel

/-- Keygen makes at least `Q_KEYGEN` calls, for every hash. -/
theorem calls_keygenIdeal_ge (h : Hash) (sk : SecretKey) : Q_KEYGEN ≤ calls h (keygenIdeal sk) := by
  rw [keygenIdeal, calls_bind, htTreeM, calls_bind]
  exact floor_num.trans ((calls_htLeavesM_ge h _ 0).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

end ShrincsGolfCandidate.S2769.Scheme
