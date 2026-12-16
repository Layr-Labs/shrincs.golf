-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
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

open ShrincsGolfCandidate.S54F (Row Table Address Digits Sends)
open ShrincsGolfCandidate.S2769.Fold (row)

theorem calls_seqM_const {α : Type} (h : Hash) {f : Nat → OracleComp HashSpec α}
    {c : Nat} (hf : ∀ j, calls h (f j) = c) : ∀ n i, calls h (seqM f n i) = n * c
  | 0, _ => by rw [seqM, calls_pure, Nat.zero_mul]
  | n + 1, i => by
    rw [seqM, calls_bind, hf, calls_bind, calls_seqM_const h hf n (i+1), calls_pure,
      Nat.add_zero, Nat.succ_mul, Nat.add_comm]

theorem calls_walkM (h : Hash) (r : Row) (a : Address) (v : Table) (c : Nat) :
    ∀ n st x, calls h (r.walkM a v c n st x) = n
  | 0, _, _ => rfl
  | n+1, st, x => by
    rw [Row.walkM, calls_bind, calls_hQuery, calls_bind, calls_walkM h r a v c n, calls_pure]
    omega

theorem calls_runM (h : Hash) (r : Row) (a : Address) (d : Digits) (x : Sends) (n : Nat) :
    calls h (r.runM a d x n) = ∑ c ∈ Finset.range n, d c := by
  induction n with
  | zero => rw [Row.runM, calls_pure, Finset.sum_range_zero]
  | succ n ih =>
    rw [Row.runM, calls_bind, ih, calls_bind, calls_walkM, calls_pure,
      Nat.add_zero, Finset.sum_range_succ]

theorem calls_htLeafM (h : Hash) (l tree lf : Nat) (co : List Nat) (save : Bool) :
    calls h (htLeafM l tree lf co save) = ∑ c ∈ Finset.range (row l).size, (row l).top c := by
  rw [htLeafM, calls_bind, calls_runM, calls_pure, Nat.add_zero]

theorem calls_htLeavesM (h : Hash) (seed : BitVec 128) (l tree : Nat) (active : Option Nat) :
    calls h (htLeavesM seed l tree active) =
      htCalls l + htN l * ∑ c ∈ Finset.range (row l).size, (row l).top c := by
  rw [htLeavesM, calls_bind, coefsM, calls_bind, calls_seqM_const h (fun _ => calls_hQuery _ _),
    calls_pure, Nat.add_zero, Nat.mul_one, calls_bind,
    calls_seqM_const h (fun j => calls_htLeafM h l tree j _ _), calls_pure, Nat.add_zero]

theorem calls_top_leaves (h : Hash) (seed : BitVec 128) (tree : Nat) (active : Option Nat) :
    calls h (htLeavesM seed 3 tree active) = 166 + 380688 := by
  rw [calls_htLeavesM]
  have e : (row 3).top = fun _ => 42 := by
    funext c
    change 43 - (if c < 0 then 1 else 0) - 1 = 42
    rw [if_neg (Nat.not_lt_zero c)]
  rw [e, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rfl

theorem calls_htLeavesM_ge (h : Hash) (seed : BitVec 128) (tree : Nat) :
    412 * (htL 3 * (htW 3 - 1)) ≤ calls h (htLeavesM seed 3 tree none) := by
  rw [calls_top_leaves]
  decide

theorem floor_num : Q_KEYGEN ≤ 412 * (htL 3 * (htW 3 - 1)) := by decide +kernel

/-- Keygen makes at least `Q_KEYGEN` calls, for every hash. -/
theorem calls_keygenIdeal_ge (h : Hash) (sk : SecretKey) : Q_KEYGEN ≤ calls h (keygenIdeal sk) := by
  rw [keygenIdeal, calls_bind, htTreeM, calls_bind]
  exact floor_num.trans ((calls_htLeavesM_ge h _ 0).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))

end ShrincsGolfCandidate.S2769.Scheme
