-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S54F.Fold
import ShrincsGolfCandidate.S2795.RedFts

namespace ShrincsGolfCandidate.S54F

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery evalWithAnswerFn_hQuery compBlocks compBlocks_bind compBlocks_pure compBlocks_hQuery)
open ShrincsGolfCandidate.S2795.Red (Within within_bind within_hQuery)

namespace Row

variable {r : Row} {h : Hash} {Q : Query → Prop} {a : Address}

theorem first_spec (r : Row) (c p n j d : Nat) (hd : d ≤ j+n) :
    r.first c p n j ≤ d ↔ ∃ k, j ≤ k ∧ k < d ∧ r.schedule c k = p := by
  induction n generalizing j with
  | zero => rw [first]; omega
  | succ n ih =>
    rw [first]
    split
    · rename_i e
      exact ⟨fun h => ⟨j, le_rfl, h, e⟩, fun ⟨_, h1, h2, _⟩ => by omega⟩
    · rename_i e
      rw [ih _ (by omega)]
      exact ⟨fun ⟨k, h1, h2, eq⟩ => ⟨k, by omega, h2, eq⟩, fun ⟨k, h1, h2, eq⟩ =>
        ⟨k, by have : k ≠ j := fun he => e (he ▸ eq); omega, h2, eq⟩⟩

theorem covers_iff {d : Digits} (hd : r.Valid d) :
    r.Covers d ↔ ∀ p < r.m+3, ∃ c < r.size, r.plain ≤ c ∧ ∃ j < d c, r.schedule c j = p := by
  have one (p c : Nat) (hc : c < r.size) :
      r.cap c p ≤ d c ↔ r.plain ≤ c ∧ ∃ j < d c, r.schedule c j = p := by
    have hh := hd.1 c hc
    unfold cap
    split
    · omega
    · rename_i hn
      rw [first_spec _ _ _ _ _ _ (by unfold top; omega)]
      simp [Nat.le_of_not_lt hn]
  exact ⟨fun H p hp => let ⟨c,hc,h⟩ := H p hp; ⟨c,hc,(one p c hc).mp h⟩,
    fun H p hp => let ⟨c,hc,h⟩ := H p hp; ⟨c,hc,(one p c hc).mpr h⟩⟩

theorem pair_congr {v w : Table} {c : Nat} (hc : r.plain ≤ c) (st : Nat)
    (e : ∀ i < c, r.endAt v i = r.endAt w i) :
    r.pair v (r.ix c st) = r.pair w (r.ix c st) := by
  have hh : r.left (r.ix c st) < c ∧ (¬ r.pad (r.ix c st) → r.left (r.ix c st)+1 < c) :=
    (r.earlier hc _).2
  unfold pair
  rw [e _ hh.1]
  split <;> [rfl; rw [e _ (hh.2 ‹_›)]]

theorem query_congr {v w : Table} {c : Nat} (st : Nat) (x : Node)
    (e : ∀ i < c, r.endAt v i = r.endAt w i) :
    r.query a v c st x = r.query a w c st x := by
  unfold query
  split
  · rfl
  · rw [pair_congr (by omega) st e]

def Steps (r : Row) (a : Address) (h : Hash) (Q : Query → Prop) (v : Table)
    (c lo hi : Nat) (t : Nat → Node) : Prop :=
  ∀ i, lo ≤ i → i < hi →
    Q (r.query a v c i (t i)) ∧ t (i+1) = chainNodeOf (h (r.query a v c i (t i)))

theorem walk_spec {v : Table} {c : Nat} (n st : Nat) (x : Node)
    (hw : Within h Q (r.walkM a v c n st x)) :
    let t := evalWithAnswerFn h (r.walkM a v c n st x)
    t st = x ∧ r.Steps a h Q v c st (st+n) t := by
  induction n generalizing st x with
  | zero =>
    exact ⟨rfl, fun i h1 h2 => by omega⟩
  | succ n ih =>
    rw [walkM, within_bind, within_hQuery, within_bind] at hw
    simp only [walkM, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have ht := ih _ _ hw.2.1
    refine ⟨if_pos trivial, fun i hlo hhi => ?_⟩
    dsimp only
    rw [if_neg (show i+1 ≠ st by omega)]
    by_cases he : i = st
    · subst i
      rw [if_pos rfl]
      exact ⟨hw.1, ht.1⟩
    · rw [if_neg he]
      exact ht.2 i (by omega) (by omega)

def Runs (r : Row) (a : Address) (h : Hash) (Q : Query → Prop) (d : Digits)
    (x : Sends) (n : Nat) (v : Table) : Prop :=
  ∀ c < n, v c (r.start d c) = x c ∧ r.Steps a h Q v c (r.start d c) (r.top c) (v c)

theorem run_spec {d : Digits} {x : Sends} {n : Nat} (hd : ∀ c < n, d c ≤ r.top c)
    (hw : Within h Q (r.runM a d x n)) :
    r.Runs a h Q d x n (evalWithAnswerFn h (r.runM a d x n)) := by
  induction n with
  | zero => exact fun _ hc => by omega
  | succ n ih =>
    rw [runM, within_bind, within_bind] at hw
    have prev := ih (fun c hc => hd c (by omega)) hw.1
    have last := walk_spec _ _ _ hw.2.1
    rw [runM, evalWithAnswerFn_bind, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    generalize evalWithAnswerFn h (r.runM a d x n) = v at *
    generalize evalWithAnswerFn h (r.walkM a v n (d n) (r.start d n) (x n)) = t at *
    have eq (c : Nat) (hc : c < n+1) (i : Nat) (z : Node) :
        r.query a (Function.update v n t) c i z = r.query a v c i z :=
      query_congr _ _ (fun j hj => by unfold endAt; rw [Function.update_of_ne (show j ≠ n by omega)])
    intro c hc
    by_cases he : c = n
    · subst c
      rw [Function.update_self]
      refine ⟨last.1, fun i h1 h2 => ?_⟩
      rw [eq n hc]
      exact last.2 i h1 (by unfold start; have := hd n hc; omega)
    · rw [Function.update_of_ne he]
      have h0 := prev c (by omega)
      refine ⟨h0.1, fun i h1 h2 => ?_⟩
      rw [eq c hc]
      exact h0.2 i h1 h2

theorem suffix {d : Digits} {v w : Table} {seed : Sends} {n : Nat}
    (hv : r.Runs a h (fun _ => True) r.top seed n v)
    (hw : r.Runs a h Q d (r.reveal v d) n w) :
    ∀ c < n, r.endAt w c = r.endAt v c := by
  intro c
  induction c using Nat.strong_induction_on with
  | h c ih =>
    intro hc
    have aux (i : Nat) (hi : r.start d c ≤ i) (hi' : i ≤ r.top c) : w c i = v c i := by
      induction i, hi using Nat.le_induction with
      | base => exact (hw c hc).1
      | succ i hlo rec =>
        rw [((hw c hc).2 i hlo hi').2, ((hv c hc).2 i (by simp [start]) hi').2,
          rec (by omega), query_congr (w := v) _ _ (fun j hj => ih j hj (by omega))]
    exact aux _ (Nat.sub_le _ _) le_rfl

theorem honest {d : Digits} (hd : r.Admissible d) (a : Address) (nonce : Nat)
    (h : Hash) (seed : Sends) (hn : nonce < mNonce r.layer) :
    let g := evalWithAnswerFn h (r.generateM a nonce seed)
    evalWithAnswerFn h (r.signM a nonce seed d) = some (g.1, r.reveal g.2 d) ∧
    evalWithAnswerFn h (r.verifyM a nonce d (r.reveal g.2 d)) =
      some (evalWithAnswerFn h (r.keygenM a nonce seed)) := by
  let v := evalWithAnswerFn h (r.runM a r.top seed r.size)
  let w := evalWithAnswerFn h (r.runM a d (r.reveal v d) r.size)
  have hv : r.Runs a h (fun _ => True) r.top seed r.size v :=
    run_spec (fun _ _ => le_rfl) (fun _ _ => trivial)
  have hw : r.Runs a h (fun _ => True) d (r.reveal v d) r.size w :=
    run_spec (fun i hi => by have := hd.1.1 i hi; unfold top; omega) (fun _ _ => trivial)
  have e := suffix hv hw
  have he : r.roots w = r.roots v := by
    unfold roots
    rw [e _ (by unfold size; omega), e _ (by unfold size; omega), e _ (by unfold size; omega)]
  simp only [signM, verifyM, if_pos (And.intro hn hd), keygenM, generateM, foldM, leafM, finish,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure, evalWithAnswerFn_hQuery]
  unfold w v at he
  rw [he]; exact ⟨trivial,rfl⟩




end Row
end ShrincsGolfCandidate.S54F
