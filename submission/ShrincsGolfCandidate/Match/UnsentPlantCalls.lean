-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.BudHard

/-! A retryable search stops on exhaustion or a twin. The log charges every
call, including guard hits. Only a fresh physical address consumes a draw. -/

namespace ShrincsGolfCandidate.S2769
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Red (asked asked_bind)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks)

namespace Signer

theorem asked_le_blocks (h : Hash) {α : Type} (p : OracleComp HashSpec α) :
    (asked h p).length ≤ compBlocks h p := by
  rw [compBlocks_asked]
  generalize asked h p = qs
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    rw [List.length_cons, List.map_cons, List.sum_cons, Query.blocks]
    omega

theorem fullU_calls (h : Hash) (c : Ctx) (A : Judge) (w : Nat → Nat)
    (hc : Bud.One c) (hw : Bud.Weigh h c w) (t : Tr) (k : Nat) :
    (asked h (fullU c A t k)).length ≤ t.cap + t.lazyHard w k :=
  (asked_le_blocks h _).trans (Bud.full_bound h c w hc hw A k t)

end Signer

namespace Red.Memo

abbrev Raw := BitVec 256

/-- Some queries, e.g. folded leaves, can already have an answer in the plant. -/
abbrev Fixed := Query → Option Raw

structure Run (α : Type) where
  out : α
  keys : List Query
  tape : List Query

variable {α : Type} (fixed : Fixed) (f : Nat → Raw)

def insert (ks : List Query) (q : Query) : List Query :=
  if (fixed q).isSome || ks.contains q then ks else ks ++ [q]

def answer (ks : List Query) (q : Query) : Raw :=
  (fixed q).getD (f (ks.idxOf q))

/-- The order on keys is the order of first reads. An alias consumes
another tick but references the original index. -/
noncomputable def run : OracleComp HashSpec α → List Query → Run α :=
  OracleComp.construct (fun a ks => ⟨a, ks, []⟩) fun q _ next ks =>
    let r := next (answer fixed f ks q) (insert fixed ks q)
    ⟨r.out, r.keys, q :: r.tape⟩

theorem query (q : Query) (g : Raw → OracleComp HashSpec α) (ks : List Query) :
    run fixed f ((liftM (HashSpec.query q) : OracleComp HashSpec Raw) >>= g) ks =
      let r := run fixed f (g (answer fixed f ks q)) (insert fixed ks q)
      ⟨r.out, r.keys, q :: r.tape⟩ := rfl

theorem extends_keys (p : OracleComp HashSpec α) (ks : List Query) :
    ks <+: (run fixed f p ks).keys := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => exact List.prefix_rfl
  | query_bind q g ih =>
    erw [query]
    refine List.IsPrefix.trans ?_ (ih _ _)
    unfold insert
    split
    · exact List.prefix_rfl
    · exact List.prefix_append _ _

theorem distinct (p : OracleComp HashSpec α) (ks : List Query) (h : ks.Nodup) :
    (run fixed f p ks).keys.Nodup := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => exact h
  | query_bind q g ih =>
    erw [query]
    apply ih
    unfold insert
    split
    · exact h
    · rename_i hn
      have hq : q ∉ ks := by intro e; exact hn (by simp [e])
      simp [List.nodup_append, h]
      rintro a ha rfl
      exact hq ha

theorem length (p : OracleComp HashSpec α) (ks : List Query) :
    (run fixed f p ks).keys.length ≤ ks.length + (run fixed f p ks).tape.length := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => exact le_rfl
  | query_bind q g ih =>
    erw [query]
    dsimp only [List.length_cons]
    have := ih (answer fixed f ks q) (insert fixed ks q)
    have h : (insert fixed ks q).length ≤ ks.length + 1 := by unfold insert; split <;> simp
    omega

/-- No key used for the stream is also assigned a fixed answer. -/
theorem fresh (p : OracleComp HashSpec α) (ks : List Query) (h : ∀ q ∈ ks, fixed q = none) :
    ∀ q ∈ (run fixed f p ks).keys, fixed q = none := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => exact h
  | query_bind q g ih =>
    erw [query]
    apply ih
    unfold insert
    split
    · exact h
    · rename_i hn
      have e : fixed q = none := by cases he : fixed q <;> simp_all
      intro a ha
      rcases List.mem_append.mp ha with hk | hl
      · exact h a hk
      · rw [List.mem_singleton.mp hl, e]

/-- Address number n is chosen before looking at answer number n. -/
theorem dep (p : OracleComp HashSpec α) (ks : List Query) {g : Nat → Raw}
    {n : Nat} (h : ∀ i < n, f i = g i) :
    (run fixed f p ks).keys[n]? = (run fixed g p ks).keys[n]? := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => rfl
  | query_bind q k ih =>
    erw [query, query]
    dsimp only
    by_cases hn : n < (insert fixed ks q).length
    · have old (u : Nat → Raw) (a : Raw) :
          (run fixed u (k a) (insert fixed ks q)).keys[n]? = (insert fixed ks q)[n]? := by
        obtain ⟨l, e⟩ := extends_keys fixed u (k a) (insert fixed ks q)
        rw [← e, List.getElem?_append_left hn]
      rw [old, old]
    · have eq : answer fixed f ks q = answer fixed g ks q := by
        unfold answer
        cases e : fixed q with
        | some => rfl
        | none =>
          simp only [Option.getD_none]
          apply h
          by_cases hq : q ∈ ks
          · simp [insert, hq] at hn
            exact (List.idxOf_lt_length_iff.mpr hq).trans_le hn
          · simp [insert, e, hq] at hn
            rw [List.idxOf_eq_length hq]
            omega
      rw [eq]
      exact ih _ _

/-- A read's stream index remains the same in the final log. -/
theorem first_read (p : OracleComp HashSpec α) (ks : List Query) (q : Query)
    (e : fixed q = none) :
    (run fixed f p (insert fixed ks q)).keys[ks.idxOf q]? = some q := by
  obtain ⟨l, eq⟩ := extends_keys fixed f p (insert fixed ks q)
  rw [← eq]
  by_cases hq : q ∈ ks
  · rw [show insert fixed ks q = ks by simp [insert, hq],
      List.getElem?_append_left (List.idxOf_lt_length_iff.mpr hq), List.getElem?_idxOf hq]
  · rw [show insert fixed ks q = ks ++ [q] by simp [insert, e, hq],
      List.idxOf_eq_length hq, List.append_assoc, List.getElem?_append_right le_rfl]
    simp

/-- Agreement at the physical keys replays the *entire* computation,
including the result of a failed search and all repeated calls. -/
theorem replay (p : OracleComp HashSpec α) (ks : List Query) (h : Hash)
    (hf : ∀ q ∈ (run fixed f p ks).tape, ∀ a, fixed q = some a → h q = a)
    (hk : ∀ i q, (run fixed f p ks).keys[i]? = some q → h q = f i) :
    evalWithAnswerFn h p = (run fixed f p ks).out ∧ asked h p = (run fixed f p ks).tape := by
  induction p using OracleComp.inductionOn generalizing ks with
  | pure => exact ⟨rfl,rfl⟩
  | query_bind q g ih =>
    erw [query] at hf hk ⊢
    dsimp only at hf hk ⊢
    have eq : h q = answer fixed f ks q := by
      unfold answer
      cases e : fixed q with
      | some a => exact hf q (by simp) a e
      | none => exact hk _ _ (first_read fixed f _ ks q e)
    have z := ih (answer fixed f ks q) (insert fixed ks q)
      (fun r hr => hf r (List.mem_cons_of_mem _ hr)) hk
    have ev : evalWithAnswerFn h (hQuery q >>= g) = evalWithAnswerFn h (g (h q)) :=
      evalWithAnswerFn_bind ..
    have aq : asked h (hQuery q >>= g) = q :: asked h (g (h q)) := asked_bind h (hQuery q) g
    erw [ev, aq, eq, z.1, z.2]
    exact ⟨rfl, rfl⟩

/-- A witness oracle for an arbitrary stream. This also lets us apply
worst-case bounds stated for a single deterministic hash. -/
def oracle (ks : List Query) : Hash := fun q => answer fixed f ks q

theorem realizes (p : OracleComp HashSpec α) :
    let r := run fixed f p []
    let h := oracle fixed f r.keys
    evalWithAnswerFn h p = r.out ∧ asked h p = r.tape := by
  intro r h
  apply replay
  · intro q _ a e
    simp [h, oracle, answer, e]
  · intro i q hi
    have e := fresh fixed f p [] (by simp) q (List.mem_of_getElem? hi)
    obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    exact (show (fixed r.keys[i]).getD (f (r.keys.idxOf r.keys[i])) = f i by
      rw [e, Option.getD_none, (distinct fixed f p [] (by simp)).idxOf_getElem])

theorem fullU_len (c : Ctx) (A : Judge) (w : Nat → Nat)
    (hc : Bud.One c) (hw : ∀ h, Bud.Weigh h c w) (t : Tr) (k : Nat) :
    let r := run fixed f (fullU c A t k) []
    r.keys.length ≤ r.tape.length ∧ r.tape.length ≤ t.cap + t.lazyHard w k := by
  intro r
  refine ⟨by simpa using length fixed f (fullU c A t k) [], ?_⟩
  have e := (realizes fixed f (fullU c A t k)).2
  exact e ▸ Signer.fullU_calls _ c A w hc (hw (oracle fixed f r.keys)) t k

end Red.Memo
end ShrincsGolfCandidate.S2769
