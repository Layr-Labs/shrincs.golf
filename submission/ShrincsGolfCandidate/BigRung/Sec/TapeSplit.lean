/-
GAME-T stream, the entry of hop H3 (`big/HOPS.md`): the game after hop H2 is the game in which the digest
component is the real one of `Sec/TapeDigest`.

After hop H2 (`Sec/PrivateCoupling`) the game runs against ONE lazy oracle on the split interface
(`ordinary false sk`: public calls with their oracle input, private calls named without the key, each call
looked up at itself), possibly with a record updated at each call (`recorded sk upd`; the flag of
`PrivateCoupling.monitored false sk` is such a record, `monitored_eq_recorded`). The digest side of that game
uses the entries of this oracle at the public inputs of MDIG class and at the private RAND inputs
(`digestInput`). This file separates them:

* `realize n`: the two digest operations as programs over the split interface: `probe q` is the public call on
  `q`; `request m` is the private RAND call of `m` followed by the retry search of cutoff `n` at the public
  inputs `mdigQuery c R m` (`splitSearch`), `R = T128` of the RAND answer. `compile n` forwards every other query.
* `merge (cb, r)`: one table of the split oracle from a table `cb` of the rest and a real digest state `r`.
* `Routed`: what a program over `SplitWorld + DigestSpec` may ask: the rest never asks a public input of MDIG
  class nor a private RAND input, and a probe is of MDIG class.
* **`split_run`**: for a routed program `P`, the game `recorded sk upd` on the compiled program has exactly the
  law of the product game `(recorded sk upd).parallelStateT (real n)` on `P`, the two states merged; the record
  must not change at digest inputs (`hupd`; true for the key flag: `flag_digestInput`).
* **`recorded_le_tape`** (entry + H3 + H4): an event of the result and of the record has at most the probability
  in the compiled game that "the event or the WIDE flag" has, in the mean over a tape drawn first, in the product
  game with the programmed digest component on that tape. `monitored_le_tape`: the same for
  `PrivateCoupling.monitored false sk`, the right-hand side of hop H2.

Also here, for whoever writes the signer over this interface: `searchProgram_congr`, and **`spec_search_eq`**: the
signer's own search loop `Spec.search` (SPEC-B) is `TapeSearch.searchProgram` followed by `readSearch` (the
counter is the number of rejected answers, the value is the parse of the accepted answer).

What is NOT here: the game itself as a routed program (the marked game of hop H1 with the adversary's hash calls
routed by class), and the instantiation of hop H2 in it.
-/
import ShrincsGolfCandidate.BigRung.Sec.TapePresample
import ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling

namespace ShrincsGolfCandidate.BigRung.Sec.TapeSplit

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.TapeSearch
open ShrincsGolfCandidate.BigRung.Sec.TapeFirst
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest
open ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding (PrivateInput)
open ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling (SplitSpec SplitWorld Cache ordinary)
open ShrincsGolfCandidate.BigRung.SecBase.Only (Only)

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-! ### The digest part of the split oracle's table -/

/-- The inputs of the split interface that belong to the digest component: the public inputs of MDIG class and
the private RAND inputs. -/
def digestInput : PrivateEncoding.Input → Bool
  | .inl q => decide (Spec.classOf q = some .mdig)
  | .inr (.rand _) => true
  | .inr _ => false

/-- The real digest state as a table on the split interface. -/
def digestPart (r : RState) : Cache
  | .inl q => r.table q
  | .inr (.rand m) => r.rand m
  | .inr _ => none

/-- One table of the split oracle: the digest state at the digest inputs, the table of the rest elsewhere. -/
def merge (x : Cache × RState) : Cache := fun i => if digestInput i then digestPart x.2 i else x.1 i

theorem digestInput_mdig {q : Query} (h : Spec.classOf q = some .mdig) : digestInput (.inl q) = true := by
  simp [digestInput, h]

theorem merge_digest {i : PrivateEncoding.Input} (h : digestInput i = true) (cb : Cache) (r : RState) :
    merge (cb, r) i = digestPart r i := if_pos h

theorem merge_rest {i : PrivateEncoding.Input} (h : digestInput i = false) (cb : Cache) (r : RState) :
    merge (cb, r) i = cb i := if_neg (by rw [h]; exact Bool.false_ne_true)

/-- Nothing asked: the merged table is empty. -/
theorem merge_init : merge (∅, RState.init) = ∅ := by
  funext i
  unfold merge
  split
  · rcases i with q | p
    · rfl
    · cases p <;> rfl
  · rfl

/-- A new entry of the rest is a new entry of the merged table. -/
theorem merge_cache_rest {i : PrivateEncoding.Input} (h : digestInput i = false) (cb : Cache) (r : RState)
    (u : BitVec 256) : merge (cb.cacheQuery i u, r) = (merge (cb, r)).cacheQuery i u := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [QueryCache.cacheQuery_self, merge_rest h, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ hj]
    unfold merge
    split
    · rfl
    · exact QueryCache.cacheQuery_of_ne _ _ hj

/-- A new entry of the digest table is a new entry of the digest part. -/
theorem digestPart_table (r : RState) (q : Query) (u : BitVec 256) :
    digestPart { r with table := r.table.cacheQuery q u } = (digestPart r).cacheQuery (.inl q) u := by
  funext j
  by_cases hj : j = .inl q
  · subst hj
    rw [QueryCache.cacheQuery_self]
    exact QueryCache.cacheQuery_self _ _ _
  · rw [QueryCache.cacheQuery_of_ne _ _ hj]
    rcases j with q' | p
    · have hq : q' ≠ q := fun h => hj (by rw [h])
      exact QueryCache.cacheQuery_of_ne _ _ hq
    · cases p <;> rfl

/-- A new RAND answer is a new entry of the digest part. -/
theorem digestPart_rand (r : RState) (m : Message) (u : BitVec 256) :
    digestPart { r with rand := Function.update r.rand m (some u) } =
      (digestPart r).cacheQuery (.inr (.rand m)) u := by
  funext j
  by_cases hj : j = .inr (.rand m)
  · subst hj
    rw [QueryCache.cacheQuery_self]
    exact Function.update_self ..
  · rw [QueryCache.cacheQuery_of_ne _ _ hj]
    rcases j with q' | p
    · rfl
    · cases p with
      | rand m' =>
        have hm : m' ≠ m := fun h => hj (by rw [h])
        exact Function.update_of_ne hm ..
      | oseed i q c => rfl
      | fseed idx gc g c => rfl

/-- A new entry of the digest part is a new entry of the merged table. -/
theorem merge_cache_digest {i : PrivateEncoding.Input} (h : digestInput i = true) (cb : Cache)
    (r r' : RState) (u : BitVec 256) (hp : digestPart r' = (digestPart r).cacheQuery i u) :
    merge (cb, r') = (merge (cb, r)).cacheQuery i u := by
  funext j
  unfold merge
  by_cases hj : j = i
  · subst hj
    rw [QueryCache.cacheQuery_self, if_pos h, hp, QueryCache.cacheQuery_self]
  · rw [QueryCache.cacheQuery_of_ne _ _ hj, hp]
    split
    · exact QueryCache.cacheQuery_of_ne _ _ hj
    · rfl

/-! ### The lazy split oracle on the merged table -/

/-- A call of the rest reads and writes the table of the rest. -/
theorem oracle_rest {i : PrivateEncoding.Input} (h : digestInput i = false) (cb : Cache) (r : RState) :
    (SplitSpec.randomOracle i).run (merge (cb, r)) =
      (fun z : BitVec 256 × Cache => (z.1, merge (z.2, r))) <$> (SplitSpec.randomOracle i).run cb := by
  rw [randomOracle.run_eq, randomOracle.run_eq, merge_rest h]
  cases cb i with
  | some u => simp only [map_pure]
  | none =>
    simp only [map_bind, map_pure]
    refine bind_congr fun u => ?_
    rw [merge_cache_rest h]

/-- A public call of MDIG class reads and writes the digest table. -/
theorem oracle_table {q : Query} (hq : Spec.classOf q = some .mdig) (cb : Cache) (r : RState) :
    (SplitSpec.randomOracle (.inl q)).run (merge (cb, r)) =
      (fun z : BitVec 256 × QueryCache HashSpec => (z.1, merge (cb, ({ r with table := z.2 } : RState)))) <$>
        (HashSpec.randomOracle q).run r.table := by
  have hd := digestInput_mdig hq
  have hdp : digestPart r (.inl q) = r.table q := rfl
  rw [randomOracle.run_eq, randomOracle.run_eq, merge_digest hd, hdp]
  cases r.table q with
  | some u => simp only [map_pure]
  | none =>
    simp only [map_bind, map_pure]
    refine bind_congr fun u => ?_
    rw [merge_cache_digest hd cb r _ u (digestPart_table r q u)]

/-- The private RAND call of `m` reads and writes the RAND answers of the digest state. -/
theorem oracle_rand (m : Message) (cb : Cache) (r : RState) :
    (SplitSpec.randomOracle (.inr (.rand m))).run (merge (cb, r)) =
      realRand m r >>= fun a =>
        pure (a, merge (cb, ({ r with rand := Function.update r.rand m (some a) } : RState))) := by
  have hd : digestInput (.inr (.rand m)) = true := rfl
  have hdp : digestPart r (.inr (.rand m)) = r.rand m := rfl
  rw [randomOracle.run_eq, merge_digest hd, hdp]
  unfold realRand
  cases hr : r.rand m with
  | some u =>
    simp only [pure_bind]
    have hu : Function.update r.rand m (some u) = r.rand := by rw [← hr, Function.update_eq_self]
    rw [hu]
  | none =>
    simp only []
    refine bind_congr fun u => ?_
    rw [merge_cache_digest hd cb r _ u (digestPart_rand r m u)]

/-! ### The digest operations over the split interface -/

section Realize

variable (accept : BitVec 256 → Prop) [DecidablePred accept]

/-- The retry search as a program over the split interface: the public calls `pts 0, pts 1, …` until an
accepted answer or `n` tries. -/
def splitSearch (pts : ℕ → Query) : ℕ → OracleComp SplitWorld Transcript
  | 0 => pure ([], none)
  | n + 1 => (liftM (SplitWorld.query (.inr (.inl (pts 0)))) : OracleComp SplitWorld (BitVec 256)) >>=
      fun y => if accept y then pure ([], some y) else reject y <$> splitSearch (fun c => pts (c + 1)) n

/-- The search over the split interface, against the lazy split oracle on a merged table, is the search
against the lazy oracle on the digest table (points of MDIG class). -/
theorem splitSearch_run (sk : SecretKey) (pts : ℕ → Query)
    (hpts : ∀ c, Spec.classOf (pts c) = some .mdig) (n : ℕ) (cb : Cache) (r : RState) :
    (simulateQ (ordinary false sk) (splitSearch accept pts n)).run (merge (cb, r)) =
      (fun z : Transcript × QueryCache HashSpec => (z.1, merge (cb, ({ r with table := z.2 } : RState)))) <$>
        (lazySearch accept pts n).run r.table := by
  induction n generalizing pts r with
  | zero =>
    rw [splitSearch, lazySearch_zero, simulateQ_pure, StateT.run_pure, StateT.run_pure, map_pure]
  | succ n ih =>
    rw [splitSearch, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      PrivateCoupling.ordinary_public, oracle_table (hpts 0), lazySearch_succ, StateT.run_bind,
      bind_map_left, map_bind]
    refine bind_congr fun w => ?_
    by_cases hy : accept w.1
    · simp only [hy, if_true, simulateQ_pure, StateT.run_pure, map_pure]
    · simp only [hy, if_false, simulateQ_map, StateT.run_map, Functor.map_map]
      rw [ih (fun c => pts (c + 1)) (fun c => hpts (c + 1)) ({ r with table := w.2 } : RState),
        Functor.map_map]

end Realize

/-- **The digest operations as programs over the split interface.** A probe is the public call; a request is
the private RAND call of the message followed by the retry search of cutoff `n` at its MDIG inputs. -/
def realize (n : ℕ) : QueryImpl DigestSpec (OracleComp SplitWorld)
  | .probe q => (liftM (SplitWorld.query (.inr (.inl q))) : OracleComp SplitWorld (BitVec 256))
  | .request m =>
      (liftM (SplitWorld.query (.inr (.inr (.rand m)))) : OracleComp SplitWorld (BitVec 256)) >>= fun a =>
        (fun t : Transcript => ((Spec.T128 a, t) : Outcome)) <$>
          splitSearch Spec.Admissible (pts m (Spec.T128 a)) n

/-- A program over `SplitWorld + DigestSpec` as a program over the split interface: the digest operations are
realized, every other query is forwarded. -/
def compile (n : ℕ) : QueryImpl (SplitWorld + DigestSpec) (OracleComp SplitWorld)
  | .inl i => (liftM (SplitWorld.query i) : OracleComp SplitWorld (SplitWorld.Range i))
  | .inr op => realize n op

/-- What a routed program may ask: coins; a call of the rest that is not a digest input (no public input of
MDIG class, no private RAND input); a probe of MDIG class; any request. -/
def Routed : (SplitWorld + DigestSpec).Domain → Prop
  | .inl (.inl _) => True
  | .inl (.inr i) => digestInput i = false
  | .inr (.probe q) => Spec.classOf q = some .mdig
  | .inr (.request _) => True

/-- A realized probe against the lazy split oracle on a merged table is the real probe. -/
theorem realize_probe_run (sk : SecretKey) (n : ℕ) {q : Query} (hq : Spec.classOf q = some .mdig)
    (cb : Cache) (r : RState) :
    (simulateQ (ordinary false sk) (realize n (.probe q))).run (merge (cb, r)) =
      (fun z : BitVec 256 × RState => (z.1, merge (cb, z.2))) <$> realProbe q r := by
  unfold realize realProbe
  rw [simulateQ_spec_query, PrivateCoupling.ordinary_public, oracle_table hq, Functor.map_map]

/-- A realized request against the lazy split oracle on a merged table is the real request. -/
theorem realize_request_run (sk : SecretKey) (n : ℕ) (m : Message) (cb : Cache) (r : RState) :
    (simulateQ (ordinary false sk) (realize n (.request m))).run (merge (cb, r)) =
      (fun z : Outcome × RState => (z.1, merge (cb, z.2))) <$> realRequest n m r := by
  unfold realize realRequest
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
    PrivateCoupling.ordinary_private false sk (.rand m), oracle_rand, bind_assoc, map_bind]
  refine bind_congr fun a => ?_
  rw [pure_bind, simulateQ_map, StateT.run_map,
    splitSearch_run Spec.Admissible sk (pts m (Spec.T128 a)) (fun c => Spec.classOf_mdig _ _ _) n cb
      ({ r with rand := Function.update r.rand m (some a) } : RState),
    Functor.map_map, Functor.map_map]

/-- A realized digest operation against the lazy split oracle on a merged table is the real operation. -/
theorem realize_run (sk : SecretKey) (n : ℕ) (op : Op) (hop : Routed (.inr op)) (cb : Cache) (r : RState) :
    (simulateQ (ordinary false sk) (realize n op)).run (merge (cb, r)) =
      (fun z : DigestSpec.Range op × RState => (z.1, merge (cb, z.2))) <$> (real n op).run r := by
  cases op with
  | probe q => exact realize_probe_run sk n hop cb r
  | request m => exact realize_request_run sk n m cb r

/-- A query of the rest against the lazy split oracle on a merged table reads and writes the table of the
rest. -/
theorem ordinary_rest_run (sk : SecretKey) (b : SplitWorld.Domain) (hb : Routed (.inl b)) (cb : Cache)
    (r : RState) :
    (ordinary false sk b).run (merge (cb, r)) =
      (fun z : SplitWorld.Range b × Cache => (z.1, merge (z.2, r))) <$> (ordinary false sk b).run cb := by
  rcases b with c | i
  · rw [PrivateCoupling.ordinary_coin, PrivateCoupling.ordinary_coin, map_bind]
    refine bind_congr fun a => ?_
    rw [map_pure]
  · rcases i with q | x
    · rw [PrivateCoupling.ordinary_public]
      exact oracle_rest hb cb r
    · rw [PrivateCoupling.ordinary_private]
      exact oracle_rest hb cb r

/-! ### A record updated at each call -/

section Recorded

variable {A : Type}

/-- The lazy split oracle with private tables, with a record updated at each call by a function of the call. -/
def recorded (sk : SecretKey) (upd : SplitWorld.Domain → A → A) :
    QueryImpl SplitWorld (StateT (Cache × A) ProbComp) :=
  fun q st => (fun step => (step.1, step.2, upd q st.2)) <$> (ordinary false sk q).run st.1

theorem recorded_run (sk : SecretKey) (upd : SplitWorld.Domain → A → A) (q : SplitWorld.Domain)
    (c : Cache) (a : A) :
    (recorded sk upd q).run (c, a) =
      (fun step : SplitWorld.Range q × Cache => (step.1, step.2, upd q a)) <$>
        (ordinary false sk q).run c := rfl

/-- The world of hop H2 with private tables and the key flag is a recorded world. -/
theorem monitored_eq_recorded (sk : SecretKey) :
    PrivateCoupling.monitored false sk =
      recorded sk (fun q (b : Bool) => b || PrivateCoupling.flag sk q) := rfl

/-- The key flag is not raised by a digest input: a public input of MDIG class names no private input, and a
private call never raises it. -/
theorem flag_digestInput (sk : SecretKey) {i : PrivateEncoding.Input} (h : digestInput i = true) :
    PrivateCoupling.flag sk (.inr i) = false := by
  rcases i with q | x
  · have hq : Spec.classOf q = some .mdig := by simpa [digestInput] using h
    refine PrivateEncoding.guessesKey_eq_false_of_keyRate ?_ sk
    unfold PrivateEncoding.keyRate
    rw [hq]
    rfl
  · rfl

/-- A call of the split interface at a digest input. -/
def DigestCall : SplitWorld.Domain → Prop
  | .inl _ => False
  | .inr i => digestInput i = true

/-- A program that only calls digest inputs leaves the record as it is. -/
theorem recorded_digest_only (sk : SecretKey) (upd : SplitWorld.Domain → A → A)
    (hupd : ∀ i, digestInput i = true → ∀ a, upd (.inr i) a = a) {β : Type}
    (X : OracleComp SplitWorld β) (hX : Only DigestCall X) (c : Cache) (a : A) :
    (simulateQ (recorded sk upd) X).run (c, a) =
      (fun z : β × Cache => (z.1, (z.2, a))) <$> (simulateQ (ordinary false sk) X).run c := by
  induction X using OracleComp.inductionOn generalizing c with
  | pure x => rw [simulateQ_pure, simulateQ_pure, StateT.run_pure, StateT.run_pure, map_pure]
  | query_bind q k ih =>
    obtain ⟨hq, hk⟩ := hX
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, recorded_run, bind_map_left, map_bind]
    refine bind_congr fun w => ?_
    rcases q with n | i
    · exact absurd hq id
    · rw [hupd i hq a]
      exact ih w.1 (hk w.1) w.2

/-- The search over the split interface only calls digest inputs (points of MDIG class). -/
theorem splitSearch_only (accept : BitVec 256 → Prop) [DecidablePred accept] (pts : ℕ → Query)
    (hpts : ∀ c, Spec.classOf (pts c) = some .mdig) (n : ℕ) :
    Only DigestCall (splitSearch accept pts n) := by
  induction n generalizing pts with
  | zero => exact SecBase.Only.ret _ _
  | succ n ih =>
    refine SecBase.Only.bind (SecBase.Only.qry _ _ (digestInput_mdig (hpts 0))) fun y => ?_
    by_cases hy : accept y
    · rw [if_pos hy]
      exact SecBase.Only.ret _ _
    · rw [if_neg hy, map_eq_bind_pure_comp]
      exact SecBase.Only.bind (ih _ fun c => hpts (c + 1)) fun _ => SecBase.Only.ret _ _

/-- A realized digest operation only calls digest inputs. -/
theorem realize_only (n : ℕ) (op : Op) (hop : Routed (.inr op)) : Only DigestCall (realize n op) := by
  cases op with
  | probe q => exact SecBase.Only.qry _ _ (digestInput_mdig hop)
  | request m =>
    refine SecBase.Only.bind (SecBase.Only.qry _ _ (show digestInput (.inr (.rand m)) = true from rfl))
      fun a => ?_
    rw [map_eq_bind_pure_comp]
    exact SecBase.Only.bind (splitSearch_only Spec.Admissible _ (fun c => Spec.classOf_mdig _ _ _) n)
      fun _ => SecBase.Only.ret _ _

/-- The two states of the product game as one state of the recorded split oracle. -/
def mergeR (x : (Cache × A) × RState) : Cache × A := (merge (x.1.1, x.2), x.1.2)

/-- One routed query: the product game, merged, is the recorded split oracle on the compiled query. -/
theorem split_step (sk : SecretKey) (upd : SplitWorld.Domain → A → A)
    (hupd : ∀ i, digestInput i = true → ∀ a, upd (.inr i) a = a) (n : ℕ)
    (q : (SplitWorld + DigestSpec).Domain) (hq : Routed q) (cb : Cache) (a : A) (r : RState) :
    Prod.map id mergeR <$> (((recorded sk upd).parallelStateT (real n)) q).run ((cb, a), r) =
      (simulateQ (recorded sk upd) (compile n q)).run (merge (cb, r), a) := by
  rcases q with b | op
  · rw [parallel_inl, recorded_run, Functor.map_map, Functor.map_map]
    change _ = (simulateQ (recorded sk upd)
      (liftM (SplitWorld.query b) : OracleComp SplitWorld (SplitWorld.Range b))).run (merge (cb, r), a)
    rw [simulateQ_spec_query, recorded_run, ordinary_rest_run sk b hq cb r, Functor.map_map]
    rfl
  · rw [parallel_inr, Functor.map_map]
    change _ = (simulateQ (recorded sk upd) (realize n op)).run (merge (cb, r), a)
    rw [recorded_digest_only sk upd hupd (realize n op) (realize_only n op hq), realize_run sk n op hq cb r,
      Functor.map_map]
    rfl

/-- **The game after hop H2 is the product game with the real digest component.** For a routed program `P`
over `SplitWorld + DigestSpec`: the lazy split oracle with private tables and a record (unchanged at digest
inputs), on the compiled program, from the merged table, has exactly the law of the product of the same oracle
and the real digest component on `P`, with the two tables merged at the end. -/
theorem split_run (sk : SecretKey) (upd : SplitWorld.Domain → A → A)
    (hupd : ∀ i, digestInput i = true → ∀ a, upd (.inr i) a = a) (n : ℕ) {α : Type}
    (P : OracleComp (SplitWorld + DigestSpec) α) (hP : Only Routed P) (cb : Cache) (a : A) (r : RState) :
    Prod.map id mergeR <$> (simulateQ ((recorded sk upd).parallelStateT (real n)) P).run ((cb, a), r) =
      (simulateQ (recorded sk upd) (simulateQ (compile n) P)).run (merge (cb, r), a) := by
  induction P using OracleComp.inductionOn generalizing cb a r with
  | pure x =>
    rw [simulateQ_pure, simulateQ_pure, StateT.run_pure, simulateQ_pure, StateT.run_pure, map_pure]
    rfl
  | query_bind q k ih =>
    obtain ⟨hq, hk⟩ := hP
    rw [run_simulateQ_query_bind, map_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_bind,
      StateT.run_bind, ← split_step sk upd hupd n q hq cb a r, bind_map_left]
    refine bind_congr fun w => ?_
    obtain ⟨u, ⟨c', a'⟩, r'⟩ := w
    exact ih u (hk u) c' a' r'

/-- **From the game after hop H2 to the game on the tape** (entry, hop H3 and hop H4 together). For a routed
program `P`, every event `e` of the result and of the record, and every `k`: the probability of `e` in the
game of the lazy split oracle with private tables on the compiled program, from the empty table, is at most the
mean, over a tape of `k` independent uniform rows drawn first, of the probability of "`e` or the WIDE flag" in
the product game with the programmed digest component on that tape. -/
theorem recorded_le_tape {n : ℕ} (hn : n ≤ 2 ^ 56) (sk : SecretKey) (upd : SplitWorld.Domain → A → A)
    (hupd : ∀ i, digestInput i = true → ∀ a, upd (.inr i) a = a) {α : Type}
    (P : OracleComp (SplitWorld + DigestSpec) α) (hP : Only Routed P) (a₀ : A) (e : α × A → Prop)
    (k : ℕ) :
    Pr[fun z => e (z.1, z.2.2) |
        (simulateQ (recorded sk upd) (simulateQ (compile n) P)).run (∅, a₀)] ≤
      expectedValue (sample k) (fun tape =>
        Pr[fun z => e (z.1, z.2.1.2) ∨ z.2.2.advance = true |
          (simulateQ ((recorded sk upd).parallelStateT (digest n)) P).run ((∅, a₀), init tape)]) := by
  have hsplit := split_run sk upd hupd n P hP ∅ a₀ RState.init
  rw [merge_init] at hsplit
  rw [← hsplit, probEvent_map]
  exact TapePresample.real_le_tape hn (recorded sk upd) P (∅, a₀) (fun x : α × Cache × A => e (x.1, x.2.2)) k

end Recorded

/-- **The right-hand side of hop H2, continued to the game on the tape.** For a routed program `P`, every event
`E` of the result and every `k`: the probability of "`E` or the key flag" in the world with private tables
(`PrivateCoupling.monitored false sk`) on the compiled program is at most the mean, over a tape of `k`
independent uniform rows drawn first, of the probability of "`E` or the key flag or the WIDE flag" in the product
game with the programmed digest component on that tape. -/
theorem monitored_le_tape {n : ℕ} (hn : n ≤ 2 ^ 56) (sk : SecretKey) {α : Type}
    (P : OracleComp (SplitWorld + DigestSpec) α) (hP : Only Routed P) (E : α → Prop) (k : ℕ) :
    Pr[fun z => E z.1 ∨ z.2.2 = true |
        (simulateQ (PrivateCoupling.monitored false sk) (simulateQ (compile n) P)).run (∅, false)] ≤
      expectedValue (sample k) (fun tape =>
        Pr[fun z => (E z.1 ∨ z.2.1.2 = true) ∨ z.2.2.advance = true |
          (simulateQ ((PrivateCoupling.monitored false sk).parallelStateT (digest n)) P).run
            ((∅, false), init tape)]) := by
  rw [monitored_eq_recorded]
  exact recorded_le_tape hn sk (fun q (b : Bool) => b || PrivateCoupling.flag sk q)
    (fun i hi b => by rw [flag_digestInput sk hi, Bool.or_false]) P hP false
    (fun x : α × Bool => E x.1 ∨ x.2 = true) k

/-! ### The signer's search loop -/

/-- A search program depends on its acceptance test only through what it accepts. -/
theorem searchProgram_congr (accept accept' : BitVec 256 → Prop) [DecidablePred accept]
    [DecidablePred accept'] (h : ∀ a, accept a ↔ accept' a) (pts : ℕ → Query) (n : ℕ) :
    searchProgram accept pts n = searchProgram accept' pts n := by
  induction n generalizing pts with
  | zero => rfl
  | succ n ih =>
    rw [searchProgram, searchProgram]
    refine bind_congr fun y => ?_
    by_cases hy : accept y
    · rw [if_pos hy, if_pos ((h y).mp hy)]
    · rw [if_neg hy, if_neg fun hc => hy ((h y).mpr hc), ih]

/-- What the signer reads off the transcript of a search started at the counter `ctr`: the accepted counter
(the number of rejected answers after `ctr`) and the value its acceptance test `acc` gives to the accepted
answer; `none` when the search reached its cutoff. -/
def readSearch {α : Type} (acc : BitVec 256 → Option α) (ctr : ℕ) (t : Transcript) : Option (ℕ × α) :=
  t.2.bind fun a => (acc a).map fun x => (ctr + t.1.length, x)

/-- **The signer's search loop is `TapeSearch.searchProgram`.** SPEC-B's `Spec.search inp acc ctr fuel` (tries
`ctr, ctr + 1, …`, `fuel` of them, stops at the first answer that `acc` accepts) is the search program at the
inputs `inp (ctr + c)` with the acceptance test "`acc` returns a value", followed by `readSearch`. -/
theorem spec_search_eq {α : Type} (inp : ℕ → Query) (acc : BitVec 256 → Option α) (fuel ctr : ℕ) :
    Spec.search inp acc ctr fuel =
      readSearch acc ctr <$>
        searchProgram (fun a => (acc a).isSome = true) (fun c => inp (ctr + c)) fuel := by
  induction fuel generalizing ctr with
  | zero =>
    rw [Spec.search, searchProgram, map_pure]
    rfl
  | succ fuel ih =>
    rw [Spec.search, searchProgram, map_bind]
    refine bind_congr fun y => ?_
    cases hy : acc y with
    | some x =>
      simp only [Option.isSome_some, if_true, map_pure]
      have hr : readSearch acc ctr ([], some y) = some (ctr, x) := by
        simp [readSearch, hy]
      rw [hr]
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, Functor.map_map]
      rw [ih (ctr + 1)]
      have hpts : (fun c => inp (ctr + 1 + c)) = fun c => inp (ctr + (c + 1)) := by
        funext c
        rw [Nat.add_assoc, Nat.add_comm 1 c]
      have hf : readSearch acc (ctr + 1) = fun t => readSearch acc ctr (reject y t) := by
        funext t
        simp only [readSearch, reject, List.length_cons]
        rw [Nat.add_assoc, Nat.add_comm 1 t.1.length]
      rw [hpts, hf]

end ShrincsGolfCandidate.BigRung.Sec.TapeSplit

#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSplit.merge_init
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSplit.oracle_rest
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSplit.oracle_table
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSplit.oracle_rand
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSplit.splitSearch_run
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSplit.realize_run
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSplit.flag_digestInput
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSplit.recorded_digest_only
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSplit.split_step
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSplit.split_run
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSplit.recorded_le_tape
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSplit.monitored_le_tape
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSplit.searchProgram_congr
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeSplit.spec_search_eq
