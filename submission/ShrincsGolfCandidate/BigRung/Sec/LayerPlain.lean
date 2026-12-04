/-
GAME-T stream: what the layer-digest component `Sec/LayerDigest.layer` does to the game, with its memory, its
flag and its logs forgotten.

`plain n` is the layer-digest oracle with NO memory of the searches, no flag and no log: its state is the table
alone. A request runs the retry search against the lazy oracle on the table, every time. A probe with a target
first runs the search of the target against the lazy oracle (its result is discarded), then is answered by the
lazy oracle; a probe without target is just answered by the lazy oracle.

* `ensure_plain`, `answer_plain`, `layer_plain_op`: one operation of `layer n`, from a state that satisfies the
  invariant `LOrigin`, returns what the same operation of `plain n` returns and leaves the same table (a stored
  transcript is what a new run of the search on the table returns: `TapeDigest.lazySearch_replay`).
* **`layer_plain_run`**: for every handler `hb` of the rest of the game and every program, the game with `layer n`,
  projected to (result, state of the rest, table), IS the game with `plain n`. An equality of computations.

So the component is the lazy layer-digest oracle, in which the honest search of the addressed key is run before
a probe that supplies its signed value; the flag and the logs are silent. What this file does NOT say: that these
early searches do not change the law of the game (they do not: the oracle is lazy, and under any fixed hash
function a search whose result is discarded changes nothing; `SecBase.OracleExt.shared_ext` is the tool, on the
game as a whole), and the separation of the ODIG entries from the game's oracle (the analogue of
`Sec/TapeSplit`).
-/
import ShrincsGolfCandidate.BigRung.Sec.LayerDigest

namespace ShrincsGolfCandidate.BigRung.Sec.LayerPlain

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.TapeSearch
open ShrincsGolfCandidate.BigRung.Sec.LayerDigest

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-- A probe of the plain layer-digest oracle: the search of the target (if any) against the lazy oracle, its
result discarded, then the lazy oracle at the input. -/
def plainProbe (n : ℕ) (q : Query) (M : Option (BitVec 128)) (c : QueryCache HashSpec) :
    ProbComp (BitVec 256 × QueryCache HashSpec) :=
  match target q M with
  | none => (HashSpec.randomOracle q).run c
  | some k => (lazySearch (LAccept k) (lpts k) n).run c >>= fun z => (HashSpec.randomOracle q).run z.2

/-- **The plain layer-digest oracle** (cutoff `n`): the lazy oracle on its table, the search of a request run
every time, the search of the target run before a probe. -/
def plain (n : ℕ) : QueryImpl LayerSpec (StateT (QueryCache HashSpec) ProbComp)
  | .probe q M => fun c => plainProbe n q M c
  | .request k => fun c => (lazySearch (LAccept k) (lpts k) n).run c

/-- `ensure`, from a state that satisfies the invariant, is a run of the search on the table. -/
theorem ensure_plain {n : ℕ} (k : LKey) {s : LState} (h : LOrigin n s) :
    (fun z : Transcript × LState => (z.1, z.2.table)) <$> ensure n k s =
      (lazySearch (LAccept k) (lpts k) n).run s.table := by
  unfold ensure
  cases hd : s.done k with
  | some t =>
    obtain ⟨hshape, hstored⟩ := h.stored k t hd
    rw [TapeDigest.lazySearch_replay (LAccept k) (lpts k) n s.table t hshape hstored, map_pure]
  | none =>
    simp only [Functor.map_map]
    exact id_map _

/-- `answer` is the lazy oracle on the table. -/
theorem answer_plain (q : Query) (ko : Option (LKey × Transcript)) (s : LState) :
    (fun z : BitVec 256 × LState => (z.1, z.2.table)) <$> answer q ko s =
      (HashSpec.randomOracle q).run s.table := by
  unfold answer
  rw [randomOracle.run_eq]
  cases hq : s.table q with
  | some y => simp only [map_pure]
  | none => simp only [map_bind, map_pure]

/-- One operation of the component, from a state that satisfies the invariant, is the same operation of the
plain oracle on the table. -/
theorem layer_plain_op {n : ℕ} (op : LOp) {d : LState} (h : LOrigin n d) :
    (fun z : LayerSpec.Range op × LState => (z.1, z.2.table)) <$> (layer n op).run d =
      (plain n op).run d.table := by
  cases op with
  | request k => exact ensure_plain k h
  | probe q M =>
    change _ <$> probeStep n q M d = plainProbe n q M d.table
    unfold probeStep plainProbe
    cases ht : target q M with
    | none => exact answer_plain q none d
    | some k =>
      simp only [map_bind]
      rw [← ensure_plain k h, bind_map_left]
      exact bind_congr fun a => answer_plain q _ a.2

section Run

variable {ι : Type} {Base : OracleSpec ι} {S : Type}

/-- **The game with the layer-digest component is the game with the plain layer-digest oracle**, once the
memory of the searches, the flag and the logs are forgotten: for every handler `hb` of the rest of the game,
every program over `Base + LayerSpec` and every state `s` of the rest. -/
theorem layer_plain_run (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + LayerSpec) α) (s : S) :
    Prod.map id (fun st : S × LState => (st.1, st.2.table)) <$>
        (simulateQ (hb.parallelStateT (layer n)) p).run (s, LState.init) =
      (simulateQ (hb.parallelStateT (plain n)) p).run (s, ∅) := by
  refine map_run_simulateQ_eq_of_query_map_eq_inv' (hb.parallelStateT (layer n))
    (hb.parallelStateT (plain n)) (fun st : S × LState => LOrigin n st.2)
    (fun st : S × LState => (st.1, st.2.table)) (layer_step n hb (LOrigin n) (lorigin_op n))
    (fun q st hst => ?_) p (s, LState.init) (lorigin_init n)
  obtain ⟨s', d⟩ := st
  rcases q with b | op
  · rw [par_inl, Functor.map_map]
    rfl
  · rw [par_inr, Functor.map_map]
    change _ = (fun z : LayerSpec.Range op × QueryCache HashSpec => (z.1, (s', z.2))) <$>
      (plain n op).run d.table
    rw [← layer_plain_op op hst, Functor.map_map]
    rfl

end Run

end ShrincsGolfCandidate.BigRung.Sec.LayerPlain

#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerPlain.ensure_plain
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerPlain.layer_plain_op
#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerPlain.layer_plain_run
