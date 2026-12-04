/-
GAME-T stream: STATEMENTS ONLY (definitions and `def … : Prop`, no proof). What is still unproved between the game
after hop H2 and the game with the layer-digest component `Sec/LayerDigest.layer`, stated so that each `Prop` can
be proved on its own in a new file that imports this one. Nothing here is proved; nothing else depends on this file.

The game after hop H2 runs against ONE lazy oracle on the split interface with a record (`TapeSplit.recorded sk upd`;
`PrivateCoupling.monitored false sk` is `recorded sk (fun q b => b || flag sk q)`, `TapeSplit.monitored_eq_recorded`).
A game program with BOTH digest-side components is `P : OracleComp ((SplitWorld + LayerSpec) + DigestSpec) α` (the
layer-digest component in the middle, the message-digest component last, as `AssemblySites.combined` wants its `hb`).

Definitions:
* `layerInput`: the inputs of the split interface that belong to the layer-digest oracle (public, ODIG class);
* `realizeLayer n`: the layer operations as the contract's game runs them (a probe is the public call, the value
  supplied with it is not used; a request is the search program);
* `realizeLayerEarly n`: the same with the search of the target run, its result discarded, before a probe;
* `compile3 nD rl`: a game program as a program over the split interface (digest operations by
  `TapeSplit.realize nD`, layer operations by `rl`);
* `layerPart`, `merge3`, `merge3R`: one table of the split oracle from the table of the rest, the real digest state
  and the table of the plain layer-digest oracle;
* `Routed3`: what a routed game may ask;
* `publicCall`: a hash call as a public call of the split interface.

The two statements asked for:
* **`EarlySearchInvisible`** (1): under the lazy split oracle from the empty table, the game compiled with
  `realizeLayer` and the game compiled with `realizeLayerEarly` have the same law of (result, record).
* **`LayerSplitRun`** (2): for a routed game, the lazy split oracle on the game compiled with `realizeLayerEarly` IS
  the product `((recorded sk upd) ⊗ LayerPlain.plain nL) ⊗ TapeDigest.real nD`, the three tables merged
  (`TapeSplit.split_run` with one more component).

Three more, small, so that the chain to the tape closes without anything else:
* `LayerPlainMiddle`: `LayerPlain.layer_plain_run` with one more component after the layer-digest component;
* `Merge3Init`: the merge of three empty tables is empty;
* `SplitSearchPublic`: `TapeSplit.splitSearch` is `TapeSearch.searchProgram` asked as public calls;
and the statement the assembly consumes, which follows from the above and `TapePresample.real_le_tape`:
* `MonitoredLeTapeLayer`: `TapeSplit.monitored_le_tape` with the layer-digest component in the game.
-/
import ShrincsGolfCandidate.BigRung.Sec.LayerPlain
import ShrincsGolfCandidate.BigRung.Sec.TapeSplit

namespace ShrincsGolfCandidate.BigRung.Sec.LayerStatements

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.TapeSearch
open ShrincsGolfCandidate.BigRung.Sec.TapeFirst
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest
open ShrincsGolfCandidate.BigRung.Sec.TapeSplit
open ShrincsGolfCandidate.BigRung.Sec.LayerDigest
open ShrincsGolfCandidate.BigRung.Sec.LayerPlain
open ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling (SplitSpec SplitWorld Cache)
open ShrincsGolfCandidate.BigRung.SecBase.Only (Only)

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-! ### Definitions -/

/-- The inputs of the split interface that belong to the layer-digest oracle: the public inputs of ODIG class
(no private input). Disjoint from `TapeSplit.digestInput` (MDIG class and the private RAND inputs). -/
def layerInput : PrivateEncoding.Input → Bool
  | .inl q => decide (Spec.classOf q = some .odig)
  | .inr _ => false

/-- **The layer operations as the contract's game runs them**: a probe is the public call on its input (the value
supplied with the probe is NOT used); a request is the retry search of cutoff `n` at the public inputs
`lpts k c`, every time. -/
def realizeLayer (n : ℕ) : QueryImpl LayerSpec (OracleComp SplitWorld)
  | .probe q _ => (liftM (SplitWorld.query (.inr (.inl q))) : OracleComp SplitWorld (BitVec 256))
  | .request k => splitSearch (LAccept k) (lpts k) n

/-- **The layer operations with the early search**: a probe with a target (`LayerDigest.target q M = some k`)
first runs the search of `k` and discards its result, then makes the public call; everything else as
`realizeLayer`. This is `LayerPlain.plain n` over the split interface. -/
def realizeLayerEarly (n : ℕ) : QueryImpl LayerSpec (OracleComp SplitWorld)
  | .probe q M =>
      match target q M with
      | none => (liftM (SplitWorld.query (.inr (.inl q))) : OracleComp SplitWorld (BitVec 256))
      | some k => splitSearch (LAccept k) (lpts k) n >>= fun _ =>
          (liftM (SplitWorld.query (.inr (.inl q))) : OracleComp SplitWorld (BitVec 256))
  | .request k => splitSearch (LAccept k) (lpts k) n

/-- A game program over `(SplitWorld + LayerSpec) + DigestSpec` as a program over the split interface: a query of
the split interface is forwarded, a layer operation is realized by `rl`, a digest operation by
`TapeSplit.realize nD`. -/
def compile3 (nD : ℕ) (rl : QueryImpl LayerSpec (OracleComp SplitWorld)) :
    QueryImpl ((SplitWorld + LayerSpec) + DigestSpec) (OracleComp SplitWorld)
  | .inl (.inl i) => (liftM (SplitWorld.query i) : OracleComp SplitWorld (SplitWorld.Range i))
  | .inl (.inr op) => rl op
  | .inr op => TapeSplit.realize nD op

/-- The table of the plain layer-digest oracle as a table on the split interface. -/
def layerPart (tl : QueryCache HashSpec) : Cache
  | .inl q => tl q
  | .inr _ => none

/-- One table of the split oracle from three: the table `tl` of the layer-digest oracle at the layer inputs, and
`TapeSplit.merge` of the table of the rest and the real digest state elsewhere. Argument: `(cb, r, tl)`. -/
def merge3 (x : Cache × RState × QueryCache HashSpec) : Cache :=
  fun i => if layerInput i then layerPart x.2.2 i else TapeSplit.merge (x.1, x.2.1) i

/-- The state `(((cb, a), tl), r)` of the product game as one state `(table, record)` of the recorded split
oracle. -/
def merge3R {A : Type} (x : ((Cache × A) × QueryCache HashSpec) × RState) : Cache × A :=
  (merge3 (x.1.1.1, x.2, x.1.2), x.1.1.2)

/-- What a routed game may ask: coins; a call of the rest that is neither a digest input nor a layer input (no
public input of MDIG or ODIG class, no private RAND input); a layer probe of ODIG class (with or without a
supplied value); any layer request; a digest probe of MDIG class; any digest request. -/
def Routed3 : ((SplitWorld + LayerSpec) + DigestSpec).Domain → Prop
  | .inl (.inl (.inl _)) => True
  | .inl (.inl (.inr i)) => digestInput i = false ∧ layerInput i = false
  | .inl (.inr (.probe q _)) => Spec.classOf q = some .odig
  | .inl (.inr (.request _)) => True
  | .inr (.probe q) => Spec.classOf q = some .mdig
  | .inr (.request _) => True

/-- A hash call as a public call of the split interface. -/
def publicCall : QueryImpl HashSpec (OracleComp SplitWorld) :=
  fun q => (liftM (SplitWorld.query (.inr (.inl q))) : OracleComp SplitWorld (BitVec 256))

/-! The definitions unfold as intended (checks, by `rfl`). -/

example (nD : ℕ) (rl : QueryImpl LayerSpec (OracleComp SplitWorld)) (q : Query) :
    compile3 nD rl (.inr (.probe q)) =
      (liftM (SplitWorld.query (.inr (.inl q))) : OracleComp SplitWorld (BitVec 256)) := rfl

example (nD nL : ℕ) (k : LKey) :
    compile3 nD (realizeLayer nL) (.inl (.inr (.request k))) = splitSearch (LAccept k) (lpts k) nL := rfl

example (nL : ℕ) (k : LKey) :
    realizeLayerEarly nL (.request k) = realizeLayer nL (.request k) := rfl

example (cb : Cache) (r : RState) (tl : QueryCache HashSpec) (m : Message) :
    merge3 (cb, r, tl) (.inr (.rand m)) = r.rand m := rfl

/-! ### (1) The early searches are invisible in law -/

/-- **(1) A discarded search run early on the lazy oracle changes nothing.** For the WHOLE game after hop H2: for
every key, every record `upd` that is not changed by a public call of ODIG class, every game program `P` over
`(SplitWorld + LayerSpec) + DigestSpec` (no routing hypothesis, any values supplied with the probes) and every
initial record: under the lazy split oracle with private tables, FROM THE EMPTY TABLE, the game compiled with
`realizeLayer nL` (probes are plain public calls: the contract's game) and the game compiled with
`realizeLayerEarly nL` (the search of the target is run and discarded before a probe) have the same law of
(result, final record). The final tables differ and are not compared.

Use: with `upd := fun q b => b || PrivateCoupling.flag sk q` this takes the right-hand side of hop H2
(`PrivateRate.shared_le_private_flag`) to the game on which `LayerSplitRun` applies.

Proof route A (extensionality, the one planned). (a) Put the record into the program: with
`track : QueryImpl SplitWorld (StateT A (OracleComp SplitWorld)) := fun q a => query q >>= fun u => pure (u, upd q a)`,
`(simulateQ (recorded sk upd) Q).run (c, a)` is `(simulateQ (ordinary false sk) ((simulateQ track Q).run a)).run c`
reassociated (`recorded_run` in `Sec/TapeSplit.lean`; VCVio `QueryImpl.mapStateTBase`,
`simulateQ_mapStateTBase_run` in `OracleComp/SimSemantics/StateT/Basic.lean`; or `AssemblyCompose.run_stack`).
(b) `PrivateCoupling.ordinary false sk` is coins plus the lazy oracle on `PrivateEncoding.Input`
(`ordinary_coin`, `ordinary_private`, `ordinary_public` in `Sec/PrivateCoupling.lean`): identify it with
`SecBase.OracleEmbedding.shared PrivateEncoding.Input`. (c) `SecBase.OracleExt.shared_ext`
(`SecBase/OracleExt.lean`): two programs with the same law under every FIXED answer function
(`SecBase.OracleExt.fixed h`) have the same output law under the lazy oracle from `∅`. (d) Under a fixed `h`, by
`OracleComp.inductionOn` on `P`: the two compiled programs differ only at a layer probe with a target, by
`splitSearch … >>= fun _ => …`; a program that makes only hash calls is `pure (its value)` under `fixed h`
(compare `SecBase.OracleExt.raw_fixed`, `LayerMatch.eval_searchProgram`), so the discarded search vanishes
(`pure_bind`); its calls are `.inr (.inl (lpts k c))`, of ODIG class by `Spec.classOf_odig`, so the tracked record
is unchanged by the hypothesis on `upd` (state the `Only`-fact as `TapeSplit.splitSearch_only` does for MDIG).
Proof route B (direct): `𝒮[(SplitSpec.randomOracle i₀).run c >>= fun w => out <$> (simulateQ (recorded sk upd) Q).run (w.2, a)]
= 𝒮[out <$> (simulateQ (recorded sk upd) Q).run (c, a)]` for `out z = (z.1, z.2.2)`, by induction on `Q` (same
point: the cached answer is the fresh one renamed; other point: `evalSPMF_bind_bind_swap` and the two
`cacheQuery` commute), then for a pre-run program by induction on it, then induction on `P`.

Traps. (i) Only (result, record) from the EMPTY table: `shared_ext` is about `run' ∅`, and the tables really
differ. (ii) `shared_ext` is output-only, hence step (a). (iii) It needs `Countable PrivateEncoding.Input`
(`Query = (n : ℕ) × Bytes …` and `PrivateInput`: a sigma of finite types and a finite sum). (iv) No hypothesis on
`P` or on the supplied values is needed; do not add one. (v) The cutoffs are symbolic: never unfold
`splitSearch` or `lazySearch` at a numeral. -/
def EarlySearchInvisible : Prop :=
  ∀ (A : Type) (sk : SecretKey) (upd : SplitWorld.Domain → A → A),
    (∀ i, layerInput i = true → ∀ a, upd (.inr i) a = a) →
    ∀ (nD nL : ℕ) (α : Type) (P : OracleComp ((SplitWorld + LayerSpec) + DigestSpec) α) (a₀ : A),
      𝒮[(fun z : α × Cache × A => (z.1, z.2.2)) <$>
          (simulateQ (recorded sk upd) (simulateQ (compile3 nD (realizeLayer nL)) P)).run (∅, a₀)] =
        𝒮[(fun z : α × Cache × A => (z.1, z.2.2)) <$>
          (simulateQ (recorded sk upd) (simulateQ (compile3 nD (realizeLayerEarly nL)) P)).run (∅, a₀)]

/-! ### (2) The split with three components -/

/-- **(2) The game after hop H2, with the early searches, is the product game with the plain layer-digest oracle
and the real digest component.** For every key, every record `upd` that is changed neither by a digest input nor
by a layer input, every ROUTED game `P` over `(SplitWorld + LayerSpec) + DigestSpec` and all states: the product
of the lazy split oracle with its record, `LayerPlain.plain nL` and `TapeDigest.real nD`, with the three tables
merged at the end (`merge3R`), is EXACTLY (as a computation) the lazy split oracle on the game compiled with
`realizeLayerEarly nL`, from the merged table. This is `TapeSplit.split_run` with one more component; with
`LayerPlainMiddle` it gives the product with `LayerDigest.layer nL`.

Proof route: the proof of `TapeSplit.split_run` (`Sec/TapeSplit.lean`), with one more class of inputs. There:
`merge_rest`, `merge_digest`, `merge_cache_rest`, `merge_cache_digest`, `digestPart_table`, `digestPart_rand`
(the merged table and its updates); `oracle_rest`, `oracle_table`, `oracle_rand` (the lazy split oracle on the
merged table); `splitSearch_run`, `realize_probe_run`, `realize_request_run`, `ordinary_rest_run` (the realized
operations); `recorded_digest_only`, `splitSearch_only`, `realize_only` (the record); `split_step`; and the
induction with `Only`. Here: (a) `merge3` at a layer input is `layerPart tl`, elsewhere `TapeSplit.merge`, and
`digestInput i = true → layerInput i = false` (MDIG is not ODIG; a private input is no layer input), so every
`TapeSplit` lemma about `merge` at digest or rest inputs transfers; (b) one new update lemma
(`merge3 (cb, r, tl.cacheQuery q u) = (merge3 (cb, r, tl)).cacheQuery (.inl q) u` for `q` of ODIG class) and the
two old ones through `merge3`; (c) the lazy oracle at a layer input reads and writes `tl`
(`oracle_table` with `layerPart`); (d) `splitSearch (LAccept k) (lpts k) n` on the merged table is
`lazySearch (LAccept k) (lpts k) n` on `tl` (as `splitSearch_run`, points of ODIG class: `Spec.classOf_odig`), so
`realizeLayerEarly nL op` is `LayerPlain.plain nL op` (unfold `plainProbe`); (e) the record is unchanged by a
realized layer operation; (f) a step lemma for each of the six kinds of query of `Routed3`; (g) induction on `P`.
Alternative: `TapeSplit.split_run` twice (peel one class, then the other); it needs a two-component split whose
"rest" still carries realized operations of the other class, which is more plumbing than (a)-(g).

Traps. (i) `plainProbe` runs the search of the target on EVERY targeted probe (it has no memory); so does
`realizeLayerEarly`: keep both that way. (ii) Both hypotheses on `upd` are needed; coins and calls of the rest
update the record on both sides. (iii) A layer probe must be of ODIG class even when it has no target
(`Routed3`), otherwise the product reads `tl` where the split oracle reads the table of the rest. (iv) The state
is `(((cb, a), tl), r)`: layer-digest table in the middle, digest state last. (v) `SplitSpec.randomOracle` and
`HashSpec.randomOracle` draw from the same `BitVec 256` sampler: `bind_congr` closes it, as in
`TapeSplit.oracle_table`. -/
def LayerSplitRun : Prop :=
  ∀ (A : Type) (sk : SecretKey) (upd : SplitWorld.Domain → A → A),
    (∀ i, digestInput i = true → ∀ a, upd (.inr i) a = a) →
    (∀ i, layerInput i = true → ∀ a, upd (.inr i) a = a) →
    ∀ (nD nL : ℕ) (α : Type) (P : OracleComp ((SplitWorld + LayerSpec) + DigestSpec) α), Only Routed3 P →
    ∀ (cb : Cache) (a : A) (tl : QueryCache HashSpec) (r : RState),
      Prod.map id merge3R <$>
          (simulateQ (((recorded sk upd).parallelStateT (plain nL)).parallelStateT (real nD)) P).run
            (((cb, a), tl), r) =
        (simulateQ (recorded sk upd) (simulateQ (compile3 nD (realizeLayerEarly nL)) P)).run
          (merge3 (cb, r, tl), a)

/-! ### Small statements that close the chain -/

/-- **`LayerPlain.layer_plain_run` with one more component after the layer-digest component.** For every handler
`hb` of the rest, every further component `hx` (any operations, any state) and every program over
`(Base + LayerSpec) + X`: the game with `layer n`, with the memory of the searches, the flag and the logs of the
layer-digest state forgotten, IS the game with `plain n`.

Proof route: the proof of `LayerPlain.layer_plain_run` (`Sec/LayerPlain.lean`): VCVio's
`map_run_simulateQ_eq_of_query_map_eq_inv'` with the invariant `LOrigin n st.1.2`, kept by every step
(`LayerDigest.lorigin_op`; a step of `hb` or of `hx` does not touch the layer-digest state), and the projection
`st ↦ ((st.1.1, st.1.2.table), st.2)`; per query: `LayerPlain.layer_plain_op` for a layer operation, `rfl` after
`Functor.map_map` for the two other kinds. Trap: the invariant is needed (a stored transcript is replayed by
`TapeDigest.lazySearch_replay`), so the lemma without `inv` does not apply. -/
def LayerPlainMiddle : Prop :=
  ∀ (ι κ : Type) (Base : OracleSpec.{0, 0} ι) (X : OracleSpec.{0, 0} κ) (S D : Type) (n : ℕ)
    (hb : QueryImpl Base (StateT S ProbComp)) (hx : QueryImpl X (StateT D ProbComp)) (α : Type)
    (P : OracleComp ((Base + LayerSpec) + X) α) (s : S) (d : D),
    Prod.map id (fun st : (S × LState) × D => ((st.1.1, st.1.2.table), st.2)) <$>
        (simulateQ ((hb.parallelStateT (layer n)).parallelStateT hx) P).run ((s, LState.init), d) =
      (simulateQ ((hb.parallelStateT (plain n)).parallelStateT hx) P).run ((s, ∅), d)

/-- The merge of three empty tables is the empty table. Proof: `funext`, `unfold merge3`, the two branches by
cases on the input, as `TapeSplit.merge_init`. -/
def Merge3Init : Prop := merge3 (∅, RState.init, ∅) = ∅

/-- `TapeSplit.splitSearch` is `TapeSearch.searchProgram` with every hash call made as a public call of the
split interface. With `TapeSplit.spec_search_eq` this turns SPEC-B's `Spec.search`, lifted to the split interface
by `publicCall`, into `splitSearch` followed by `readSearch`: the form in which the signer's digest search is
`TapeSplit.realize nD (.request m)` and its layer searches are `realizeLayer nL (.request k)`.

Proof route: induction on `n` generalizing `pts`; `simulateQ_bind`, `simulateQ_spec_query`, then cases on
`accept y` with `simulateQ_pure` and `simulateQ_map` (compare `TapeSearch.simulateQ_searchProgram`). -/
def SplitSearchPublic : Prop :=
  ∀ (accept : BitVec 256 → Prop) [DecidablePred accept] (pts : ℕ → Query) (n : ℕ),
    splitSearch accept pts n = simulateQ publicCall (searchProgram accept pts n)

/-! ### The statement the assembly consumes -/

/-- **From the right-hand side of hop H2 to the game on the tape, with the layer-digest component**
(`TapeSplit.monitored_le_tape` with one more component). For a digest cutoff `nD ≤ 2^56`, any layer cutoff, every
key, every ROUTED game `P`, every event `E` of the result and every `k`: the probability of "`E` or the key flag"
in the world with private tables on the game compiled with `realizeLayer nL` (the contract's game: ODIG probes are
plain public calls) is at most the mean, over a tape of `k` independent uniform rows drawn first, of the
probability of "`E` or the key flag or the WIDE flag" in the product game with the layer-digest component
`layer nL` and the programmed digest component `digest nD` on that tape.

Proof route (no new idea): `TapeSplit.monitored_eq_recorded`; the record `fun q b => b || flag sk q` is unchanged
at digest inputs (`TapeSplit.flag_digestInput`) and at layer inputs (same proof:
`PrivateEncoding.guessesKey_eq_false_of_keyRate`, the key rate of the ODIG class is `0`); `EarlySearchInvisible`
(`probEvent` of an event of (result, record) through `probEvent_map` and `probEvent_def`); `LayerSplitRun` at
`(∅, false)`, `∅`, `RState.init` with `Merge3Init`; `TapePresample.real_le_tape` with
`hb := (monitored false sk).parallelStateT (plain nL)`; `LayerPlainMiddle` with `hx := digest nD` under the
expectation (the event does not read the layer-digest state). -/
def MonitoredLeTapeLayer : Prop :=
  ∀ (nD nL : ℕ), nD ≤ 2 ^ 56 → ∀ (sk : SecretKey) (α : Type)
    (P : OracleComp ((SplitWorld + LayerSpec) + DigestSpec) α), Only Routed3 P → ∀ (E : α → Prop) (k : ℕ),
    Pr[fun z => E z.1 ∨ z.2.2 = true |
        (simulateQ (PrivateCoupling.monitored false sk)
          (simulateQ (compile3 nD (realizeLayer nL)) P)).run (∅, false)] ≤
      expectedValue (sample k) (fun tape =>
        Pr[fun z => (E z.1 ∨ z.2.1.1.2 = true) ∨ z.2.2.advance = true |
          (simulateQ (((PrivateCoupling.monitored false sk).parallelStateT (layer nL)).parallelStateT
            (digest nD)) P).run (((∅, false), LState.init), init tape)])

end ShrincsGolfCandidate.BigRung.Sec.LayerStatements
