/-
GAME-F stream, relay 3: FARMABLE STATEMENTS of the final assembly (exact, typechecked Props; no proof here).
Each Prop is self-contained over the definitions of `Sec/AssemblyGame.lean` and can be proved in a new file that
imports this one. GAME-F consumes them as hypotheses of `Proof.blind_experiment_closed`.

Objects (all in `Sec/AssemblyGame.lean`): the marked game `mgame`, the cut game `cutG a Q : MProg CutOut` (result:
`none` when cut, else verdict and the messages of the signing requests; and the log of its probes), its two
implementations `realImpl sk` (functional programs over the contract's world) and `labelImpl` (label-reading, over
`L3 = (AdvSpec sites Disc + LayerSpec) + DigestSpec`), the game program `MGL a Q = simulateQ labelImpl (cutG a Q)`,
the blind experiment `law a Q t` with handler `H7 g`, the game over the routed split interface `Pfull p`, the site
adversary with both components inline `a3 p t`, the honest implementation `honestL3 H sk`.

Hop H1:           `H1Cut`.
Hops H2-H5 entry: `PerOpHonest` (label-reading = functional, one marked query at a time, one hash function),
                  `PerHash` (the whole game, one hash function), `RoutedGame`, `BridgeB`.
Rates:            `LogPerm` (the three component logs are a rearrangement of the probes).
Hop H8:           `TerminalStep` (the whole step, for the experiment as defined), and its ingredients
                  `DigestReplay`, `LayerReplay`, `RealWin`, `RoutingInv`, `HandlerLog`, `CacheLogged`,
                  `TargetsInv`, `DigestRequests`.
-/
import ShrincsGolfCandidate.BigRung.Sec.AssemblyGame
import ShrincsGolfCandidate.BigRung.Sec.Assembly

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.Sites
open ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure (Disc slots)
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest (DigestSpec DState digest Row)
open ShrincsGolfCandidate.BigRung.Sec.LayerDigest (LayerSpec LState LKey layer lpts LAccept)
open ShrincsGolfCandidate.BigRung.Sec.TapeSearch (Transcript)
open ShrincsGolfCandidate.BigRung.Sec.AssemblyGame
open ShrincsGolfCandidate.BigRung.SecBase.Only (Only)

set_option backward.isDefEq.respectTransparency false

/-! ### Hop H1 -/

/-- **Hop H1 (the budget event becomes the cut game).** A win within `Q` hash calls in the contract's game on the
functional programs is, for a uniform key, a run of the cut marked game under the real implementation, against
the contract's lazy oracle, that is not cut and whose verdict is `true`.

Route. (i) `ShrincsSecurityGame.game Skeleton.Spec.program a` is
`liftM ($ᵗ SecretKey) >>= fun sk => Prod.fst <$> simulateQ (realImpl sk) (mgame a)` (same `do` block; the adversary's
run: `simulateQ (realImpl sk) ((simulateQ advM (a pk)).run) = ShrincsSecurityGame.interact Spec.program sk a pk` by
induction on `a pk`, `WriterT.run_bind`, `QueryImpl.run_withLogging_apply`). (ii) Key generation makes at least one
hash call on every path (`Spec.keygenF sk` is not `pure _`: its trace under any hash function is not empty), so
after it at most `Q - 1` calls are left. (iii) For every marked program `p` and budgets `B ≤ B'`, by induction on
`p`: `Pr[E ∧ cost ≤ B | counted run of simulateQ (realImpl sk) p] ≤ Pr[= some x, E x | run of simulateQ (realImpl sk)
(cut charge p B')]` from the same cache (a probe costs exactly 1, coins 0, honest work at least 0 = its charge).
(iv) The logging of the probes (`AssemblyCut.logImpl`) does not change the results (`Prod.fst <$> … = …`).
`SecBase/Cutoff.win_within_budget` and `ShrincsQueryCutoff.cut_event` are the exact-cost form of (iii). -/
def H1Cut : Prop :=
  ∀ (a : Adversary sizes) (Q : ℕ), 1 ≤ Q →
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | ShrincsSecurityGame.experiment Skeleton.Spec.program a] ≤
      Pr[fun r : CutOut => r.1.map Prod.fst = some true |
        ($ᵗ SecretKey) >>= fun sk =>
          (simulateQ Circuit.lazyWorld (simulateQ (realImpl sk) (cutG a Q))).run' ∅]

/-! ### One hash function: the label-reading game is the functional game -/

/-- **The label-reading implementation is the functional one, one marked query at a time.** Under one hash
function `H` and a key `sk`, with the honest implementation `honestL3 H sk` of the label-reading interface: a
coin is a coin, a probe returns `H q` whatever its routing, label-reading key generation returns the public key,
the label-reading signer returns `Spec.sign`.

Route: coins and probes by unfolding (`routeL`, `targetL`: a node read is `pure`); key generation from EXT's
`SpecHonest.keygen_eq` and MLBL's node identification at the top root (`LabelsProofs.labelsNodeInRange`); the
signer from MSHN's `Labels.signerHonest` (`signL3` differs from `Labels.signL` in the layer searches only: a
request answered by `Labels.transcriptOf H (lpts k) …` then `TapeSplit.readSearch`, against
`Labels.searchL`; `LayerMatch.eval_layer_search`, `TapeSplit.spec_search_eq`; `Spec.frozen_d : frozen.d = LAYERS`
makes the guard `i < LAYERS` of `layersL3` true on every layer reached). -/
def PerOpHonest : Prop :=
  ∀ (H : Hash) (sk : SecretKey) (op : MSpec.Domain),
    simulateQ (SecBase.FiniteTable.fixed H) (simulateQ (honestL3 H sk) (labelImpl op)) =
      simulateQ (SecBase.FiniteTable.fixed H) (realImpl sk op)

/-- **One hash function, the whole game.** For every marked program `c`, every hash function `H` and key `sk`:
the functional implementation has the law of the label-reading program run over the routed split interface
(`Pfull`: start values from the private OSEED / FSEED calls, every label by a public call, then label reading),
compiled to the split interface (`compile3`: digest operations by `TapeSplit.realize`, layer operations by
`LayerStatements.realizeLayer`) and realized with the key.

Route: under `fixed H`, `sourcesR` returns a table that agrees with `LabelsStatements.startOf H sk` at the chain
starts (`Spec.oseed_bridge`, `Spec.fseed_bridge`; the other entries are coins that nothing reads:
`CircuitScheme.honestTable_unique`), `Circuit.eval` returns the honest table (`CircuitScheme.fixed_eval`), and
each query of the label-reading interface is answered as `honestL3 H sk` answers it (`SplitSearchPublic`,
`LayerMatch.eval_searchProgram`, MSHN's `digest_search_transcript`); then `PerOpHonest` and
`QueryImpl.simulateQ_compose`. The unused coins are dropped by `evalSPMF` (`probFailure = 0`). -/
def PerHash : Prop :=
  ∀ (α : Type) (c : MProg α) (H : Hash) (sk : SecretKey),
    𝒮[simulateQ (SecBase.FiniteTable.fixed H) (simulateQ (realImpl sk) c)] =
      𝒮[simulateQ (SecBase.FiniteTable.fixed H) (simulateQ (PrivateCoupling.realize sk)
          (simulateQ (LayerStatements.compile3 nD (LayerStatements.realizeLayer nL))
            (Pfull (simulateQ labelImpl c))))]

/-- **The game over the routed split interface is routed.** No call of the rest is a digest input or a layer
input, a digest probe is of MDIG class, a layer probe of ODIG class.

Route: `SecBase.Only.bind` / `translate`; `sourcesR` asks coins and private OSEED / FSEED calls; `Circuit.eval`
asks the wires of sites that are not sources (`Sites.classOf_wire`: a site class); `routeL` sends MDIG and ODIG
to their components by `classOf`; `keygenL3` and `signL3` ask node reads, disclosures and requests only. -/
def RoutedGame : Prop :=
  ∀ (a : Adversary sizes) (Q : ℕ), Only LayerStatements.Routed3 (Pfull (MGL a Q))

/-- **From the game with private tables to GAME-B's honest law.** For every label-reading program `p`, key and
tape, and every event `E` of the result: "`E` or the key flag or the WIDE flag" in the world with private tables
and the two digest-side components in product, on `Pfull p`, is at most "`E` or a hit of the key on the site
adversary's own log of hash calls or the WIDE flag" in GAME-B's honest law (uniform start values, every label by a
call to ONE lazy oracle) of the site adversary `a3 p tape` (both components inline, own log).

Route: (i) the private OSEED / FSEED calls of `sourcesR`, each asked once (`privOf` is injective on the chain
starts: `c < 2^8`, `g < 2^4`), with the coins of the other entries, are a uniform table (lazy oracle at distinct
inputs); (ii) after them the game asks only coins and PUBLIC calls: the lazy split oracle on public inputs is the
contract's lazy oracle (`PrivateCoupling.ordinary_public`; as `PrivateCoupling.shared_eq_raw`); (iii) the
components in product are the components inline (`TapeInline.inline_run`, `AssemblyCompose.run_parallel_lift`);
(iv) the key flag is raised only by a public call of key class; the wires of `Circuit.eval` have a site class
(`Sites.classOf_wire`, `PrivateEncoding.guessesKey_eq_false_of_keyRate`), so a raised flag is a hit on a hash
call of `p`, which `a3` logs (`PrivateRate.hit`). The laws are in fact equal; only `≤` is used. -/
def BridgeB : Prop :=
  ∀ (α : Type) (p : LProg3 α) (sk : SecretKey) (tape : List Row) (E : α → Prop),
    Pr[fun z => (E z.1 ∨ z.2.1.1.2 = true) ∨ z.2.2.advance = true |
        (simulateQ (((PrivateCoupling.monitored false sk).parallelStateT (layer nL)).parallelStateT
          (digest nD)) (Pfull p)).run (((∅, false), LState.init), TapeDigest.init tape)] ≤
      Pr[fun r => (E r.1.1.1 ∨ PrivateRate.hit sk r.2 = true) ∨ r.1.1.2.advance = true |
        Circuit.honestLaw sites slots CircuitScheme.order (a3 p tape)]

/-! ### The three logs -/

/-- **Routing: the three component logs are a rearrangement of the probes.** In every run of the handler of E7
on the game program, the plain hash calls logged by the site adversary, the probes logged by the layer-digest
component and the probes logged by the digest component are together a permutation of the probes logged by the
cut game.

Route: induction on the marked program under `H7 g ∘ labelImpl` (generalize the initial logs). A probe adds its
input to the cut game's log and is routed to exactly one component, which logs it once (`BlindSitesLazy.logImpl`:
`newProbes`; `LayerDigest.probeStep_probes`; `TapeDigest.probeStep_support`); coins, node reads, disclosures and
requests add to no log (`LayerDigest.ensure_support`, `TapeDigest.requestStep_support`). -/
def LogPerm : Prop :=
  ∀ (a : Adversary sizes) (Q : ℕ) (t : List Row) (g : Table sites.Site),
    ∀ w ∈ support ((simulateQ (H7 g) (MGL a Q)).run (st0 t)),
      (w.1.2.filterMap probeOf).Perm (w.2.1.1.1 ++ (w.2.1.2.probes ++ w.2.2.probes))

/-! ### Hop H8: the terminal step and its ingredients -/

/-- **Hop H8, the terminal step, for the blind experiment as defined.** On a run of E7 on a tape of `2^40` rows
whose verdict is `true` and that raised none of the flags (key, WIDE, site handler, layer-digest), some fresh
answer of an MDIG probe is `Covered` by the tape.

Route (`big/PROGRESS-GAMEF.md`, "Relay 3, terminal step"): `DigestReplay`, `LayerReplay` (the component answers
are those of any hash function extending the final tables), GAME-B's `BlindSitesLazy.blind_unflagged_terminal`
(the site part is the real game under `overlay sites g base`), a hash function built from the final tables, the
planted table and the key (`RoutingInv`: the tables do not overlap; the key requests are free because no plain
hash call hit the key), `PerOpHonest` (the run is a run of the functional cut game under that hash function),
`RealWin`, EXT's `SpecBridge.winning_frozen` (events: GAME-B's `Terminal.no_second_preimage` / `no_hidden_guess`
with MFRM's `qEvent_frame_iff`, MLBL's label identifications, MSHN's `Labels.discClosure`; GAME-T's
`LayerMatch.no_qevent_layerMatch` with `TargetsInv`), then `TapeOrigin.Origin.classify` on the verifier's digest
point: a rejected try is not admissible, the accepted point of a returned signature is excluded by freshness
(`SpecBridge.sign_digest_frozen`, `DigestRequests`), an orphan row by `OrphanRow.orphanRow` and
`SpecBridge.covered_nonempty_digest`, and a fresh answer is covered by the tape (`TapeOrigin.freshCovered_tape`). -/
def TerminalStep : Prop :=
  ∀ (a : Adversary sizes) (Q : ℕ) (t : List Row), t.length = 2 ^ 40 →
    ∀ z ∈ support (law a Q t), verdict z = some true → ¬ keyHit z → ¬ advance z → ¬ ghost z →
      Assembly.FreshCovered fresh t z

/-- The digest operations answered by fixed functions; the other queries forwarded. -/
def substD {ι : Type} {Base : OracleSpec ι} (ansP : Query → BitVec 256)
    (ansR : Message → TapeDigest.Outcome) : QueryImpl (Base + DigestSpec) (OracleComp Base)
  | .inl b => liftM (Base.query b)
  | .inr (.probe q) => pure (ansP q)
  | .inr (.request m) => pure (ansR m)

/-- **Replay of the digest component.** A run of the product game with the programmed digest component whose
WIDE flag stayed down is a run of the rest alone on the program in which every digest operation is answered by
fixed functions, for ANY functions that extend the final table (probes) and the final stored outcomes
(requests): without the WIDE flag no entry of the table is ever overwritten, and a stored outcome is final. -/
def DigestReplay : Prop :=
  ∀ (ι : Type) (Base : OracleSpec.{0, 0} ι) (S : Type) (n : ℕ), n ≤ 2 ^ 56 →
    ∀ (hb : QueryImpl Base (StateT S ProbComp)) (α : Type) (p : OracleComp (Base + DigestSpec) α) (s : S)
      (t : List Row),
    ∀ z ∈ support ((simulateQ (hb.parallelStateT (digest n)) p).run (s, TapeDigest.init t)),
      z.2.2.advance = false →
      ∀ (ansP : Query → BitVec 256) (ansR : Message → TapeDigest.Outcome),
        (∀ q y, z.2.2.table q = some y → ansP q = y) → (∀ m o, z.2.2.out m = some o → ansR m = o) →
          (z.1, z.2.1) ∈ support ((simulateQ hb (simulateQ (substD ansP ansR) p)).run s)

/-- The layer operations answered by fixed functions; the other queries forwarded. -/
def substL {ι : Type} {Base : OracleSpec ι} (ansP : Query → BitVec 256) (ansR : LKey → Transcript) :
    QueryImpl (Base + LayerSpec) (OracleComp Base)
  | .inl b => liftM (Base.query b)
  | .inr (.probe q _) => pure (ansP q)
  | .inr (.request k) => pure (ansR k)

/-- **Replay of the layer-digest component.** A run of the product game with the layer-digest component is a run
of the rest alone on the program in which every layer operation is answered by fixed functions, for ANY functions
that extend the final table (probes) and the final stored transcripts (requests): the table is lazy, a stored
transcript is final. -/
def LayerReplay : Prop :=
  ∀ (ι : Type) (Base : OracleSpec.{0, 0} ι) (S : Type) (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp))
    (α : Type) (p : OracleComp (Base + LayerSpec) α) (s : S),
    ∀ z ∈ support ((simulateQ (hb.parallelStateT (layer n)) p).run (s, LState.init)),
      ∀ (ansP : Query → BitVec 256) (ansR : LKey → Transcript),
        (∀ q y, z.2.2.table q = some y → ansP q = y) → (∀ k tr, z.2.2.done k = some tr → ansR k = tr) →
          (z.1, z.2.1) ∈ support ((simulateQ hb (simulateQ (substL ansP ansR) p)).run s)

/-- **A win of the functional cut game under one hash function.** If the cut game, under the real implementation
and one hash function, is not cut and its verdict is `true`, then there is a forgery `(msg, sig)` that
`Spec.verify` accepts under that hash function for the public key of `sk`, that is not a returned signature
(a signature `Spec.sign` gives for a requested message), every oracle input of its verification is a logged
probe, and there were at most `LIFETIME` signing requests. -/
def RealWin : Prop :=
  ∀ (a : Adversary sizes) (Q : ℕ) (hash : Hash) (sk : SecretKey) (r : CutOut),
    r ∈ support (simulateQ (SecBase.FiniteTable.fixed hash) (simulateQ (realImpl sk) (cutG a Q))) →
    ∀ rq : List Message, r.1 = some (true, rq) →
      ∃ (msg : Message) (sig : Bytes Spec.frozen.S),
        Spec.eval hash (Spec.verify Spec.frozen msg (Spec.eval hash (Spec.keygen Spec.frozen sk)) sig) = true ∧
        (∀ s, msg ∈ rq → Spec.eval hash (Spec.sign Spec.frozen sk msg) = some s → s ≠ sig) ∧
        (∀ q ∈ Spec.qtrace hash
            (Spec.verify Spec.frozen msg (Spec.eval hash (Spec.keygen Spec.frozen sk)) sig),
          q ∈ r.2.filterMap probeOf) ∧
        rq.length ≤ LIFETIME

/-- **Routing: the three tables do not overlap.** In every run of the handler of E7 on the game program: no
plain hash call of the site adversary is of MDIG or ODIG class; every entry of the digest table is at an input of
MDIG class; every entry of the layer-digest table is at an input of ODIG class. -/
def RoutingInv : Prop :=
  ∀ (a : Adversary sizes) (Q : ℕ) (t : List Row) (g : Table sites.Site),
    ∀ w ∈ support ((simulateQ (H7 g) (MGL a Q)).run (st0 t)),
      (∀ q ∈ w.2.1.1.1, classOf q ≠ some .mdig ∧ classOf q ≠ some .odig) ∧
      (∀ q y, w.2.2.table q = some y → classOf q = some .mdig) ∧
      (∀ q y, w.2.1.2.table q = some y → classOf q = some .odig)

/-- **The site adversary's log is the handler's log.** In every run of the handler of E7, the hash calls the
blind handler logged (`State.probes`) are the plain hash calls the site adversary logged. -/
def HandlerLog : Prop :=
  ∀ (α : Type) (p : LProg3 α) (t : List Row) (g : Table sites.Site),
    ∀ w ∈ support ((simulateQ (H7 g) p).run (st0 t)), w.2.1.1.2.1.probes = w.2.1.1.1

/-- **The handler's cache holds answers of logged calls only.** In every run of the handler of E7, an input with
a stored residual answer is a logged hash call of the blind handler. -/
def CacheLogged : Prop :=
  ∀ (α : Type) (p : LProg3 α) (t : List Row) (g : Table sites.Site),
    ∀ w ∈ support ((simulateQ (H7 g) p).run (st0 t)), ∀ q, w.2.1.1.2.1.cache q ≠ none → q ∈ w.2.1.1.2.1.probes

/-- **Routing: the targets of the layer-digest component are the planted node labels.** In every run of the
handler of E7 on the game program with the planted table `g`: every stored search is for a key in the range of
its layer and for the node label of the root below the key; every logged fresh answer at an ODIG input whose key
is in range was tested against that key with that label. -/
def TargetsInv : Prop :=
  ∀ (a : Adversary sizes) (Q : ℕ) (t : List Row) (g : Table sites.Site),
    ∀ w ∈ support ((simulateQ (H7 g) (MGL a Q)).run (st0 t)),
      (∀ (I : Fin LAYERS) (key : BitVec 40) (M : BitVec 128), w.2.1.2.done (I, key, M) ≠ none →
        key.toNat < 2 ^ keyBits I ∧ M = low .w128 (g (rootSite I key))) ∧
      (∀ (q : Query) (y : BitVec 256) (ko : Option LKey), (q, y, ko) ∈ w.2.1.2.fresh →
        ∀ f, parseOdig q = some f → f.2.1.toNat < 2 ^ keyBits f.1 →
          ko = some (f.1, f.2.1, low .w128 (g (rootSite f.1 f.2.1))))

/-- **The digest requests are the signing requests.** In every run of the handler of E7 on the game program
that was not cut: a message with a stored digest outcome is one of the signing requests, and the accepted digests
of first requests are at most as many as the signing requests. -/
def DigestRequests : Prop :=
  ∀ (a : Adversary sizes) (Q : ℕ) (t : List Row) (g : Table sites.Site),
    ∀ w ∈ support ((simulateQ (H7 g) (MGL a Q)).run (st0 t)),
      ∀ (b : Bool) (rq : List Message), w.1.1 = some (b, rq) →
        (∀ m, w.2.2.out m ≠ none → m ∈ rq) ∧ w.2.2.used.length ≤ rq.length

end ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
