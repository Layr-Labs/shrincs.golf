/-
GAME-F stream (final assembly), relay 3: THE GAME PROGRAM and THE BLIND EXPERIMENT E7 (definitions only).

One marked program, many worlds. The contract's game is written ONCE as a program over a marked interface
(`MSpec`: coins and hash calls = PROBES of the adversary and of the final verification; honest work = two marked
queries, `keygen` and `sign m`), `mgame`; it is cut at `Q - 1` probes after key generation (`cutG`, hop H1).
Every experiment of `big/HOPS.md` is this ONE cut program under an implementation of the marked interface:

* `realImpl sk`: the functional programs (`Spec.program`) over the contract's world: experiment E2;
* `labelImpl`: the LABEL-READING implementation over
  `L3 = (AdvSpec sites Disc + LayerSpec) + DigestSpec` (GAME-B's site adversary interface, GAME-T's layer-digest
  component in the middle, GAME-T's message-digest component last): a probe is ROUTED by its class (`routeL`:
  MDIG to the digest component; ODIG to the layer-digest component, with the value the addressed key signs read
  first from the node labels when the key is in range, reviewer's condition C6; everything else a plain hash call
  of the site adversary), key generation reads the top root (`keygenL3`), a signing request is the label-reading
  signer in the pure form of reviewer's condition C4 (`signL3`: digest request, ALL layer requests, then ONE
  disclosure, then node reads). `MGL a Q = simulateQ labelImpl (cutG a Q)` is the game program of E7.

The blind experiment E7 (`law`): draw the key (it enters only through the flag `keyHit`), draw the planted table
`g`, run `MGL a Q` with three components in product: the blind site handler under the monitor of `g`, with the
site adversary's own log of plain hash calls in front (`hbK g`), the layer-digest component (`layer nL`), the
programmed digest component on the tape (`digest nD`).

Also here, for the statements of the hops (`Sec/AssemblyStatements`): the game over the ROUTED SPLIT interface of
`Sec/LayerStatements` (`J3`, `sourcesR`, `Psplit`, `Pfull`), the site adversary with both components inline and its
own log (`a3`), and the honest implementation of `L3` under one hash function (`honestL3`).
-/
import ShrincsGolfCandidate.BigRung.Sec.AssemblySites
import ShrincsGolfCandidate.BigRung.Sec.AssemblyCut
import ShrincsGolfCandidate.BigRung.Sec.Labels
import ShrincsGolfCandidate.BigRung.Sec.LayerStatements
import ShrincsGolfCandidate.BigRung.Sec.LayerAccounting
import ShrincsGolfCandidate.BigRung.Sec.PrivateRate

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyGame

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.Sites
open ShrincsGolfCandidate.BigRung.Sec.Sites.Site (onodeAt)
open ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure (Disc slots)
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest (DigestSpec DState digest Row)
open ShrincsGolfCandidate.BigRung.Sec.LayerDigest (LayerSpec LState LKey layer lpts LAccept)
open ShrincsGolfCandidate.BigRung.Sec.TapeSearch (Transcript)
open ShrincsGolfCandidate.BigRung.Sec.PrivateEncoding (PrivateInput)
open ShrincsGolfCandidate.BigRung.Sec.PrivateCoupling (SplitWorld)
open ShrincsGolfCandidate.ShrincsQueryCutoff (cut)

set_option backward.isDefEq.respectTransparency false

/-- The declared sizes. -/
abbrev sizes : Sizes := Skeleton.sizes

/-! ### The marked interface and the game program (hop H1) -/

/-- Honest work as single marked queries: key generation and a signing request. -/
abbrev HSpec : OracleSpec (Unit ⊕ Message) := (Unit →ₒ Option PublicKey) + SigningSpec sizes

/-- The marked interface: the contract's world (coins; hash calls = probes) and the honest work. -/
abbrev MSpec := World + HSpec

/-- Programs over the marked interface. -/
abbrev MProg := OracleComp MSpec

/-- Key generation, as one marked query. -/
def keygenM : MProg (Option PublicKey) := liftM (MSpec.query (.inr (.inl ())))

/-- A signing request, as one marked query. -/
def signM (m : Message) : MProg (Option (Bytes sizes.signature)) := liftM (MSpec.query (.inr (.inr m)))

/-- A probe: one hash call of the adversary or of the final verification. -/
def probeM (q : Query) : MProg (BitVec 256) := liftM (MSpec.query (.inl (.inr q)))

/-- The signing oracle of the marked game: the marked query. -/
def signImplM : QueryImpl (SigningSpec sizes) MProg := fun m => signM m

/-- The world of the marked game, for the adversary: coins and hash calls forwarded (hash calls are probes). -/
def worldImplM : QueryImpl World (WriterT (SigningLog sizes) MProg) := fun t =>
  (monadLift (liftM (MSpec.query (.inl t)) : MProg (World.Range t)) :
    WriterT (SigningLog sizes) MProg (World.Range t))

/-- The adversary's oracles in the marked game: coins and hash calls are forwarded (hash calls are probes), a
signing request is the marked query, logged as the contract logs it. -/
def advM : QueryImpl (World + SigningSpec sizes) (WriterT (SigningLog sizes) MProg) :=
  worldImplM + QueryImpl.withLogging signImplM

/-- The adversary's run in the marked game: its final answer and the signing log. -/
def minteract (a : Adversary sizes) (pk : PublicKey) :
    MProg (Option (Forgery sizes) × SigningLog sizes) :=
  (simulateQ advM (a pk)).run

/-- The final check: the functional verifier with every hash call made as a probe, and freshness. -/
def mcheck (pk : PublicKey) (log : SigningLog sizes) (f : Forgery sizes) : MProg Bool :=
  simulateQ (fun q => probeM q) (ShrincsSecurityGame.checkForgery Skeleton.Spec.program pk log f)

/-- The game after key generation: the verdict, and the messages of the signing requests (most recent last, as
the contract's signing log). -/
def mrest (a : Adversary sizes) : Option PublicKey → MProg (Bool × List Message)
  | none => pure (false, [])
  | some pk => minteract a pk >>= fun r =>
      match r.1 with
      | none => pure (false, r.2.map fun e => e.1)
      | some forgery => mcheck pk r.2 forgery >>= fun forged =>
          pure (decide r.2.WithinLifetime && forged, r.2.map fun e => e.1)

/-- **The marked game**: the contract's game for a fixed key, with honest work as marked queries. Its result:
the verdict and the messages of the signing requests. -/
def mgame (a : Adversary sizes) : MProg (Bool × List Message) := keygenM >>= mrest a

/-- The charge of the cut: a probe 1, coins and honest work 0. -/
def charge : MSpec.Domain → ℕ
  | .inl (.inr _) => 1
  | _ => 0

/-- The result of the cut game: `none` when cut, else the verdict and the messages of the signing requests;
and the log of the charged queries (the probes), most recent first. -/
abbrev CutOut := Option (Bool × List Message) × List MSpec.Domain

/-- **The cut game** (hop H1): key generation, then the rest of the game cut before probe number `Q`, with its
probes logged (`AssemblyCut.logImpl`: the queries of positive charge).

Irreducible (use `unfold cutG`): every game of the assembly is this program under an implementation; a statement
about such a game, passed as an argument, would otherwise be evaluated by the elaborator through the functional
programs (`realImpl sk` runs `Spec.keygen`). -/
@[irreducible] def cutG (a : Adversary sizes) (Q : ℕ) : MProg CutOut :=
  keygenM >>= fun pk => (simulateQ (AssemblyCut.logImpl charge) (cut charge (mrest a pk) (Q - 1))).run []

/-- The hash input of a logged query (the logged queries are probes). -/
def probeOf : MSpec.Domain → Option Query
  | .inl (.inr q) => some q
  | _ => none

/-- The real implementation of the marked interface: the functional programs under the key `sk`. -/
def realImpl (sk : SecretKey) : QueryImpl MSpec (OracleComp World)
  | .inl t => liftM (World.query t)
  | .inr (.inl _) => liftM (Skeleton.Spec.program .keygen sk)
  | .inr (.inr m) => liftM (Skeleton.Spec.program .sign (sk, m))

/-! ### The label-reading interface -/

/-- The oracles of the label-reading game: the site adversary's interface (coins, hash calls, disclosures,
node-label reads), the layer-digest component, the message-digest component. -/
abbrev L3 := (BlindSites.AdvSpec sites Disc + LayerSpec) + DigestSpec

/-- Programs of the label-reading game. -/
abbrev LProg3 := OracleComp L3

/-- A coin. -/
def coinL3 (n : ℕ) : LProg3 (unifSpec.Range n) := liftM (L3.query (.inl (.inl (.inl (.inl n)))))

/-- A plain hash call of the site adversary. -/
def hashL3 (q : Query) : LProg3 (BitVec 256) := liftM (L3.query (.inl (.inl (.inl (.inr q)))))

/-- The disclosure of a whole signature. -/
def discL3 (d : Disc) : LProg3 (Site → Option (BitVec 129)) := liftM (L3.query (.inl (.inl (.inr (.inl d)))))

/-- A node-label read (128 kept bits). -/
def nodeL3 (v : Site) : LProg3 (BitVec 128) := liftM (L3.query (.inl (.inl (.inr (.inr v)))))

/-- A hash call routed to the layer-digest component, with the value the addressed key signs. -/
def lprobeL (q : Query) (M : Option (BitVec 128)) : LProg3 (BitVec 256) :=
  liftM (L3.query (.inl (.inr (.probe q M))))

/-- The honest layer search of a key for a signed value. -/
def lrequestL (k : LKey) : LProg3 Transcript := liftM (L3.query (.inl (.inr (.request k))))

/-- A hash call routed to the message-digest component. -/
def dprobeL (q : Query) : LProg3 (BitVec 256) := liftM (L3.query (.inr (.probe q)))

/-- The digest search of a message. -/
def drequestL (m : Message) : LProg3 TapeDigest.Outcome := liftM (L3.query (.inr (.request m)))

/-- The label-reading interface of relay 2 (`Labels.LSpec`, no layer-digest component) inside `L3`. -/
def emb : QueryImpl Labels.LSpec LProg3
  | .inl t => liftM (L3.query (.inl (.inl t)))
  | .inr op => liftM (L3.query (.inr op))

/-- The site whose node label is the value signed by one-time key `key` of layer `i`: the few-time public key of
instance `key` for layer 0, the root of tree `key` of the layer below otherwise (EXT's `msgH`). -/
def rootSite : (i : Fin LAYERS) → BitVec 40 → Site
  | ⟨0, _⟩, key => .froot key
  | ⟨i + 1, h⟩, key =>
      onodeAt ⟨i, by omega⟩ ⟨(layer ⟨i, by omega⟩).height, Nat.lt_succ_self _⟩ key

/-- The value signed by the key that a layer-digest input addresses, read from the node labels: `none` for an
input that is not an ODIG input and for a key index outside the range of its layer. -/
def targetL (q : Query) : LProg3 (Option (BitVec 128)) :=
  match parseOdig q with
  | some f => if f.2.1.toNat < 2 ^ keyBits f.1 then some <$> nodeL3 (rootSite f.1 f.2.1) else pure none
  | none => pure none

/-- **The routing of a probe**: MDIG class to the digest component; ODIG class to the layer-digest component
with the signed value of the addressed key; every other input is a plain hash call of the site adversary. -/
def routeL (q : Query) : LProg3 (BitVec 256) :=
  match classOf q with
  | some .mdig => dprobeL q
  | some .odig => targetL q >>= fun M => lprobeL q M
  | _ => hashL3 q

/-- The root of the only tree of the top layer. -/
def topRoot : Site := rootSite' where
  rootSite' : Site :=
    onodeAt ⟨LAYERS - 1, by decide⟩ ⟨(layer ⟨LAYERS - 1, by decide⟩).height, Nat.lt_succ_self _⟩ 0

/-- **Label-reading key generation**: the public key is the node label of the top root. -/
def keygenL3 : LProg3 (Option PublicKey) := (fun r : BitVec 128 => some r) <$> nodeL3 topRoot

/-- Layers `i, i+1, ...` (`fuel` of them) of the label-reading signer: per layer ONE request to the layer-digest
component for the key and the value it signs; the value signed by the next layer is the NODE read of the root of
the layer's tree. No slot label is read. -/
def layersL3 (idx : ℕ) : (i : ℕ) → (M : BitVec 128) → (fuel : ℕ) → LProg3 (Option (List (ℕ × List ℕ)))
  | _, _, 0 => pure (some [])
  | i, M, fuel + 1 =>
      if hi : i < LAYERS then
        lrequestL (⟨i, hi⟩, BitVec.ofNat 40 (Labels.keyOf idx i), M) >>= fun t =>
          match TapeSplit.readSearch (Spec.decodeDigits (Spec.frozen.layer i)) 0 t with
          | none => pure none
          | some (ctr, x) =>
              nodeL3 (onodeAt ⟨i, hi⟩ ⟨(layer ⟨i, hi⟩).height, Nat.lt_succ_self _⟩
                (BitVec.ofNat 40 (Labels.keyOf idx i / 2 ^ (layer ⟨i, hi⟩).height))) >>= fun r =>
              layersL3 idx (i + 1) r fuel >>= fun rest =>
                match rest with
                | none => pure none
                | some rest => pure (some ((ctr, x) :: rest))
      else pure none

/-- **The label-reading signer** (C4 by construction): the digest request, the forest root (a node read), ALL
layer requests, then ONE disclosure, then node reads of the paths and pure assembly. A request that fails in a
search discloses nothing. -/
noncomputable def signL3 (m : Message) : LProg3 (Option (Bytes Spec.frozen.S)) :=
  drequestL m >>= fun o =>
    match o.2.2 with
    | none => pure none
    | some a =>
      match Spec.frozen.parseDigest a, Labels.codesOf <$> Spec.frozen.parseDigest a with
      | some f, some (some codes) =>
          nodeL3 (.froot (BitVec.ofNat 40 f.idx)) >>= fun root =>
          layersL3 f.idx 0 root Spec.frozen.d >>= fun r =>
            match r with
            | none => pure none
            | some ls =>
                discL3 (Labels.discOf f codes ls) >>= fun labs =>
                simulateQ emb (Labels.fpartsL labs (Labels.discOf f codes ls) f) >>= fun fp =>
                simulateQ emb (Labels.lpartsL labs (Labels.discOf f codes ls) f.idx) >>= fun lp =>
                  pure (some (Spec.encodeSig Spec.frozen
                    { R := o.1, dctr := o.2.1.length, ctrs := ls.map Prod.fst, fparts := fp, lparts := lp }))
      | _, _ => pure none

/-- **The label-reading implementation of the marked interface.** -/
noncomputable def labelImpl : QueryImpl MSpec LProg3
  | .inl (.inl n) => coinL3 n
  | .inl (.inr q) => routeL q
  | .inr (.inl _) => keygenL3
  | .inr (.inr m) => signL3 m

/-- **The game program of the blind experiment**: the cut marked game, label-reading. -/
noncomputable def MGL (a : Adversary sizes) (Q : ℕ) : LProg3 CutOut :=
  simulateQ labelImpl (cutG a Q)

/-! ### The blind experiment E7 -/

/-- The state of the flat blind site handler. -/
abbrev FlatState := BlindSites.State sites × (Record sites.Site × Bool)

/-- The site component: the adversary's own log of plain hash calls, then the flat blind handler. -/
abbrev KState := List Query × FlatState

/-- The layer cutoff and the digest cutoff of the frozen set. -/
abbrev nL : ℕ := Spec.LAYER_CUTOFF
abbrev nD : ℕ := Spec.DIGEST_CUTOFF

/-- The blind site handler under the monitor of the table `g`, with the site adversary's own log of its plain
hash calls in front (`BlindSitesLazy.logImpl`). -/
noncomputable def hbK (g : Table sites.Site) :
    QueryImpl (BlindSites.AdvSpec sites Disc) (StateT KState ProbComp) :=
  AssemblyCompose.stack (BlindSitesLazy.logImpl sites Disc) (AssemblySites.flat slots g)

/-- The state of E7: sites (log, handler, record, flag), layer-digest component, digest component. -/
abbrev St7 := (KState × LState) × DState

/-- The handler of E7 for the table `g`. -/
noncomputable def H7 (g : Table sites.Site) : QueryImpl L3 (StateT St7 ProbComp) :=
  ((hbK g).parallelStateT (layer nL)).parallelStateT (digest nD)

/-- The initial state of E7 on the tape `t`. -/
def st0 (t : List Row) : St7 := ((([], AssemblySites.init0), LState.init), TapeDigest.init t)

/-- A program of the label-reading interface in the blind world: a uniform planted table, three components. -/
noncomputable def combinedK {α : Type} (p : LProg3 α) (t : List Row) : ProbComp (α × St7) :=
  ($ᵗ Table sites.Site) >>= fun g => (simulateQ (H7 g) p).run (st0 t)

/-- The outcome of one run of E7: the key (it enters only through `keyHit`), the verdict, the final state. -/
abbrev Out := SecretKey × (CutOut × St7)

/-- **The blind experiment E7.** -/
noncomputable def law (a : Adversary sizes) (Q : ℕ) (t : List Row) : ProbComp Out :=
  ($ᵗ SecretKey) >>= fun sk => (fun z => (sk, z)) <$> combinedK (MGL a Q) t

/-- The verdict of the cut game (`none`: cut). -/
def verdict (z : Out) : Option Bool := z.2.1.1.map Prod.fst

/-- The messages of the signing requests of a run that was not cut. -/
def reqs (z : Out) : List Message := (z.2.1.1.map Prod.snd).getD []

/-- **The probes**: the hash calls of the adversary and of the final verification, most recent first, as logged
by the cut game itself. -/
def probes (z : Out) : List Query := z.2.1.2.filterMap probeOf

/-- The plain hash calls of the site adversary (most recent first): the probes that are neither of MDIG nor of
ODIG class. -/
def klog (z : Out) : List Query := z.2.2.1.1.1

/-- The silent flag of the blind site handler ((B1), (B2)). -/
def siteFlag (z : Out) : Prop := z.2.2.1.1.2.2.2 = true

/-- The final state of the layer-digest component. -/
def lstate (z : Out) : LState := z.2.2.1.2

/-- The final state of the digest component. -/
def dstate (z : Out) : DState := z.2.2.2

/-- (B5): a plain hash call names a private input of the key. -/
def keyHit (z : Out) : Prop := PrivateRate.hit z.1 (klog z) = true

/-- (B1), (B2), (B3): the silent flag of the site handler or the flag of the layer-digest component. -/
def ghost (z : Out) : Prop := siteFlag z ∨ (lstate z).hit = true

/-- (B4a): the WIDE flag of the digest component. -/
def advance (z : Out) : Prop := (dstate z).advance = true

/-- The fresh answers of MDIG probes. -/
def fresh (z : Out) : List (BitVec 256) := (dstate z).fresh.map Prod.snd

/-- The probes as the three components log them: the plain hash calls, the probes of the layer-digest
component, the probes of the digest component. Every probe of the cut game is in exactly one of the three logs
(routing): a rearrangement of `probes` (`AssemblyStatements.LogPerm`). -/
def routed (z : Out) : List Query := klog z ++ ((lstate z).probes ++ (dstate z).probes)

/-! ### The game over the routed split interface (for the statements of hops H2-H5) -/

/-- The routed split interface of `Sec/LayerStatements`. -/
abbrev R3 := (SplitWorld + LayerSpec) + DigestSpec

/-- A coin of the routed split interface. -/
def coinR (n : ℕ) : OracleComp R3 (unifSpec.Range n) := liftM (R3.query (.inl (.inl (.inl n))))

/-- A public call of the routed split interface. -/
def publicR (q : Query) : OracleComp R3 (BitVec 256) := liftM (R3.query (.inl (.inl (.inr (.inl q)))))

/-- A private call of the routed split interface. -/
def privateR (x : PrivateInput) : OracleComp R3 (BitVec 256) :=
  liftM (R3.query (.inl (.inl (.inr (.inr x)))))

/-- The contract's world inside the routed split interface: coins, hash calls as public calls. -/
def worldR : QueryImpl World (OracleComp R3)
  | .inl n => coinR n
  | .inr q => publicR q

/-- **The label-reading interface over the routed split interface**, from a table of labels: coins and plain
hash calls go to the split oracle (public calls), disclosures and node reads are answered by the table, the
operations of the two digest-side components are forwarded. -/
def J3 (val : Table sites.Site) : QueryImpl L3 (OracleComp R3)
  | .inl (.inl (.inl t)) => worldR t
  | .inl (.inl (.inr (.inl d))) => pure (fun u => if u ∈ slots d then some (low .w129 (val u)) else none)
  | .inl (.inl (.inr (.inr v))) => pure (if sites.width v = .w128 then low .w128 (val v) else (0 : BitVec 128))
  | .inl (.inr op) => liftM (R3.query (.inl (.inr op)))
  | .inr op => liftM (R3.query (.inr op))

/-- The private input behind a chain start (a source site). -/
def privOf : Site → Option PrivateInput
  | .oseed i q c => some (.oseed i q (BitVec.ofNat 8 c.val))
  | .fseed idx gc g c => some (.fseed idx gc (BitVec.ofNat 4 g.val) (BitVec.ofNat 8 c.val))
  | _ => none

/-- **The start values, from the private tables**: a table whose entries at the chain starts are the answers of
the private OSEED / FSEED calls (each asked once), and whose other entries are fresh coins (never used).

Irreducible (use `unfold sourcesR`): a predicate defined by recursion on programs (`SecBase.Only`), applied to a
game that starts with `sourcesR`, would otherwise be evaluated by the elaborator through the enumeration of all
sites (`Finset.univ.toList`), which does not terminate in practice. -/
@[irreducible] noncomputable def sourcesR : OracleComp R3 (Table sites.Site) :=
  (liftM ($ᵗ Table sites.Site : ProbComp (Table sites.Site)) : OracleComp R3 (Table sites.Site)) >>= fun junk =>
    (Finset.univ : Finset Site).toList.foldlM
      (fun (acc : Table sites.Site) (v : Site) =>
        match privOf v with
        | some x => (fun y => Function.update acc v y) <$> privateR x
        | none => pure acc) junk

/-- **The game over the routed split interface from given start values**: every label computed by a public call
(GAME-B's evaluation order), then the label-reading program on the computed labels. -/
noncomputable def Psplit {α : Type} (p : LProg3 α) (start : Table sites.Site) : OracleComp R3 α :=
  simulateQ worldR (Circuit.eval sites CircuitScheme.order start) >>= fun val => simulateQ (J3 val) p

/-- **The game over the routed split interface**: start values from the private tables, then `Psplit`. -/
noncomputable def Pfull {α : Type} (p : LProg3 α) : OracleComp R3 α := sourcesR >>= Psplit p

/-! ### The site adversary with both components inline -/

/-- Coins of a `ProbComp`, asked from the coin oracle of `AdvSpec + LayerSpec`. -/
def coinLiftAL : QueryImpl unifSpec (OracleComp (BlindSites.AdvSpec sites Disc + LayerSpec)) := fun n =>
  (liftM ((BlindSites.AdvSpec sites Disc + LayerSpec).query (.inl (.inl (.inl n)))) :
    OracleComp (BlindSites.AdvSpec sites Disc + LayerSpec) (unifSpec.Range n))

/-- **The site adversary of a label-reading program**: the digest component inline, then the layer-digest
component inline (their coins asked from the coin oracle), then the adversary's own log of its hash calls. Its
result: the program's result, the two final component states, the log. -/
noncomputable def a3 {α : Type} (p : LProg3 α) (t : List Row) :
    OracleComp (BlindSites.AdvSpec sites Disc) (((α × DState) × LState) × List Query) :=
  (simulateQ (BlindSitesLazy.logImpl sites Disc)
    ((simulateQ (AssemblyCompose.inside AssemblySites.coinLift (layer nL))
      ((simulateQ (AssemblyCompose.inside coinLiftAL (digest nD)) p).run (TapeDigest.init t))).run
        LState.init)).run []

/-! ### The honest implementation under one hash function (for the label-reading statements) -/

/-- The start values under `H` and `sk`, by private input (SPEC-A's oracle inputs). -/
def startOfA (H : Hash) (sk : SecretKey) : Table sites.Site := fun v =>
  match privOf v with
  | some x => H (PrivateEncoding.request sk x)
  | none => 0

/-- **The honest implementation of the label-reading interface** under one hash function `H` and a key `sk`:
GAME-B's honest site oracles on the honest table of `sk`; every probe is the hash call; a layer request is
answered by the honest transcript of the key's search under `H`, a digest request by the honest outcome. -/
noncomputable def honestL3 (H : Hash) (sk : SecretKey) : QueryImpl L3 (OracleComp World)
  | .inl (.inl t) => Circuit.honestImpl sites slots
      (CircuitScheme.honestTable H (LabelsStatements.startOf H sk)) t
  | .inl (.inr (.probe q _)) => Circuit.hashCall q
  | .inl (.inr (.request k)) => pure (Labels.transcriptOf H (lpts k) (fun a => decide (LAccept k a)) 0 nL)
  | .inr (.probe q) => Circuit.hashCall q
  | .inr (.request m) => pure (Labels.honestOutcome H sk m)

end ShrincsGolfCandidate.BigRung.Sec.AssemblyGame
