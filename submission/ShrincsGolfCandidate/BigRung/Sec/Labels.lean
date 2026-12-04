/-
GAME-F stream: the LABEL-READING SIGNER of the game program (hop H5), in the PURE form (reviewer's condition C4,
`notes/VERIFY-HOPS.md` section 4, by construction):
1. the digest outcome of the message from the digest component (`request`);
2. the forest root and, layer by layer, the layer-digest search (hash calls) and the root of the layer's tree
   (NODE reads only: the message of the next layer);
3. only if every search succeeded: ONE `disclose` of the whole signature (`discOf`), then node reads of the
   authentication paths and pure assembly (`encodeSig`) from the disclosed labels.
No slot label is read anywhere else, and a request that fails discloses nothing.

`SignerHonest` (farmable, typechecked Prop): under the honest implementation (labels = GAME-B's honest table of
the start values of `sk`, digest requests answered by the honest search) and one fixed hash, `signL m` returns
`Spec.sign Spec.frozen sk m`. It is the hypothesis `h` of `CircuitScheme.scheme_world_le_blind` for the signing
oracle, once the digest component is inlined (`AssemblySites.inner`).
-/
import ShrincsGolfCandidate.BigRung.Sec.AssemblySites
import ShrincsGolfCandidate.BigRung.Sec.LabelsStatements

namespace ShrincsGolfCandidate.BigRung.Sec.Labels

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.Sites
open ShrincsGolfCandidate.BigRung.Sec.Sites.Site (oslot fslot gslot onodeAt fnodeAt)
open ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure (Disc)

/-- The game program's oracles: the site adversary's interface and the digest component. -/
abbrev LSpec := BlindSites.AdvSpec sites Disc + TapeDigest.DigestSpec

/-- Programs of the label-reading game. -/
abbrev LProg := OracleComp LSpec

/-- A hash call. -/
def hashL (q : Query) : LProg (BitVec 256) := liftM (LSpec.query (.inl (.inl (.inr q))))

/-- A node-label read (128 kept bits). -/
def nodeL (v : Site) : LProg (BitVec 128) := liftM (LSpec.query (.inl (.inr (.inr v))))

/-- The disclosure of a whole signature. -/
def discL (d : Disc) : LProg (Site → Option (BitVec 129)) := liftM (LSpec.query (.inl (.inr (.inl d))))

/-- The digest search of a message, from the digest component. -/
def requestL (m : Message) : LProg TapeDigest.Outcome := liftM (LSpec.query (.inr (.request m)))

/-- A natural number clamped into `Fin n`. -/
def clampFin (n : ℕ) (hn : 0 < n) (x : ℕ) : Fin n := ⟨min x (n - 1), by omega⟩

/-- The retry search of `Spec.search`, its tries as hash calls of the game. -/
def searchL {α : Type} (inp : ℕ → Query) (acc : BitVec 256 → Option α) :
    (ctr fuel : ℕ) → LProg (Option (ℕ × α))
  | _, 0 => pure none
  | ctr, fuel + 1 => do
      let a ← hashL (inp ctr)
      match acc a with
      | some x => pure (some (ctr, x))
      | none => searchL inp acc (ctr + 1) fuel

/-- The one-time key of layer `i` for instance `idx`. -/
def keyOf (idx i : ℕ) : ℕ := idx / 2 ^ Spec.frozen.off i

/-- Layers `i, i+1, ...` (`fuel` of them): per layer the counter and the digits of the accepted layer digest;
the message of the next layer is the NODE read of the root of the layer's tree. No slot label is read. -/
def layersL (idx : ℕ) : (i : ℕ) → (M : BitVec 128) → (fuel : ℕ) → LProg (Option (List (ℕ × List ℕ)))
  | _, _, 0 => pure (some [])
  | i, M, fuel + 1 => do
      let L := Spec.frozen.layer i
      let q := keyOf idx i
      match ← searchL (Spec.layerInput i q M) (Spec.decodeDigits L) 0 (2 ^ L.ctrBits) with
      | none => pure none
      | some (ctr, x) =>
          let r ← if hi : i < LAYERS then
              nodeL (onodeAt ⟨i, hi⟩ ⟨(layer ⟨i, hi⟩).height, Nat.lt_succ_self _⟩
                (BitVec.ofNat 40 (q / 2 ^ (layer ⟨i, hi⟩).height)))
            else pure 0
          match ← layersL idx (i + 1) r fuel with
          | none => pure none
          | some rest => pure (some ((ctr, x) :: rest))

/-- The codeword of every tree from the ranks of the digest fields (`none` if a rank is out of range). -/
noncomputable def codesOf (f : Spec.Gen.DigestFields) : Option (Fin FOREST_TREES → Cover.Codeword child) :=
  let u : Fin FOREST_TREES → Option (Cover.Codeword child) := fun t =>
    Sec.Cover.unrankCodeword (f.ranks.getD t 0)
  if h : ∀ t, (u t).isSome then some fun t => (u t).get (h t) else none

/-- The global index of the child opened in tree `t`. -/
def openedOf (f : Spec.Gen.DigestFields) (t : ℕ) : ℕ := t * Spec.frozen.n + f.cs.getD t 0

/-- **What the signature discloses**, from the digest fields, the codewords and the layer digits. -/
def discOf (f : Spec.Gen.DigestFields) (codes : Fin FOREST_TREES → Cover.Codeword child)
    (ls : List (ℕ × List ℕ)) : Disc where
  key i := BitVec.ofNat 40 (keyOf f.idx i)
  digits i c := clampFin _ (radix_pos i) (((ls.getD i (0, [])).2).getD c 0)
  idx := BitVec.ofNat 40 f.idx
  opened t := BitVec.ofNat 12 (openedOf f t)
  word t g := (codes t).1 g

/-- The 129 kept bits of a disclosed label (`0` if not disclosed). -/
def labOf (labs : Site → Option (BitVec 129)) (u : Site) : BitVec 129 := (labs u).getD 0

/-- The child signature values of group `g` of an opened child, from the disclosed labels. -/
def groupVals (labs : Site → Option (BitVec 129)) (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) :
    Cover.GroupWord child → List (BitVec 129)
  | .inl a => List.ofFn fun c : Fin child.s => labOf labs (fslot idx gc g c (a.1 c).rev)
  | .inr b => [labOf labs (gslot idx gc g b.rev)]

/-- The authentication path of tree `t` of the forest: node reads of the siblings. -/
def forestPathL (idx : BitVec 40) (t sel : ℕ) : LProg (List (BitVec 128)) :=
  (List.finRange FOREST_HEIGHT).mapM fun e =>
    nodeL (fnodeAt idx ⟨e.val, by omega⟩
      (BitVec.ofNat 12 (t * Spec.frozen.n / 2 ^ e.val + ((sel / 2 ^ e.val) ^^^ 1))))

/-- The authentication path of the key `q` of layer `i`: node reads of the siblings. -/
def layerPathL (i : Fin LAYERS) (q : ℕ) : LProg (List (BitVec 128)) :=
  let h := (layer i).height
  (List.finRange h).mapM fun e =>
    nodeL (onodeAt i ⟨e.val, by omega⟩
      (BitVec.ofNat 40 (q / 2 ^ h * 2 ^ h / 2 ^ e.val + (((q % 2 ^ h) / 2 ^ e.val) ^^^ 1))))

/-- The forest parts (per tree: child signature values and path). -/
def fpartsL (labs : Site → Option (BitVec 129)) (d : Disc) (f : Spec.Gen.DigestFields) :
    LProg (List (List (BitVec 129) × List (BitVec 128))) :=
  (List.finRange FOREST_TREES).mapM fun t => do
    let path ← forestPathL d.idx t.val (f.cs.getD t.val 0)
    pure ((List.finRange child.k).flatMap (fun g => groupVals labs d.idx (d.opened t) g (d.word t g)), path)

/-- The layer parts (per layer: one-time signature values and path). -/
def lpartsL (labs : Site → Option (BitVec 129)) (d : Disc) (idx : ℕ) :
    LProg (List (List (BitVec 129) × List (BitVec 128))) :=
  (List.finRange LAYERS).mapM fun i => do
    let path ← layerPathL i (keyOf idx i.val)
    pure (List.ofFn (fun c : Fin (layer i).chains => labOf labs (oslot i (d.key i) c (d.digits i c).rev)), path)

/-- **The label-reading signer** (C4 by construction): searches first, then one disclosure, then node reads
and pure assembly. -/
noncomputable def signL (m : Message) : LProg (Option (Bytes Spec.frozen.S)) := do
  let (R, tr) ← requestL m
  match tr.2 with
  | none => pure none
  | some a =>
    match Spec.frozen.parseDigest a, codesOf <$> Spec.frozen.parseDigest a with
    | some f, some (some codes) =>
        let root ← nodeL (.froot (BitVec.ofNat 40 f.idx))
        match ← layersL f.idx 0 root Spec.frozen.d with
        | none => pure none
        | some ls =>
            let d := discOf f codes ls
            let labs ← discL d
            let fp ← fpartsL labs d f
            let lp ← lpartsL labs d f.idx
            pure (some (Spec.encodeSig Spec.frozen
              { R := R, dctr := tr.1.length, ctrs := ls.map Prod.fst, fparts := fp, lparts := lp }))
    | _, _ => pure none

/-! ### The honest implementation and the farmable statement -/

/-- The honest transcript of a retry search under a fixed hash (rejected answers, accepted answer). -/
def transcriptOf (H : Hash) (inp : ℕ → Query) (acc : BitVec 256 → Bool) : (ctr fuel : ℕ) → TapeSearch.Transcript
  | _, 0 => ([], none)
  | ctr, fuel + 1 =>
      if acc (H (inp ctr)) then ([], some (H (inp ctr)))
      else TapeSearch.reject (H (inp ctr)) (transcriptOf H inp acc (ctr + 1) fuel)

/-- The honest digest outcome of `m` under `H` and `sk`. -/
def honestOutcome (H : Hash) (sk : SecretKey) (m : Message) : TapeDigest.Outcome :=
  let R := Spec.T128 (H (Spec.randQuery sk m))
  (R, transcriptOf H (Spec.digestInput R m) (fun a => (Spec.frozen.parseDigest a).isSome) 0
    (2 ^ Spec.frozen.dctrBits))

/-- The honest implementation of the game's oracles: GAME-B's honest site oracles on the honest table of `sk`
under `H`, the digest component answering probes by hash calls and requests by the honest outcome. -/
noncomputable def honestL (H : Hash) (sk : SecretKey) : QueryImpl LSpec (OracleComp World)
  | .inl t => Circuit.honestImpl sites BlindDisclosure.slots
      (CircuitScheme.honestTable H (LabelsStatements.startOf H sk)) t
  | .inr (.probe q) => Circuit.hashCall q
  | .inr (.request m) => pure (honestOutcome H sk m)

/-- **The label-reading signer is the signer (farmable).** Under one fixed hash and the honest
implementation, `signL m` returns `Spec.sign Spec.frozen sk m`. -/
def SignerHonest : Prop :=
  ∀ (H : Hash) (sk : SecretKey) (m : Message),
    simulateQ (SecBase.FiniteTable.fixed H) (simulateQ (honestL H sk) (signL m)) =
      pure (Spec.eval H (Spec.sign Spec.frozen sk m))

end ShrincsGolfCandidate.BigRung.Sec.Labels

namespace ShrincsGolfCandidate.BigRung.Sec.Labels

open ShrincsGolf
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.Sites
open ShrincsGolfCandidate.BigRung.Sec.Sites.Site (onodeAt)
open ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure (Disc osignedOf fsignedOf)
open ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge (FS returnedOf)

/-! ### What the honest signer discloses (pure), and the closure statement -/

/-- The honest node label (128 kept bits) of `v` under `H` and `sk`. -/
noncomputable def nodeVal (H : Hash) (sk : SecretKey) (v : Site) : BitVec 128 :=
  low .w128 (CircuitScheme.honestTable H (LabelsStatements.startOf H sk) v)

/-- `layersL` under the honest implementation, as a pure function. -/
noncomputable def layersPure (H : Hash) (sk : SecretKey) (idx : ℕ) :
    (i : ℕ) → (M : BitVec 128) → (fuel : ℕ) → Option (List (ℕ × List ℕ))
  | _, _, 0 => some []
  | i, M, fuel + 1 =>
      let L := Spec.frozen.layer i
      let q := keyOf idx i
      match Spec.eval H (Spec.search (Spec.layerInput i q M) (Spec.decodeDigits L) 0 (2 ^ L.ctrBits)) with
      | none => none
      | some (ctr, x) =>
          let r := if hi : i < LAYERS then
              nodeVal H sk (onodeAt ⟨i, hi⟩ ⟨(layer ⟨i, hi⟩).height, Nat.lt_succ_self _⟩
                (BitVec.ofNat 40 (q / 2 ^ (layer ⟨i, hi⟩).height)))
            else 0
          (layersPure H sk idx (i + 1) r fuel).map ((ctr, x) :: ·)

/-- **The disclosure the label-reading signer makes for `m`** under the honest implementation (`none` when
a search fails: then it discloses nothing). -/
noncomputable def discPure (H : Hash) (sk : SecretKey) (m : Message) : Option Disc :=
  match (honestOutcome H sk m).2.2 with
  | none => none
  | some a =>
    match Spec.frozen.parseDigest a with
    | none => none
    | some f =>
      match codesOf f with
      | none => none
      | some codes =>
        (layersPure H sk f.idx 0 (nodeVal H sk (.froot (BitVec.ofNat 40 f.idx))) Spec.frozen.d).map
          (discOf f codes)

/-- **Disclosure closure = EXT's signed sets (farmable; GAME-B's open item (1)).** For a history of
signatures returned by `Spec.sign`, the signed digit vectors and codewords of the disclosures the
label-reading signer makes are EXT's `osigned` / `fsigned` of `returnedOf`. -/
def DiscClosure : Prop :=
  ∀ (H : Hash) (sk : SecretKey) (hist : List (Message × Bytes Spec.frozen.S)),
    (∀ e ∈ hist, Spec.eval H (Spec.sign Spec.frozen sk e.1) = some e.2) →
    let ds := hist.filterMap fun e => discPure H sk e.1
    (∀ (i : Fin LAYERS) (q : BitVec 40) (x : Fin (layer i).chains → ℕ),
      x ∈ osignedOf ds i q ↔
        ∃ y ∈ (FS H sk).osigned (returnedOf H hist) i.val q.toNat, ∀ c c', c.val = Fin.val c' → x c = y c') ∧
    (∀ (idx : BitVec 40) (gc : BitVec 12) (u : Cover.Codeword child),
      u ∈ fsignedOf ds idx gc ↔ u ∈ (FS H sk).fsigned (returnedOf H hist) idx.toNat gc.toNat)

end ShrincsGolfCandidate.BigRung.Sec.Labels
