/-
EXT stream (extraction / classification). The instance of the abstract interface (`Scheme.lean`) given
by SPEC-B's programs under one hash function, the view of a parsed signature, and the hypertree half of
the verify bridge (obligation V1 of the list at the end of `Classification.lean`).

* `shapeOf G`, `schemeOf G hash sk conv octr`: the typed hash functions are the truncated answers of
  `hash` on SPEC-B's oracle inputs (`stepQuery`, `packQuery`, `nodeQuery`, `rootsQuery`, `layerInput`,
  `digestInput`, `seedQuery` with the words `wordAH`, `wordAF`); `decode` is `decodeDigits`, `select` is
  `Gen.parseDigest` with the unranked words converted by `conv : List Spec.GroupW → Cover.Codeword G.child`
  (an inverse of the list form; at the frozen set `frozenConv`, with V2: `frozenConv_listForm`,
  `frozenConv_unrank`), `octr` the honest accepted layer counter of each one-time key.
* `frame`: the oracle input of a typed call.
* `gwOf`, `listForm`: SPEC-B's list form of a codeword; `voff`, `childView`: the values of a child
  signature, consumed in slot order according to the codeword (`s` per revealed group, one per hidden
  group), as a `ChildSig`; `viewOf`, `sigView`: the parsed signature (`Spec.SigParts`) as a `Sig`.
* `msgOf`, `octrOf`, `fullScheme`: the honest message of each one-time key, its honest accepted counter
  (the first counter below the cutoff whose layer digest decodes), and the scheme with that counter.
* `frozenConv`, `FS hash sk`, `frozenView`: the same at the frozen parameter set.
* `eval_verifyLayers`: **SPEC-B's `verifyLayers` computes the abstract `layersFrom`** of this instance;
  `qtrace_verifyLayers`: **its oracle inputs are the framed `layersCalls`**, in order (with
  `SpecBridge.eval_walk`, `qtrace_walk`, `eval_climb`, `qtrace_climb`). This is the hypertree half of V1.
-/
import ShrincsGolfCandidate.BigRung.Spec.Bridge
import ShrincsGolfCandidate.BigRung.Sec.Extract.Ranges
import ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

namespace ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

open ShrincsGolf

/-- A list built from a function on `Fin n` that only uses the index as a number. -/
theorem ofFn_val (n : ℕ) {α : Type*} (f : ℕ → α) :
    List.ofFn (fun c : Fin n => f c.val) = (List.range n).map f := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-! ### The instance -/

/-- The shape of a generic parameter set of SPEC-B. -/
def shapeOf (G : Spec.Gen) : Shape where
  d := G.d
  h := fun i => (G.layer i).h
  l := fun i => (G.layer i).l
  w := fun i c => (G.layer i).radix c.val
  vsum := fun i => (G.layer i).V
  kt := G.kt
  a := G.a

/-- The offsets of the shape are SPEC-B's `Gen.off`. -/
theorem off_shapeOf (G : Spec.Gen) (i : ℕ) : (shapeOf G).off i = G.off i := by
  induction i with
  | zero => simp [Spec.Gen.off]
  | succ i ih =>
    rw [Shape.off_succ, ih]
    show G.off i + (G.layer i).h = G.off (i + 1)
    unfold Spec.Gen.off Spec.Gen.layer
    rw [List.take_add_one]
    cases h : G.layers[i]? with
    | none => simp [List.getD, h]; rfl
    | some L => simp [List.getD, h]

theorem key_shapeOf (G : Spec.Gen) (idx i : ℕ) : (shapeOf G).key idx i = idx / 2 ^ G.off i := by
  unfold Shape.key
  rw [off_shapeOf]

/-- The scheme of `Scheme.lean` under one hash function, from SPEC-B's oracle inputs. -/
def schemeOf (G : Spec.Gen) (hash : Hash) (sk : SecretKey)
    (conv : List Spec.GroupW → Cover.Codeword G.child) (octr : ℕ → ℕ → ℕ) :
    Scheme (shapeOf G) G.child (BitVec 129) (BitVec 128) (BitVec 256) Message (BitVec 128) ℕ ℕ
      (BitVec 256) where
  ostep := fun i q c p v => stepFn hash (Spec.wordAH 2 i 0 q) c.val p v
  opk := fun i q e => Spec.T128 (hash (Spec.packQuery (Spec.wordAH 3 i 0 q) (List.ofFn e)))
  onode := fun i e g l r => nodeFn hash (Spec.onodeWord i) e g l r
  odig := fun i q ctr M => hash (Spec.layerInput i q M ctr)
  decode := fun i a => (Spec.decodeDigits (G.layer i) a).map fun x c => x.getD c.val 0
  fstep := fun idx gc g c p v => stepFn hash (Spec.wordAF 7 gc g.val idx) c.val p v
  fgrp := fun idx gc g e => Spec.T129 (hash (Spec.packQuery (Spec.wordAF 8 gc g.val idx) (List.ofFn e)))
  fgstep := fun idx gc g p v => stepFn hash (Spec.wordAF 9 gc g.val idx) 0 p v
  fpk := fun idx gc e => Spec.T128 (hash (Spec.packQuery (Spec.wordAF 10 gc 0 idx) (List.ofFn e)))
  fnode := fun idx e y l r => nodeFn hash (Spec.fnodeWord idx) e y l r
  froot := fun idx r => Spec.T128 (hash (Spec.rootsQuery (Spec.wordAF 12 0 0 idx) (List.ofFn r)))
  mdig := fun ctr R m => hash (Spec.digestInput R m ctr)
  select := fun d => (G.parseDigest d).map fun f =>
    ⟨f.idx, fun t => f.cs.getD t.val 0, fun t => conv (G.unrankCodeword (f.ranks.getD t.val 0))⟩
  oseed := fun i q c => Spec.T129 (hash (Spec.seedQuery (Spec.wordAH 1 i 0 q) c.val sk))
  fseed := fun idx gc g c => Spec.T129 (hash (Spec.seedQuery (Spec.wordAF 6 gc g.val idx) c.val sk))
  octr := octr

/-- The oracle input of a typed call (`big/SPEC.md` section 3, in SPEC-B's constructors). -/
def frame (G : Spec.Gen) :
    Call (shapeOf G) G.child (BitVec 129) (BitVec 128) Message (BitVec 128) ℕ ℕ → Query
  | .mdig ctr R m => Spec.digestInput R m ctr
  | .fstep idx gc g c p v => Spec.stepQuery (Spec.wordAF 7 gc g.val idx) c.val p v
  | .fgrp idx gc g e => Spec.packQuery (Spec.wordAF 8 gc g.val idx) (List.ofFn e)
  | .fgstep idx gc g p v => Spec.stepQuery (Spec.wordAF 9 gc g.val idx) 0 p v
  | .fpk idx gc e => Spec.packQuery (Spec.wordAF 10 gc 0 idx) (List.ofFn e)
  | .fnode idx e y l r => Spec.nodeQuery (Spec.fnodeWord idx e y) l r
  | .froot idx r => Spec.rootsQuery (Spec.wordAF 12 0 0 idx) (List.ofFn r)
  | .odig i q ctr M => Spec.layerInput i q M ctr
  | .ostep i q c p v => Spec.stepQuery (Spec.wordAH 2 i 0 q) c.val p v
  | .opk i q e => Spec.packQuery (Spec.wordAH 3 i 0 q) (List.ofFn e)
  | .onode i e g l r => Spec.nodeQuery (Spec.onodeWord i e g) l r

/-- The parsed signature of SPEC-B as a `Sig`; `fsig` is the child-signature view of each tree. -/
def viewOf (G : Spec.Gen) (p : Spec.SigParts) (fsig : Fin G.kt → ChildSig G.child (BitVec 129)) :
    Sig (shapeOf G) G.child (BitVec 129) (BitVec 128) (BitVec 128) ℕ ℕ where
  R := p.R
  dctr := p.dctr
  fsig := fsig
  fpath := fun t e => (p.fparts.getD t.val ([], [])).2.getD e 0
  lctr := fun i => p.ctrs.getD i 0
  osig := fun i c => (p.lparts.getD i ([], [])).1.getD c.val 0
  opath := fun i e => (p.lparts.getD i ([], [])).2.getD e 0

/-! ### Codewords in list form and the view of a child signature -/

/-- SPEC-B's list entry of one group of a codeword. -/
def gwOf {P : Cover.Params} : Cover.GroupWord P → Spec.GroupW
  | .inl a => .revealed (List.ofFn fun i => (a.1 i : ℕ))
  | .inr b => .hidden b

/-- SPEC-B's list form of a codeword: one entry per group, in order. -/
def listForm {P : Cover.Params} (c : Cover.Codeword P) : List Spec.GroupW := List.ofFn fun g => gwOf (c.1 g)

/-- The number of child-signature values that the groups before group `g` consume: `s` per revealed
group, one per hidden group (`big/SPEC.md` 9.1). -/
def voff {P : Cover.Params} (c : Cover.Codeword P) (g : ℕ) : ℕ :=
  (((listForm c).take g).map (Spec.rlen P)).sum

/-- The values of a child signature, read in slot order according to the codeword `c`, as the view
`ChildSig` of the abstract interface: chain `i` of a revealed group `g` reads slot `voff c g + i`, a
hidden group `g` reads slot `voff c g`. -/
def childView {P : Cover.Params} (c : Cover.Codeword P) (vals : List (BitVec 129)) :
    ChildSig P (BitVec 129) where
  cv := fun g i => vals.getD (voff c g.val + i.val) 0
  gv := fun g => vals.getD (voff c g.val) 0

/-- The rank that the digest of `(p.dctr, p.R, msg)` gives to tree `t` (0 if it is not admissible). -/
def rankOf (G : Spec.Gen) (hash : Hash) (msg : Message) (p : Spec.SigParts) (t : ℕ) : ℕ :=
  ((G.parseDigest (hash (Spec.digestInput p.R msg p.dctr))).map fun f => f.ranks.getD t 0).getD 0

/-- **The view of a parsed signature**: what the verifier reads in it for the message `msg`. The child
values of tree `t` are read according to the codeword that the digest of `(p.dctr, p.R, msg)` selects. -/
def sigView (G : Spec.Gen) (hash : Hash) (conv : List Spec.GroupW → Cover.Codeword G.child) (msg : Message)
    (p : Spec.SigParts) : Sig (shapeOf G) G.child (BitVec 129) (BitVec 128) (BitVec 128) ℕ ℕ :=
  viewOf G p fun t =>
    childView (conv (G.unrankCodeword (rankOf G hash msg p t.val))) (p.fparts.getD t.val ([], [])).1

/-! ### The honest accepted counters, and the frozen set -/

/-- The honest message of one-time key `q` of layer `i` (it does not depend on the counters). -/
def msgOf (G : Spec.Gen) (hash : Hash) (sk : SecretKey) (conv : List Spec.GroupW → Cover.Codeword G.child) (i q : ℕ) :
    BitVec 128 :=
  (schemeOf G hash sk conv fun _ _ => 0).msgH i q

/-- The honest accepted counter of one-time key `q` of layer `i`: the first counter below the cutoff whose
layer digest of the honest message decodes (0 when the search fails). -/
def octrOf (G : Spec.Gen) (hash : Hash) (sk : SecretKey) (conv : List Spec.GroupW → Cover.Codeword G.child) (i q : ℕ) : ℕ :=
  ((Spec.eval hash (Spec.search (Spec.layerInput i q (msgOf G hash sk conv i q))
    (Spec.decodeDigits (G.layer i)) 0 (2 ^ (G.layer i).ctrBits))).map Prod.fst).getD 0

/-- The scheme of one hash function and one secret key, with the honest accepted counters. -/
def fullScheme (G : Spec.Gen) (hash : Hash) (sk : SecretKey) (conv : List Spec.GroupW → Cover.Codeword G.child) :
    Scheme (shapeOf G) G.child (BitVec 129) (BitVec 128) (BitVec 256) Message (BitVec 128) ℕ ℕ
      (BitVec 256) :=
  schemeOf G hash sk conv (octrOf G hash sk conv)

theorem fullScheme_msgH (G : Spec.Gen) (hash : Hash) (sk : SecretKey)
    (conv : List Spec.GroupW → Cover.Codeword G.child) (i q : ℕ) :
    (fullScheme G hash sk conv).msgH i q = msgOf G hash sk conv i q := rfl

/-! ### From SPEC-B's list form back to codewords (obligation V2) -/

theorem gwOf_injective {P : Cover.Params} : Function.Injective (gwOf (P := P)) := by
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl a' =>
      have hl : (List.ofFn fun i => (a.1 i : ℕ)) = List.ofFn fun i => (a'.1 i : ℕ) :=
        Spec.GroupW.revealed.inj h
      have hf := List.ofFn_injective hl
      exact congrArg Sum.inl (Subtype.ext (funext fun i => Fin.ext (congrFun hf i)))
    | inr b' => exact absurd h (by simp [gwOf])
  | inr b =>
    cases y with
    | inl a' => exact absurd h (by simp [gwOf])
    | inr b' =>
      have hb : (b : ℕ) = (b' : ℕ) := Spec.GroupW.hidden.inj h
      exact congrArg Sum.inr (Fin.ext hb)

/-- The list form determines the codeword. -/
theorem listForm_injective {P : Cover.Params} : Function.Injective (listForm (P := P)) := by
  intro c c' h
  have hf := List.ofFn_injective h
  exact Subtype.ext (funext fun g => gwOf_injective (congrFun hf g))

open Classical in
/-- An inverse of the list form: the codeword whose list form is `ws` (`dflt` when there is none). -/
noncomputable def convOf {P : Cover.Params} (dflt : Cover.Codeword P) (ws : List Spec.GroupW) :
    Cover.Codeword P :=
  if h : ∃ c : Cover.Codeword P, listForm c = ws then Classical.choose h else dflt

theorem convOf_listForm {P : Cover.Params} (dflt c : Cover.Codeword P) :
    convOf dflt (listForm c) = c := by
  have h : ∃ c' : Cover.Codeword P, listForm c' = listForm c := ⟨c, rfl⟩
  unfold convOf
  rw [dif_pos h]
  exact listForm_injective (Classical.choose_spec h)

/-- The conversion at the frozen set: the inverse of the list form of the codewords of the frozen child. -/
noncomputable def frozenConv : List Spec.GroupW → Cover.Codeword Spec.frozen.child :=
  convOf (Spec.unrankCodeword ⟨0, by decide⟩)

/-- At the frozen child, my list form is SPEC-B's list of `Spec.groupWOf` entries (`Spec/Bridge.lean`). -/
theorem listForm_child (c : Cover.Codeword Spec.child) :
    listForm (P := Spec.child) c = List.ofFn fun g => Spec.groupWOf (c.1 g) := by
  unfold listForm
  congr 1
  funext g
  cases c.1 g <;> rfl

/-- **V2**, in the form the coverage bridge asks for (`Sec/Cover/SpecSelect`, `hconv`): `frozenConv`
inverts SPEC-B's list form of a codeword of the frozen child. -/
theorem frozenConv_listForm (c : Cover.Codeword Spec.child) :
    frozenConv (List.ofFn fun g => Spec.groupWOf (c.1 g)) = c := by
  rw [← listForm_child c]
  exact convOf_listForm _ c

/-- SPEC-B's unranking of a rank below `|C|` is the list form of SPEC-A's codeword, and `frozenConv`
recovers that codeword. -/
theorem frozenConv_unrank (ρ : ℕ) (h : ρ < Spec.CODEWORDS) :
    frozenConv (Spec.frozen.unrankCodeword ρ) = Spec.unrankCodeword ⟨ρ, h⟩ ∧
      listForm (frozenConv (Spec.frozen.unrankCodeword ρ)) = Spec.frozen.unrankCodeword ρ := by
  have h1 : frozenConv (Spec.frozen.unrankCodeword ρ) = Spec.unrankCodeword ⟨ρ, h⟩ :=
    (congrArg frozenConv (Spec.unrankCodeword_bridge ρ h)).trans (frozenConv_listForm _)
  exact ⟨h1, (congrArg listForm h1).trans
    ((listForm_child _).trans (Spec.unrankCodeword_bridge ρ h).symm)⟩

/-- **The scheme of the frozen parameter set** under one hash function and one secret key. -/
noncomputable def FS (hash : Hash) (sk : SecretKey) :
    Scheme (shapeOf Spec.frozen) Spec.frozen.child (BitVec 129) (BitVec 128) (BitVec 256) Message
      (BitVec 128) ℕ ℕ (BitVec 256) :=
  fullScheme Spec.frozen hash sk frozenConv

/-- The view of a parsed signature at the frozen set. -/
noncomputable def frozenView (hash : Hash) (msg : Message) (p : Spec.SigParts) :
    Sig (shapeOf Spec.frozen) Spec.frozen.child (BitVec 129) (BitVec 128) (BitVec 128) ℕ ℕ :=
  sigView Spec.frozen hash frozenConv msg p

/-! ### The hypertree half of the verify bridge, value level -/

/-- **SPEC-B's `verifyLayers` computes the abstract `layersFrom`** of the instance: the same digits, the
same recomputed one-time public keys and roots, the same rejection. -/
theorem eval_verifyLayers (G : Spec.Gen) (hash : Hash) (sk : SecretKey)
    (conv : List Spec.GroupW → Cover.Codeword G.child) (octr : ℕ → ℕ → ℕ) (idx : ℕ)
    (p : Spec.SigParts) (fsig : Fin G.kt → ChildSig G.child (BitVec 129)) :
    ∀ (fuel i : ℕ) (M : BitVec 128),
      Spec.eval hash (Spec.verifyLayers G idx p i M fuel) =
        (schemeOf G hash sk conv octr).layersFrom idx (viewOf G p fsig) i fuel M := by
  intro fuel
  induction fuel with
  | zero => intro i M; rfl
  | succ fuel ih =>
    intro i M
    simp only [Spec.verifyLayers, Scheme.layersFrom]
    rw [Spec.eval_ask_bind, key_shapeOf]
    show _ = ((Spec.decodeDigits (G.layer i)
      (hash (Spec.layerInput i (idx / 2 ^ G.off i) M (p.ctrs.getD i 0)))).map
        fun x (c : Fin (G.layer i).l) => x.getD c.val 0).bind _
    cases hdec : Spec.decodeDigits (G.layer i)
        (hash (Spec.layerInput i (idx / 2 ^ G.off i) M (p.ctrs.getD i 0))) with
    | none => rfl
    | some x =>
      simp only [Option.map_some, Spec.eval_bind, Spec.eval_ask, Spec.eval_mapM, ih, eval_climb,
        eval_walk, pow_zero, Nat.div_one]
      rw [← ofFn_val]
      show _ = (schemeOf G hash sk conv octr).layersFrom idx (viewOf G p fsig) (i + 1) fuel
        ((schemeOf G hash sk conv octr).layerRoot idx (viewOf G p fsig) i fun c => x.getD c.val 0)
      congr 1
      simp only [Scheme.layerRoot, Scheme.recOpk, key_shapeOf]
      rfl

/-! ### The hypertree half of the verify bridge, oracle inputs -/

theorem flatMap_finRange_val {β : Type*} (n : ℕ) (g : ℕ → List β) :
    (List.finRange n).flatMap (fun c => g c.val) = ((List.range n).map g).flatten := by
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.flatMap_def]
  rfl

/-- The framed calls of one layer (after its layer digest), in SPEC-B's terms: the chain walks in order,
the OPK compression of the recomputed ends, the climb. -/
theorem layerCalls_frame (G : Spec.Gen) (hash : Hash) (sk : SecretKey)
    (conv : List Spec.GroupW → Cover.Codeword G.child) (octr : ℕ → ℕ → ℕ) (idx : ℕ)
    (p : Spec.SigParts) (fsig : Fin G.kt → ChildSig G.child (BitVec 129)) (i : ℕ) (x : List ℕ) :
    ((schemeOf G hash sk conv octr).layerCalls idx (viewOf G p fsig) i
        (fun c => x.getD c.val 0)).map (frame G) =
      ((List.range (G.layer i).l).map fun c =>
          (walkCalls (stepFn hash (Spec.wordAH 2 i 0 (idx / 2 ^ G.off i)) c)
            ((G.layer i).radix c - 1 - x.getD c 0) (x.getD c 0)
            ((p.lparts.getD i ([], [])).1.getD c 0)).map
              (stepFrame (Spec.wordAH 2 i 0 (idx / 2 ^ G.off i)) c)).flatten ++
        Spec.packQuery (Spec.wordAH 3 i 0 (idx / 2 ^ G.off i))
            ((List.range (G.layer i).l).map fun c =>
              walk (stepFn hash (Spec.wordAH 2 i 0 (idx / 2 ^ G.off i)) c)
                ((G.layer i).radix c - 1 - x.getD c 0) (x.getD c 0)
                ((p.lparts.getD i ([], [])).1.getD c 0)) ::
          (climbCalls (nodeFn hash (Spec.onodeWord i)) (fun e' => (p.lparts.getD i ([], [])).2.getD e' 0) 0
            (idx / 2 ^ G.off i) (G.layer i).h
            (Spec.T128 (hash (Spec.packQuery (Spec.wordAH 3 i 0 (idx / 2 ^ G.off i))
              ((List.range (G.layer i).l).map fun c =>
                walk (stepFn hash (Spec.wordAH 2 i 0 (idx / 2 ^ G.off i)) c)
                  ((G.layer i).radix c - 1 - x.getD c 0) (x.getD c 0)
                  ((p.lparts.getD i ([], [])).1.getD c 0)))))).map (nodeFrame (Spec.onodeWord i)) := by
  rw [← flatMap_finRange_val, ← ofFn_val]
  simp only [Scheme.layerCalls, Scheme.recOpk, key_shapeOf, OtsHash.calls, OtsHash.chainCalls,
    List.map_append, List.map_flatMap, List.map_map, List.map_cons, List.map_nil,
    List.append_assoc, List.singleton_append]
  rfl

/-- The root recomputed in layer `i`, in SPEC-B's terms. -/
theorem layerRoot_eq (G : Spec.Gen) (hash : Hash) (sk : SecretKey)
    (conv : List Spec.GroupW → Cover.Codeword G.child) (octr : ℕ → ℕ → ℕ) (idx : ℕ)
    (p : Spec.SigParts) (fsig : Fin G.kt → ChildSig G.child (BitVec 129)) (i : ℕ) (x : List ℕ) :
    (schemeOf G hash sk conv octr).layerRoot idx (viewOf G p fsig) i (fun c => x.getD c.val 0) =
      climb (nodeFn hash (Spec.onodeWord i)) (fun e' => (p.lparts.getD i ([], [])).2.getD e' 0) 0
        (idx / 2 ^ G.off i) (G.layer i).h
        (Spec.T128 (hash (Spec.packQuery (Spec.wordAH 3 i 0 (idx / 2 ^ G.off i))
          ((List.range (G.layer i).l).map fun c =>
            walk (stepFn hash (Spec.wordAH 2 i 0 (idx / 2 ^ G.off i)) c)
              ((G.layer i).radix c - 1 - x.getD c 0) (x.getD c 0)
              ((p.lparts.getD i ([], [])).1.getD c 0))))) := by
  rw [← ofFn_val]
  simp only [Scheme.layerRoot, Scheme.recOpk, key_shapeOf]
  rfl

/-- **The oracle inputs of SPEC-B's `verifyLayers` are the framed `layersCalls`** of the instance, in
order: each layer its layer digest, then (if it decodes) the chain walks, OPK, the climb. -/
theorem qtrace_verifyLayers (G : Spec.Gen) (hash : Hash) (sk : SecretKey)
    (conv : List Spec.GroupW → Cover.Codeword G.child) (octr : ℕ → ℕ → ℕ) (idx : ℕ)
    (p : Spec.SigParts) (fsig : Fin G.kt → ChildSig G.child (BitVec 129)) :
    ∀ (fuel i : ℕ) (M : BitVec 128),
      Spec.qtrace hash (Spec.verifyLayers G idx p i M fuel) =
        ((schemeOf G hash sk conv octr).layersCalls idx (viewOf G p fsig) i fuel M).map (frame G) := by
  intro fuel
  induction fuel with
  | zero => intro i M; rfl
  | succ fuel ih =>
    intro i M
    have hS : (schemeOf G hash sk conv octr).decode i ((schemeOf G hash sk conv octr).odig i
          ((shapeOf G).key idx i) ((viewOf G p fsig).lctr i) M) =
        (Spec.decodeDigits (G.layer i)
          (hash (Spec.layerInput i (idx / 2 ^ G.off i) M (p.ctrs.getD i 0)))).map
            fun x (c : Fin ((shapeOf G).l i)) => x.getD c.val 0 := by
      rw [key_shapeOf]
      rfl
    have hframe : frame G (.odig i ((shapeOf G).key idx i) ((viewOf G p fsig).lctr i) M) =
        Spec.layerInput i (idx / 2 ^ G.off i) M (p.ctrs.getD i 0) := by
      rw [key_shapeOf]
      rfl
    simp only [Spec.verifyLayers]
    rw [Spec.qtrace_ask_bind]
    cases hdec : Spec.decodeDigits (G.layer i)
        (hash (Spec.layerInput i (idx / 2 ^ G.off i) M (p.ctrs.getD i 0))) with
    | none =>
      rw [hdec] at hS
      simp only [Scheme.layersCalls, hS, Option.map_none, List.map_cons, List.map_nil, hframe]
      rfl
    | some x =>
      have hS' : (schemeOf G hash sk conv octr).decode i ((schemeOf G hash sk conv octr).odig i
            ((shapeOf G).key idx i) ((viewOf G p fsig).lctr i) M) =
          some (fun (c : Fin ((shapeOf G).l i)) => x.getD c.val 0) := by
        rw [hS, hdec]
        rfl
      rw [Scheme.layersCalls_succ _ hS', List.map_cons, List.map_append, hframe, layerCalls_frame,
        ← ih, layerRoot_eq]
      simp only [Spec.qtrace_bind, Spec.qtrace_ask, Spec.eval_ask, Spec.eval_mapM,
        Spec.qtrace_mapM, qtrace_walk, eval_walk, qtrace_climb, eval_climb, pow_zero, Nat.div_one,
        List.append_assoc, List.cons_append, List.nil_append]

end ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.qtrace_verifyLayers

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge.eval_verifyLayers
