/-
EXT stream (extraction / classification). The abstract interface against which the classification of
winning transcripts (`big/SECURITY.md` section 4) is proved in `Classification.lean`.

`Scheme` is the scheme of `big/SPEC.md` with every hash class replaced by a typed function whose
arguments are the address fields and the payload of the class (one field per class of section 3 that the
verifier calls; the three secret-key classes appear only through the honest chain starts `oseed`,
`fseed`), the digest parser `select` (section 6) and the layer decoder `decode` (section 5.3). Nothing is
assumed about these functions beyond `WellFormed`: decoded digits are in range and have the layer's digit
sum, the digit sums are positive, selected indices are in range.

From it this module defines, following the text of the specification:
* the honest structure (`big/SECURITY.md` section 2): honest chain values, one-time public keys, hypertree
  nodes, child public keys, forest nodes, few-time public keys, the message of each one-time key, the
  public key, the honest digits of each one-time key (`hdigits`, from its honest accepted counter `octr`);
* the verification of `big/SPEC.md` section 10 as a function of a parsed signature (`Sig`), and its list
  of calls in the verifier's order (`trace`);
* the events of a call: `SecondPreimage` (B1), `HiddenGuess` (B2, chain-step classes only),
  `LayerMatch` (B3);
* the history: the selections of the returned signatures give the codewords signed with each child
  (`fsigned`) and the one-time keys that signed (`KeyUsed`, `osigned`); `Covered`, `HonestView`,
  `SameView`.

What remains to connect this interface to the certificate is listed at the end of `Classification.lean`.
-/
import ShrincsGolfCandidate.BigRung.Sec.Extract.Child
import ShrincsGolfCandidate.BigRung.Sec.Extract.OneTime
import ShrincsGolfCandidate.BigRung.Sec.Extract.Merkle

namespace ShrincsGolfCandidate.BigRung.Sec.Extract

/-! ### Shape, selections, signatures, calls -/

/-- The shape of the scheme (`big/SPEC.md` section 2), besides the HG-WOTS child parameters. -/
structure Shape where
  /-- `d`: hypertree layers, numbered bottom-up; layer 0 signs the few-time public key -/
  d : ℕ
  /-- `h_i`: height of the trees of layer `i` -/
  h : ℕ → ℕ
  /-- `l_i`: chains of a one-time key of layer `i` -/
  l : ℕ → ℕ
  /-- `w_{i,c}`: positions of chain `c` of layer `i` -/
  w : (i : ℕ) → Fin (l i) → ℕ
  /-- `V_i`: digit sum of a layer codeword -/
  vsum : ℕ → ℕ
  /-- `kt`: trees of the few-time forest -/
  kt : ℕ
  /-- `a`: height of a forest tree; it has `n = 2^a` children -/
  a : ℕ

namespace Shape

variable (Sh : Shape)

/-- `o_i = h_0 + ... + h_{i-1}`: offset of layer `i` in the hypertree index. -/
def off : ℕ → ℕ
  | 0 => 0
  | i + 1 => off i + Sh.h i

/-- The one-time key of layer `i` on the path of instance `idx`: `q_i = idx div 2^(o_i)`. -/
def key (idx i : ℕ) : ℕ := idx / 2 ^ Sh.off i

/-- The global child index of child `c` of tree `t`: `gc = t n + c`. -/
def gc (t : Fin Sh.kt) (c : ℕ) : ℕ := t.val * 2 ^ Sh.a + c

@[simp] theorem off_zero : Sh.off 0 = 0 := rfl

theorem off_succ (i : ℕ) : Sh.off (i + 1) = Sh.off i + Sh.h i := rfl

@[simp] theorem key_zero (idx : ℕ) : Sh.key idx 0 = idx := by simp [key]

/-- The key of the next layer is the tree index of the key of this layer. -/
theorem key_succ (idx i : ℕ) : Sh.key idx (i + 1) = Sh.key idx i / 2 ^ Sh.h i := by
  simp only [key, off_succ, pow_add, Nat.div_div_eq_div_mul]

/-- The tree of a child: `gc div 2^a = t` when the child index is below `n`. -/
theorem gc_div (t : Fin Sh.kt) {c : ℕ} (hc : c < 2 ^ Sh.a) : Sh.gc t c / 2 ^ Sh.a = t.val := by
  unfold gc
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hc, Nat.zero_add]

end Shape

/-- What an admissible digest selects (`big/SPEC.md` section 6): the instance, and for each tree of the
forest a child and a codeword. -/
structure Selection (Sh : Shape) (P : Cover.Params) where
  /-- the few-time instance `idx` -/
  idx : ℕ
  /-- the child `c_t` of tree `t` -/
  child : Fin Sh.kt → ℕ
  /-- the codeword of tree `t` -/
  word : Fin Sh.kt → Cover.Codeword P

/-- A signature as the verifier reads it (`big/SPEC.md` 9.2), after the padding test: randomizer, digest
counter, per tree the child-signature values and the path, per layer the counter, the one-time signature
values and the path. Path nodes are indexed by their height (`e = 0` first). The map from the `n_sig`
slots of a child signature to (group, chain) depends on the codeword; `ChildSig` is the view after that
map. -/
structure Sig (Sh : Shape) (P : Cover.Params) (V N Rand DCtr LCtr : Type) where
  /-- the randomizer `R` -/
  R : Rand
  /-- the digest counter `ctr_D` -/
  dctr : DCtr
  /-- the child-signature values of tree `t` -/
  fsig : Fin Sh.kt → ChildSig P V
  /-- the path of tree `t`: node of height `e` -/
  fpath : Fin Sh.kt → ℕ → N
  /-- the counter of layer `i` -/
  lctr : ℕ → LCtr
  /-- the one-time signature values of layer `i` -/
  osig : (i : ℕ) → Fin (Sh.l i) → V
  /-- the path of layer `i`: node of height `e` -/
  opath : ℕ → ℕ → N

/-- Two signatures agree on everything the verifier reads for the selection `sel`. With the canonical
encoding of `big/SPEC.md` 9.3 (every bit is read or tested to be zero) this is equality of the byte
strings. -/
def Sig.SameView {Sh : Shape} {P : Cover.Params} {V N Rand DCtr LCtr : Type} (sel : Selection Sh P)
    (σ σ' : Sig Sh P V N Rand DCtr LCtr) : Prop :=
  σ.R = σ'.R ∧ σ.dctr = σ'.dctr ∧
    (∀ t, (∀ g a, (sel.word t).1 g = .inl a → ∀ i, (σ.fsig t).cv g i = (σ'.fsig t).cv g i) ∧
      (∀ g b, (sel.word t).1 g = .inr b → (σ.fsig t).gv g = (σ'.fsig t).gv g) ∧
      ∀ e, e < Sh.a → σ.fpath t e = σ'.fpath t e) ∧
    ∀ i, i < Sh.d → σ.lctr i = σ'.lctr i ∧ (∀ c, σ.osig i c = σ'.osig i c) ∧
      ∀ e, e < Sh.h i → σ.opath i e = σ'.opath i e

/-- A call of the verifier: its class, its address fields, its payload (`big/SPEC.md` section 3; the
verifier makes no secret-key call). -/
inductive Call (Sh : Shape) (P : Cover.Params) (V N Msg Rand DCtr LCtr : Type) where
  /-- MDIG -/
  | mdig (ctr : DCtr) (R : Rand) (m : Msg)
  /-- FSTEP: instance, child, group, chain, input position, input value -/
  | fstep (idx gc : ℕ) (g : Fin P.k) (i : Fin P.s) (p : ℕ) (v : V)
  /-- FGRP: instance, child, group, the `s` chain ends -/
  | fgrp (idx gc : ℕ) (g : Fin P.k) (ends : Fin P.s → V)
  /-- FGSTEP: instance, child, group, input position, input value -/
  | fgstep (idx gc : ℕ) (g : Fin P.k) (p : ℕ) (v : V)
  /-- FPK: instance, child, the `k` group-chain ends -/
  | fpk (idx gc : ℕ) (ends : Fin P.k → V)
  /-- FNODE: instance, height, global node index, left, right -/
  | fnode (idx e y : ℕ) (left right : N)
  /-- FROOT: instance, the `kt` roots -/
  | froot (idx : ℕ) (roots : Fin Sh.kt → N)
  /-- ODIG: layer, key, counter, message of the key -/
  | odig (i q : ℕ) (ctr : LCtr) (M : N)
  /-- OSTEP: layer, key, chain, input position, input value -/
  | ostep (i q : ℕ) (c : Fin (Sh.l i)) (p : ℕ) (v : V)
  /-- OPK: layer, key, the `l_i` chain ends -/
  | opk (i q : ℕ) (ends : Fin (Sh.l i) → V)
  /-- ONODE: layer, height, global node index, left, right -/
  | onode (i e g : ℕ) (left right : N)

namespace Call

variable {Sh : Shape} {P : Cover.Params} {V N Msg Rand DCtr LCtr : Type}

/-- A call inside child `gc` of instance `idx`. -/
def ofChild (idx gc : ℕ) : ChildCall P V → Call Sh P V N Msg Rand DCtr LCtr
  | .step g i p v => .fstep idx gc g i p v
  | .grp g e => .fgrp idx gc g e
  | .gstep g p v => .fgstep idx gc g p v
  | .pk e => .fpk idx gc e

/-- A call inside one-time key `q` of layer `i`. -/
def ofOts (i q : ℕ) : OtsCall (Sh.l i) V → Call Sh P V N Msg Rand DCtr LCtr
  | .step c p v => .ostep i q c p v
  | .pk e => .opk i q e

/-- A forest node call of instance `idx`. -/
def ofFNode (idx : ℕ) (c : NodeCall N) : Call Sh P V N Msg Rand DCtr LCtr :=
  .fnode idx c.height c.index c.left c.right

/-- A hypertree node call of layer `i`. -/
def ofONode (i : ℕ) (c : NodeCall N) : Call Sh P V N Msg Rand DCtr LCtr :=
  .onode i c.height c.index c.left c.right

end Call

/-! ### The scheme -/

/-- The scheme at the level of typed hash functions. `V`: slot values (129 bits), `N`: nodes and public
keys (128 bits), `D`: digests, `Ans`: layer-digest answers. -/
structure Scheme (Sh : Shape) (P : Cover.Params) (V N D Msg Rand DCtr LCtr Ans : Type) where
  /-- OSTEP of chain `c` of key `q` of layer `i`, from position `p` -/
  ostep : (i q : ℕ) → Fin (Sh.l i) → ℕ → V → V
  /-- OPK of key `q` of layer `i` -/
  opk : (i q : ℕ) → (Fin (Sh.l i) → V) → N
  /-- ONODE of layer `i` at height `e`, global index `g` -/
  onode : (i e g : ℕ) → N → N → N
  /-- ODIG of key `q` of layer `i`: counter, message -/
  odig : (i q : ℕ) → LCtr → N → Ans
  /-- `DECODE_i`: the digits, or `none` when the answer is rejected -/
  decode : (i : ℕ) → Ans → Option (Fin (Sh.l i) → ℕ)
  /-- FSTEP of chain `c` of group `g` of child `gc` of instance `idx`, from position `p` -/
  fstep : (idx gc : ℕ) → Fin P.k → Fin P.s → ℕ → V → V
  /-- FGRP of group `g` of child `gc` of instance `idx` -/
  fgrp : (idx gc : ℕ) → Fin P.k → (Fin P.s → V) → V
  /-- FGSTEP of the group chain of `g`, from position `p` -/
  fgstep : (idx gc : ℕ) → Fin P.k → ℕ → V → V
  /-- FPK of child `gc` of instance `idx` -/
  fpk : (idx gc : ℕ) → (Fin P.k → V) → N
  /-- FNODE of instance `idx` at height `e`, global node index `y` -/
  fnode : (idx e y : ℕ) → N → N → N
  /-- FROOT of instance `idx` -/
  froot : (idx : ℕ) → (Fin Sh.kt → N) → N
  /-- MDIG: counter, randomizer, message -/
  mdig : DCtr → Rand → Msg → D
  /-- the fields of an admissible digest, `none` when the digest is not admissible -/
  select : D → Option (Selection Sh P)
  /-- the honest start of chain `c` of key `q` of layer `i` (an OSEED answer) -/
  oseed : (i q : ℕ) → Fin (Sh.l i) → V
  /-- the honest start of chain `c` of group `g` of child `gc` of instance `idx` (an FSEED answer) -/
  fseed : (idx gc : ℕ) → Fin P.k → Fin P.s → V
  /-- the honest accepted counter of key `q` of layer `i` -/
  octr : (i q : ℕ) → LCtr

namespace Scheme

variable {Sh : Shape} {P : Cover.Params} {V N D Msg Rand DCtr LCtr Ans : Type}
variable (S : Scheme Sh P V N D Msg Rand DCtr LCtr Ans)

/-! ### The honest structure (`big/SECURITY.md` section 2) -/

/-- The hash functions of one-time key `q` of layer `i`. -/
def ots (i q : ℕ) : OtsHash (Sh.l i) V N := ⟨S.ostep i q, S.opk i q⟩

/-- The hash functions of child `gc` of instance `idx`. -/
def child (idx gc : ℕ) : ChildHash P V N :=
  ⟨S.fstep idx gc, S.fgrp idx gc, S.fgstep idx gc, S.fpk idx gc⟩

/-- The honest one-time public key `opk(i, q)`. -/
def opkH (i q : ℕ) : N := (S.ots i q).honestPk (Sh.w i) (S.oseed i q)

/-- The honest hypertree node `node_i(e, g)`. -/
def onodeH (i e g : ℕ) : N := merkleNode (S.onode i) (S.opkH i) e g

/-- The honest child public key `fpk(idx, gc)`. -/
def fpkH (idx gc : ℕ) : N := (S.child idx gc).honestPk (S.fseed idx gc)

/-- The honest forest node `fnode(e, y)` of instance `idx`. -/
def fnodeH (idx e y : ℕ) : N := merkleNode (S.fnode idx) (S.fpkH idx) e y

/-- The honest roots of the forest of instance `idx`: `root_t = fnode(a, t)`. -/
def frootsH (idx : ℕ) : Fin Sh.kt → N := fun t => S.fnodeH idx Sh.a t.val

/-- The honest few-time public key `P(idx)`. -/
def fkeyH (idx : ℕ) : N := S.froot idx (S.frootsH idx)

/-- The message of one-time key `q` of layer `i` (`big/SPEC.md` 4.3): the few-time public key of instance
`q` for layer 0, the root of tree `q` of the layer below otherwise. -/
def msgH : ℕ → ℕ → N
  | 0, q => S.fkeyH q
  | i + 1, q => S.onodeH i (Sh.h i) q

/-- The public key: the root of the only tree of the top layer. -/
def pk : N := S.msgH Sh.d 0

/-- The honest digits of one-time key `q` of layer `i`: the decoding of its layer digest at the honest
accepted counter (`none` if the key's search failed). -/
def hdigits (i q : ℕ) : Option (Fin (Sh.l i) → ℕ) :=
  S.decode i (S.odig i q (S.octr i q) (S.msgH i q))

/-! ### Verification (`big/SPEC.md` section 10) -/

/-- The child public key recomputed in tree `t`. -/
def recChildPk (sel : Selection Sh P) (σ : Sig Sh P V N Rand DCtr LCtr) (t : Fin Sh.kt) : N :=
  (S.child sel.idx (Sh.gc t (sel.child t))).recPk (sel.word t) (σ.fsig t)

/-- The root recomputed for tree `t`. -/
def recRoot (sel : Selection Sh P) (σ : Sig Sh P V N Rand DCtr LCtr) (t : Fin Sh.kt) : N :=
  climb (S.fnode sel.idx) (σ.fpath t) 0 (Sh.gc t (sel.child t)) Sh.a (S.recChildPk sel σ t)

/-- `M_0`: the few-time public key recomputed from the forest part of the signature. -/
def recFKey (sel : Selection Sh P) (σ : Sig Sh P V N Rand DCtr LCtr) : N :=
  S.froot sel.idx (S.recRoot sel σ)

/-- The one-time public key recomputed in layer `i` for the digits `x`. -/
def recOpk (idx : ℕ) (σ : Sig Sh P V N Rand DCtr LCtr) (i : ℕ) (x : Fin (Sh.l i) → ℕ) : N :=
  (S.ots i (Sh.key idx i)).recPk (Sh.w i) x (σ.osig i)

/-- `M_{i+1}`: the root recomputed in layer `i` for the digits `x`. -/
def layerRoot (idx : ℕ) (σ : Sig Sh P V N Rand DCtr LCtr) (i : ℕ) (x : Fin (Sh.l i) → ℕ) : N :=
  climb (S.onode i) (σ.opath i) 0 (Sh.key idx i) (Sh.h i) (S.recOpk idx σ i x)

/-- Layers `i, i + 1, ..., i + r - 1` from the message `M` of layer `i`; `none` when a layer digest is
rejected. -/
def layersFrom (idx : ℕ) (σ : Sig Sh P V N Rand DCtr LCtr) : ℕ → ℕ → N → Option N
  | _, 0, M => some M
  | i, r + 1, M =>
      (S.decode i (S.odig i (Sh.key idx i) (σ.lctr i) M)).bind fun x =>
        layersFrom idx σ (i + 1) r (S.layerRoot idx σ i x)

/-- The verifier accepts: the digest is admissible, no layer digest is rejected, and `M_d = pk`. -/
def Accepts (m : Msg) (σ : Sig Sh P V N Rand DCtr LCtr) : Prop :=
  ∃ sel, S.select (S.mdig σ.dctr σ.R m) = some sel ∧
    S.layersFrom sel.idx σ 0 Sh.d (S.recFKey sel σ) = some S.pk

/-! ### The calls of the verification, in the verifier's order -/

/-- Tree `t`: the child, then the path. -/
def treeCalls (sel : Selection Sh P) (σ : Sig Sh P V N Rand DCtr LCtr) (t : Fin Sh.kt) :
    List (Call Sh P V N Msg Rand DCtr LCtr) :=
  ((S.child sel.idx (Sh.gc t (sel.child t))).calls (sel.word t) (σ.fsig t)).map
      (Call.ofChild sel.idx (Sh.gc t (sel.child t))) ++
    (climbCalls (S.fnode sel.idx) (σ.fpath t) 0 (Sh.gc t (sel.child t)) Sh.a
      (S.recChildPk sel σ t)).map (Call.ofFNode sel.idx)

/-- The forest: the trees in order, then FROOT. -/
def forestCalls (sel : Selection Sh P) (σ : Sig Sh P V N Rand DCtr LCtr) :
    List (Call Sh P V N Msg Rand DCtr LCtr) :=
  (List.finRange Sh.kt).flatMap (S.treeCalls sel σ) ++ [.froot sel.idx (S.recRoot sel σ)]

/-- Layer `i` after its layer digest: the chains, OPK, the path. -/
def layerCalls (idx : ℕ) (σ : Sig Sh P V N Rand DCtr LCtr) (i : ℕ) (x : Fin (Sh.l i) → ℕ) :
    List (Call Sh P V N Msg Rand DCtr LCtr) :=
  ((S.ots i (Sh.key idx i)).calls (Sh.w i) x (σ.osig i)).map (Call.ofOts i (Sh.key idx i)) ++
    (climbCalls (S.onode i) (σ.opath i) 0 (Sh.key idx i) (Sh.h i) (S.recOpk idx σ i x)).map
      (Call.ofONode i)

/-- Layers `i, ..., i + r - 1`: each starts with its layer digest; a rejected digest ends the run. -/
def layersCalls (idx : ℕ) (σ : Sig Sh P V N Rand DCtr LCtr) :
    ℕ → ℕ → N → List (Call Sh P V N Msg Rand DCtr LCtr)
  | _, 0, _ => []
  | i, r + 1, M =>
      .odig i (Sh.key idx i) (σ.lctr i) M ::
        match S.decode i (S.odig i (Sh.key idx i) (σ.lctr i) M) with
        | none => []
        | some x => S.layerCalls idx σ i x ++ layersCalls idx σ (i + 1) r (S.layerRoot idx σ i x)

/-- **The calls of the verification of `(m, σ)`**: MDIG; if the digest is admissible the forest and then
the layers bottom-up. -/
def trace (m : Msg) (σ : Sig Sh P V N Rand DCtr LCtr) : List (Call Sh P V N Msg Rand DCtr LCtr) :=
  .mdig σ.dctr σ.R m ::
    match S.select (S.mdig σ.dctr σ.R m) with
    | none => []
    | some sel => S.forestCalls sel σ ++ S.layersCalls sel.idx σ 0 Sh.d (S.recFKey sel σ)

/-! ### Events of a call (`big/SECURITY.md` sections 3 and 4) -/

/-- **(B1) Second preimage**: the input is not the honest input at the address of the call and the
output is the honest output at that address. Every class of rows 2-12 of the rate table; never ODIG or
MDIG. -/
def SecondPreimage : Call Sh P V N Msg Rand DCtr LCtr → Prop
  | .fstep idx gc g i p v => (S.child idx gc).SecondPreimage (S.fseed idx gc) (.step g i p v)
  | .fgrp idx gc g e => (S.child idx gc).SecondPreimage (S.fseed idx gc) (.grp g e)
  | .fgstep idx gc g p v => (S.child idx gc).SecondPreimage (S.fseed idx gc) (.gstep g p v)
  | .fpk idx gc e => (S.child idx gc).SecondPreimage (S.fseed idx gc) (.pk e)
  | .fnode idx e y l r => (⟨e, y, l, r⟩ : NodeCall N).SecondPreimage (S.fnode idx) (S.fpkH idx)
  | .froot idx roots => roots ≠ S.frootsH idx ∧ S.froot idx roots = S.fkeyH idx
  | .ostep i q c p v => (S.ots i q).SecondPreimage (Sh.w i) (S.oseed i q) (.step c p v)
  | .opk i q e => (S.ots i q).SecondPreimage (Sh.w i) (S.oseed i q) (.pk e)
  | .onode i e g l r => (⟨e, g, l, r⟩ : NodeCall N).SecondPreimage (S.onode i) (S.opkH i)
  | .odig _ _ _ _ => False
  | .mdig _ _ _ => False

variable (returned : Set (Msg × Sig Sh P V N Rand DCtr LCtr))

/-- The selection of the digest of a returned pair. -/
def selOf (p : Msg × Sig Sh P V N Rand DCtr LCtr) : Option (Selection Sh P) :=
  S.select (S.mdig p.2.dctr p.2.R p.1)

/-- The codewords that the returned signatures signed with child `gc` of instance `idx`. -/
def fsigned (idx gc : ℕ) : Set (Cover.Codeword P) :=
  {u | ∃ p ∈ returned, ∃ sel, S.selOf p = some sel ∧ sel.idx = idx ∧
    ∃ t, Sh.gc t (sel.child t) = gc ∧ sel.word t = u}

/-- One-time key `q` of layer `i` signed: it is on the path of a returned signature. -/
def KeyUsed (i q : ℕ) : Prop := ∃ p ∈ returned, ∃ sel, S.selOf p = some sel ∧ Sh.key sel.idx i = q

/-- The digit vectors signed under key `q` of layer `i`: its honest digits if it signed, nothing
otherwise. -/
def osigned (i q : ℕ) : Set (Fin (Sh.l i) → ℕ) := {x | S.KeyUsed returned i q ∧ S.hdigits i q = some x}

/-- **(B2) Guess of a hidden slot value**: a chain-step call (OSTEP, FSTEP, FGSTEP) whose value is the
honest value of its position, that position being outside the forward closure of what the returned
signatures reveal. No other class has this event; in particular no node class (ONODE, FNODE, FROOT). -/
def HiddenGuess : Call Sh P V N Msg Rand DCtr LCtr → Prop
  | .fstep idx gc g i p v =>
      (S.child idx gc).Guess (S.fseed idx gc) (S.fsigned returned idx gc) (.step g i p v)
  | .fgstep idx gc g p v =>
      (S.child idx gc).Guess (S.fseed idx gc) (S.fsigned returned idx gc) (.gstep g p v)
  | .ostep i q c p v =>
      (S.ots i q).Guess (Sh.w i) (S.oseed i q) (S.osigned returned i q) (.step c p v)
  | _ => False

/-- **(B3) Layer-digest match**: an ODIG call whose input is not the honest accepted `(ctr, M)` of the
addressed key and whose answer decodes to the honest digits of that key (equivalently, by injectivity of
the decoding on accepted answers, has the honest 128 pinned bits). -/
def LayerMatch : Call Sh P V N Msg Rand DCtr LCtr → Prop
  | .odig i q ctr M =>
      (ctr, M) ≠ (S.octr i q, S.msgH i q) ∧
        ∃ x, S.decode i (S.odig i q ctr M) = some x ∧ S.hdigits i q = some x
  | _ => False

/-! ### Honest views, coverage, replay -/

/-- The forest part of tree `t` of `σ` is the honest one for the selection: every value the codeword
names is the honest value of its slot, and the path is the honest path of the selected child. -/
def TreeHonest (sel : Selection Sh P) (σ : Sig Sh P V N Rand DCtr LCtr) (t : Fin Sh.kt) : Prop :=
  (S.child sel.idx (Sh.gc t (sel.child t))).HonestSig (S.fseed sel.idx (Sh.gc t (sel.child t)))
      (sel.word t) (σ.fsig t) ∧
    ∀ e, e < Sh.a → σ.fpath t e = S.fnodeH sel.idx e (sibling (Sh.gc t (sel.child t) / 2 ^ e))

/-- The part of layer `i` of `σ` is the honest one for the instance `idx`: the counter is the honest
accepted counter of the key, the values are the honest values at the positions the honest digits name,
and the path is the honest path of the key. -/
def LayerHonest (idx : ℕ) (σ : Sig Sh P V N Rand DCtr LCtr) (i : ℕ) : Prop :=
  σ.lctr i = S.octr i (Sh.key idx i) ∧
    ∃ x, S.hdigits i (Sh.key idx i) = some x ∧
      (∀ c, σ.osig i c = (S.ots i (Sh.key idx i)).val (S.oseed i (Sh.key idx i)) c (Sh.w i c - 1 - x c)) ∧
      ∀ e, e < Sh.h i → σ.opath i e = S.onodeH i e (sibling (Sh.key idx i / 2 ^ e))

/-- Everything the verifier reads in `σ` besides `R` and the digest counter is the honest value for the
selection `sel`. -/
def HonestView (sel : Selection Sh P) (σ : Sig Sh P V N Rand DCtr LCtr) : Prop :=
  (∀ t, S.TreeHonest sel σ t) ∧ ∀ i, i < Sh.d → S.LayerHonest sel.idx σ i

/-- What the signing oracle returns for `m`: a signature whose digest is admissible and whose parts are
the honest ones for the selection of that digest. -/
def IsHonest (m : Msg) (σ : Sig Sh P V N Rand DCtr LCtr) : Prop :=
  ∃ sel, S.select (S.mdig σ.dctr σ.R m) = some sel ∧ S.HonestView sel σ

/-- The selection is **covered** by the returned signatures: in every tree its codeword is derivable
(forward hashing only) from the codewords signed with the child it selects. -/
def Covered (sel : Selection Sh P) : Prop :=
  ∀ t, ChildClosure.DerivableFrom (S.fsigned returned sel.idx (Sh.gc t (sel.child t))) (sel.word t)

/-- **(B4), covered part: a fresh covered digest.** An MDIG call whose input is not the digest input of a
returned signature and whose answer is admissible and covered by the returned signatures. (The other part
of (B4), the advance, is an event of the signing phase, not of a verification.) -/
def FreshCovered : Call Sh P V N Msg Rand DCtr LCtr → Prop
  | .mdig ctr R m =>
      (∀ p ∈ returned, (p.2.dctr, p.2.R, p.1) ≠ (ctr, R, m)) ∧
        ∃ sel, S.select (S.mdig ctr R m) = some sel ∧ S.Covered returned sel
  | _ => False

/-- What the classification assumes about the parameters and the two parsers. -/
structure WellFormed : Prop where
  /-- decoded digits are positions of their chains -/
  decode_lt : ∀ i a x, S.decode i a = some x → ∀ c, x c < Sh.w i c
  /-- decoded digits have the digit sum of the layer -/
  decode_sum : ∀ i a x, S.decode i a = some x → ∑ c, x c = Sh.vsum i
  /-- `V_i > 0` (`big/SECURITY.md` section 3) -/
  vsum_pos : ∀ i, i < Sh.d → 0 < Sh.vsum i
  /-- the instance index has `H = o_d` bits -/
  select_idx_lt : ∀ D sel, S.select D = some sel → sel.idx < 2 ^ Sh.off Sh.d
  /-- a child index has `a` bits -/
  select_child_lt : ∀ D sel, S.select D = some sel → ∀ t, sel.child t < 2 ^ Sh.a

end Scheme

end ShrincsGolfCandidate.BigRung.Sec.Extract
