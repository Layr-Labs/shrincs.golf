/-
GAME stream, hops H5-H7 of `big/HOPS.md` (section 1, "Sites and labels"): the scheme's sites, the
data. The laws are in `Sec/SitesLaws`.

The honest structure of the frozen design (`big/SPEC.md` sections 3 and 4) as an instance `sites`
of `BlindSystem.SiteSystem`. A site is one honest oracle call at one address; its label is the full
256-bit answer, of which the scheme keeps `T129 = low .w129` (a slot label) or `T128 = low .w128`
(a node label). The parents of a site are the sites whose labels its input holds.

Sites, with what each one reads (its parents) and its input (`Spec/Framing`):

* `oseed i q c`, position 0 of chain `c` of one-time key `(i, q)`: source, 129 kept bits.
* `ostep i q c p`, the step of that chain from position `p` to `p + 1` (`p + 1 < radix`): step,
  129 bits; parent: the site of position `p` (`oseed i q c` if `p = 0`, else `ostep i q c (p - 1)`);
  input `ostepQuery i q c p value`.
* `opk i q`, the public key of the one-time key: tuple, 128 bits; parents: for every chain the site
  of position `radix - 1`; input `opkQuery i q ends`.
* `onode i e g`, the hypertree node at height `e + 1` (`e < height`): node, 128 bits; parents: the
  nodes at height `e` with indices `2 g` and `2 g + 1` (`opk i` if `e = 0`, else `onode i (e - 1)`);
  input `onodeQuery i (e + 1) g left right`.
* `fseed idx gc g c`, position 0 of chain `c` of group `g` of child `gc` of instance `idx`: source,
  129 bits.
* `fstep idx gc g c p`, the step of that chain from position `p` to `p + 1` (`p + 1 < w`): step,
  129 bits; parent: the site of position `p`; input `fstepQuery idx gc g c p value`.
* `fgrp idx gc g`, position 0 of the group chain of the group: tuple, 129 bits; parents: for every
  chain of the group the site of position `w - 1`; input `fgrpQuery idx gc g ends`.
* `fgstep idx gc g p`, the step of the group chain from position `p` to `p + 1` (`p + 1 < w2`):
  step, 129 bits; parent: the site of group-chain position `p` (`fgrp idx gc g` if `p = 0`, else
  `fgstep idx gc g (p - 1)`); input `fgstepQuery idx gc g p value`.
* `fpk idx gc`, the public key of the child: tuple, 128 bits; parents: for every group the site of
  group-chain position `w2 - 1`; input `fpkQuery idx gc gends`.
* `fnode idx e y`, the forest node at height `e + 1` (`e < FOREST_HEIGHT`): node, 128 bits; parents:
  the forest nodes at height `e` with indices `2 y` and `2 y + 1` (`fpk idx` if `e = 0`, else
  `fnode idx (e - 1)`); input `fnodeQuery idx (e + 1) y left right`.
* `froot idx`, the few-time public key: node, 128 bits; parents: the roots
  `fnode idx (FOREST_HEIGHT - 1) t`, `t < FOREST_TREES`; input `frootQuery idx roots`.

The label of a step site is the chain value at the position the step reaches (`p + 1`); the position
field of its input is the position of the value it reads (`p`), as in SPEC 3.

Ranges. Layers, chains, groups, chain positions and heights are restricted to the honest ranges
(they are `Fin` fields). Key, instance, child and node indices range over their whole address field
(`BitVec 40`, `BitVec 12`), and the children of the node with index `g` have the indices `2 * g` and
`2 * g + 1` in the arithmetic of that field (it wraps). So there are more sites than honest calls
(SPEC 4 bounds the indices); every site obeys the same laws.

Sources. The honest input of an OSEED or FSEED call holds the secret key: it is not a function of
labels. Here a source has the all-zero block as its input (`Site.noInput`), and `addr` never returns
a source.

Besides `sites`, this file has: `Site.input` (the input of a site as a function of the values of
its parents; `Site.wire` is `input` at the kept bits of a table of labels), `Site.callClass`,
`Site.index`, `Site.rank`, the rate rows `siteRate` of the site classes, and the instance
`SampleableType (Table sites.Site)` for the uniform planted table.

What this file does NOT contain: any proof about these definitions beyond unfoldings by `rfl`
(`Sec/SitesLaws`); the honest values (labels as functions of a secret key and an oracle) and the
label-reading forms of key generation and signing; what a signature discloses and the
all-or-nothing property of the disclosures; the classes ODIG, RAND and MDIG (not sites) and the
real inputs of OSEED and FSEED (hop H2).
-/
import ShrincsGolfCandidate.BigRung.Sec.BlindSystem
import ShrincsGolfCandidate.BigRung.Spec.Parse
import VCVio.OracleComp.Constructions.SampleableType

namespace ShrincsGolfCandidate.BigRung.Sec.Sites

open ShrincsGolf ENNReal
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.BlindSystem

/-! ### Sites -/

/-- A site of the scheme: one honest oracle call of the classes OSEED, OSTEP, OPK, ONODE, FSEED,
FSTEP, FGRP, FGSTEP, FPK, FNODE or FROOT at one address (`big/SPEC.md` 3, 4). Layers, chains,
groups, positions and heights are in the honest ranges; key, instance, child and node indices range
over their whole address field. -/
inductive Site where
  /-- OSEED: position 0 (the start) of chain `c` of one-time key `q` of layer `i`. -/
  | oseed (i : Fin LAYERS) (q : BitVec 40) (c : Fin (layer i).chains)
  /-- OSTEP: the step of chain `c` of one-time key `q` of layer `i` from position `p` to position
  `p + 1`, for `p + 1 < radix`. Its label holds the chain value at position `p + 1`. -/
  | ostep (i : Fin LAYERS) (q : BitVec 40) (c : Fin (layer i).chains)
      (p : Fin ((layer i).radix - 1))
  /-- OPK: the public key of one-time key `q` of layer `i` (the hypertree node at height 0 with
  index `q`). -/
  | opk (i : Fin LAYERS) (q : BitVec 40)
  /-- ONODE: the hypertree node of layer `i` at height `e + 1`, for `e + 1 ≤ height`, with index
  `g`. -/
  | onode (i : Fin LAYERS) (e : Fin (layer i).height) (g : BitVec 40)
  /-- FSEED: position 0 (the start) of chain `c` of group `g` of child `gc` of instance `idx`. -/
  | fseed (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) (c : Fin child.s)
  /-- FSTEP: the step of chain `c` of group `g` of child `gc` of instance `idx` from position `p`
  to position `p + 1`, for `p + 1 < w`. Its label holds the chain value at position `p + 1`. -/
  | fstep (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) (c : Fin child.s)
      (p : Fin (child.w - 1))
  /-- FGRP: the compression of group `g` of child `gc` of instance `idx`. Its label holds position
  0 of the group chain of the group. -/
  | fgrp (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k)
  /-- FGSTEP: the step of the group chain of group `g` of child `gc` of instance `idx` from
  position `p` to position `p + 1`, for `p + 1 < w2`. Its label holds the group-chain value at
  position `p + 1`. -/
  | fgstep (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) (p : Fin (child.w2 - 1))
  /-- FPK: the public key of child `gc` of instance `idx` (the forest node at height 0 with index
  `gc`). -/
  | fpk (idx : BitVec 40) (gc : BitVec 12)
  /-- FNODE: the forest node of instance `idx` at height `e + 1`, for `e + 1 ≤ FOREST_HEIGHT`,
  with index `y`. -/
  | fnode (idx : BitVec 40) (e : Fin FOREST_HEIGHT) (y : BitVec 12)
  /-- FROOT: the few-time public key of instance `idx`. -/
  | froot (idx : BitVec 40)
  deriving DecidableEq

/- The `Fintype` instance goes through a sum of eleven sigma types; the search for the instance of
that sum needs more than the default 128 instances. Nothing ever enumerates the type (it has more
than `2^40` elements). -/
set_option synthInstance.maxSize 256 in
deriving instance Fintype for Site

/-- Every chain of every layer has a position. -/
theorem radix_pos (i : Fin LAYERS) : 0 < (layer i).radix := by revert i; decide

/-- The chains and the group chains of a child have a position. -/
theorem child_radix_pos : 0 < child.w ∧ 0 < child.w2 := by decide

namespace Site

/-! ### Chain values and nodes as sites -/

/-- The site whose label holds the value at position `p` of chain `c` of one-time key `(i, q)`: the
chain start for `p = 0`, the step from position `p - 1` otherwise. -/
def oslot (i : Fin LAYERS) (q : BitVec 40) (c : Fin (layer i).chains) (p : Fin (layer i).radix) :
    Site :=
  match p with
  | ⟨0, _⟩ => .oseed i q c
  | ⟨p + 1, h⟩ => .ostep i q c ⟨p, by omega⟩

/-- The site whose label holds the value at position `p` of chain `c` of group `g` of child `gc`
of instance `idx`: the chain start for `p = 0`, the step from position `p - 1` otherwise. -/
def fslot (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) (c : Fin child.s)
    (p : Fin child.w) : Site :=
  match p with
  | ⟨0, _⟩ => .fseed idx gc g c
  | ⟨p + 1, h⟩ => .fstep idx gc g c ⟨p, by omega⟩

/-- The site whose label holds the value at position `p` of the group chain of group `g` of child
`gc` of instance `idx`: the group compression for `p = 0`, the step from position `p - 1`
otherwise. -/
def gslot (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) (p : Fin child.w2) : Site :=
  match p with
  | ⟨0, _⟩ => .fgrp idx gc g
  | ⟨p + 1, h⟩ => .fgstep idx gc g ⟨p, by omega⟩

/-- The site whose label holds the hypertree node of layer `i` at height `e ≤ height` with index
`g`: the one-time public key for `e = 0`, the ONODE site otherwise. -/
def onodeAt (i : Fin LAYERS) (e : Fin ((layer i).height + 1)) (g : BitVec 40) : Site :=
  match e with
  | ⟨0, _⟩ => .opk i g
  | ⟨e + 1, h⟩ => .onode i ⟨e, by omega⟩ g

/-- The site whose label holds the forest node of instance `idx` at height `e ≤ FOREST_HEIGHT`
with index `y`: the child public key for `e = 0`, the FNODE site otherwise. -/
def fnodeAt (idx : BitVec 40) (e : Fin (FOREST_HEIGHT + 1)) (y : BitVec 12) : Site :=
  match e with
  | ⟨0, _⟩ => .fpk idx y
  | ⟨e + 1, h⟩ => .fnode idx ⟨e, by omega⟩ y

/-- The site of the end (position `radix - 1`) of chain `c` of one-time key `(i, q)`. -/
def oend (i : Fin LAYERS) (q : BitVec 40) (c : Fin (layer i).chains) : Site :=
  oslot i q c ⟨(layer i).radix - 1, Nat.sub_one_lt (radix_pos i).ne'⟩

/-- The site of the end (position `w - 1`) of chain `c` of group `g` of child `gc` of instance
`idx`. -/
def fend (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) (c : Fin child.s) : Site :=
  fslot idx gc g c ⟨child.w - 1, Nat.sub_one_lt child_radix_pos.1.ne'⟩

/-- The site of the end (position `w2 - 1`) of the group chain of group `g` of child `gc` of
instance `idx`. -/
def gend (idx : BitVec 40) (gc : BitVec 12) (g : Fin child.k) : Site :=
  gslot idx gc g ⟨child.w2 - 1, Nat.sub_one_lt child_radix_pos.2.ne'⟩

/-- The site of the root of forest tree `t` of instance `idx`: the forest node at height
`FOREST_HEIGHT` with index `t`. -/
def rootAt (idx : BitVec 40) (t : Fin FOREST_TREES) : Site :=
  fnodeAt idx (Fin.last FOREST_HEIGHT) (BitVec.ofNat 12 t.val)

/-! ### Kind, kept bits, class, parents, input -/

/-- What a site reads: nothing (a chain start), one slot label (a chain step or group-chain step),
several slot labels (OPK, FGRP, FPK), node labels (ONODE, FNODE, FROOT). -/
def kind : Site → Kind
  | .oseed .. => .source
  | .ostep .. => .step
  | .opk .. => .tuple
  | .onode .. => .node
  | .fseed .. => .source
  | .fstep .. => .step
  | .fgrp .. => .tuple
  | .fgstep .. => .step
  | .fpk .. => .tuple
  | .fnode .. => .node
  | .froot .. => .node

/-- The bits the scheme keeps of the answer at a site: 129 (`T129`) for chain values and
group-chain values, 128 (`T128`) for public keys and nodes. -/
def width : Site → Width
  | .oseed .. => .w129
  | .ostep .. => .w129
  | .opk .. => .w128
  | .onode .. => .w128
  | .fseed .. => .w129
  | .fstep .. => .w129
  | .fgrp .. => .w129
  | .fgstep .. => .w129
  | .fpk .. => .w128
  | .fnode .. => .w128
  | .froot .. => .w128

/-- The call class (`big/SPEC.md` 3) of the honest call at a site. -/
def callClass : Site → CallClass
  | .oseed .. => .oseed
  | .ostep .. => .ostep
  | .opk .. => .opk
  | .onode .. => .onode
  | .fseed .. => .fseed
  | .fstep .. => .fstep
  | .fgrp .. => .fgrp
  | .fgstep .. => .fgstep
  | .fpk .. => .fpk
  | .fnode .. => .fnode
  | .froot .. => .froot

/-- The sites whose labels the honest input of a site holds, in the order of the input. -/
def parents : Site → List Site
  | .oseed .. => []
  | .ostep i q c p => [oslot i q c ⟨p.val, Nat.lt_of_lt_pred p.isLt⟩]
  | .opk i q => List.ofFn fun c => oend i q c
  | .onode i e g => [onodeAt i e.castSucc (2 * g), onodeAt i e.castSucc (2 * g + 1)]
  | .fseed .. => []
  | .fstep idx gc g c p => [fslot idx gc g c ⟨p.val, Nat.lt_of_lt_pred p.isLt⟩]
  | .fgrp idx gc g => List.ofFn fun c => fend idx gc g c
  | .fgstep idx gc g p => [gslot idx gc g ⟨p.val, Nat.lt_of_lt_pred p.isLt⟩]
  | .fpk idx gc => List.ofFn fun g => gend idx gc g
  | .fnode idx e y => [fnodeAt idx e.castSucc (2 * y), fnodeAt idx e.castSucc (2 * y + 1)]
  | .froot idx => List.ofFn fun t => rootAt idx t

/-- The all-zero block. It stands for the input of a source, which is not a function of labels
(the real input holds the secret key). -/
def noInput : Query := oneBlock 0

/-- The oracle input of a site when its slot parents hold the values `slot` and its node parents
the values `node`: the framing of `Spec/Framing` at the address of the site. In a step input the
position field is the position of the value read. A source gets `noInput`. -/
def input (v : Site) (slot : Site → BitVec 129) (node : Site → BitVec 128) : Query :=
  match v with
  | .oseed .. => noInput
  | .ostep i q c p =>
      ostepQuery i q (BitVec.ofNat 8 c.val) (BitVec.ofNat 8 p.val)
        (slot (oslot i q c ⟨p.val, Nat.lt_of_lt_pred p.isLt⟩))
  | .opk i q => opkQuery i q fun c => slot (oend i q c)
  | .onode i e g =>
      onodeQuery i (BitVec.ofNat 8 (e.val + 1)) g (node (onodeAt i e.castSucc (2 * g)))
        (node (onodeAt i e.castSucc (2 * g + 1)))
  | .fseed .. => noInput
  | .fstep idx gc g c p =>
      fstepQuery idx gc (BitVec.ofNat 4 g.val) (BitVec.ofNat 8 c.val) (BitVec.ofNat 8 p.val)
        (slot (fslot idx gc g c ⟨p.val, Nat.lt_of_lt_pred p.isLt⟩))
  | .fgrp idx gc g => fgrpQuery idx gc (BitVec.ofNat 4 g.val) fun c => slot (fend idx gc g c)
  | .fgstep idx gc g p =>
      fgstepQuery idx gc (BitVec.ofNat 4 g.val) (BitVec.ofNat 8 p.val)
        (slot (gslot idx gc g ⟨p.val, Nat.lt_of_lt_pred p.isLt⟩))
  | .fpk idx gc => fpkQuery idx gc fun g => slot (gend idx gc g)
  | .fnode idx e y =>
      fnodeQuery idx (BitVec.ofNat 4 (e.val + 1)) y (node (fnodeAt idx e.castSucc (2 * y)))
        (node (fnodeAt idx e.castSucc (2 * y + 1)))
  | .froot idx => frootQuery idx fun t => node (rootAt idx t)

/-- The honest input of a site for a table of labels: `input` at `T129` of the labels of the slot
parents and `T128` of the labels of the node parents. -/
def wire (v : Site) (t : Table Site) : Query :=
  v.input (fun u => T129 (t u)) (fun u => T128 (t u))

/-! ### Index and rank -/

/-- The last address field of a site, as a natural number: the chain of a chain value, the group of
a group-chain value, the key, child or node index of a node label; 0 for FROOT. For a parent of a
tuple site it is the place of the parent in the tuple (`SitesLaws`: `index_oend`, `index_fend`,
`index_gend`); `field` finds the entry of a parent with it. -/
def index : Site → ℕ
  | .oseed _ _ c => c.val
  | .ostep _ _ c _ => c.val
  | .opk _ q => q.toNat
  | .onode _ _ g => g.toNat
  | .fseed _ _ _ c => c.val
  | .fstep _ _ _ c _ => c.val
  | .fgrp _ _ g => g.val
  | .fgstep _ _ g _ => g.val
  | .fpk _ gc => gc.toNat
  | .fnode _ _ y => y.toNat
  | .froot _ => 0

/-- A rank that falls from every site to each of its parents (`SitesLaws`:
`rank_lt_of_mem_parents`). A chain value has its position; a one-time public key comes above its
chains and a hypertree node above its children; a group-chain value comes above the chains of its
group, a child public key above its group chains, a forest node above its children and the
few-time public key above the roots. -/
def rank : Site → ℕ
  | .oseed .. => 0
  | .ostep _ _ _ p => p.val + 1
  | .opk i _ => (layer i).radix
  | .onode i e _ => (layer i).radix + e.val + 1
  | .fseed .. => 0
  | .fstep _ _ _ _ p => p.val + 1
  | .fgrp .. => child.w
  | .fgstep _ _ _ p => child.w + p.val + 1
  | .fpk .. => child.w + child.w2
  | .fnode _ e _ => child.w + child.w2 + e.val + 1
  | .froot _ => child.w + child.w2 + FOREST_HEIGHT + 1

/-! ### Unfoldings -/

section Unfold

variable (i : Fin LAYERS) (q : BitVec 40) (idx : BitVec 40) (gc : BitVec 12)

theorem oslot_zero (c : Fin (layer i).chains) (h : 0 < (layer i).radix) :
    oslot i q c ⟨0, h⟩ = .oseed i q c := rfl

theorem oslot_succ (c : Fin (layer i).chains) (p : ℕ) (h : p + 1 < (layer i).radix) :
    oslot i q c ⟨p + 1, h⟩ = .ostep i q c ⟨p, Nat.lt_sub_of_add_lt h⟩ := rfl

theorem fslot_zero (g : Fin child.k) (c : Fin child.s) (h : 0 < child.w) :
    fslot idx gc g c ⟨0, h⟩ = .fseed idx gc g c := rfl

theorem fslot_succ (g : Fin child.k) (c : Fin child.s) (p : ℕ) (h : p + 1 < child.w) :
    fslot idx gc g c ⟨p + 1, h⟩ = .fstep idx gc g c ⟨p, Nat.lt_sub_of_add_lt h⟩ := rfl

theorem gslot_zero (g : Fin child.k) (h : 0 < child.w2) :
    gslot idx gc g ⟨0, h⟩ = .fgrp idx gc g := rfl

theorem gslot_succ (g : Fin child.k) (p : ℕ) (h : p + 1 < child.w2) :
    gslot idx gc g ⟨p + 1, h⟩ = .fgstep idx gc g ⟨p, Nat.lt_sub_of_add_lt h⟩ := rfl

theorem onodeAt_zero (g : BitVec 40) : onodeAt i 0 g = .opk i g := rfl

theorem onodeAt_succ (e : Fin (layer i).height) (g : BitVec 40) :
    onodeAt i e.succ g = .onode i e g := rfl

theorem fnodeAt_zero (y : BitVec 12) : fnodeAt idx 0 y = .fpk idx y := rfl

theorem fnodeAt_succ (e : Fin FOREST_HEIGHT) (y : BitVec 12) :
    fnodeAt idx e.succ y = .fnode idx e y := rfl

/-- The root of tree `t` is the FNODE site at height `FOREST_HEIGHT` (height field
`FOREST_HEIGHT - 1`) with index `t`. -/
theorem rootAt_eq (t : Fin FOREST_TREES) :
    rootAt idx t = .fnode idx ⟨FOREST_HEIGHT - 1, by decide⟩ (BitVec.ofNat 12 t.val) := rfl

end Unfold

end Site

/-! ### The site a query addresses -/

/-- A natural number as an index below `n`; `none` if it is not below `n`. -/
def below (n x : ℕ) : Option (Fin n) := if h : x < n then some ⟨x, h⟩ else none

/-- A height `x` with `1 ≤ x ≤ n` as the index `x - 1` below `n`; `none` for every other `x`. -/
def belowPred (n : ℕ) : ℕ → Option (Fin n)
  | 0 => none
  | x + 1 => below n x

/-- Entry `k` of a tuple; zero if `k` is not an index of the tuple. -/
def pick {n w : ℕ} (f : Fin n → BitVec w) (k : ℕ) : BitVec w := if h : k < n then f ⟨k, h⟩ else 0

/-- The OSTEP site an input addresses: the exact parse (`Spec/Parse`), with the chain in range and
the position `p` such that `p + 1 < radix` (the chain end is not the input of a step). -/
def addrOstep (x : Query) : Option Site := do
  let (i, q, c, p, _) ← parseOstep x
  let c ← below (layer i).chains c.toNat
  let p ← below ((layer i).radix - 1) p.toNat
  pure (.ostep i q c p)

/-- The OPK site an input addresses: the exact parse. -/
def addrOpk (x : Query) : Option Site := do
  let ⟨i, q, _⟩ ← parseOpk x
  pure (.opk i q)

/-- The ONODE site an input addresses: the exact parse, with the height in `1 .. height`. -/
def addrOnode (x : Query) : Option Site := do
  let (i, e, g, _, _) ← parseOnode x
  let e ← belowPred (layer i).height e.toNat
  pure (.onode i e g)

/-- The FSTEP site an input addresses: the exact parse, with the group and the chain in range and
the position `p` such that `p + 1 < w`. -/
def addrFstep (x : Query) : Option Site := do
  let (idx, gc, g, c, p, _) ← parseFstep x
  let g ← below child.k g.toNat
  let c ← below child.s c.toNat
  let p ← below (child.w - 1) p.toNat
  pure (.fstep idx gc g c p)

/-- The FGRP site an input addresses: the exact parse, with the group in range. -/
def addrFgrp (x : Query) : Option Site := do
  let (idx, gc, g, _) ← parseFgrp x
  let g ← below child.k g.toNat
  pure (.fgrp idx gc g)

/-- The FGSTEP site an input addresses: the exact parse, with the group in range and the position
`p` such that `p + 1 < w2`. -/
def addrFgstep (x : Query) : Option Site := do
  let (idx, gc, g, p, _) ← parseFgstep x
  let g ← below child.k g.toNat
  let p ← below (child.w2 - 1) p.toNat
  pure (.fgstep idx gc g p)

/-- The FPK site an input addresses: the exact parse. -/
def addrFpk (x : Query) : Option Site := do
  let (idx, gc, _) ← parseFpk x
  pure (.fpk idx gc)

/-- The FNODE site an input addresses: the exact parse, with the height in
`1 .. FOREST_HEIGHT`. -/
def addrFnode (x : Query) : Option Site := do
  let (idx, e, y, _, _) ← parseFnode x
  let e ← belowPred FOREST_HEIGHT e.toNat
  pure (.fnode idx e y)

/-- The FROOT site an input addresses: the exact parse. -/
def addrFroot (x : Query) : Option Site := do
  let (idx, _) ← parseFroot x
  pure (.froot idx)

/-- The site a query addresses: by its class (`Spec.classOf`), through the exact parser of the
class and the range checks. `none` for a query with no class, for the classes OSEED, ODIG, FSEED,
RAND and MDIG, for a query that the parser of its class rejects, and for a chain, group, position
or height out of range. -/
def addr (x : Query) : Option Site :=
  match classOf x with
  | some .ostep => addrOstep x
  | some .opk => addrOpk x
  | some .onode => addrOnode x
  | some .fstep => addrFstep x
  | some .fgrp => addrFgrp x
  | some .fgstep => addrFgstep x
  | some .fpk => addrFpk x
  | some .fnode => addrFnode x
  | some .froot => addrFroot x
  | _ => none

/-- The 129-bit value a query carries for the slot parent `u`: the value field of a step input
(OSTEP, FSTEP, FGSTEP; the same for every `u`), the entry at place `u.index` of the packed tuple of
a tuple input (OPK, FGRP, FPK; zero if the tuple has no such entry). Zero for every other query. -/
def field (x : Query) (u : Site) : BitVec 129 :=
  match classOf x with
  | some .ostep =>
    match parseOstep x with
    | some (_, _, _, _, val) => val
    | none => 0
  | some .opk =>
    match parseOpk x with
    | some ⟨_, _, ends⟩ => pick ends u.index
    | none => 0
  | some .fstep =>
    match parseFstep x with
    | some (_, _, _, _, _, val) => val
    | none => 0
  | some .fgrp =>
    match parseFgrp x with
    | some (_, _, _, ends) => pick ends u.index
    | none => 0
  | some .fgstep =>
    match parseFgstep x with
    | some (_, _, _, _, val) => val
    | none => 0
  | some .fpk =>
    match parseFpk x with
    | some (_, _, gends) => pick gends u.index
    | none => 0
  | _ => 0

/-! ### The system -/

/-- The scheme's system of sites. -/
def sites : SiteSystem where
  Site := Site
  kind := Site.kind
  parents := Site.parents
  width := Site.width
  wire := Site.wire
  addr := addr
  field := field

theorem sites_kind (v : Site) : sites.kind v = v.kind := rfl

theorem sites_parents (v : Site) : sites.parents v = v.parents := rfl

theorem sites_width (v : Site) : sites.width v = v.width := rfl

theorem sites_wire (v : Site) (t : Table Site) : sites.wire v t = v.wire t := rfl

theorem sites_addr (x : Query) : sites.addr x = addr x := rfl

theorem sites_field (x : Query) (u : Site) : sites.field x u = field x u := rfl

/-- `T129` is the 129 kept bits of `Sec/BlindRates`. -/
theorem T129_eq_low (y : BitVec 256) : T129 y = low .w129 y := rfl

/-- `T128` is the 128 kept bits of `Sec/BlindRates`. -/
theorem T128_eq_low (y : BitVec 256) : T128 y = low .w128 y := rfl

/-- The honest input of a site reads the kept bits of the labels of its parents. -/
theorem sites_wire_eq (v : Site) (t : Table Site) :
    sites.wire v t = v.input (fun u => low .w129 (t u)) (fun u => low .w128 (t u)) := rfl

/-! ### Rates -/

/-- The rows of the rate table of `big/HOPS.md` (hop H7, and section 3) that concern sites: a chain
step or group-chain step `2^-129 + 2^-129`; FGRP `2^-258 + 2^-129`; OPK and FPK `2^-258 + 2^-128`;
ONODE, FNODE and FROOT `2^-128`. The classes OSEED, ODIG, FSEED, RAND and MDIG get 0 here: their
rows are not about sites. -/
noncomputable def siteRate : CallClass → ℝ≥0∞
  | .ostep => ((2 : ℝ≥0∞) ^ 129)⁻¹ + ((2 : ℝ≥0∞) ^ 129)⁻¹
  | .fstep => ((2 : ℝ≥0∞) ^ 129)⁻¹ + ((2 : ℝ≥0∞) ^ 129)⁻¹
  | .fgstep => ((2 : ℝ≥0∞) ^ 129)⁻¹ + ((2 : ℝ≥0∞) ^ 129)⁻¹
  | .fgrp => ((2 : ℝ≥0∞) ^ 258)⁻¹ + ((2 : ℝ≥0∞) ^ 129)⁻¹
  | .opk => ((2 : ℝ≥0∞) ^ 258)⁻¹ + ((2 : ℝ≥0∞) ^ 128)⁻¹
  | .fpk => ((2 : ℝ≥0∞) ^ 258)⁻¹ + ((2 : ℝ≥0∞) ^ 128)⁻¹
  | .onode => ((2 : ℝ≥0∞) ^ 128)⁻¹
  | .fnode => ((2 : ℝ≥0∞) ^ 128)⁻¹
  | .froot => ((2 : ℝ≥0∞) ^ 128)⁻¹
  | .oseed => 0
  | .odig => 0
  | .fseed => 0
  | .rand => 0
  | .mdig => 0

/-! ### The uniform table -/

/-- A uniform table of labels can be drawn (the type of tables is finite and inhabited): the
uniform planted table of the blind game. The sampler is `SampleableType.ofFintype`; nothing is
computed with it. -/
noncomputable instance instSampleableTable : SampleableType (Table sites.Site) :=
  SampleableType.ofFintype _

end ShrincsGolfCandidate.BigRung.Sec.Sites

#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.sites
#print axioms ShrincsGolfCandidate.BigRung.Sec.Sites.instSampleableTable
