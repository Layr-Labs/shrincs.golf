/-
SPEC-B, functional scheme of `big/SPEC.md` (frozen design A39-3312, generic in the parameters).

This module has two parts.

1. **Parameter record and test-only generality** (section `Interface`): the generic parameter record `Gen`
   (the toy sets of `Spec/Vectors` need other parameters), the word integers, the little-endian input
   constructors and the list codecs of sections 5, 6, 9. INTEGRATION (l1/b-int): the truncations
   `T128`/`T129`, `oneBlock`/`twoBlocks`, `randQuery`/`mdigQuery` (SPEC-A's `Spec/Bits`, `Spec/Framing`) and
   `cnt`, `unrankTuple` (`Spec/Tuples`), `unrankSubset` (`Spec/ChildCodec`) are no longer defined here: the
   programs use SPEC-A's constants. Everything still defined here is proved equal, at the frozen set, to
   SPEC-A's definition in `Spec/Bridge.lean` (12 input classes, ODIG, `DECODE_i`, the digest parse,
   `UNRANK_CODEWORD`, the signature codec).
2. **Chains** (`big/SPEC.md` 4.1, 4.2): chain starts, chain walks, chains with a recorded position,
   as `OracleComp HashSpec` programs making exactly the reference's calls in its order; the honest
   values are the evaluations of these programs under a fixed hash function.

The calculus that relates evaluation, query traces, block counts and locality is in
`Spec/OneTime.lean` (section `Calculus`).
-/
import ShrincsGolf
import ShrincsGolfCandidate.BigRung.Spec.Framing
import ShrincsGolfCandidate.BigRung.Spec.ChildCodec

namespace ShrincsGolfCandidate.BigRung.Spec

open ShrincsGolf OracleComp OracleSpec

/-! ## Interface: parameter record, test-only generality (bridged to SPEC-A in `Spec/Bridge.lean`) -/

section Interface

/-- One hypertree layer, generic (`big/SPEC.md` section 2 and the test-only generalisation). -/
structure LayerP where
  /-- `h_i` -/
  h : ℕ
  /-- `w_{i,c}`, one radix per chain; `l_i` is the length -/
  radices : List ℕ
  /-- `V_i` -/
  V : ℕ
  /-- `s_i` -/
  split : ℕ
  /-- `b_i` -/
  ctrBits : ℕ
  /-- pinned bits of the low word (64 for the frozen set) -/
  loBits : ℕ
  /-- pinned bits of the high word (64 for the frozen set) -/
  hiBits : ℕ
  deriving Inhabited, DecidableEq

/-- `l_i`. -/
def LayerP.l (L : LayerP) : ℕ := L.radices.length

/-- Radix of chain `c`. -/
def LayerP.radix (L : LayerP) (c : ℕ) : ℕ := L.radices.getD c 0

/-- A generic parameter set (`big/ref/sbig/params.py`, `Params`). -/
structure Gen where
  /-- layers bottom-up -/
  layers : List LayerP
  /-- `kt` -/
  kt : ℕ
  /-- `a` -/
  a : ℕ
  /-- the HG-WOTS child `(k, s, w, d_g, j, w2, d_h)` -/
  child : Cover.Params
  /-- `gb` -/
  gateBits : ℕ
  /-- `tau` -/
  tau : ℕ
  /-- `b_D` -/
  dctrBits : ℕ
  /-- `S` (declared; `S_eq` checks it against the layout formula with the padding unit) -/
  S : ℕ
  /-- padding unit -/
  pad : ℕ

namespace Gen

variable (G : Gen)

/-- `d`. -/
def d : ℕ := G.layers.length
/-- Layer `i` (default record out of range). -/
def layer (i : ℕ) : LayerP := G.layers.getD i default
/-- `o_i = h_0 + ... + h_{i-1}`. -/
def off (i : ℕ) : ℕ := ((G.layers.take i).map LayerP.h).sum
/-- `H`. -/
def Htot : ℕ := (G.layers.map LayerP.h).sum
/-- `n = 2^a`. -/
def n : ℕ := 2 ^ G.a
/-- `m = k - j`. -/
def m : ℕ := G.child.k - G.child.j

end Gen

/-! ### Fixed-sum tuples and subsets: SPEC-A's `cnt`, `unrankTuple` (`Spec/Tuples`) and `unrankSubset`
(`Spec/ChildCodec`), generic in their arguments; here only a list view. -/

/-- `UNRANK_TUPLE(rho, r, w, e)` as a list: SPEC-A's `unrankTuple`, coordinate 0 first, for a rank in range
`rho < cnt(r, w, e)` (the only ranks `UNRANK_CODEWORD` passes: they are residues mod `cnt`); the all-zero
list out of range (never reached; it keeps the generic bounds unconditional). -/
def tupleList (w r e rho : ℕ) : List ℕ :=
  if rho < cnt r w e then List.ofFn (unrankTuple r w e rho) else List.replicate r 0

/-- What a codeword says about one group. -/
inductive GroupW where
  /-- revealed, with its chain distances `a_g` -/
  | revealed (a : List ℕ)
  /-- hidden, with its group-chain distance `b_g` -/
  | hidden (b : ℕ)
  deriving Inhabited, DecidableEq

namespace Gen

variable (G : Gen)

/-- `n_g`. -/
def ng : ℕ := cnt G.child.s G.child.w G.child.dg
/-- `n_h`. -/
def nh : ℕ := cnt G.child.j G.child.w2 G.child.dh
/-- `C(k, m)`. -/
def nsets : ℕ := Nat.choose G.child.k G.m
/-- `|C|`. -/
def ncode : ℕ := G.nsets * G.nh * G.ng ^ G.m
/-- `rb`: smallest `rb ≥ 1` with `|C| ≤ 2^rb`. -/
def rb : ℕ := max 1 (Nat.size (G.ncode - 1))
/-- `n_sig = m s + j`. -/
def nsig : ℕ := G.m * G.child.s + G.child.j

/-- Bit offset of the child index of tree `t` in the digest. -/
def childOff (t : ℕ) : ℕ := G.Htot + G.gateBits + t * (G.a + G.rb)
/-- Bit offset of the rank of tree `t`. -/
def rankOff (t : ℕ) : ℕ := G.childOff t + G.a

/-- `UNRANK_CODEWORD(rho)` (`big/SPEC.md` 5.2): one entry per group. -/
def unrankCodeword (rho : ℕ) : List GroupW :=
  let rset := rho % G.nsets
  let rho1 := rho / G.nsets
  let rh := rho1 % G.nh
  let rho2 := rho1 / G.nh
  let rev := unrankSubset G.child.k G.m rset
  let b := tupleList G.child.w2 G.child.j G.child.dh rh
  let a := (List.range rev.length).map fun u =>
    tupleList G.child.w G.child.s G.child.dg (rho2 / G.ng ^ u % G.ng)
  let rec go : ℕ → List ℕ → List (List ℕ) → List ℕ → List GroupW
    | 0, _, _, _ => []
    | fuel + 1, rv, as, bs =>
        let g := G.child.k - (fuel + 1)
        match rv, as with
        | r :: rv', a0 :: as' =>
            if r = g then .revealed a0 :: go fuel rv' as' bs
            else .hidden (bs.headD 0) :: go fuel rv as bs.tail
        | _, _ => .hidden (bs.headD 0) :: go fuel rv as bs.tail
  go G.child.k rev a b

/-- The fields of an admissible digest. -/
structure DigestFields where
  /-- instance index -/
  idx : ℕ
  /-- child index per tree -/
  cs : List ℕ
  /-- codeword rank per tree -/
  ranks : List ℕ

/-- Bits `[o, o + len)` of a 256-bit answer. -/
def field (d : BitVec 256) (o len : ℕ) : ℕ := (d.extractLsb' o len).toNat

/-- `big/SPEC.md` 6: the fields of `D`, or `none` when `D` is not admissible. -/
def parseDigest (d : BitVec 256) : Option DigestFields :=
  if field d G.Htot G.gateBits < G.tau ∧ ∀ t ∈ List.range G.kt, field d (G.rankOff t) G.rb < G.ncode then
    some ⟨field d 0 G.Htot, (List.range G.kt).map fun t => field d (G.childOff t) G.a,
      (List.range G.kt).map fun t => field d (G.rankOff t) G.rb⟩
  else none

end Gen

/-- Digit loop of `DECODE`: base-`radix` digits of `x`, least significant first, and what is left. -/
def digitsOfRadices : List ℕ → ℕ → List ℕ × ℕ
  | [], x => ([], x)
  | r :: rs, x => let (ds, rest) := digitsOfRadices rs (x / r); (x % r :: ds, rest)

/-- `DECODE_i(A)` (`big/SPEC.md` 5.3, with the test-only pinned-bit widths). -/
def decodeDigits (L : LayerP) (a : BitVec 256) : Option (List ℕ) :=
  let lo := (a.extractLsb' 0 64).toNat % 2 ^ L.loBits
  let hi := (a.extractLsb' 64 64).toNat % 2 ^ L.hiBits
  let (xl, restl) := digitsOfRadices (L.radices.take L.split) lo
  let (xh, resth) := digitsOfRadices (L.radices.drop L.split) hi
  if restl = 0 ∧ resth = 0 ∧ (xl ++ xh).sum = L.V then some (xl ++ xh) else none

/-! ### Truncations and oracle inputs (`big/SPEC.md` 1, 3) -/

/-- ODIG with the layer as a natural number (test-only generalisation for parameter sets with other layer
counts): at the frozen set `odigQueryN i.val = odigQuery i` (SPEC-A's, `Spec/Bridge.lean`, by `rfl`). -/
def odigQueryN (i : ℕ) (q : BitVec 40) (ctr : BitVec 64) (m : BitVec 128) : Query :=
  oneBlock ((0#256 ++ m ++ ctr ++ q ++ 0#8 ++ BitVec.ofNat 8 i ++ 5#8 :
    BitVec (256 + 128 + 64 + 40 + 8 + 8 + 8)))

/-- An oracle input of `k + 1` blocks given by the little-endian integer of its bytes. -/
def leQuery (k x : ℕ) : Query := ⟨k, BitVec.ofNat _ x⟩

/-- Blocks needed for `nbytes` bytes (at least one). -/
def blocksFor (nbytes : ℕ) : ℕ := (nbytes + 63) / 64

/-- `AH(tag, i, e, g)`. -/
def wordAH (tag i e g : ℕ) : ℕ := tag + 2 ^ 8 * i + 2 ^ 16 * e + 2 ^ 24 * g
/-- `AF(tag, gc, u, idx)`. -/
def wordAF (tag gc u idx : ℕ) : ℕ := tag + 2 ^ 8 * gc + 2 ^ 20 * u + 2 ^ 24 * idx
/-- `CW(c, p)`. -/
def wordCW (c p : ℕ) : ℕ := c + 2 ^ 8 * p

/-- Little-endian integer of `lo(v_0) || ... || lo(v_{m-1})`. -/
def lowsNat : List (BitVec 129) → ℕ
  | [] => 0
  | v :: vs => v.toNat % 2 ^ 128 + 2 ^ 128 * lowsNat vs

/-- The bitmap of extra bits: bit `i` is `x(v_i)`. -/
def bitsNat : List (BitVec 129) → ℕ
  | [] => 0
  | v :: vs => v.toNat / 2 ^ 128 + 2 * bitsNat vs

/-- `PACK(v_0 .. v_{m-1})` as a little-endian integer. -/
def packListNat (vs : List (BitVec 129)) : ℕ := lowsNat vs + 2 ^ (128 * vs.length) * bitsNat vs

/-- Little-endian integer of a list of 16-byte values. -/
def nodesNat : List (BitVec 128) → ℕ
  | [] => 0
  | v :: vs => v.toNat + 2 ^ 128 * nodesNat vs

/-- OSEED / FSEED: `w0 || CW(c, 0) || sk || Z(16)`. -/
def seedQuery (w0 c : ℕ) (sk : SecretKey) : Query := leQuery 0 (w0 + 2 ^ 64 * c + 2 ^ 128 * sk.toNat)

/-- OSTEP / FSTEP / FGSTEP: `w0 || CW(c, p) || V17(v) || Z(31)`. -/
def stepQuery (w0 c p : ℕ) (v : BitVec 129) : Query :=
  leQuery 0 (w0 + 2 ^ 64 * wordCW c p + 2 ^ 128 * v.toNat)

/-- OPK / FGRP / FPK: `w0 || PACK(vs) || pad`. -/
def packQuery (w0 : ℕ) (vs : List (BitVec 129)) : Query :=
  leQuery (blocksFor (8 + 16 * vs.length + (vs.length + 7) / 8) - 1) (w0 + 2 ^ 64 * packListNat vs)

/-- ONODE / FNODE: `w0 || left || right || Z(24)`. -/
def nodeQuery (w0 : ℕ) (l r : BitVec 128) : Query :=
  leQuery 0 (w0 + 2 ^ 64 * l.toNat + 2 ^ 192 * r.toNat)

/-- FROOT: `w0 || root_0 || ... || root_{kt-1} || pad`. -/
def rootsQuery (w0 : ℕ) (rs : List (BitVec 128)) : Query :=
  leQuery (blocksFor (8 + 16 * rs.length) - 1) (w0 + 2 ^ 64 * nodesNat rs)

/-- The class tag of an oracle input: its byte 0. -/
def tagOf (q : Query) : ℕ := q.2.toNat % 256

/-! ### Signature layout (`big/SPEC.md` 9.2), provisional -/

namespace Gen

variable (G : Gen)

/-- 16-byte slots: `1 + kt (n_sig + a) + sum_i (l_i + h_i)`. -/
def nslots : ℕ := 1 + G.kt * (G.nsig + G.a) + (G.layers.map fun L => L.l + L.h).sum
/-- Tail bit of `ctr_i`. -/
def ctrOff (i : ℕ) : ℕ := G.dctrBits + ((G.layers.take i).map LayerP.ctrBits).sum
/-- Tail bit of the first extra bit of the forest values. -/
def forestBit0 : ℕ := G.dctrBits + (G.layers.map LayerP.ctrBits).sum
/-- Tail bit of the first extra bit of layer `i`. -/
def layerBit0 (i : ℕ) : ℕ := G.forestBit0 + G.kt * G.nsig + ((G.layers.take i).map LayerP.l).sum
/-- Information bits of the tail. -/
def tailBits : ℕ := G.forestBit0 + G.kt * G.nsig + (G.layers.map LayerP.l).sum
/-- First slot of forest tree `t`. -/
def treeSlot (t : ℕ) : ℕ := 1 + t * (G.nsig + G.a)
/-- First slot of layer `i`. -/
def layerSlot (i : ℕ) : ℕ :=
  1 + G.kt * (G.nsig + G.a) + ((G.layers.take i).map fun L => L.l + L.h).sum

end Gen

/-- The content of a signature. -/
structure SigParts where
  /-- randomizer -/
  R : BitVec 128
  /-- `ctr_D` -/
  dctr : ℕ
  /-- `ctr_0 .. ctr_{d-1}` -/
  ctrs : List ℕ
  /-- per forest tree: the child signature values and the path -/
  fparts : List (List (BitVec 129) × List (BitVec 128))
  /-- per layer: the one-time signature values and the path -/
  lparts : List (List (BitVec 129) × List (BitVec 128))

/-- `lo(v)`. -/
def lo128 (v : BitVec 129) : ℕ := v.toNat % 2 ^ 128
/-- `x(v)`. -/
def hiBit (v : BitVec 129) : ℕ := v.toNat / 2 ^ 128

/-- The slots in order. -/
def SigParts.slots (p : SigParts) : List ℕ :=
  p.R.toNat :: ((p.fparts.map fun x => x.1.map lo128 ++ x.2.map BitVec.toNat).flatten ++
    (p.lparts.map fun x => x.1.map lo128 ++ x.2.map BitVec.toNat).flatten)

/-- The tail fields in order, with their widths. -/
def SigParts.fields (G : Gen) (p : SigParts) : List (ℕ × ℕ) :=
  (p.dctr, G.dctrBits) :: ((List.range G.d).map fun i => (p.ctrs.getD i 0, (G.layer i).ctrBits)) ++
    (p.fparts.map fun x => x.1.map fun v => (hiBit v, 1)).flatten ++
    (p.lparts.map fun x => x.1.map fun v => (hiBit v, 1)).flatten

/-- Little-endian integer of 16-byte slots. -/
def slotsNat : List ℕ → ℕ
  | [] => 0
  | s :: r => s + 2 ^ 128 * slotsNat r

/-- Bit stream of fields, least significant bit first. -/
def fieldsNat : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (v, w) :: r => v % 2 ^ w + 2 ^ w * fieldsNat r

/-- The signature bytes of `big/SPEC.md` 9.2. -/
def encodeSig (G : Gen) (p : SigParts) : Bytes G.S :=
  BitVec.ofNat _ (slotsNat p.slots + 2 ^ (128 * G.nslots) * fieldsNat (p.fields G))

/-- The first `n` 16-byte slots of a little-endian integer. -/
def readSlots : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, N => N % 2 ^ 128 :: readSlots n (N / 2 ^ 128)

/-- Fields of the given widths of a bit stream, least significant first. -/
def readFields : List ℕ → ℕ → List ℕ
  | [], _ => []
  | w :: ws, T => T % 2 ^ w :: readFields ws (T / 2 ^ w)

/-- A 129-bit value from its slot and its extra bit. -/
def mkVal (s b : ℕ) : BitVec 129 := BitVec.ofNat 129 (s + 2 ^ 128 * b)

/-- Parse consecutive parts of `(values, nodes)` with the given lengths from the slots and the extra bits. -/
def parseBlocks : List (ℕ × ℕ) → List ℕ → List ℕ → List (List (BitVec 129) × List (BitVec 128))
  | [], _, _ => []
  | (nv, np) :: rest, S, B =>
      (List.zipWith mkVal (S.take nv) (B.take nv), ((S.drop nv).take np).map (BitVec.ofNat 128)) ::
        parseBlocks rest ((S.drop nv).drop np) (B.drop nv)

/-- Widths of the tail fields: `ctr_D`, the layer counters, one bit per extra bit. -/
def Gen.fieldWidths (G : Gen) : List ℕ :=
  G.dctrBits :: ((List.range G.d).map fun i => (G.layer i).ctrBits) ++
    List.replicate (G.kt * G.nsig + (G.layers.map LayerP.l).sum) 1

/-- Parse a signature; `none` iff a tail bit after the information bits is set (`big/SPEC.md` 10 step 0). -/
def decodeSig (G : Gen) (sig : Bytes G.S) : Option SigParts :=
  let N := sig.toNat
  let tail := N / 2 ^ (128 * G.nslots)
  if tail / 2 ^ G.tailBits ≠ 0 then none else
  let S := (readSlots G.nslots N).drop 1
  let V := readFields G.fieldWidths tail
  let bits := V.drop (1 + G.d)
  some
    { R := BitVec.ofNat 128 ((readSlots G.nslots N).headD 0)
      dctr := V.headD 0
      ctrs := (V.drop 1).take G.d
      fparts := parseBlocks (List.replicate G.kt (G.nsig, G.a)) S bits
      lparts := parseBlocks (G.layers.map fun L => (L.l, L.h)) (S.drop (G.kt * (G.nsig + G.a)))
        (bits.drop (G.kt * G.nsig)) }

end Interface

/-! ## Chains -/

/-- Programs of the scheme. -/
abbrev Prog := OracleComp HashSpec

/-- One oracle call. -/
def ask (q : Query) : Prog (BitVec 256) := HashSpec.query q

/-- `n` chain steps from position `p` (classes OSTEP, FSTEP, FGSTEP, by the first word `w0`): the input
of a step carries the position of its input value. -/
def walk (w0 c : ℕ) : (p : ℕ) → (v : BitVec 129) → (n : ℕ) → Prog (BitVec 129)
  | _, v, 0 => pure v
  | p, v, n + 1 => do
      let a ← ask (stepQuery w0 c p v)
      walk w0 c (p + 1) (T129 a) n

/-- Chain start (OSEED, FSEED by `w0`). -/
def chainStart (w0 c : ℕ) (sk : SecretKey) : Prog (BitVec 129) := do
  let a ← ask (seedQuery w0 c sk)
  pure (T129 a)

/-- A whole chain of `w` positions, from its start to its end; with `some x` the value at position
`w - 1 - x` is recorded on the way (the signer's one-time and child signatures). Calls: the seed, then
the steps in increasing position, as the reference's `_ots_key` / `_child`. -/
def chain (ws wc c : ℕ) (sk : SecretKey) (w : ℕ) (x : Option ℕ) :
    Prog (BitVec 129 × Option (BitVec 129)) := do
  let v ← chainStart ws c sk
  match x with
  | none =>
      let e ← walk wc c 0 v (w - 1)
      pure (e, none)
  | some x =>
      let r ← walk wc c 0 v (w - 1 - x)
      let e ← walk wc c (w - 1 - x) r x
      pure (e, some r)

/-- A group chain of `w2` positions from its start `v` (FGSTEP, chain field 0); with `some b` the value at
position `w2 - 1 - b` is recorded. -/
def groupChain (wg : ℕ) (v : BitVec 129) (w2 : ℕ) (b : Option ℕ) :
    Prog (BitVec 129 × Option (BitVec 129)) :=
  match b with
  | none => do
      let e ← walk wg 0 0 v (w2 - 1)
      pure (e, none)
  | some b => do
      let r ← walk wg 0 0 v (w2 - 1 - b)
      let e ← walk wg 0 (w2 - 1 - b) r b
      pure (e, some r)

end ShrincsGolfCandidate.BigRung.Spec
