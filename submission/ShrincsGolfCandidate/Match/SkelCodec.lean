import ShrincsGolfCandidate.Match.SkelParams
import ShrincsGolfCandidate.S2795.Wots
import ShrincsGolfCandidate.S2795.Starts
import ShrincsGolfCandidate.S2795.Codec
import ShrincsGolfCandidate.Match.CodeWDig

/-!
# Positions, digest, one-time words, signature bytes (`SkelCodec.lean`)

`Pos.lean`, `Wots.lean` and `Codec.lean` of the 2,790 entry with the new numbers. New: the stream of sent path bits (`slotBits`, `slotOff`,
`sibAt`), the rule that its unused bits are 0 (`padOK`), and the nonces. The message digest is the weighted decoder `CodeW.Dig.dec` with the numbers
`CodeW.Dig.p60` (`decodeHMsg_eq`, `card_decodeHMsg`).
-/

namespace ShrincsGolfCandidate.S2769

open ShrincsGolf
open ShrincsGolfCandidate.S2795 (cntW digFind unrankHalf splitFind FracCodec.encode FracCodec.decodeChecked ofBits)

/-! ### Positions -/

theorem tree_full : ∀ l < 4, htDeep l % 4 = 0 ∧ htN l % 4 = 0 ∧ htDeep l / 2 + (htN l - htDeep l) = 2 ^ (htHeight l - 1) := by decide

/-- 1 for a shallow leaf, else 0: the height at which the leaf hangs. -/
def shallow (l lf : Nat) : Nat := if htDeep l ≤ lf then 1 else 0
def leafIdx (l lf : Nat) : Nat := if htDeep l ≤ lf then htDeep l / 2 + (lf - htDeep l) else lf

structure HTPos where
  lf0 : Fin (htN 0)
  lf1 : Fin (htN 1)
  lf2 : Fin (htN 2)
  lf3 : Fin (htN 3)
  deriving DecidableEq

def htPosEquiv : HTPos ≃ Fin (htN 0) × Fin (htN 1) × Fin (htN 2) × Fin (htN 3) where
  toFun p := (p.lf0, p.lf1, p.lf2, p.lf3)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype HTPos := Fintype.ofEquiv _ htPosEquiv.symm
instance : Inhabited HTPos := ⟨⟨⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩⟩⟩

def HTPos.leafAt (p : HTPos) : Nat → Nat | 0 => p.lf0.val | 1 => p.lf1.val | 2 => p.lf2.val | _ => p.lf3.val
def HTPos.nat (p : HTPos) : Nat := p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28
def htTree (l pos : Nat) : Nat := pos / 2 ^ (htBitOffset l + htHeight l)
def HTPos.sh (p : HTPos) : Nat := shallow 1 p.lf1.val + shallow 3 p.lf3.val
/-- log2 of the number of round-0 owners, and that number: 16, 32 or 64. -/
def HTPos.uLog (p : HTPos) : Nat := 4 + p.sh
def HTPos.U (p : HTPos) : Nat := 2 ^ p.uLog

/-- Deep leaves of layers 1 and 3 weigh 5, shallow ones 6. -/
def lw (l lf : Nat) : Nat := if htDeep l ≤ lf then 6 else 5
def lwTot (l : Nat) : Nat := 5 * htDeep l + 6 * (htN l - htDeep l)
def pickLeaf (l v : Nat) : Nat := if v < 5 * htDeep l then v / 5 else htDeep l + (v - 5 * htDeep l) / 6
theorem lwTot_eq : lwTot 1 = 2 ^ 7 * 39 ∧ lwTot 3 = 2 ^ 4 * 135 := by decide
theorem pickLeaf_lt {l v : Nat} (hv : v < lwTot l) (h : htDeep l < htN l) : pickLeaf l v < htN l := by
  unfold lwTot at hv; unfold pickLeaf; split_ifs <;> omega
def HTPos.slot (p : HTPos) : Nat := lw 1 p.lf1.val * lw 3 p.lf3.val
def wgt (S : Finset HTPos) : Nat := ∑ p ∈ S, p.slot
abbrev Z_POS : Nat := 2 ^ 18 * 4992 * 2160

structure GoodDigest where
  pos : HTPos
  ch : Choice
  deriving DecidableEq
instance : Inhabited GoodDigest := ⟨⟨default, default⟩⟩
def GoodDigest.owner (g : GoodDigest) (r : Nat) : Nat := CodeW.owner g.pos.U g.ch r

/-! ### Message digest: `CodeW.Dig.dec` with the numbers `p60`

Raw bits (81): `lf0` (9), `lf2` (9), low part of `v1` (7), low part of `v3` (4), `u` (6), few-time leaves (46); then fields of 50, 62 and 63 bits.
The first field holds the high parts of `v1` and `v3` and the ranks of rounds 0, 1 and 14; the others six middle ranks below 255 each. -/

section
open ShrincsGolfCandidate.CodeW.Dig (p60 ok60)

/-- The numbers of the decoder are those of this file. -/
theorem p60_nums : p60.N1 = htN 1 ∧ p60.D1 = htDeep 1 ∧ p60.N3 = htN 3 ∧ p60.D3 = htDeep 3 ∧ p60.T = HMSG_T ∧ p60.R1 = HMSG_R1 ∧ p60.R2 = HMSG_R2 ∧
    p60.R3 = HMSG_R3 ∧ p60.BASE = HMSG_BASE ∧ p60.Q1 = HMSG_Q1 ∧ p60.Q2 = HMSG_Q2 ∧ p60.Q3 = HMSG_Q3 ∧ p60.K = HMSG_K ∧ p60.MULT = HMSG_MULT ∧
    p60.Z = Z_POS ∧ p60.Z1 = lwTot 1 ∧ p60.Z3 = lwTot 3 := by
  decide +kernel

/-- Positions of the decoder and of the scheme. -/
def posOf (x : CodeW.Dig.Pos p60) : HTPos := ⟨⟨x.lf0.val, x.lf0.isLt⟩, ⟨x.lf1.val, x.lf1.isLt⟩, ⟨x.lf2.val, x.lf2.isLt⟩, ⟨x.lf3.val, x.lf3.isLt⟩⟩
def posTo (x : HTPos) : CodeW.Dig.Pos p60 := ⟨⟨x.lf0.val, x.lf0.isLt⟩, ⟨x.lf1.val, x.lf1.isLt⟩, ⟨x.lf2.val, x.lf2.isLt⟩, ⟨x.lf3.val, x.lf3.isLt⟩⟩
def posEquiv60 : HTPos ≃ CodeW.Dig.Pos p60 where
  toFun := posTo
  invFun := posOf
  left_inv _ := rfl
  right_inv _ := rfl
theorem slot_posOf (x : CodeW.Dig.Pos p60) : (posOf x).slot = x.slot := rfl
theorem slot_posTo (x : HTPos) : (posTo x).slot = x.slot := rfl

/-- Decoded digests of the decoder and of the scheme. -/
def goodOf (g : CodeW.Dig.Good p60) : GoodDigest := ⟨posOf g.pos, g.ch⟩
def goodEquiv60 : GoodDigest ≃ CodeW.Dig.Good p60 where
  toFun g := ⟨posTo g.pos, g.ch⟩
  invFun := goodOf
  left_inv _ := rfl
  right_inv _ := rfl

def dgOK (a : BitVec 256) : Prop := CodeW.Dig.ok p60 a
instance (a : BitVec 256) : Decidable (dgOK a) := by unfold dgOK; infer_instance
def dgGate (a : BitVec 256) : Nat := CodeW.Dig.gate p60 a
def dgPos (a : BitVec 256) : HTPos := posOf (CodeW.Dig.pos ok60 a)
def dgChoice (a : BitVec 256) : Choice := CodeW.Dig.choice p60 a

def decodeHMsg (a : BitVec 256) : Option (GoodDigest × Nat) :=
  if dgOK a then some (⟨dgPos a, dgChoice a⟩, dgGate a % HMSG_T) else none
def decodeHMsgTarget (target : Nat → Nat) (a : BitVec 256) : Option GoodDigest :=
  match decodeHMsg a with
  | some (gd, c) => if c = target gd.pos.lf3.val then some gd else none
  | none => none

/-- **The digest is that of the weighted decoder.** -/
theorem decodeHMsg_eq (a : BitVec 256) : decodeHMsg a = (CodeW.Dig.dec ok60 a).map fun x => (goodOf x.1, x.2) := by
  unfold decodeHMsg CodeW.Dig.dec
  by_cases h : dgOK a
  · rw [if_pos h, if_pos (show CodeW.Dig.ok p60 a from h)]; rfl
  · rw [if_neg h, if_neg (show ¬ CodeW.Dig.ok p60 a from h)]; rfl
theorem decodeHMsgTarget_eq (target : Nat → Nat) (a : BitVec 256) : decodeHMsgTarget target a = (CodeW.Dig.decT ok60 target a).map goodOf := by
  unfold decodeHMsgTarget CodeW.Dig.decT
  rw [decodeHMsg_eq]
  rcases CodeW.Dig.dec ok60 a with _ | ⟨g, c⟩
  · rfl
  · show (if c = target g.pos.lf3.val then some (goodOf g) else none) = Option.map goodOf (if c = target g.pos.lf3.val then some g else none)
    split_ifs <;> rfl

theorem decodeHMsg_some {a : BitVec 256} {gd : GoodDigest} {t : Nat} : decodeHMsg a = some (gd, t) ↔ CodeW.Dig.dec ok60 a = some (goodEquiv60 gd, t) := by
  rw [decodeHMsg_eq]
  constructor
  · intro h
    obtain ⟨⟨g, c⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rw [h1]; rfl
  · intro h; rw [h]; rfl

/-- **Every digest and carry has `slot * HMSG_MULT` answers** (`CodeW.Dig.card_dec`). -/
theorem card_decodeHMsg (gd : GoodDigest) {t : Nat} (ht : t < HMSG_T) :
    (Finset.univ.filter fun a : BitVec 256 => decodeHMsg a = some (gd, t)).card = gd.pos.slot * HMSG_MULT := by
  rw [Finset.filter_congr fun a _ => decodeHMsg_some, CodeW.Dig.card_dec ok60 (goodEquiv60 gd) ht]
  exact congrArg (gd.pos.slot * ·) p60_nums.2.2.2.2.2.2.2.2.2.2.2.2.2.1
end

/-! ### One-time words -/

def unrankWots (l r : Nat) : List Nat :=
  let x := splitFind (htW l) (htLeft l) (htRight l) (htV l) (htV l) 0 r
  let R := cntW (htW l) (htRight l) (htV l - x.1)
  unrankHalf (htW l) (htLeft l) x.1 (x.2 / R) ++ unrankHalf (htW l) (htRight l) (htV l - x.1) (x.2 % R)
def WotsOK (l : Nat) (v : List Nat) : Prop := v.length = htL l ∧ (∀ d ∈ v, d < htW l) ∧ v.sum = htV l
def startsOf (l : Nat) (v : List Nat) : Nat := v.count (htW l - 1)

namespace Fold
/-- Ordinary chains: `c < foldA l` (18 or 19). Absorbing chains: last 3 chains (`foldA l ≤ c < htL l`). -/
def foldA (l : Nat) : Nat := htL l - 3
/-- Number of folded pairs: 9 or 10. -/
def foldM (l : Nat) : Nat := (foldA l + 1) / 2
/-- **The rule of the cyclic 3-chain folded leaf** (staggered offsets 0, 3, 6 mod `foldM l` ∈ {9, 10}):
    the three circular arcs `[0, d0)`, `[3, 3+d1)`, `[6, 6+d2)` cover `0 .. foldM l - 1`. -/
def FoldOK (l : Nat) (ds : List Nat) : Prop :=
  let a := foldA l; let m := foldM l
  let d0 := ds.getD a 0; let d1 := ds.getD (a + 1) 0; let d2 := ds.getD (a + 2) 0
  (3 ≤ d0 ∨ m - 3 ≤ d2 ∨ m ≤ d1) ∧
  (3 ≤ d1 ∨ 6 ≤ d0 ∨ m ≤ d2) ∧
  (m - 6 ≤ d2 ∨ m - 3 ≤ d1 ∨ m ≤ d0)
instance (l : Nat) (ds : List Nat) : Decidable (FoldOK l ds) := by unfold FoldOK; infer_instance
end Fold

def skipOK (l : Nat) (v : List Nat) : Bool := decide (startsOf l v ≤ START_MAX ∧ Fold.FoldOK l v)
def hWotsX (ans : BitVec 256) : Nat := (ans.extractLsb' 0 144).toNat
def decodeHWots (l : Nat) (ans : BitVec 256) : Option (List Nat × Nat) :=
  let x := hWotsX ans
  if x < K_HIT_144 * htCarryT l * N_HTX l then some (unrankWots l (x % N_HTX l), x / N_HTX l % htCarryT l) else none
def decodeHWotsTarget (l target : Nat) (ans : BitVec 256) : Option (List Nat) :=
  match decodeHWots l ans with
  | some (v, c) => if c = target then some v else none
  | none => none

/-! ### Parsed signatures -/

abbrev Sig := Bytes S_BYTES

structure ParsedSig where
  r : RVal
  ctr : Fin 4 → Nat
  /-- Nonces of the lowest tree node on the path: layers 0 to 3, few-time top. -/
  nonce : Fin 5 → Nat
  authTopRem : Nat
  auth0Rem : Fin 4 → Nat
  guard : Node
  chains : Fin N_CHAINS → Node
  /-- Top digits of the path nodes, and the stream of their sent lower bits. -/
  hi : Fin N_MERKLE → Nat
  stream : BitVec STREAM_BITS
  deriving DecidableEq

def ParsedSig.chainLike (p : ParsedSig) (i : Nat) : Node :=
  if i = 0 then p.guard else if h : i - 1 < N_CHAINS then p.chains ⟨i - 1, h⟩ else 0
def ParsedSig.carried (p : ParsedSig) (l : Nat) : Nat := if h : l < 4 then p.auth0Rem ⟨l, h⟩ else 0
def ParsedSig.non (p : ParsedSig) (t : Nat) : Nat := if h : t < 5 then p.nonce ⟨t, h⟩ else 0

def Encodable (p : ParsedSig) : Prop :=
  (∀ l : Fin 4, p.ctr l < htMaxCtr l.val) ∧ (∀ t : Fin 5, p.nonce t < mNonce t.val) ∧ p.authTopRem < AUTH_TOP_HI * 2 ^ 80 ∧
  (∀ l : Fin 4, p.auth0Rem l < htAuth0HiRadix l.val * 2 ^ 104) ∧ InStep1 p.guard ∧ (∀ i, InChain (p.chains i)) ∧ ∀ j, p.hi j < HI_A

/-! ### Path nodes on the wire -/

/-- Nodes on the path of leaf `lf` of layer `l`, its sibling leaf included. -/
def pathLen (l lf : Nat) : Nat := htHeight l - shallow l lf
/-- Matched bits of path node `j` (from the bottom): none for the sibling leaf (`j = 0`, carried). -/
def layBits (l lf j : Nat) : Nat := if j = 0 then 0 else mBit l (pathLen l lf - j)
/-- The same at height `k` of the few-time top (`k = 0` matches `mBitTip 4 = 3` bits). -/
def ftsBits (uLog k : Nat) : Nat := if k = 0 then mBitTip 4 else mBit 4 (uLog - k)
/-- Path nodes in the stream: the few-time top, then the layers without the sibling leaf; layer 3 also without its top node. -/
def layLen (p : HTPos) (l : Nat) : Nat := pathLen l (p.leafAt l) - 1 - (if l = 3 then 1 else 0)
def laySlot (p : HTPos) : Nat → Nat
  | 0 => p.uLog
  | l + 1 => laySlot p l + layLen p l
def slotBits (p : HTPos) : List Nat :=
  (List.range p.uLog).map (ftsBits p.uLog) ++ (List.range 4).flatMap fun l => (List.range (layLen p l)).map fun j => layBits l (p.leafAt l) (j + 1)
/-- First bit of slot `j`. -/
def slotOff (p : HTPos) (j : Nat) : Nat := (((slotBits p).take j).map fun b => 120 - b).sum

/-- Few-time paths send 453, 570 or 687 bits. -/
theorem fts_sent : ∀ u ∈ [(4, 453), (5, 570), (6, 687)], ((List.range u.1).map fun k => 120 - ftsBits u.1 k).sum = u.2 := by decide

/-- The path node in slot `j`, whose sibling on the path is `cur`. -/
def sibAt (p : HTPos) (sg : ParsedSig) (j : Nat) (cur : Node) : Node :=
  let b := (slotBits p).getD j 0
  BitVec.ofNat 129 ((if h : j < N_MERKLE then sg.hi ⟨j, h⟩ else 0) * 2 ^ 120 + (sg.stream.extractLsb' (slotOff p j) (120 - b)).toNat * 2 ^ b + cur.toNat % 2 ^ b)
/-- Nonce limit of layer `l` at position `p` (`mNonceSh` for shallow leaves of layers 1 and 3). -/
def nonLim (p : HTPos) (l : Nat) : Nat :=
  if l < 4 ∧ shallow l (p.leafAt l) = 1 then mNonceSh l else mNonce l
/-- Extra bits packed at the end of `stream` for shallow-leaf nonces: 1 bit if layer 1 is shallow, 2 bits if layer 3 is shallow. -/
def extraNonceBits (p : HTPos) : Nat := shallow 1 p.lf1.val + 2 * shallow 3 p.lf3.val
/-- High part of layer `l`'s leaf nonce stored in `stream` (0 for deep leaves and layers 0, 2, 4). -/
def nonHi (p : HTPos) (sg : ParsedSig) (l : Nat) : Nat :=
  if l = 1 ∧ shallow 1 p.lf1.val = 1 then (sg.stream.extractLsb' (slotOff p N_MERKLE) 1).toNat
  else if l = 3 ∧ shallow 3 p.lf3.val = 1 then (sg.stream.extractLsb' (slotOff p N_MERKLE + shallow 1 p.lf1.val) 2).toNat
  else 0
/-- Full leaf nonce of layer `l` (`< nonLim p l` when `padOK`). -/
def nonFull (p : HTPos) (sg : ParsedSig) (l : Nat) : Nat :=
  sg.non l + mNonce l * nonHi p sg l
/-- **Unused stream bits are 0, and shallow-leaf nonces are in range.** Without this check signatures could be changed. -/
def padOK (p : HTPos) (sg : ParsedSig) : Bool :=
  decide (sg.stream.toNat < 2 ^ (slotOff p N_MERKLE + extraNonceBits p) ∧ nonFull p sg 1 < nonLim p 1 ∧ nonFull p sg 3 < nonLim p 3)
def streamOf (p : HTPos) (nodes : List Node) (n1 n3 : Nat) : BitVec STREAM_BITS :=
  let base := ((List.range N_MERKLE).map fun j => (nodes.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ slotOff p j).sum
  let hi1 := if shallow 1 p.lf1.val = 1 then (n1 / mNonce 1) * 2 ^ slotOff p N_MERKLE else 0
  let hi3 := if shallow 3 p.lf3.val = 1 then (n3 / mNonce 3) * 2 ^ (slotOff p N_MERKLE + shallow 1 p.lf1.val) else 0
  BitVec.ofNat _ (base + hi1 + hi3)

/-- Top sibling of layer 3 without its matched bits: remainder, and the part that the digest carries. -/
def authTopStrip (nd : Node) : Nat × Nat := (nd.toNat / 2 ^ mBit 3 1 / HMSG_T, nd.toNat / 2 ^ mBit 3 1 % HMSG_T)
/-- The sent bits; `topJoin` adds the matched ones. -/
def authTopJoin (rem carry : Nat) : Option Nat :=
  let v := rem * HMSG_T + carry
  if v * 2 ^ mBit 3 1 < MERKLE_RADIX then some v else none
def topJoin (v : Nat) (cur : Node) : Node := BitVec.ofNat 129 (v * 2 ^ mBit 3 1 + cur.toNat % 2 ^ mBit 3 1)
def auth0Strip (l : Nat) (nd : Node) : Nat × Nat := (nd.toNat / htCarryT l, nd.toNat % htCarryT l)
def auth0Join (l rem carry : Nat) : Option Node :=
  let v := rem * htCarryT l + carry
  if v < MERKLE_RADIX then some (BitVec.ofNat 129 v) else none

/-! ### Bytes -/

def smallDigits (p : ParsedSig) : List Nat :=
  [p.ctr 0, p.ctr 1, p.ctr 2, p.ctr 3, p.nonce 0, p.nonce 1, p.nonce 2, p.nonce 3, p.nonce 4, p.authTopRem / 2 ^ 80,
   p.auth0Rem 0 / 2 ^ 104, p.auth0Rem 1 / 2 ^ 104, p.auth0Rem 2 / 2 ^ 104, p.auth0Rem 3 / 2 ^ 104,
   ((p.chainLike 132).getLsbD 120).toNat,
   p.r.toNat / 2 ^ SALT_LO, p.guard.toNat / 2 ^ 121]
  ++ (List.range N_CHAINS).map (fun i => (p.chainLike (1 + i)).toNat / 2 ^ 121)
  ++ (List.finRange N_MERKLE).map p.hi

def encodeSig (p : ParsedSig) : Sig :=
  let small := FracCodec.encode smallRad (smallDigits p)
  ofBits (8 * S_BYTES) fun k =>
    if k < OFF_STREAM then (p.chainLike (k / 120)).getLsbD (k % 120)
    else if k < OFF_MID2 then p.stream.getLsbD (k - OFF_STREAM)
    else if k < OFF_CARRY then (p.chainLike (128 + (k - OFF_MID2))).getLsbD 120
    else if k < OFF_TOP then (p.carried ((k - OFF_CARRY) / 104)).testBit ((k - OFF_CARRY) % 104)
    else if k < OFF_SALT then p.authTopRem.testBit (k - OFF_TOP)
    else if k < OFF_MID then p.r.getLsbD (k - OFF_SALT)
    else if k < OFF_SMALL then (p.chainLike (k - OFF_MID)).getLsbD 120
    else small.testBit (k - OFF_SMALL)

def decodeSig (raw : Sig) : Option ParsedSig :=
  match FracCodec.decodeChecked smallRad (raw.extractLsb' OFF_SMALL (8 * SMALL_BYTES)).toNat with
  | none => none
  | some ds =>
    let d (k : Nat) : Nat := ds.getD k 0
    let bit (i : Nat) : Bool :=
      if i < 128 then raw.getLsbD (OFF_MID + i)
      else if i < 132 then raw.getLsbD (OFF_MID2 + (i - 128))
      else (d 14).testBit 0
    let chain (i : Nat) : Node := BitVec.ofNat 129 ((raw.extractLsb' (120 * i) 120).toNat + (if bit i then 2 ^ 120 else 0) + d (16 + i) * 2 ^ 121)
    some {
      r := BitVec.ofNat R_BITS ((raw.extractLsb' OFF_SALT SALT_LO).toNat + d 15 * 2 ^ SALT_LO)
      ctr := fun l => d l.val
      nonce := fun t => d (4 + t.val)
      authTopRem := (raw.extractLsb' OFF_TOP 80).toNat + d 9 * 2 ^ 80
      auth0Rem := fun l => (raw.extractLsb' (OFF_CARRY + 104 * l.val) 104).toNat + d (10 + l.val) * 2 ^ 104
      guard := chain 0
      chains := fun i => chain (1 + i.val)
      hi := fun j => d (17 + N_CHAINS + j.val)
      stream := raw.extractLsb' OFF_STREAM STREAM_BITS }

end ShrincsGolfCandidate.S2769
