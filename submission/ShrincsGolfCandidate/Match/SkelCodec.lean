import ShrincsGolfCandidate.Match.SkelParams
import ShrincsGolfCandidate.S2795.Wots
import ShrincsGolfCandidate.S2795.Starts
import ShrincsGolfCandidate.S2795.Codec

/-!
# Positions, digest, one-time words, signature bytes (`SkelCodec.lean`)

`Pos.lean`, `Digest.lean`, `Wots.lean` and `Codec.lean` of the 2,790 entry with the new numbers. New: the stream of sent path bits (`slotBits`, `slotOff`,
`sibAt`), the rule that its unused bits are 0 (`padOK`), and the nonces.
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
theorem lwTot_eq : lwTot 1 = 2 ^ 8 * 19 ∧ lwTot 3 = 2 ^ 7 * 17 := by decide
theorem pickLeaf_lt {l v : Nat} (hv : v < lwTot l) (h : htDeep l < htN l) : pickLeaf l v < htN l := by
  unfold lwTot at hv; unfold pickLeaf; split_ifs <;> omega
def HTPos.slot (p : HTPos) : Nat := lw 1 p.lf1.val * lw 3 p.lf3.val
def wgt (S : Finset HTPos) : Nat := ∑ p ∈ S, p.slot
abbrev Z_POS : Nat := 2 ^ 18 * 4864 * 2176

structure GoodDigest where
  pos : HTPos
  ch : Choice
  deriving DecidableEq
instance : Inhabited GoodDigest := ⟨⟨default, default⟩⟩
def GoodDigest.owner (g : GoodDigest) (r : Nat) : Nat := S2795.owner g.pos.U g.ch r

/-! ### Message digest

64 raw bits; then three times 7 raw bits and a 57-bit field (`f1`, `f2`, `f3`). Raw bits: `lf0` (9),
`lf2` (9), low part of `v1` (8), low part of `v3` (7), `u` (6), few-time leaves (46). -/

def dgRaw (a : BitVec 256) : Nat :=
  (a.extractLsb' 0 64).toNat + (a.extractLsb' 64 7).toNat * 2 ^ 64 + (a.extractLsb' 128 7).toNat * 2 ^ 71 + (a.extractLsb' 192 7).toNat * 2 ^ 78
def dgF1 (a : BitVec 256) : Nat := (a.extractLsb' 71 57).toNat
def dgF2 (a : BitVec 256) : Nat := (a.extractLsb' 135 57).toNat
def dgF3 (a : BitVec 256) : Nat := (a.extractLsb' 199 57).toNat
def dgGate (a : BitVec 256) : Nat := dgF1 a / HMSG_BASE * HMSG_Q3 + dgF3 a / HMSG_MID
def dgOK (a : BitVec 256) : Prop :=
  dgF1 a < HMSG_Q1 * HMSG_BASE ∧ dgF2 a < HMSG_Q2 * HMSG_MID ∧ dgF3 a < HMSG_Q3 * HMSG_MID ∧ dgGate a < HMSG_K * HMSG_T
instance (a : BitVec 256) : Decidable (dgOK a) := by unfold dgOK; infer_instance

def leafBit (r : Nat) : Nat := if r < 2 then 39 + 4 * r else 47 + 3 * (r - 2)
def dgV1 (a : BitVec 256) : Nat := dgRaw a / 2 ^ 18 % 256 + 256 * (dgF1 a % 19)
def dgV3 (a : BitVec 256) : Nat := dgRaw a / 2 ^ 26 % 128 + 128 * (dgF1 a / 19 % 17)
theorem dgV1_lt (a : BitVec 256) : dgV1 a < lwTot 1 := by have := lwTot_eq.1; unfold dgV1; omega
theorem dgV3_lt (a : BitVec 256) : dgV3 a < lwTot 3 := by have := lwTot_eq.2; unfold dgV3; omega

def dgPos (a : BitVec 256) : HTPos where
  lf0 := ⟨dgRaw a % 512, Nat.mod_lt _ (by decide)⟩
  lf1 := ⟨pickLeaf 1 (dgV1 a), pickLeaf_lt (dgV1_lt a) (by decide)⟩
  lf2 := ⟨dgRaw a / 2 ^ 9 % 512, Nat.mod_lt _ (by decide)⟩
  lf3 := ⟨pickLeaf 3 (dgV3 a), pickLeaf_lt (dgV3_lt a) (by decide)⟩

def dgWord (a : BitVec 256) (r : Nat) : Nat :=
  if r = 0 then dgF1 a / (19 * 17)
  else if r = 1 then dgF1 a / (19 * 17 * 173)
  else if r < 8 then dgF2 a / 47 ^ (r - 2)
  else if r < 14 then dgF3 a / 47 ^ (r - 8)
  else dgF1 a / (19 * 17 * 173 * 167)

def dgChoice (a : BitVec 256) : Choice where
  u := Fin.ofNat 64 (dgRaw a / 2 ^ 33)
  lf r := ⟨dgRaw a / 2 ^ leafBit r.val % 2 ^ roundL r.val, Nat.mod_lt _ (by positivity)⟩
  wd r := Fin.ofNat _ (dgWord a r.val)

def decodeHMsg (a : BitVec 256) : Option (GoodDigest × Nat) :=
  if dgOK a then some (⟨dgPos a, dgChoice a⟩, dgGate a % HMSG_T) else none
def decodeHMsgTarget (target : Nat → Nat) (a : BitVec 256) : Option GoodDigest :=
  match decodeHMsg a with
  | some (gd, c) => if c = target gd.pos.lf3.val then some gd else none
  | none => none

/-! ### One-time words -/

def unrankWots (l r : Nat) : List Nat :=
  let x := splitFind (htW l) (htLeft l) (htRight l) (htV l) (htV l) 0 r
  let R := cntW (htW l) (htRight l) (htV l - x.1)
  unrankHalf (htW l) (htLeft l) x.1 (x.2 / R) ++ unrankHalf (htW l) (htRight l) (htV l - x.1) (x.2 % R)
def WotsOK (l : Nat) (v : List Nat) : Prop := v.length = htL l ∧ (∀ d ∈ v, d < htW l) ∧ v.sum = htV l
def startsOf (l : Nat) (v : List Nat) : Nat := v.count (htW l - 1)

namespace Fold
/-- Number of absorbing chains (`midout_1blk`): 3 chains fit in 1 SHA-256 block (`16 B` header + `3 × 16 B`). -/
abbrev foldK : Nat := 3
/-- Ordinary chains: `c < foldA l` (18 for `L = 21`, 19 for `L = 22`). Absorbing chains: `foldA l ≤ c < htL l`. -/
def foldA (l : Nat) : Nat := htL l - foldK
/-- Number of folded pairs: 9 (`L = 21`) or 10 (`L = 22`). -/
def foldM (l : Nat) : Nat := (foldA l + 1) / 2
/-- Middle-out pair order (`sorted(0..m-1, key=|p - (m-1)/2|)`):
`[4, 3, 5, 2, 6, 1, 7, 0, 8]` for `m = 9`, `[4, 5, 3, 6, 2, 7, 1, 8, 0, 9]` for `m = 10`. -/
def midOrder (m k : Nat) : Nat :=
  let c := (m - 1) / 2
  if m % 2 = 1 then
    if k % 2 = 1 then c - (k + 1) / 2 else c + k / 2
  else
    if k % 2 = 0 then c - k / 2 else c + (k + 1) / 2
/-- Inverse of `midOrder m`: verifier step index at which chain `foldA l + 2` absorbs pair `p`. -/
def midRank (m p : Nat) : Nat :=
  let c := (m - 1) / 2
  if m % 2 = 1 then
    if p < c then 2 * (c - p) - 1 else 2 * (p - c)
  else
    if p ≤ c then 2 * (c - p) else 2 * (p - c) - 1
theorem midOrder_lt {m k : Nat} (hk : k < m) : midOrder m k < m := by
  unfold midOrder; dsimp only; split_ifs <;> omega
theorem midRank_lt {m p : Nat} (hp : p < m) : midRank m p < m := by
  unfold midRank; dsimp only; split_ifs <;> omega
theorem midOrder_midRank {m p : Nat} (_hp : p < m) : midOrder m (midRank m p) = p := by
  unfold midOrder midRank; dsimp only
  by_cases hm : m % 2 = 1
  · rw [if_pos hm, if_pos hm]
    by_cases h : p < (m - 1) / 2
    · rw [if_pos h, if_pos (by omega)]; omega
    · rw [if_neg h, if_neg (by omega)]; omega
  · rw [if_neg hm, if_neg hm]
    by_cases h : p ≤ (m - 1) / 2
    · rw [if_pos h, if_pos (by omega)]; omega
    · rw [if_neg h, if_neg (by omega)]; omega
/-- Coverage predicate for the 3 absorbing digits `(d0, d1, d2)` over `m` pairs. -/
def foldCov (m d0 d1 d2 : Nat) : Prop :=
  ∀ p < m, p < d0 ∨ m - 1 - p < d1 ∨ midRank m p < d2
instance (m d0 d1 d2 : Nat) : Decidable (foldCov m d0 d1 d2) := by unfold foldCov; infer_instance
/-- **The rule of the folded leaf** (`midout_1blk`): every folded pair is absorbed by at least one of the 3 absorbing chains
(forward, reverse, or middle-out). The signer skips other words, the verifier rejects them. -/
def FoldOK (l : Nat) (ds : List Nat) : Prop :=
  ∀ p < foldM l, p < ds.getD (foldA l) 0 ∨ foldM l - 1 - p < ds.getD (foldA l + 1) 0 ∨ midRank (foldM l) p < ds.getD (foldA l + 2) 0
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
/-- Matched bits of path node `j` (from the bottom): none for the sibling of a nonce node (`j = 1`). -/
def layBits (l lf j : Nat) : Nat := if j ≤ 1 then 0 else mBit l (pathLen l lf - j)
/-- The same at height `k` of the few-time top. -/
def ftsBits (uLog k : Nat) : Nat := if k = 0 then 0 else mBit 4 (uLog - k)
/-- Path nodes in the stream: the few-time top, then the layers without the sibling leaf; layer 3 also without its top node. -/
def layLen (p : HTPos) (l : Nat) : Nat := pathLen l (p.leafAt l) - 1 - (if l = 3 then 1 else 0)
def laySlot (p : HTPos) : Nat → Nat
  | 0 => p.uLog
  | l + 1 => laySlot p l + layLen p l
def slotBits (p : HTPos) : List Nat :=
  (List.range p.uLog).map (ftsBits p.uLog) ++ (List.range 4).flatMap fun l => (List.range (layLen p l)).map fun j => layBits l (p.leafAt l) (j + 1)
/-- First bit of slot `j`. -/
def slotOff (p : HTPos) (j : Nat) : Nat := (((slotBits p).take j).map fun b => 120 - b).sum

/-- Few-time paths send 456, 572 or 688 bits. -/
theorem fts_sent : ∀ u ∈ [(4, 456), (5, 572), (6, 688)], ((List.range u.1).map fun k => 120 - ftsBits u.1 k).sum = u.2 := by decide

/-- The path node in slot `j`, whose sibling on the path is `cur`. -/
def sibAt (p : HTPos) (sg : ParsedSig) (j : Nat) (cur : Node) : Node :=
  let b := (slotBits p).getD j 0
  BitVec.ofNat 129 ((if h : j < N_MERKLE then sg.hi ⟨j, h⟩ else 0) * 2 ^ 120 + (sg.stream.extractLsb' (slotOff p j) (120 - b)).toNat * 2 ^ b + cur.toNat % 2 ^ b)
/-- **Unused stream bits are 0.** Without this check signatures could be changed. -/
def padOK (p : HTPos) (sg : ParsedSig) : Bool := decide (sg.stream.toNat < 2 ^ slotOff p N_MERKLE)
def streamOf (p : HTPos) (nodes : List Node) : BitVec STREAM_BITS :=
  BitVec.ofNat _ ((List.range N_MERKLE).map fun j => (nodes.getD j 0).toNat % 2 ^ 120 / 2 ^ (slotBits p).getD j 0 * 2 ^ slotOff p j).sum

/-- Number of omitted values of layer 3's top sibling tried at the root (`k_top = 3`). -/
abbrev K_TOP : Nat := 3
/-- Top sibling of layer 3 without its matched bits: remainder (with `log2(K_TOP)` omitted bits), and the part that the digest carries. -/
def authTopStrip (nd : Node) : Nat × Nat := (nd.toNat / 2 ^ mBit 3 1 / (K_TOP * HMSG_T), nd.toNat / 2 ^ mBit 3 1 % HMSG_T)
/-- Candidate sent bits for omitted value `b < K_TOP`; `topJoin` adds the matched ones. -/
def authTopJoin (rem carry b : Nat) : Option Nat :=
  let v := (K_TOP * rem + b) * HMSG_T + carry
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
   0, p.r.toNat / 2 ^ 89, p.guard.toNat / 2 ^ 121]
  ++ (List.range N_CHAINS).map (fun i => (p.chainLike (1 + i)).toNat / 2 ^ 121)
  ++ (List.finRange N_MERKLE).map p.hi

def encodeSig (p : ParsedSig) : Sig :=
  let small := FracCodec.encode smallRad (smallDigits p)
  ofBits (8 * S_BYTES) fun k =>
    if k < OFF_STREAM then (p.chainLike (k / 120)).getLsbD (k % 120)
    else if k < OFF_STREAM + STREAM_BITS then p.stream.getLsbD (k - OFF_STREAM)
    else if k < OFF_STREAM + STREAM_BITS + 5 then (p.chainLike (128 + (k - (OFF_STREAM + STREAM_BITS)))).getLsbD 120
    else if k < OFF_CARRY then p.r.getLsbD 88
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
    let bit (i : Nat) : Bool := if i < 128 then raw.getLsbD (OFF_MID + i) else raw.getLsbD (OFF_STREAM + STREAM_BITS + (i - 128))
    let chain (i : Nat) : Node := BitVec.ofNat 129 ((raw.extractLsb' (120 * i) 120).toNat + (if bit i then 2 ^ 120 else 0) + d (16 + i) * 2 ^ 121)
    some {
      r := BitVec.ofNat R_BITS ((raw.extractLsb' OFF_SALT 88).toNat + (if raw.getLsbD (OFF_STREAM + STREAM_BITS + 5) then 2 ^ 88 else 0) + d 15 * 2 ^ 89)
      ctr := fun l => d l.val
      nonce := fun t => d (4 + t.val)
      authTopRem := (raw.extractLsb' OFF_TOP 80).toNat + d 9 * 2 ^ 80
      auth0Rem := fun l => (raw.extractLsb' (OFF_CARRY + 104 * l.val) 104).toNat + d (10 + l.val) * 2 ^ 104
      guard := chain 0
      chains := fun i => chain (1 + i.val)
      hi := fun j => d (17 + N_CHAINS + j.val)
      stream := raw.extractLsb' OFF_STREAM STREAM_BITS }

end ShrincsGolfCandidate.S2769
