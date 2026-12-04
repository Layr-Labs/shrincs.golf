import ShrincsGolf
import ShrincsGolfCandidate.V1.Digits
import ShrincsGolfCandidate.V1.Requests

/-!
# V1 Functional Specification (`S = 4,602 B`, FORS+C `k = 8, a = 16, b = 16`)

Clean `OracleComp HashSpec` implementation of V1 (`v1Keygen`, `v1Sign`, `v1Verify`),
exact signature wire codec (`Sig ≃ Bytes 4602`), and deterministic correctness.
-/

namespace ShrincsGolfCandidate.V1.Spec

open ShrincsGolf OracleComp ShrincsGolfCandidate.V1.Digits ShrincsGolfCandidate.V1.Requests

/-- Structured representation of a 4,602-byte V1 FORS+C signature. -/
structure ForsTreeSig where
  skLeaf : Node
  auth   : Fin 16 → Node
  deriving DecidableEq

structure LayerSig where
  wots : Fin 22 → Node
  auth : Fin 8 → Node
  ctr  : BitVec 16
  deriving DecidableEq

structure Sig where
  rand   : Node
  fors   : Fin 8 → ForsTreeSig
  layers : Fin 5 → LayerSig
  deriving DecidableEq

/-! ### Exact 4,602-byte wire codec (bijection `Sig ≃ Bytes 4602`) -/

def nodeOfBytes (b : Bytes 4602) (byteOff : Nat) : Node :=
  (b.extractLsb' (8 * byteOff) 64, b.extractLsb' (8 * (byteOff + 8)) 64)

def ctrOfBytes (b : Bytes 4602) (layer : Fin 5) : BitVec 16 :=
  b.extractLsb' (8 * (4592 + 2 * layer.val)) 16

def decodeSig (b : Bytes 4602) : Sig where
  rand := nodeOfBytes b 0
  fors := fun k =>
    let base := 16 + 272 * k.val
    { skLeaf := nodeOfBytes b base
      auth := fun lvl => nodeOfBytes b (base + 16 + 16 * lvl.val) }
  layers := fun l =>
    let base := 2192 + 480 * l.val
    { wots := fun c => nodeOfBytes b (base + 16 * c.val)
      auth := fun lvl => nodeOfBytes b (base + 352 + 16 * lvl.val)
      ctr := ctrOfBytes b l }

/-- Node `nodeIdx` (`0..286`) of the 4592-byte node prefix of a signature. -/
def sigNode (s : Sig) (nodeIdx : Fin 287) : Node :=
  if nodeIdx.val = 0 then s.rand
  else if h1 : nodeIdx.val < 137 then
    let fIdx := nodeIdx.val - 1
    let k : Fin 8 := ⟨fIdx / 17, by omega⟩
    let j := fIdx % 17
    if j = 0 then (s.fors k).skLeaf
    else (s.fors k).auth ⟨j - 1, by omega⟩
  else
    let htIdx := nodeIdx.val - 137
    let l : Fin 5 := ⟨htIdx / 30, by omega⟩
    let j := htIdx % 30
    if hj : j < 22 then (s.layers l).wots ⟨j, hj⟩
    else (s.layers l).auth ⟨j - 22, by omega⟩

/-- Word `i` (`0..573`) of the 4592-byte node prefix of a signature. -/
def sigWord (s : Sig) (i : Fin 574) : BitVec 64 :=
  let node := sigNode s ⟨i.val / 2, by omega⟩
  if i.val % 2 = 1 then node.2 else node.1

def encodeSig (s : Sig) : Bytes 4602 :=
  let prefixNat : Nat := ∑ i : Fin 574, (sigWord s i).toNat * 2 ^ (64 * i.val)
  let ctrsNat : Nat := ∑ l : Fin 5, ((s.layers l).ctr).toNat * 2 ^ (16 * l.val)
  BitVec.ofNat (8 * 4602) (prefixNat + ctrsNat * 2 ^ (64 * 574))

/-! ### Oracle helper operations -/

def queryH (q : Query) : OracleComp HashSpec (BitVec 256) :=
  HashSpec.query q

def wotsChainM (layer leaf chain : Nat) (treeAddr : BitVec 64)
    (node : Node) (start : Nat) : Nat → OracleComp HashSpec Node
  | 0 => pure node
  | steps + 1 => do
    let ans ← queryH (reqWotsChain layer leaf chain start treeAddr node)
    wotsChainM layer leaf chain treeAddr (loNode ans) (start + 1) steps

/-- Pure deterministic version for a fixed `hash : Hash`. -/
def wotsChainF (h : Hash) (layer leaf chain : Nat) (treeAddr : BitVec 64)
    (node : Node) (start : Nat) : Nat → Node
  | 0 => node
  | steps + 1 =>
    let next := loNode (h (reqWotsChain layer leaf chain start treeAddr node))
    wotsChainF h layer leaf chain treeAddr next (start + 1) steps

theorem eval_wotsChainM (h : Hash) (layer leaf chain : Nat) (treeAddr : BitVec 64)
    (node : Node) (start steps : Nat) :
    evalWithAnswerFn h (wotsChainM layer leaf chain treeAddr node start steps) =
      wotsChainF h layer leaf chain treeAddr node start steps := by
  induction steps generalizing node start with
  | zero => simp [wotsChainM, wotsChainF]
  | succ steps ih =>
    simp only [wotsChainM, wotsChainF, queryH, evalWithAnswerFn_bind]
    exact ih _ _

theorem wotsChainF_add (h : Hash) (layer leaf chain : Nat) (treeAddr : BitVec 64)
    (node : Node) (start a b : Nat) :
    wotsChainF h layer leaf chain treeAddr
      (wotsChainF h layer leaf chain treeAddr node start a) (start + a) b =
    wotsChainF h layer leaf chain treeAddr node start (a + b) := by
  induction a generalizing node start with
  | zero => simp [wotsChainF]
  | succ a ih =>
    simp only [wotsChainF, Nat.succ_add]
    have heq : start + (a + 1) = (start + 1) + a := by omega
    rw [heq]
    exact ih _ (start + 1)

/-- Bottom-up Merkle tree fold on `2^height` leaves (represented as `Fin (2^height) → Node`),
matching the iterative loop in `keygen`, `sign`, and `verify`. -/
def merkleFoldM (combine : Nat → Nat → Node → Node → OracleComp HashSpec Node) :
    (height : Nat) → (lvl : Nat) → (Fin (2 ^ height) → Node) → OracleComp HashSpec Node
  | 0, _, nodes => pure (nodes ⟨0, by decide⟩)
  | height + 1, lvl, nodes => do
    let mut next : Fin (2 ^ height) → Node := fun _ => (0#64, 0#64)
    for j in (List.finRange (2 ^ height)) do
      let left := nodes ⟨2 * j.val, by have := j.isLt; simp [pow_succ]; omega⟩
      let right := nodes ⟨2 * j.val + 1, by have := j.isLt; simp [pow_succ]; omega⟩
      let p ← combine lvl j.val left right
      next := Function.update next j p
    merkleFoldM combine height (lvl + 1) next

/-- Pure Merkle tree root at height `height`, node index `idx`, starting from leaves. -/
def merkleNodeF (combine : Nat → Nat → Node → Node → Node)
    (leaves : Nat → Node) : (height : Nat) → (idx : Nat) → Node
  | 0, idx => leaves idx
  | height + 1, idx =>
    let l := merkleNodeF combine leaves height (2 * idx)
    let r := merkleNodeF combine leaves height (2 * idx + 1)
    combine (height + 1) idx l r

/-- Pure authentication path of length `height` for `leafIdx`. -/
def merkleAuthF (combine : Nat → Nat → Node → Node → Node)
    (leaves : Nat → Node) (height : Nat) (leafIdx : Nat) : Fin height → Node :=
  fun lvl => merkleNodeF combine leaves lvl.val ((leafIdx / 2 ^ lvl.val) ^^^ 1)

/-- Pure Merkle climb from leaf + authentication path. -/
def merkleClimbF (combine : Nat → Nat → Node → Node → Node)
    (leafIdx : Nat) (leafVal : Node) : (height : Nat) → (Fin height → Node) → Node
  | 0, _ => leafVal
  | height + 1, auth =>
    let cur := merkleClimbF combine leafIdx leafVal height (fun i => auth ⟨i.val, by omega⟩)
    let sib := auth ⟨height, by omega⟩
    let pos := leafIdx / 2 ^ height
    if pos % 2 = 0 then combine (height + 1) (pos / 2) cur sib
    else combine (height + 1) (pos / 2) sib cur

private theorem nat_xor_one_of_even {n : Nat} (h : n % 2 = 0) : n ^^^ 1 = n + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  cases i with
  | zero =>
    simp only [Nat.testBit_zero]
    have h1 : (n + 1) % 2 = 1 := by omega
    simp [h, h1]
  | succ i =>
    have h1 : (1 : Nat).testBit (i + 1) = false := by
      rw [Nat.testBit_succ]; simp
    have hn : (n + 1) / 2 = n / 2 := by omega
    rw [h1, Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ, hn]

private theorem nat_xor_one_of_odd {n : Nat} (h : n % 2 = 1) : n ^^^ 1 = n - 1 := by
  have hev : (n - 1) % 2 = 0 := by omega
  have h1 := nat_xor_one_of_even hev
  have h2 : n - 1 + 1 = n := by omega
  rw [h2] at h1
  calc n ^^^ 1 = ((n - 1) ^^^ 1) ^^^ 1 := by rw [h1]
    _ = (n - 1) ^^^ (1 ^^^ 1) := Nat.xor_assoc _ _ _
    _ = n - 1 := by simp

/-- Fundamental Merkle correctness theorem: climbing an honest authentication path
always recovers the exact tree root `merkleNodeF combine leaves height 0`. -/
theorem merkleClimbF_merkleAuthF (combine : Nat → Nat → Node → Node → Node)
    (leaves : Nat → Node) (height leafIdx : Nat) :
    merkleClimbF combine leafIdx (leaves leafIdx) height (merkleAuthF combine leaves height leafIdx) =
      merkleNodeF combine leaves height (leafIdx / 2 ^ height) := by
  induction height with
  | zero => simp [merkleClimbF, merkleNodeF]
  | succ height ih =>
    simp only [merkleClimbF, merkleAuthF]
    have hprev :
        merkleClimbF combine leafIdx (leaves leafIdx) height
          (fun i => merkleNodeF combine leaves i.val ((leafIdx / 2 ^ i.val) ^^^ 1)) =
        merkleNodeF combine leaves height (leafIdx / 2 ^ height) := ih
    rw [hprev]
    set pos := leafIdx / 2 ^ height
    have hdiv : leafIdx / 2 ^ (height + 1) = pos / 2 := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    rw [hdiv]
    simp only [merkleNodeF]
    by_cases heven : pos % 2 = 0
    · rw [if_pos heven]
      have h0 : 2 * (pos / 2) = pos := by omega
      have h1 : pos ^^^ 1 = pos + 1 := nat_xor_one_of_even heven
      rw [h0, h1]
    · rw [if_neg heven]
      have hodd : pos % 2 = 1 := by omega
      have h0 : 2 * (pos / 2) = pos ^^^ 1 := by
        have := nat_xor_one_of_odd hodd
        omega
      have h1 : (pos ^^^ 1) + 1 = pos := by
        have := nat_xor_one_of_odd hodd
        omega
      rw [h0, h1]

/-! ### Pure fixed-hash V1 specification (`v1KeygenF`, `v1SignF`, `v1VerifyF`) -/

def skSeed (sk : SecretKey) : Node := (sk.extractLsb' 0 64, sk.extractLsb' 64 64)
def skPrf (sk : SecretKey) : Node := (sk.extractLsb' 128 64, sk.extractLsb' 192 64)

def packNode (n : Node) : PublicKey :=
  BitVec.ofNat 128 (n.1.toNat + n.2.toNat * 2 ^ 64)

def unpackNode (pk : PublicKey) : Node :=
  (pk.extractLsb' 0 64, pk.extractLsb' 64 64)

def wotsSecretF (h : Hash) (sk : SecretKey) (layer : Nat) (treeAddr : BitVec 64)
    (leaf : Nat) (c : Fin 22) : Node :=
  let out := h (reqPrfSecret 0 layer (leaf * 16 + c.val / 2) treeAddr (skSeed sk))
  if c.val % 2 = 0 then loNode out else hiNode out

def wotsLeafPkF (h : Hash) (sk : SecretKey) (layer : Nat) (treeAddr : BitVec 64) (leaf : Nat) : Node :=
  let ends : Fin 22 → Node := fun c =>
    wotsChainF h layer leaf c.val treeAddr (wotsSecretF h sk layer treeAddr leaf c) 0 (digitMax c)
  loNode (h (reqWotsCompress layer leaf treeAddr ends))

def xmssCombineF (h : Hash) (layer : Nat) (treeAddr : BitVec 64) (height idx : Nat) (l r : Node) : Node :=
  loNode (h (reqXmssNode layer height idx treeAddr l r))

def xmssRootF (h : Hash) (sk : SecretKey) (layer : Nat) (treeAddr : BitVec 64) : Node :=
  merkleNodeF (xmssCombineF h layer treeAddr) (wotsLeafPkF h sk layer treeAddr) 8 0

def forsSecretF (h : Hash) (sk : SecretKey) (treeIdx : BitVec 64) (k : Fin 8) (leafIdx : Nat) : Node :=
  let out := h (reqPrfSecret 1 k.val (leafIdx / 2) treeIdx (skSeed sk))
  if leafIdx % 2 = 0 then loNode out else hiNode out

def forsLeafPkF (h : Hash) (sk : SecretKey) (treeIdx : BitVec 64) (k : Fin 8) (leafIdx : Nat) : Node :=
  loNode (h (reqForsLeaf k.val leafIdx treeIdx (forsSecretF h sk treeIdx k leafIdx)))

def forsCombineF (h : Hash) (treeIdx : BitVec 64) (k : Fin 8) (height idx : Nat) (l r : Node) : Node :=
  loNode (h (reqForsNode k.val height idx treeIdx l r))

def forsRootF (h : Hash) (sk : SecretKey) (treeIdx : BitVec 64) : Node :=
  let roots : Fin 8 → Node := fun k =>
    merkleNodeF (forsCombineF h treeIdx k) (forsLeafPkF h sk treeIdx k) 16 0
  loNode (h (reqForsCompress treeIdx roots))

/-- Structural fuel-based grind loop: scans `ctr, ctr+1, ..., ctr+fuel-1`. -/
def grindCtrAux (h : Hash) (layer leaf : Nat) (treeAddr : BitVec 64) (childRoot : Node) :
    Nat → Nat → Option (BitVec 16 × Node)
  | _, 0 => none
  | ctr, fuel + 1 =>
    let d := loNode (h (reqWotsGrind layer leaf ctr treeAddr childRoot))
    if digitSum d.1 d.2 = TARGET_SUM then some (BitVec.ofNat 16 ctr, d)
    else grindCtrAux h layer leaf treeAddr childRoot (ctr + 1) fuel

/-- Find minimal `ctr < 65536` with `digitSum = 663` on `WOTS_GRIND`. -/
def grindCtrF (h : Hash) (layer leaf : Nat) (treeAddr : BitVec 64) (childRoot : Node) :
    Option (BitVec 16 × Node) :=
  grindCtrAux h layer leaf treeAddr childRoot 0 65536

/-- 16-bit FORS+C proof-of-work field in bits `192..207` of `H_MSG`. -/
def powField (dig : BitVec 256) : BitVec 16 :=
  dig.extractLsb' 192 16

/-- Maximum `H_MSG` randomizer-grinding attempts (`272 * 65536 = 17,825,792`). -/
def HMSG_GRIND_MAX : Nat := 272 * 65536

/-- Randomizer candidate `R_c = (rand0.1 XOR c, rand0.2)`. -/
def randStep (rand0 : Node) (ctr : Nat) : Node :=
  (rand0.1 ^^^ BitVec.ofNat 64 ctr, rand0.2)

/-- Structural fuel-based `H_MSG` grind loop: scans `ctr, ctr+1, ..., ctr+fuel-1`. -/
def grindHMsgAux (h : Hash) (rand0 : Node) (msg : Message) :
    Nat → Nat → Option (Nat × Node × BitVec 256)
  | _, 0 => none
  | ctr, fuel + 1 =>
    let r := randStep rand0 ctr
    let dig := h (reqHMsg r msg)
    if powField dig = 0#16 then some (ctr, r, dig)
    else grindHMsgAux h rand0 msg (ctr + 1) fuel

/-- Find minimal `ctr < HMSG_GRIND_MAX` with `powField (h (reqHMsg (randStep rand0 ctr) msg)) = 0#16`. -/
def grindHMsgF (h : Hash) (rand0 : Node) (msg : Message) : Option (Nat × Node × BitVec 256) :=
  grindHMsgAux h rand0 msg 0 HMSG_GRIND_MAX

/-- Parse `(treeIdx, forsIdxs)` from the 256-bit answer of `H_MSG`. -/
def parseDigest (dig : BitVec 256) : BitVec 64 × (Fin 8 → Nat) :=
  let treeIdx := BitVec.ofNat 64 (dig.extractLsb' 0 40).toNat
  let forsIdxs : Fin 8 → Nat := fun k => (dig.extractLsb' (64 + 16 * k.val) 16).toNat
  (treeIdx, forsIdxs)

def v1KeygenF (h : Hash) (sk : SecretKey) : PublicKey :=
  packNode (xmssRootF h sk 4 0#64)

def v1SignStructF (h : Hash) (sk : SecretKey) (msg : Message) : Option Sig := do
  let rand0 := loNode (h (reqPrfMsg (skPrf sk) msg))
  let (_, rand, dig) ← grindHMsgF h rand0 msg
  let (treeIdx, forsIdxs) := parseDigest dig
  let forsSig : Fin 8 → ForsTreeSig := fun k =>
    let idx := forsIdxs k
    { skLeaf := forsSecretF h sk treeIdx k idx
      auth := merkleAuthF (forsCombineF h treeIdx k) (forsLeafPkF h sk treeIdx k) 16 idx }
  let r0 := forsRootF h sk treeIdx
  let layerTree : Fin 5 → BitVec 64 := fun l => treeIdx >>> (8 * (l.val + 1))
  let layerLeaf : Fin 5 → Nat := fun l => ((treeIdx >>> (8 * l.val)) &&& 255#64).toNat
  let childOf : Fin 5 → Node := fun l =>
    if l.val = 0 then r0 else xmssRootF h sk (l.val - 1) (treeIdx >>> (8 * l.val))
  let g0 ← grindCtrF h 0 (layerLeaf 0) (layerTree 0) (childOf 0)
  let g1 ← grindCtrF h 1 (layerLeaf 1) (layerTree 1) (childOf 1)
  let g2 ← grindCtrF h 2 (layerLeaf 2) (layerTree 2) (childOf 2)
  let g3 ← grindCtrF h 3 (layerLeaf 3) (layerTree 3) (childOf 3)
  let g4 ← grindCtrF h 4 (layerLeaf 4) (layerTree 4) (childOf 4)
  let grinds : Fin 5 → BitVec 16 × Node := ![g0, g1, g2, g3, g4]
  let layers : Fin 5 → LayerSig := fun l =>
    let leaf := layerLeaf l
    let taddr := layerTree l
    let (ctr, d) := grinds l
    { wots := fun c =>
        wotsChainF h l.val leaf c.val taddr (wotsSecretF h sk l.val taddr leaf c) 0 (extractDigit d.1 d.2 c)
      auth := merkleAuthF (xmssCombineF h l.val taddr) (wotsLeafPkF h sk l.val taddr) 8 leaf
      ctr := ctr }
  return { rand := rand, fors := forsSig, layers := layers }

def verifyLayerStepF (h : Hash) (s : Sig) (l : Fin 5) (curTree : BitVec 64) (curRoot : Node) :
    Option (BitVec 64 × Node) :=
  let leaf := (curTree &&& 255#64).toNat
  let taddr := curTree >>> 8
  let ls := s.layers l
  let d := loNode (h (reqWotsGrind l.val leaf ls.ctr.toNat taddr curRoot))
  if digitSum d.1 d.2 = TARGET_SUM then
    let ends : Fin 22 → Node := fun c =>
      let dc := extractDigit d.1 d.2 c
      wotsChainF h l.val leaf c.val taddr (ls.wots c) dc (digitMax c - dc)
    let leafPk := loNode (h (reqWotsCompress l.val leaf taddr ends))
    some (taddr, merkleClimbF (xmssCombineF h l.val taddr) leaf leafPk 8 ls.auth)
  else none

def verifyAllLayersF (h : Hash) (s : Sig) (treeIdx : BitVec 64) (r0 : Node) : Option Node :=
  match verifyLayerStepF h s 0 treeIdx r0 with
  | none => none
  | some (t1, r1) =>
  match verifyLayerStepF h s 1 t1 r1 with
  | none => none
  | some (t2, r2) =>
  match verifyLayerStepF h s 2 t2 r2 with
  | none => none
  | some (t3, r3) =>
  match verifyLayerStepF h s 3 t3 r3 with
  | none => none
  | some (t4, r4) =>
  match verifyLayerStepF h s 4 t4 r4 with
  | none => none
  | some (_, r5) => some r5

def v1VerifyStructF (h : Hash) (msg : Message) (pk : PublicKey) (s : Sig) : Bool :=
  let dig := h (reqHMsg s.rand msg)
  if powField dig ≠ 0#16 then false
  else
    let (treeIdx, forsIdxs) := parseDigest dig
    let forsRoots : Fin 8 → Node := fun k =>
      let idx := forsIdxs k
      let leafPk := loNode (h (reqForsLeaf k.val idx treeIdx (s.fors k).skLeaf))
      merkleClimbF (forsCombineF h treeIdx k) idx leafPk 16 (s.fors k).auth
    let r0 := loNode (h (reqForsCompress treeIdx forsRoots))
    match verifyAllLayersF h s treeIdx r0 with
    | some root => root = unpackNode pk
    | none => false

/-! ### Codec roundtrips (`packNode`/`unpackNode`, `encodeSig`/`decodeSig`) -/

theorem unpackNode_packNode (n : Node) : unpackNode (packNode n) = n := by
  have h1 : unpackWord (m := 2) (packWords 2 ![n.1, n.2]) ⟨0, by decide⟩ = n.1 := by
    simpa using unpackWord_packWords (m := 2) ![n.1, n.2] ⟨0, by decide⟩
  have h2 : unpackWord (m := 2) (packWords 2 ![n.1, n.2]) ⟨1, by decide⟩ = n.2 := by
    simpa using unpackWord_packWords (m := 2) ![n.1, n.2] ⟨1, by decide⟩
  have hpw : packWords 2 ![n.1, n.2] = packNode n := by
    simp [packWords, packNode, Fin.sum_univ_two]
  rw [hpw] at h1 h2
  exact Prod.ext (by simpa [unpackNode, unpackWord] using h1)
    (by simpa [unpackNode, unpackWord] using h2)

theorem packNode_unpackNode (pk : PublicKey) : packNode (unpackNode pk) = pk := by
  apply BitVec.eq_of_toNat_eq
  simp only [packNode, unpackNode, BitVec.toNat_ofNat, BitVec.extractLsb'_toNat]
  rw [Nat.shiftRight_zero, Nat.shiftRight_eq_div_pow]
  have hdiv : pk.toNat / 2 ^ 64 < 2 ^ 64 := by
    have := pk.isLt
    omega
  rw [Nat.mod_eq_of_lt hdiv]
  have hrec : pk.toNat % 2 ^ 64 + (pk.toNat / 2 ^ 64) * 2 ^ 64 = pk.toNat := by
    have := Nat.div_add_mod pk.toNat (2 ^ 64)
    omega
  rw [hrec, Nat.mod_eq_of_lt pk.isLt]

private theorem sum_limbs_lt (w m : Nat) (f : Fin m → BitVec w) :
    (∑ i : Fin m, (f i).toNat * 2 ^ (w * i.val)) < 2 ^ (w * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i => f i.castSucc)
    have h2 : (f (Fin.last m)).toNat + 1 ≤ 2 ^ w := (f (Fin.last m)).isLt
    have hpow : 2 ^ (w * (m + 1)) = 2 ^ w * 2 ^ (w * m) := by
      rw [← pow_add]; congr 1; ring
    rw [hpow]
    calc (∑ i : Fin m, (f i.castSucc).toNat * 2 ^ (w * i.val)) +
          (f (Fin.last m)).toNat * 2 ^ (w * m)
        < 2 ^ (w * m) + (f (Fin.last m)).toNat * 2 ^ (w * m) := Nat.add_lt_add_right h1 _
      _ = ((f (Fin.last m)).toNat + 1) * 2 ^ (w * m) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * m) := Nat.mul_le_mul_right _ h2

private theorem extract_limb_sum (w m : Nat) (f : Fin m → BitVec w) (j : Fin m) :
    ((∑ i : Fin m, (f i).toNat * 2 ^ (w * i.val)) / 2 ^ (w * j.val)) % 2 ^ w = (f j).toNat := by
  have hsplit :
      (∑ i : Fin m, (f i).toNat * 2 ^ (w * i.val)) =
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)) +
      (f j).toNat * 2 ^ (w * j.val) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val), (f i).toNat * 2 ^ (w * i.val)) := by
    have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin m => i.val < j.val)) {j} := by
      simp [Finset.disjoint_singleton_right]
    have hdisj2 : Disjoint ((Finset.univ.filter (fun i : Fin m => i.val < j.val)) ∪ {j})
        (Finset.univ.filter (fun i : Fin m => j.val < i.val)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at hx1 hx2
      rcases hx1 with hlt' | rfl <;> omega
    have hunion :
        ((Finset.univ.filter (fun i : Fin m => i.val < j.val)) ∪ {j}) ∪
        (Finset.univ.filter (fun i : Fin m => j.val < i.val)) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, iff_true]
      rcases lt_trichotomy x.val j.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
  have hlow :
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)) <
      2 ^ (w * j.val) := by
    have hbij :
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)) =
        ∑ i : Fin j.val, (f ⟨i.val, by omega⟩).toNat * 2 ^ (w * i.val) := by
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (fun x : Fin j.val => x.val) h)
      · intro i _
        exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
      · intro _ _; rfl
    rw [hbij]
    exact sum_limbs_lt w j.val (fun i => f ⟨i.val, by omega⟩)
  have hhigh :
      ∃ q, (∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val), (f i).toNat * 2 ^ (w * i.val)) =
        q * 2 ^ (w * (j.val + 1)) := by
    refine ⟨∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val),
      (f i).toNat * 2 ^ (w * (i.val - (j.val + 1))), ?_⟩
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : j.val + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [mul_assoc, ← pow_add]
    congr 2
    have : w * (i.val - (j.val + 1)) + w * (j.val + 1) = w * ((i.val - (j.val + 1)) + (j.val + 1)) := by
      ring
    rw [this, Nat.sub_add_cancel hij]
  obtain ⟨q, hq⟩ := hhigh
  rw [hsplit, hq]
  set lo := ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < j.val), (f i).toNat * 2 ^ (w * i.val)
  have hpow1 : 2 ^ (w * (j.val + 1)) = 2 ^ w * 2 ^ (w * j.val) := by
    rw [← pow_add]; congr 1; ring
  rw [hpow1]
  have hrew : lo + (f j).toNat * 2 ^ (w * j.val) + q * (2 ^ w * 2 ^ (w * j.val)) =
      lo + ((f j).toNat + q * 2 ^ w) * 2 ^ (w * j.val) := by ring
  rw [hrew, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hlow, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (f j).isLt]

private theorem concat_lt {a b P C : Nat} (hP : P < 2 ^ a) (hC : C < 2 ^ b) :
    P + C * 2 ^ a < 2 ^ (a + b) := by
  rw [pow_add, mul_comm (2 ^ a)]
  have hle : C + 1 ≤ 2 ^ b := hC
  calc P + C * 2 ^ a < 2 ^ a + C * 2 ^ a := Nat.add_lt_add_right hP _
    _ = (C + 1) * 2 ^ a := by ring
    _ ≤ 2 ^ b * 2 ^ a := Nat.mul_le_mul_right _ hle

private theorem concat_low_extract {w m b P C : Nat} (j : Fin m)
    (hP : P < 2 ^ (w * m)) (hC : C < 2 ^ b) :
    ((P + C * 2 ^ (w * m)) % 2 ^ (w * m + b) / 2 ^ (w * j.val)) % 2 ^ w =
      (P / 2 ^ (w * j.val)) % 2 ^ w := by
  rw [Nat.mod_eq_of_lt (concat_lt hP hC)]
  have hsplit : 2 ^ (w * m) = (2 ^ (w * (m - (j.val + 1))) * 2 ^ w) * 2 ^ (w * j.val) := by
    rw [← pow_add, ← pow_add]
    congr 1
    have hj : j.val + 1 ≤ m := j.isLt
    have : w * (m - (j.val + 1)) + w + w * j.val = w * (m - (j.val + 1) + (j.val + 1)) := by ring
    rw [this, Nat.sub_add_cancel hj]
  rw [hsplit, ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
    ← mul_assoc, Nat.add_mul_mod_self_right]

private theorem concat_high_extract {a b w P C : Nat} (k : Nat)
    (hP : P < 2 ^ a) (hC : C < 2 ^ b) :
    ((P + C * 2 ^ a) % 2 ^ (a + b) / 2 ^ (a + k)) % 2 ^ w = (C / 2 ^ k) % 2 ^ w := by
  rw [Nat.mod_eq_of_lt (concat_lt hP hC), pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hP, Nat.zero_add]

private theorem bitvec_extract_low {N w m b P C : Nat} (j : Fin m)
    (hN : N = w * m + b) (hP : P < 2 ^ (w * m)) (hC : C < 2 ^ b) :
    ((BitVec.ofNat N (P + C * 2 ^ (w * m))).extractLsb' (w * j.val) w).toNat =
      (P / 2 ^ (w * j.val)) % 2 ^ w := by
  subst hN
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  exact concat_low_extract j hP hC

private theorem bitvec_extract_high {N a b w P C : Nat} (k : Nat)
    (hN : N = a + b) (hP : P < 2 ^ a) (hC : C < 2 ^ b) :
    ((BitVec.ofNat N (P + C * 2 ^ a)).extractLsb' (a + k) w).toNat =
      (C / 2 ^ k) % 2 ^ w := by
  subst hN
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  exact concat_high_extract k hP hC

theorem extract_encodeSig_word (s : Sig) (j : Fin 574) :
    (encodeSig s).extractLsb' (64 * j.val) 64 = sigWord s j := by
  apply BitVec.eq_of_toNat_eq
  unfold encodeSig
  dsimp only
  rw [bitvec_extract_low (w := 64) (m := 574) (b := 16 * 5) j (by decide)
    (sum_limbs_lt 64 574 (sigWord s))
    (sum_limbs_lt 16 5 (fun l => (s.layers l).ctr))]
  exact extract_limb_sum 64 574 (sigWord s) j

theorem extract_encodeSig_ctr (s : Sig) (l : Fin 5) :
    ctrOfBytes (encodeSig s) l = (s.layers l).ctr := by
  apply BitVec.eq_of_toNat_eq
  unfold ctrOfBytes encodeSig
  dsimp only
  have h3 : 8 * (4592 + 2 * l.val) = 64 * 574 + 16 * l.val := by omega
  rw [h3]
  rw [bitvec_extract_high (a := 64 * 574) (b := 16 * 5) (w := 16) (16 * l.val) (by decide)
    (sum_limbs_lt 64 574 (sigWord s))
    (sum_limbs_lt 16 5 (fun j => (s.layers j).ctr))]
  exact extract_limb_sum 16 5 (fun j => (s.layers j).ctr) l

theorem nodeOfBytes_encodeSig (s : Sig) (nodeIdx : Nat) (hn : nodeIdx < 287) :
    nodeOfBytes (encodeSig s) (16 * nodeIdx) = sigNode s ⟨nodeIdx, hn⟩ := by
  have h0 := extract_encodeSig_word s ⟨2 * nodeIdx, by omega⟩
  have h1 := extract_encodeSig_word s ⟨2 * nodeIdx + 1, by omega⟩
  have e0 : 64 * (2 * nodeIdx) = 8 * (16 * nodeIdx) := by omega
  have e1 : 64 * (2 * nodeIdx + 1) = 8 * (16 * nodeIdx + 8) := by omega
  rw [e0] at h0
  rw [e1] at h1
  have hdiv0 : (2 * nodeIdx) / 2 = nodeIdx := by omega
  have hdiv1 : (2 * nodeIdx + 1) / 2 = nodeIdx := by omega
  have hm0 : ¬ ((2 * nodeIdx) % 2 = 1) := by omega
  have hm1 : (2 * nodeIdx + 1) % 2 = 1 := by omega
  have hfin0 : (⟨(2 * nodeIdx) / 2, by omega⟩ : Fin 287) = ⟨nodeIdx, hn⟩ := Fin.ext hdiv0
  have hfin1 : (⟨(2 * nodeIdx + 1) / 2, by omega⟩ : Fin 287) = ⟨nodeIdx, hn⟩ := Fin.ext hdiv1
  apply Prod.ext
  · change (encodeSig s).extractLsb' (8 * (16 * nodeIdx)) 64 = (sigNode s ⟨nodeIdx, hn⟩).1
    rw [h0]
    simp only [sigWord, hfin0, hm0, ↓reduceIte]
  · change (encodeSig s).extractLsb' (8 * (16 * nodeIdx + 8)) 64 = (sigNode s ⟨nodeIdx, hn⟩).2
    rw [h1]
    simp only [sigWord, hfin1, hm1, ↓reduceIte]

theorem decodeSig_encodeSig (s : Sig) : decodeSig (encodeSig s) = s := by
  cases s with
  | mk rand fors layers =>
    simp only [decodeSig, Sig.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · have h := nodeOfBytes_encodeSig ⟨rand, fors, layers⟩ 0 (by decide)
      rw [show (0 : Nat) = 16 * 0 from rfl, h]
      simp [sigNode]
    · funext k
      have hk : k.val < 8 := k.isLt
      cases hfk : fors k with
      | mk skLeaf auth =>
        simp only [ForsTreeSig.mk.injEq]
        refine ⟨?_, ?_⟩
        · have h := nodeOfBytes_encodeSig ⟨rand, fors, layers⟩ (1 + 17 * k.val) (by omega)
          have heq : 16 * (1 + 17 * k.val) = 16 + 272 * k.val := by omega
          rw [heq] at h; rw [h]
          have hne0 : 1 + 17 * k.val ≠ 0 := by omega
          have hlt : 1 + 17 * k.val < 137 := by omega
          have hsub : 1 + 17 * k.val - 1 = 17 * k.val := by omega
          have hq : (17 * k.val) / 17 = k.val := by omega
          have hr : (17 * k.val) % 17 = 0 := by omega
          simp only [sigNode, hne0, hlt, hsub, hq, hr, ↓reduceIte, ↓reduceDIte, Fin.eta, hfk]
        · funext lvl
          have hlvl : lvl.val < 16 := lvl.isLt
          have h := nodeOfBytes_encodeSig ⟨rand, fors, layers⟩ (2 + 17 * k.val + lvl.val) (by omega)
          have heq : 16 * (2 + 17 * k.val + lvl.val) = 16 + 272 * k.val + 16 + 16 * lvl.val := by omega
          rw [heq] at h; rw [h]
          have hne0 : 2 + 17 * k.val + lvl.val ≠ 0 := by omega
          have hlt : 2 + 17 * k.val + lvl.val < 137 := by omega
          have hsub : 2 + 17 * k.val + lvl.val - 1 = 17 * k.val + (lvl.val + 1) := by omega
          have hq : (17 * k.val + (lvl.val + 1)) / 17 = k.val := by omega
          have hr : (17 * k.val + (lvl.val + 1)) % 17 = lvl.val + 1 := by omega
          have hne : lvl.val + 1 ≠ 0 := by omega
          have hsub1 : lvl.val + 1 - 1 = lvl.val := by omega
          simp only [sigNode, hne0, hlt, hsub, hq, hr, hne, hsub1, ↓reduceIte, ↓reduceDIte, Fin.eta, hfk]
    · funext l
      have hl : l.val < 5 := l.isLt
      cases hll : layers l with
      | mk wots auth ctr =>
        simp only [LayerSig.mk.injEq]
        refine ⟨?_, ?_, ?_⟩
        · funext c
          have hc : c.val < 22 := c.isLt
          have h := nodeOfBytes_encodeSig ⟨rand, fors, layers⟩ (137 + 30 * l.val + c.val) (by omega)
          have heq : 16 * (137 + 30 * l.val + c.val) = 2192 + 480 * l.val + 16 * c.val := by omega
          rw [heq] at h; rw [h]
          have hne0 : 137 + 30 * l.val + c.val ≠ 0 := by omega
          have hge : ¬ (137 + 30 * l.val + c.val < 137) := by omega
          have hj : (137 + 30 * l.val + c.val - 137) % 30 < 22 := by omega
          have hl' : (⟨(137 + 30 * l.val + c.val - 137) / 30, by omega⟩ : Fin 5) = l := Fin.ext (by dsimp; omega)
          have hc' : (⟨(137 + 30 * l.val + c.val - 137) % 30, hj⟩ : Fin 22) = c := Fin.ext (by dsimp; omega)
          unfold sigNode; dsimp only
          rw [if_neg hne0, dif_neg hge, dif_pos hj, hl', hc', hll]
        · funext lvl
          have hlvl : lvl.val < 8 := lvl.isLt
          have h := nodeOfBytes_encodeSig ⟨rand, fors, layers⟩ (159 + 30 * l.val + lvl.val) (by omega)
          have heq : 16 * (159 + 30 * l.val + lvl.val) = 2192 + 480 * l.val + 352 + 16 * lvl.val := by omega
          rw [heq] at h; rw [h]
          have hne0 : 159 + 30 * l.val + lvl.val ≠ 0 := by omega
          have hge : ¬ (159 + 30 * l.val + lvl.val < 137) := by omega
          have hj : ¬ ((159 + 30 * l.val + lvl.val - 137) % 30 < 22) := by omega
          have hl' : (⟨(159 + 30 * l.val + lvl.val - 137) / 30, by omega⟩ : Fin 5) = l := Fin.ext (by dsimp; omega)
          have hlvl' : (⟨(159 + 30 * l.val + lvl.val - 137) % 30 - 22, by omega⟩ : Fin 8) = lvl := Fin.ext (by dsimp; omega)
          unfold sigNode; dsimp only
          rw [if_neg hne0, dif_neg hge, dif_neg hj, hl', hlvl', hll]
        · have h := extract_encodeSig_ctr ⟨rand, fors, layers⟩ l
          rw [h]
          dsimp only
          rw [hll]

theorem encodeSig_injective {s₁ s₂ : Sig} (h : encodeSig s₁ = encodeSig s₂) : s₁ = s₂ := by
  have := congrArg decodeSig h
  simpa only [decodeSig_encodeSig] using this

/-! ### Grind specification & Deterministic Correctness -/

theorem grindCtrAux_spec (h : Hash) (layer leaf : Nat) (treeAddr : BitVec 64) (childRoot : Node) :
    ∀ (fuel start : Nat) (ctr : BitVec 16) (d : Node),
      start + fuel ≤ 65536 →
      grindCtrAux h layer leaf treeAddr childRoot start fuel = some (ctr, d) →
      start ≤ ctr.toNat ∧ ctr.toNat < start + fuel ∧
      loNode (h (reqWotsGrind layer leaf ctr.toNat treeAddr childRoot)) = d ∧
      digitSum d.1 d.2 = TARGET_SUM ∧
      ∀ c, start ≤ c → c < ctr.toNat →
        digitSum (loNode (h (reqWotsGrind layer leaf c treeAddr childRoot))).1
          (loNode (h (reqWotsGrind layer leaf c treeAddr childRoot))).2 ≠ TARGET_SUM := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hgo; cases hgo
  | succ fuel ih =>
    intro start ctr d hbd hgo
    simp only [grindCtrAux] at hgo
    set d0 := loNode (h (reqWotsGrind layer leaf start treeAddr childRoot))
    by_cases hsum : digitSum d0.1 d0.2 = TARGET_SUM
    · rw [if_pos hsum] at hgo
      simp only [Option.some.injEq, Prod.mk.injEq] at hgo
      rcases hgo with ⟨rfl, rfl⟩
      have hlt : start < 65536 := by omega
      have htn : (BitVec.ofNat 16 start).toNat = start := by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      refine ⟨by omega, by omega, ?_, hsum, fun c h1 h2 => by omega⟩
      rw [htn]
    · rw [if_neg hsum] at hgo
      obtain ⟨hge, hlt, hd, hds, hmin⟩ := ih (start + 1) ctr d (by omega) hgo
      refine ⟨by omega, by omega, hd, hds, fun c hc1 hc2 => ?_⟩
      by_cases heq : c = start
      · subst heq; exact hsum
      · exact hmin c (by omega) hc2

theorem grindCtrF_spec {h : Hash} {layer leaf : Nat} {treeAddr : BitVec 64} {childRoot : Node}
    {ctr : BitVec 16} {d : Node}
    (hg : grindCtrF h layer leaf treeAddr childRoot = some (ctr, d)) :
    loNode (h (reqWotsGrind layer leaf ctr.toNat treeAddr childRoot)) = d ∧
    digitSum d.1 d.2 = TARGET_SUM ∧
    ∀ c < ctr.toNat,
      digitSum (loNode (h (reqWotsGrind layer leaf c treeAddr childRoot))).1
        (loNode (h (reqWotsGrind layer leaf c treeAddr childRoot))).2 ≠ TARGET_SUM := by
  obtain ⟨_, _, hd, hds, hmin⟩ := grindCtrAux_spec h layer leaf treeAddr childRoot 65536 0 ctr d (by omega) hg
  exact ⟨hd, hds, fun c hc => hmin c (Nat.zero_le _) hc⟩

theorem grindCtrAux_none_iff (h : Hash) (layer leaf : Nat) (treeAddr : BitVec 64) (childRoot : Node) :
    ∀ (fuel start : Nat),
      grindCtrAux h layer leaf treeAddr childRoot start fuel = none ↔
      ∀ c, start ≤ c → c < start + fuel →
        digitSum (loNode (h (reqWotsGrind layer leaf c treeAddr childRoot))).1
          (loNode (h (reqWotsGrind layer leaf c treeAddr childRoot))).2 ≠ TARGET_SUM := by
  intro fuel
  induction fuel with
  | zero =>
    intro start
    simp only [grindCtrAux, true_iff]
    intro c h1 h2; omega
  | succ fuel ih =>
    intro start
    simp only [grindCtrAux]
    set d0 := loNode (h (reqWotsGrind layer leaf start treeAddr childRoot))
    by_cases hsum : digitSum d0.1 d0.2 = TARGET_SUM
    · rw [if_pos hsum]
      constructor
      · intro h'; cases h'
      · intro hall; exact absurd hsum (hall start le_rfl (by omega))
    · rw [if_neg hsum, ih (start + 1)]
      constructor
      · intro hall c hc1 hc2
        by_cases heq : c = start
        · subst heq; exact hsum
        · exact hall c (by omega) (by omega)
      · intro hall c hc1 hc2
        exact hall c (by omega) (by omega)

theorem grindCtrF_none_iff (h : Hash) (layer leaf : Nat) (treeAddr : BitVec 64) (childRoot : Node) :
    grindCtrF h layer leaf treeAddr childRoot = none ↔
    ∀ c < 65536,
      digitSum (loNode (h (reqWotsGrind layer leaf c treeAddr childRoot))).1
        (loNode (h (reqWotsGrind layer leaf c treeAddr childRoot))).2 ≠ TARGET_SUM := by
  simpa [grindCtrF] using grindCtrAux_none_iff h layer leaf treeAddr childRoot 65536 0

/-- Exact number of `WOTS_GRIND` compressions attempted by `grindCtrF` (`1..65536`). -/
def grindStepsF (h : Hash) (layer leaf : Nat) (treeAddr : BitVec 64) (childRoot : Node) : Nat :=
  match grindCtrF h layer leaf treeAddr childRoot with
  | some (ctr, _) => ctr.toNat + 1
  | none => 65536

theorem grindHMsgAux_spec (h : Hash) (rand0 : Node) (msg : Message) :
    ∀ (fuel start ctr : Nat) (r : Node) (dig : BitVec 256),
      grindHMsgAux h rand0 msg start fuel = some (ctr, r, dig) →
      start ≤ ctr ∧ ctr < start + fuel ∧
      r = randStep rand0 ctr ∧
      dig = h (reqHMsg r msg) ∧
      powField dig = 0#16 ∧
      ∀ c, start ≤ c → c < ctr → powField (h (reqHMsg (randStep rand0 c) msg)) ≠ 0#16 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hg; simp [grindHMsgAux] at hg
  | succ fuel ih =>
    intro start ctr r dig hg
    simp only [grindHMsgAux] at hg
    set r0 := randStep rand0 start
    set d0 := h (reqHMsg r0 msg)
    by_cases hp : powField d0 = 0#16
    · rw [if_pos hp] at hg
      have h' := Option.some.inj hg
      rcases Prod.mk.inj h' with ⟨rfl, h''⟩
      rcases Prod.mk.inj h'' with ⟨rfl, rfl⟩
      exact ⟨le_rfl, by omega, rfl, rfl, hp, fun c h1 h2 => by omega⟩
    · rw [if_neg hp] at hg
      obtain ⟨h1, h2, hr, hdig, hpow, hmin⟩ := ih (start + 1) ctr r dig hg
      refine ⟨by omega, by omega, hr, hdig, hpow, fun c hc1 hc2 => ?_⟩
      by_cases heq : c = start
      · subst heq; exact hp
      · exact hmin c (by omega) hc2

theorem grindHMsgF_spec (h : Hash) (rand0 : Node) (msg : Message) (ctr : Nat) (r : Node) (dig : BitVec 256)
    (hg : grindHMsgF h rand0 msg = some (ctr, r, dig)) :
    ctr < HMSG_GRIND_MAX ∧ r = randStep rand0 ctr ∧ dig = h (reqHMsg r msg) ∧ powField dig = 0#16 ∧
    ∀ c < ctr, powField (h (reqHMsg (randStep rand0 c) msg)) ≠ 0#16 := by
  obtain ⟨_, hlt, hr, hdig, hpow, hmin⟩ := grindHMsgAux_spec h rand0 msg HMSG_GRIND_MAX 0 ctr r dig hg
  exact ⟨by omega, hr, hdig, hpow, fun c hc => hmin c (Nat.zero_le _) hc⟩

theorem grindHMsgAux_none_iff (h : Hash) (rand0 : Node) (msg : Message) :
    ∀ (fuel start : Nat),
      grindHMsgAux h rand0 msg start fuel = none ↔
      ∀ c, start ≤ c → c < start + fuel →
        powField (h (reqHMsg (randStep rand0 c) msg)) ≠ 0#16 := by
  intro fuel
  induction fuel with
  | zero =>
    intro start
    simp only [grindHMsgAux, true_iff]
    intro c h1 h2; omega
  | succ fuel ih =>
    intro start
    simp only [grindHMsgAux]
    set d0 := h (reqHMsg (randStep rand0 start) msg)
    by_cases hp : powField d0 = 0#16
    · rw [if_pos hp]
      constructor
      · intro h'; cases h'
      · intro hall; exact absurd hp (hall start le_rfl (by omega))
    · rw [if_neg hp, ih (start + 1)]
      constructor
      · intro hall c hc1 hc2
        by_cases heq : c = start
        · subst heq; exact hp
        · exact hall c (by omega) (by omega)
      · intro hall c hc1 hc2
        exact hall c (by omega) (by omega)

theorem grindHMsgF_none_iff (h : Hash) (rand0 : Node) (msg : Message) :
    grindHMsgF h rand0 msg = none ↔
    ∀ c < HMSG_GRIND_MAX, powField (h (reqHMsg (randStep rand0 c) msg)) ≠ 0#16 := by
  simpa [grindHMsgF] using grindHMsgAux_none_iff h rand0 msg HMSG_GRIND_MAX 0

/-- Exact number of `H_MSG` compressions attempted by `grindHMsgF` (`1..HMSG_GRIND_MAX`). -/
def hmsgGrindStepsF (h : Hash) (rand0 : Node) (msg : Message) : Nat :=
  match grindHMsgF h rand0 msg with
  | some (ctr, _, _) => ctr + 1
  | none => HMSG_GRIND_MAX

theorem v1VerifyStructF_v1SignStructF (h : Hash) (sk : SecretKey) (msg : Message) (s : Sig)
    (hs : v1SignStructF h sk msg = some s) :
    v1VerifyStructF h msg (v1KeygenF h sk) s = true := by
  unfold v1SignStructF at hs
  simp only at hs
  set rand0 := loNode (h (reqPrfMsg (skPrf sk) msg))
  cases hhm : grindHMsgF h rand0 msg with
  | none => rw [hhm] at hs; simp at hs
  | some res =>
  rcases res with ⟨hmCtr, rand, dig⟩
  obtain ⟨_, _, hdig_eq, hpow_eq, _⟩ := grindHMsgF_spec h rand0 msg hmCtr rand dig hhm
  rw [hhm] at hs
  dsimp only [Bind.bind, Option.bind] at hs
  set treeIdx := (parseDigest dig).1
  set forsIdxs := (parseDigest dig).2
  set r0 := forsRootF h sk treeIdx
  set layerTree : Fin 5 → BitVec 64 := fun l => treeIdx >>> (8 * (l.val + 1))
  set layerLeaf : Fin 5 → Nat := fun l => ((treeIdx >>> (8 * l.val)) &&& 255#64).toNat
  set childOf : Fin 5 → Node := fun l =>
    if l.val = 0 then r0 else xmssRootF h sk (l.val - 1) (treeIdx >>> (8 * l.val))
  change (do
    let g0 ← grindCtrF h 0 (layerLeaf 0) (layerTree 0) (childOf 0)
    let g1 ← grindCtrF h 1 (layerLeaf 1) (layerTree 1) (childOf 1)
    let g2 ← grindCtrF h 2 (layerLeaf 2) (layerTree 2) (childOf 2)
    let g3 ← grindCtrF h 3 (layerLeaf 3) (layerTree 3) (childOf 3)
    let g4 ← grindCtrF h 4 (layerLeaf 4) (layerTree 4) (childOf 4)
    let grinds : Fin 5 → BitVec 16 × Node := ![g0, g1, g2, g3, g4]
    let layers : Fin 5 → LayerSig := fun l =>
      let leaf := layerLeaf l
      let taddr := layerTree l
      let (ctr, d) := grinds l
      { wots := fun c =>
          wotsChainF h l.val leaf c.val taddr (wotsSecretF h sk l.val taddr leaf c) 0 (extractDigit d.1 d.2 c)
        auth := merkleAuthF (xmssCombineF h l.val taddr) (wotsLeafPkF h sk l.val taddr) 8 leaf
        ctr := ctr }
    pure { rand := rand
           fors := fun k =>
             { skLeaf := forsSecretF h sk treeIdx k (forsIdxs k)
               auth := merkleAuthF (forsCombineF h treeIdx k) (forsLeafPkF h sk treeIdx k) 16 (forsIdxs k) }
           layers := layers }) = some s at hs
  cases hg0 : grindCtrF h 0 (layerLeaf 0) (layerTree 0) (childOf 0) with
  | none => rw [hg0] at hs; simp at hs
  | some g0 =>
  cases hg1 : grindCtrF h 1 (layerLeaf 1) (layerTree 1) (childOf 1) with
  | none => rw [hg0, hg1] at hs; simp at hs
  | some g1 =>
  cases hg2 : grindCtrF h 2 (layerLeaf 2) (layerTree 2) (childOf 2) with
  | none => rw [hg0, hg1, hg2] at hs; simp at hs
  | some g2 =>
  cases hg3 : grindCtrF h 3 (layerLeaf 3) (layerTree 3) (childOf 3) with
  | none => rw [hg0, hg1, hg2, hg3] at hs; simp at hs
  | some g3 =>
  cases hg4 : grindCtrF h 4 (layerLeaf 4) (layerTree 4) (childOf 4) with
  | none => rw [hg0, hg1, hg2, hg3, hg4] at hs; simp at hs
  | some g4 =>
  rw [hg0, hg1, hg2, hg3, hg4] at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  have hs' : { rand := rand
               fors := fun k =>
                 { skLeaf := forsSecretF h sk treeIdx k (forsIdxs k)
                   auth := merkleAuthF (forsCombineF h treeIdx k) (forsLeafPkF h sk treeIdx k) 16 (forsIdxs k) }
               layers := fun l =>
                 let leaf := layerLeaf l
                 let taddr := layerTree l
                 let (ctr, d) := (![g0, g1, g2, g3, g4] : Fin 5 → BitVec 16 × Node) l
                 { wots := fun c =>
                     wotsChainF h l.val leaf c.val taddr (wotsSecretF h sk l.val taddr leaf c) 0 (extractDigit d.1 d.2 c)
                   auth := merkleAuthF (xmssCombineF h l.val taddr) (wotsLeafPkF h sk l.val taddr) 8 leaf
                   ctr := ctr } } = s := Option.some.inj hs
  subst hs'
  -- Unfold verify and track PoW check + FORS root + 5 XMSS climbs
  unfold v1VerifyStructF
  dsimp only
  rw [← hdig_eq, if_neg (not_not.mpr hpow_eq)]
  have htreeIdx_lt : treeIdx.toNat < 2 ^ 40 := by
    simp only [treeIdx, parseDigest, BitVec.toNat_ofNat]
    have h40 : (dig.extractLsb' 0 40).toNat < 2 ^ 40 := (dig.extractLsb' 0 40).isLt
    have h64 : (dig.extractLsb' 0 40).toNat < 2 ^ 64 := lt_trans h40 (by decide)
    rw [Nat.mod_eq_of_lt h64]
    exact h40
  have hfors_roots : (fun k : Fin 8 =>
      let idx := forsIdxs k
      let leafPk := loNode (h (reqForsLeaf k.val idx treeIdx (forsSecretF h sk treeIdx k idx)))
      merkleClimbF (forsCombineF h treeIdx k) idx leafPk 16
        (merkleAuthF (forsCombineF h treeIdx k) (forsLeafPkF h sk treeIdx k) 16 idx)) =
      (fun k : Fin 8 => merkleNodeF (forsCombineF h treeIdx k) (forsLeafPkF h sk treeIdx k) 16 0) := by
    funext k
    have hidx_lt : forsIdxs k < 2 ^ 16 := (dig.extractLsb' (64 + 16 * k.val) 16).isLt
    have hdiv0 : forsIdxs k / 2 ^ 16 = 0 := Nat.div_eq_of_lt hidx_lt
    have hm := merkleClimbF_merkleAuthF (forsCombineF h treeIdx k) (forsLeafPkF h sk treeIdx k) 16 (forsIdxs k)
    rw [hdiv0] at hm
    exact hm
  -- Helper for one layer climb
  have hlayer_step : ∀ (l : Fin 5) (g : BitVec 16 × Node),
      grindCtrF h l.val (layerLeaf l) (layerTree l) (childOf l) = some g →
      let leaf := layerLeaf l
      let taddr := layerTree l
      let d := loNode (h (reqWotsGrind l.val leaf g.1.toNat taddr (childOf l)))
      digitSum d.1 d.2 = TARGET_SUM ∧
      merkleClimbF (xmssCombineF h l.val taddr) leaf
        (loNode (h (reqWotsCompress l.val leaf taddr fun c =>
          let dc := extractDigit d.1 d.2 c
          wotsChainF h l.val leaf c.val taddr
            (wotsChainF h l.val leaf c.val taddr (wotsSecretF h sk l.val taddr leaf c) 0 (extractDigit g.2.1 g.2.2 c))
            dc (digitMax c - dc))))
        8 (merkleAuthF (xmssCombineF h l.val taddr) (wotsLeafPkF h sk l.val taddr) 8 leaf) =
      xmssRootF h sk l.val taddr := by
    intro l g hgl
    obtain ⟨hd, hds, _⟩ := grindCtrF_spec hgl
    refine ⟨by simpa [hd] using hds, ?_⟩
    have hends : (fun c : Fin 22 =>
        let dc := extractDigit (loNode (h (reqWotsGrind l.val (layerLeaf l) g.1.toNat (layerTree l) (childOf l)))).1
          (loNode (h (reqWotsGrind l.val (layerLeaf l) g.1.toNat (layerTree l) (childOf l)))).2 c
        wotsChainF h l.val (layerLeaf l) c.val (layerTree l)
          (wotsChainF h l.val (layerLeaf l) c.val (layerTree l)
            (wotsSecretF h sk l.val (layerTree l) (layerLeaf l) c) 0 (extractDigit g.2.1 g.2.2 c))
          dc (digitMax c - dc)) =
        (fun c : Fin 22 =>
          wotsChainF h l.val (layerLeaf l) c.val (layerTree l)
            (wotsSecretF h sk l.val (layerTree l) (layerLeaf l) c) 0 (digitMax c)) := by
      funext c
      rw [hd]
      have hle := extractDigit_le_max g.2.1 g.2.2 c
      have hadd := wotsChainF_add h l.val (layerLeaf l) c.val (layerTree l)
        (wotsSecretF h sk l.val (layerTree l) (layerLeaf l) c) 0
        (extractDigit g.2.1 g.2.2 c) (digitMax c - extractDigit g.2.1 g.2.2 c)
      simpa [Nat.zero_add, Nat.add_sub_of_le hle] using hadd
    rw [hends]
    have hleaf_lt : layerLeaf l < 2 ^ 8 := by
      simp only [layerLeaf, BitVec.toNat_and]
      have : (255#64).toNat = 255 := by decide
      rw [this]
      exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
    have hdiv0 : layerLeaf l / 2 ^ 8 = 0 := Nat.div_eq_of_lt hleaf_lt
    have hm := merkleClimbF_merkleAuthF (xmssCombineF h l.val (layerTree l))
      (wotsLeafPkF h sk l.val (layerTree l)) 8 (layerLeaf l)
    rw [hdiv0] at hm
    exact hm
  -- Check treeIdx shift chain
  have bv_shr_shr : ∀ (x : BitVec 64) (a b : Nat), (x >>> a) >>> b = x >>> (a + b) := by
    intro x a b
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  have hsh1 : treeIdx >>> 8 = layerTree 0 := rfl
  have hsh2 : (layerTree 0) >>> 8 = layerTree 1 := bv_shr_shr treeIdx 8 8
  have hsh3 : (layerTree 1) >>> 8 = layerTree 2 := bv_shr_shr treeIdx 16 8
  have hsh4 : (layerTree 2) >>> 8 = layerTree 3 := bv_shr_shr treeIdx 24 8
  have hsh5 : (layerTree 3) >>> 8 = layerTree 4 := bv_shr_shr treeIdx 32 8
  have htop0 : layerTree 4 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [layerTree, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt htreeIdx_lt
  obtain ⟨hs0, hr0⟩ := hlayer_step 0 g0 hg0
  obtain ⟨hs1, hr1⟩ := hlayer_step 1 g1 hg1
  obtain ⟨hs2, hr2⟩ := hlayer_step 2 g2 hg2
  obtain ⟨hs3, hr3⟩ := hlayer_step 3 g3 hg3
  obtain ⟨hs4, hr4⟩ := hlayer_step 4 g4 hg4
  have hr0_eq : loNode (h (reqForsCompress treeIdx fun k =>
      merkleClimbF (forsCombineF h treeIdx k) (forsIdxs k)
        (loNode (h (reqForsLeaf k.val (forsIdxs k) treeIdx (forsSecretF h sk treeIdx k (forsIdxs k)))))
        16 (merkleAuthF (forsCombineF h treeIdx k) (forsLeafPkF h sk treeIdx k) 16 (forsIdxs k)))) = childOf 0 := by
    simpa [r0, forsRootF, childOf] using congrArg (fun f => loNode (h (reqForsCompress treeIdx f))) hfors_roots
  dsimp only
  rw [hr0_eq]
  set sig0 : Sig :=
    { rand := rand
      fors := fun k =>
        { skLeaf := forsSecretF h sk treeIdx k (forsIdxs k)
          auth := merkleAuthF (forsCombineF h treeIdx k) (forsLeafPkF h sk treeIdx k) 16 (forsIdxs k) }
      layers := fun l' =>
        let leaf := layerLeaf l'
        let taddr := layerTree l'
        let (ctr, d) := (![g0, g1, g2, g3, g4] : Fin 5 → BitVec 16 × Node) l'
        { wots := fun c =>
            wotsChainF h l'.val leaf c.val taddr (wotsSecretF h sk l'.val taddr leaf c) 0 (extractDigit d.1 d.2 c)
          auth := merkleAuthF (xmssCombineF h l'.val taddr) (wotsLeafPkF h sk l'.val taddr) 8 leaf
          ctr := ctr } }
  have hstep : ∀ (l : Fin 5) (curTree : BitVec 64) (g : BitVec 16 × Node),
      (curTree &&& 255#64).toNat = layerLeaf l →
      curTree >>> 8 = layerTree l →
      grindCtrF h l.val (layerLeaf l) (layerTree l) (childOf l) = some g →
      ![g0, g1, g2, g3, g4] l = g →
      verifyLayerStepF h sig0 l curTree (childOf l) = some (layerTree l, xmssRootF h sk l.val (layerTree l)) := by
    intro l curTree g hleaf htree hgl hvec
    obtain ⟨hsum_ok, hroot_ok⟩ := hlayer_step l g hgl
    unfold verifyLayerStepF
    dsimp only [sig0]
    rw [hleaf, htree, hvec]
    rw [if_pos hsum_ok, hroot_ok]
  have hl0 : (treeIdx &&& 255#64).toNat = layerLeaf 0 := by simp [layerLeaf]
  have hl1 : ((layerTree 0) &&& 255#64).toNat = layerLeaf 1 := by simp [layerLeaf, layerTree]
  have hl2 : ((layerTree 1) &&& 255#64).toNat = layerLeaf 2 := by simp [layerLeaf, layerTree]
  have hl3 : ((layerTree 2) &&& 255#64).toNat = layerLeaf 3 := by simp [layerLeaf, layerTree]
  have hl4 : ((layerTree 3) &&& 255#64).toNat = layerLeaf 4 := by simp [layerLeaf, layerTree]
  have hs0' := hstep 0 treeIdx g0 hl0 hsh1 hg0 rfl
  have hs1' := hstep 1 (layerTree 0) g1 hl1 hsh2 hg1 rfl
  have hs2' := hstep 2 (layerTree 1) g2 hl2 hsh3 hg2 rfl
  have hs3' := hstep 3 (layerTree 2) g3 hl3 hsh4 hg3 rfl
  have hs4' := hstep 4 (layerTree 3) g4 hl4 hsh5 hg4 rfl
  have hc1 : xmssRootF h sk (0 : Fin 5).val (layerTree 0) = childOf 1 := by simp [childOf, layerTree]
  have hc2 : xmssRootF h sk (1 : Fin 5).val (layerTree 1) = childOf 2 := by simp [childOf, layerTree]
  have hc3 : xmssRootF h sk (2 : Fin 5).val (layerTree 2) = childOf 3 := by simp [childOf, layerTree]
  have hc4 : xmssRootF h sk (3 : Fin 5).val (layerTree 3) = childOf 4 := by simp [childOf, layerTree]
  have hall : verifyAllLayersF h sig0 treeIdx (childOf 0) = some (xmssRootF h sk 4 (layerTree 4)) := by
    unfold verifyAllLayersF
    rw [hs0', hc1]
    dsimp only
    rw [hs1', hc2]
    dsimp only
    rw [hs2', hc3]
    dsimp only
    rw [hs3', hc4]
    dsimp only
    rw [hs4']
    rfl
  dsimp only [sig0] at hall ⊢
  rw [hall]
  simp only [htop0, v1KeygenF, unpackNode_packNode, decide_true]

/-! ### Monadic `OracleComp HashSpec` functional programs (matching RV64IM query trace) -/

@[simp] theorem evalWithAnswerFn_queryH (h : Hash) (q : Query) :
    evalWithAnswerFn h (queryH q) = h q := rfl

/-- Build an XMSS tree (256 leaves) in exact RV64IM order (2-in-1 `PRF_SECRET`), returning
`(root, authFor targetLeaf, wotsSigFor targetLeaf)` where `wotsSig` records the node at step
`digits c` when `recSig = true`. -/
def buildXmssM (sk : SecretKey) (layer : Nat) (treeAddr : BitVec 64)
    (targetLeaf : Nat) (digits : Fin 22 → Nat) :
    OracleComp HashSpec (Node × (Fin 8 → Node) × (Fin 22 → Node)) := do
  let mut tree : Fin 256 → Node := fun _ => (0#64, 0#64)
  let mut wotsSig : Fin 22 → Node := fun _ => (0#64, 0#64)
  for leaf in List.finRange 256 do
    let mut ends : Fin 22 → Node := fun _ => (0#64, 0#64)
    for pair in List.finRange 11 do
      let prfOut ← queryH (reqPrfSecret 0 layer (leaf.val * 16 + pair.val) treeAddr (skSeed sk))
      for half in List.finRange 2 do
        let c : Fin 22 := ⟨2 * pair.val + half.val, by omega⟩
        let initNode := if half.val = 0 then loNode prfOut else hiNode prfOut
        let d := digits c
        let m := digitMax c
        if leaf.val = targetLeaf ∧ d ≤ m then
          let mid ← wotsChainM layer leaf.val c.val treeAddr initNode 0 d
          wotsSig := Function.update wotsSig c mid
          let endN ← wotsChainM layer leaf.val c.val treeAddr mid d (m - d)
          ends := Function.update ends c endN
        else
          let endN ← wotsChainM layer leaf.val c.val treeAddr initNode 0 m
          ends := Function.update ends c endN
    let leafPk := loNode (← queryH (reqWotsCompress layer leaf.val treeAddr ends))
    tree := Function.update tree leaf leafPk
  -- Fold 8 levels, capturing auth path
  let mut curSize := 256
  let mut curIdx := targetLeaf
  let mut cur : Nat → Node := fun i => if hi : i < 256 then tree ⟨i, hi⟩ else (0#64, 0#64)
  let mut auth : Fin 8 → Node := fun _ => (0#64, 0#64)
  for lvl in List.finRange 8 do
    auth := Function.update auth lvl (cur (curIdx ^^^ 1))
    curIdx := curIdx / 2
    curSize := curSize / 2
    let mut nxt : Nat → Node := fun _ => (0#64, 0#64)
    for j in List.range curSize do
      let p := loNode (← queryH (reqXmssNode layer (lvl.val + 1) j treeAddr (cur (2 * j)) (cur (2 * j + 1))))
      nxt := Function.update nxt j p
    cur := nxt
  return (cur 0, auth, wotsSig)

def grindCtrAuxM (layer leaf : Nat) (treeAddr : BitVec 64) (childRoot : Node) :
    Nat → Nat → OracleComp HashSpec (Option (BitVec 16 × Node))
  | _, 0 => pure none
  | ctr, fuel + 1 => do
    let d := loNode (← queryH (reqWotsGrind layer leaf ctr treeAddr childRoot))
    if digitSum d.1 d.2 = TARGET_SUM then
      return some (BitVec.ofNat 16 ctr, d)
    else
      grindCtrAuxM layer leaf treeAddr childRoot (ctr + 1) fuel

def grindCtrM (layer leaf : Nat) (treeAddr : BitVec 64) (childRoot : Node) :
    OracleComp HashSpec (Option (BitVec 16 × Node)) :=
  grindCtrAuxM layer leaf treeAddr childRoot 0 65536

theorem eval_grindCtrM (h : Hash) (layer leaf : Nat) (treeAddr : BitVec 64) (childRoot : Node) :
    evalWithAnswerFn h (grindCtrM layer leaf treeAddr childRoot) =
      grindCtrF h layer leaf treeAddr childRoot := by
  have hgo : ∀ fuel start,
      evalWithAnswerFn h (grindCtrAuxM layer leaf treeAddr childRoot start fuel) =
      grindCtrAux h layer leaf treeAddr childRoot start fuel := by
    intro fuel
    induction fuel with
    | zero => intro _; simp [grindCtrAuxM, grindCtrAux]
    | succ fuel ih =>
      intro start
      simp only [grindCtrAuxM, grindCtrAux, evalWithAnswerFn_bind]
      change evalWithAnswerFn h
        (if digitSum (loNode (h (reqWotsGrind layer leaf start treeAddr childRoot))).1
            (loNode (h (reqWotsGrind layer leaf start treeAddr childRoot))).2 = TARGET_SUM
         then pure (some (BitVec.ofNat 16 start, loNode (h (reqWotsGrind layer leaf start treeAddr childRoot))))
         else grindCtrAuxM layer leaf treeAddr childRoot (start + 1) fuel) = _
      by_cases hsum : digitSum (loNode (h (reqWotsGrind layer leaf start treeAddr childRoot))).1
          (loNode (h (reqWotsGrind layer leaf start treeAddr childRoot))).2 = TARGET_SUM
      · rw [if_pos hsum, if_pos hsum, evalWithAnswerFn_pure]
      · rw [if_neg hsum, if_neg hsum]; exact ih (start + 1)
  exact hgo 65536 0

def v1KeygenM (sk : SecretKey) : OracleComp HashSpec (Option PublicKey) := do
  let (root, _, _) ← buildXmssM sk 4 0#64 256 (fun _ => 0)
  return some (packNode root)

def v1VerifyM (msg : Message) (pk : PublicKey) (sigBytes : Bytes 4602) :
    OracleComp HashSpec (Option Unit) := do
  let s := decodeSig sigBytes
  let dig ← queryH (reqHMsg s.rand msg)
  if powField dig ≠ 0#16 then return none
  let (treeIdx, forsIdxs) := parseDigest dig
  let mut forsRoots : Fin 8 → Node := fun _ => (0#64, 0#64)
  for k in List.finRange 8 do
    let idx := forsIdxs k
    let mut cur := loNode (← queryH (reqForsLeaf k.val idx treeIdx (s.fors k).skLeaf))
    let mut pos := idx
    for lvl in List.finRange 16 do
      let sib := (s.fors k).auth lvl
      let (l, r) := if pos % 2 = 0 then (cur, sib) else (sib, cur)
      pos := pos / 2
      cur := loNode (← queryH (reqForsNode k.val (lvl.val + 1) pos treeIdx l r))
    forsRoots := Function.update forsRoots k cur
  let mut curRoot := loNode (← queryH (reqForsCompress treeIdx forsRoots))
  let mut curTree := treeIdx
  let mut ok := true
  for l in List.finRange 5 do
    if ok then
      let leaf := (curTree &&& 255#64).toNat
      let taddr := curTree >>> 8
      let ls := s.layers l
      let d := loNode (← queryH (reqWotsGrind l.val leaf ls.ctr.toNat taddr curRoot))
      if digitSum d.1 d.2 = TARGET_SUM then
        let mut ends : Fin 22 → Node := fun _ => (0#64, 0#64)
        for c in List.finRange 22 do
          let dc := extractDigit d.1 d.2 c
          let e ← wotsChainM l.val leaf c.val taddr (ls.wots c) dc (digitMax c - dc)
          ends := Function.update ends c e
        let mut cur := loNode (← queryH (reqWotsCompress l.val leaf taddr ends))
        let mut pos := leaf
        for lvl in List.finRange 8 do
          let sib := ls.auth lvl
          let (ln, rn) := if pos % 2 = 0 then (cur, sib) else (sib, cur)
          pos := pos / 2
          cur := loNode (← queryH (reqXmssNode l.val (lvl.val + 1) pos taddr ln rn))
        curRoot := cur
        curTree := taddr
      else
        ok := false
  if ok && decide (curRoot = unpackNode pk) then return some () else return none

/-! ### Shared contracts for Budgets, Security, and RV64IM Refinement -/

/-- Exact number of raw `HashSpec` calls made along the `evalWithAnswerFn h` execution path. -/
def hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => 1 + next (h q)) p

theorem hashCalls_pure {α : Type} (h : Hash) (a : α) :
    hashCalls h (pure a : OracleComp HashSpec α) = 0 := rfl

theorem hashCalls_queryH (h : Hash) (q : Query) :
    hashCalls h (queryH q) = 1 := rfl

theorem hashCalls_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
    (k : α → OracleComp HashSpec β) :
    hashCalls h (p >>= k) = hashCalls h p + hashCalls h (k (evalWithAnswerFn h p)) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [hashCalls]
  | query_bind q f ih =>
    rw [bind_assoc, evalWithAnswerFn_bind]
    change 1 + hashCalls h (f (h q) >>= k) =
      (1 + hashCalls h (f (h q))) + hashCalls h (k (evalWithAnswerFn h (f (h q))))
    rw [ih, Nat.add_assoc]

/-- Every `HashSpec` query reachable in `p` has at most 6 blocks (`q.1 < 6`). -/
def AllQueriesBounded {α : Type} (p : OracleComp HashSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ next => q.1 < 6 ∧ ∀ y, next y) p

theorem allQueriesBounded_pure {α : Type} (a : α) :
    AllQueriesBounded (pure a : OracleComp HashSpec α) := trivial

theorem allQueriesBounded_bind {α β : Type} {p : OracleComp HashSpec α}
    {k : α → OracleComp HashSpec β}
    (hp : AllQueriesBounded p) (hk : ∀ a, AllQueriesBounded (k a)) :
    AllQueriesBounded (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hk a
  | query_bind q f ih =>
    rw [bind_assoc]
    exact ⟨hp.1, fun y => ih y (hp.2 y)⟩

/-- Exact hash call count of `v1VerifyStructF` (stops at first layer with `digitSum ≠ 663`). -/
def verifyLayersCallsF (h : Hash) (s : Sig) (treeIdx : BitVec 64) (r0 : Node) : Nat :=
  match verifyLayerStepF h s 0 treeIdx r0 with
  | none => 1
  | some (t1, r1) => 673 +
  match verifyLayerStepF h s 1 t1 r1 with
  | none => 1
  | some (t2, r2) => 673 +
  match verifyLayerStepF h s 2 t2 r2 with
  | none => 1
  | some (t3, r3) => 673 +
  match verifyLayerStepF h s 3 t3 r3 with
  | none => 1
  | some (t4, r4) => 673 +
  match verifyLayerStepF h s 4 t4 r4 with
  | none => 1
  | some _ => 673

def verifyCallsF (h : Hash) (msg : Message) (s : Sig) : Nat :=
  let dig := h (reqHMsg s.rand msg)
  if powField dig ≠ 0#16 then 1
  else
    let (treeIdx, forsIdxs) := parseDigest dig
    let forsRoots : Fin 8 → Node := fun k =>
      let idx := forsIdxs k
      let leafPk := loNode (h (reqForsLeaf k.val idx treeIdx (s.fors k).skLeaf))
      merkleClimbF (forsCombineF h treeIdx k) idx leafPk 16 (s.fors k).auth
    let r0 := loNode (h (reqForsCompress treeIdx forsRoots))
    138 + verifyLayersCallsF h s treeIdx r0

/-- Exact hash call count of `v1Sign` (stops at first `H_MSG` or WOTS grind failure). -/
def signCallsF (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let rand0 := loNode (h (reqPrfMsg (skPrf sk) msg))
  let hsteps := hmsgGrindStepsF h rand0 msg
  match grindHMsgF h rand0 msg with
  | none => 1 + HMSG_GRIND_MAX
  | some (_, _, dig) =>
    let treeIdx := (parseDigest dig).1
    let r0 := forsRootF h sk treeIdx
    let layerTree : Fin 5 → BitVec 64 := fun l => treeIdx >>> (8 * (l.val + 1))
    let layerLeaf : Fin 5 → Nat := fun l => ((treeIdx >>> (8 * l.val)) &&& 255#64).toNat
    let childOf : Fin 5 → Node := fun l =>
      if l.val = 0 then r0 else xmssRootF h sk (l.val - 1) (treeIdx >>> (8 * l.val))
    let g (l : Fin 5) := grindStepsF h l.val (layerLeaf l) (layerTree l) (childOf l)
    1310714 + hsteps +
    match grindCtrF h 0 (layerLeaf 0) (layerTree 0) (childOf 0) with
    | none => 65536
    | some _ => g 0 + 342783 +
    match grindCtrF h 1 (layerLeaf 1) (layerTree 1) (childOf 1) with
    | none => 65536
    | some _ => g 1 + 342783 +
    match grindCtrF h 2 (layerLeaf 2) (layerTree 2) (childOf 2) with
    | none => 65536
    | some _ => g 2 + 342783 +
    match grindCtrF h 3 (layerLeaf 3) (layerTree 3) (childOf 3) with
    | none => 65536
    | some _ => g 3 + 342783 +
    match grindCtrF h 4 (layerLeaf 4) (layerTree 4) (childOf 4) with
    | none => 65536
    | some _ => g 4 + 342783

/-- Exact `sign` compression bound used by `Budgets.lean` and proved by `SignRefinement.lean`. -/
def signCompBoundF (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let rand0 := loNode (h (reqPrfMsg (skPrf sk) msg))
  let hsteps := hmsgGrindStepsF h rand0 msg
  match grindHMsgF h rand0 msg with
  | none => 1 + HMSG_GRIND_MAX
  | some (_, _, dig) =>
    let treeIdx := (parseDigest dig).1
    let r0 := forsRootF h sk treeIdx
    let layerTree : Fin 5 → BitVec 64 := fun l => treeIdx >>> (8 * (l.val + 1))
    let layerLeaf : Fin 5 → Nat := fun l => ((treeIdx >>> (8 * l.val)) &&& 255#64).toNat
    let childOf : Fin 5 → Node := fun l =>
      if l.val = 0 then r0 else xmssRootF h sk (l.val - 1) (treeIdx >>> (8 * l.val))
    3031031 + hsteps + ∑ l : Fin 5, grindStepsF h l.val (layerLeaf l) (layerTree l) (childOf l)

end ShrincsGolfCandidate.V1.Spec
