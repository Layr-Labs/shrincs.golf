import ShrincsGolf
import ShrincsGolfCandidate.F139_2846.Requests
import ShrincsGolfCandidate.F139_2846.Digits
import ShrincsGolfCandidate.F139_2846.DigitsCarry
import ShrincsGolfCandidate.F139_2846.BgsCode
import ShrincsGolfCandidate.F139_2846.WireLayout

/-! Functional specification of the radix-139 signature scheme. -/

namespace ShrincsGolfCandidate.F139_2846.Spec

open ShrincsGolf BigOperators
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.DigitsCarry
open ShrincsGolfCandidate.F139_2846.Simplex
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.OccOwner

set_option exponentiation.threshold 3000
set_option maxRecDepth 8192

abbrev SIG_BYTES : Nat := WireLayout.SIG_BYTES
abbrev N_CHAIN : Nat := 136
abbrev N_MERKLE : Nat := 36
abbrev N_D139 : Nat := 173
abbrev TAIL_BYTES : Nat := WireLayout.TAIL_BYTES
abbrev TAIL_LIMIT : Nat := WireLayout.TAIL_LIMIT
abbrev FTS_CTR_BITS : Nat := 25
abbrev FTS_MAX_CTR : Nat := 2 ^ 25 - 1

theorem tail_limit_lt : TAIL_LIMIT < 2 ^ (8 * TAIL_BYTES) := WireLayout.tail_limit_lt

def skSeedOf (sk : SecretKey) : Node :=
  (sk.extractLsb' 0 64, sk.extractLsb' 64 64)

def skPrfOf (sk : SecretKey) : Node :=
  (sk.extractLsb' 128 64, sk.extractLsb' 192 64)

def packNode16 (n : Node) : PublicKey := n.2 ++ n.1

def unpackNode16 (pk : PublicKey) : Node :=
  (pk.extractLsb' 0 64, pk.extractLsb' 64 64)

theorem unpackNode16_packNode16 (n : Node) : unpackNode16 (packNode16 n) = n := by
  apply Prod.ext
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [unpackNode16, packNode16, BitVec.getLsbD_extractLsb', hi, decide_true,
      Bool.true_and, Nat.zero_add, BitVec.getLsbD_append, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [unpackNode16, packNode16, BitVec.getLsbD_extractLsb', hi, decide_true,
      Bool.true_and, BitVec.getLsbD_append, show ¬ (64 + i < 64) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]

theorem packNode16_injective : Function.Injective packNode16 := by
  intro a b h
  have := congrArg unpackNode16 h
  simpa only [unpackNode16_packNode16] using this

def htShift : Fin 4 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 20
  | ⟨3, _⟩ => 29

def htLeafIdx (pos : Nat) (layer : Fin 4) : Nat :=
  (pos / 2 ^ htShift layer) % 2 ^ htH layer

def htTreeAddr (pos : Nat) (layer : Fin 4) : BitVec 64 :=
  BitVec.ofNat 64 (pos / 2 ^ (htShift layer + htH layer))

theorem htTreeAddr_toNat_lt (pos : Nat) (hpos : pos < BGS_POS) (layer : Fin 4) :
    (htTreeAddr pos layer).toNat < 2 ^ 40 := by
  unfold htTreeAddr
  rw [BitVec.toNat_ofNat]
  have hlt : pos / 2 ^ (htShift layer + htH layer) < 2 ^ 40 := by
    have : pos < 2 ^ 37 := hpos
    calc pos / 2 ^ (htShift layer + htH layer) ≤ pos := Nat.div_le_self ..
      _ < 2 ^ 40 := lt_trans this (by decide)
  rw [Nat.mod_eq_of_lt (lt_trans hlt (by decide))]
  exact hlt

theorem htTreeAddr_top_zero (pos : Nat) (hpos : pos < BGS_POS) :
    htTreeAddr pos 3 = 0#64 := by
  unfold htTreeAddr htShift htH
  have hdiv : pos / 2 ^ (29 + 8) = 0 := Nat.div_eq_of_lt hpos
  rw [hdiv]

/-! ### Exact Signature Structures -/

/-- Guarded depth-4 BGS-CC round signature (`ri = 5`): leaf guard + 4 edge siblings. -/
structure BgsRoundG4Sig where
  guard : NodeC
  edges : Fin 4 → NodeC
  deriving DecidableEq

/-- Guarded depth-3 terminal BGS-CC round signature (`ri = 11`): leaf guard + 3 edge siblings. -/
structure BgsRoundG3Sig where
  guard : NodeC
  edges : Fin 3 → NodeC
  deriving DecidableEq

/-- The number of auth path nodes transmitted in full in layer `l`. -/
def authCount (l : Fin 4) : Nat := htH l - 1 - if l = 3 then 1 else 0

structure HtLayerSig (l : Fin 4) where
  wots : Fin (htL l) → NodeC
  auth : Fin (authCount l) → NodeM
  authQuot : Fin (qAuthCap l)
  ctr : Nat
  deriving DecidableEq

structure BgsSig where
  uPath0 : NodeC
  uPath : Fin 4 → NodeM
  bgs0 : Fin 4 → NodeC
  bgsHi : Fin 4 → Fin 4 → NodeC
  bgs5 : BgsRoundG4Sig
  bgsLo : Fin 5 → Fin 4 → NodeC
  bgsL : BgsRoundG3Sig
  deriving DecidableEq

structure Sig extends BgsSig where
  salt : Salt
  ht : (l : Fin 4) → HtLayerSig l
  topQuot : Fin qTopCap
  validTail : Bool := true
  deriving DecidableEq

def authZero (l : Fin 4) : Fin (htH l) := ⟨0, htH_pos l⟩

def CtrInBounds (s : Sig) : Prop :=
  (s.ht 0).ctr / step 0 + (s.ht 1).ctr / step 1 +
    (s.ht 2).ctr / step 2 + (s.ht 3).ctr / step 3 ≤ Kq

instance (s : Sig) : Decidable (CtrInBounds s) := by
  unfold CtrInBounds
  infer_instance

class WireCodec where
  encodeSig : Sig → Bytes SIG_BYTES
  decodeSig : Bytes SIG_BYTES → Sig
  decode_ctr : ∀ raw, CtrInBounds (decodeSig raw)
  decode_encode : ∀ s, s.validTail = true → CtrInBounds s → decodeSig (encodeSig s) = s
  encode_decode : ∀ raw, (decodeSig raw).validTail = true → encodeSig (decodeSig raw) = raw

/-! ### Deterministic Hash Chains & Counter Search -/

def findCtrAux (pred : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | n + 1, start => if pred start then some start else findCtrAux pred n (start + 1)

theorem findCtrAux_spec (pred : Nat → Bool) (n start c : Nat)
    (h : findCtrAux pred n start = some c) :
    start ≤ c ∧ c < start + n ∧ pred c = true ∧ ∀ k, start ≤ k → k < c → pred k = false := by
  induction n generalizing start with
  | zero => simp [findCtrAux] at h
  | succ n ih =>
    unfold findCtrAux at h
    split at h
    · rename_i hp
      injection h with hc; subst hc
      exact ⟨le_rfl, by omega, hp, fun _ h1 h2 => by omega⟩
    · rename_i hp
      have hpf : pred start = false := Bool.eq_false_iff.mpr hp
      obtain ⟨h1, h2, h3, h4⟩ := ih (start + 1) h
      refine ⟨by omega, by omega, h3, fun k hk1 hk2 => ?_⟩
      by_cases hks : k = start
      · subst hks; exact hpf
      · exact h4 k (by omega) hk2

/-- Count how many oracle trials `findCtrAux` inspects before stopping (bounded by `n`). -/
def findCtrSteps (pred : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, start => if pred start then 1 else 1 + findCtrSteps pred n (start + 1)

theorem findCtrSteps_le (pred : Nat → Bool) (n start : Nat) :
    findCtrSteps pred n start ≤ n := by
  induction n generalizing start with
  | zero => exact le_rfl
  | succ n ih =>
    unfold findCtrSteps
    split
    · omega
    · have := ih (start + 1); omega

def bgsGuardChainF (h : Hash) (ri ow lf : Nat) (tIdx : BitVec 64) :
    Nat → NodeC → Nat → NodeC
  | _, node, 0 => node
  | start, node, steps + 1 =>
    bgsGuardChainF h ri ow lf tIdx (start + 1)
      (loNodeC (h (reqBgsGuard ri ow lf start tIdx node))) steps

theorem bgsGuardChainF_add (h : Hash) (ri ow lf : Nat) (tIdx : BitVec 64)
    (start : Nat) (node : NodeC) (a b : Nat) :
    bgsGuardChainF h ri ow lf tIdx (start + a) (bgsGuardChainF h ri ow lf tIdx start node a) b =
      bgsGuardChainF h ri ow lf tIdx start node (a + b) := by
  induction a generalizing start node with
  | zero => simp [bgsGuardChainF]
  | succ a ih =>
    simp only [bgsGuardChainF, Nat.succ_add]
    rw [show start + (a + 1) = (start + 1) + a by omega]
    exact ih (start + 1) _

def bgsEdgeChainF (h : Hash) (ri ow d idx : Nat) (tIdx : BitVec 64) :
    Nat → NodeC → Nat → NodeC
  | _, node, 0 => node
  | start, node, steps + 1 =>
    bgsEdgeChainF h ri ow d idx tIdx (start + 1)
      (loNodeC (h (reqBgsEdge ri ow d idx start tIdx node))) steps

theorem bgsEdgeChainF_add (h : Hash) (ri ow d idx : Nat) (tIdx : BitVec 64)
    (start : Nat) (node : NodeC) (a b : Nat) :
    bgsEdgeChainF h ri ow d idx tIdx (start + a) (bgsEdgeChainF h ri ow d idx tIdx start node a) b =
      bgsEdgeChainF h ri ow d idx tIdx start node (a + b) := by
  induction a generalizing start node with
  | zero => simp [bgsEdgeChainF]
  | succ a ih =>
    simp only [bgsEdgeChainF, Nat.succ_add]
    rw [show start + (a + 1) = (start + 1) + a by omega]
    exact ih (start + 1) _

def wotsChainF (h : Hash) (layer : Fin 4) (lf ch : Nat) (ta : BitVec 64) :
    Nat → NodeC → Nat → NodeC
  | _, node, 0 => node
  | start, node, steps + 1 =>
    wotsChainF h layer lf ch ta (start + 1)
      (loNodeC (h (reqWotsStep layer.val lf ch start ta node))) steps

theorem wotsChainF_add (h : Hash) (layer : Fin 4) (lf ch : Nat) (ta : BitVec 64)
    (start : Nat) (node : NodeC) (a b : Nat) :
    wotsChainF h layer lf ch ta (start + a) (wotsChainF h layer lf ch ta start node a) b =
      wotsChainF h layer lf ch ta start node (a + b) := by
  induction a generalizing start node with
  | zero => simp [wotsChainF]
  | succ a ih =>
    simp only [wotsChainF, Nat.succ_add]
    rw [show start + (a + 1) = (start + 1) + a by omega]
    exact ih (start + 1) _

/-! ### 12-Round Guardless/1-Guard Sparse De Bruijn BGS-CC Tree & Top Tree -/

def rowDepth (ri : Nat) : Nat := if ri = 11 then 3 else 4
def rowHasGuard (ri : Nat) : Bool := decide (ri = 5 ∨ ri = 11)

/-- Subtree node at height `k` (`0` = leaf, `rowDepth ri` = owner root) and index `p`. -/
def bgsSubtreeF (h : Hash) (skSeed : Node) (tIdx : BitVec 64) (ri ow : Nat)
    (nextRoot : Nat → NodeC) : Nat → Nat → NodeC
  | 0, p =>
    let gTop := if rowHasGuard ri then
      bgsGuardChainF h ri ow p tIdx 0 (loNodeC (h (reqPrfBgs ri ow p tIdx skSeed))) (rowCap ri (rowDepth ri))
    else zeroNodeC
    loNodeC (h (reqBgsLeaf ri ow p tIdx gTop (nextRoot p)))
  | k + 1, p =>
    let d := rowDepth ri - (k + 1)
    let l := bgsEdgeChainF h ri ow d (2 * p) tIdx 0 (bgsSubtreeF h skSeed tIdx ri ow nextRoot k (2 * p)) (rowCap ri d)
    let r := bgsEdgeChainF h ri ow d (2 * p + 1) tIdx 0 (bgsSubtreeF h skSeed tIdx ri ow nextRoot k (2 * p + 1)) (rowCap ri d)
    loNodeC (h (reqBgsMerge ri ow d p tIdx l r))

/-- Bottom-up owner root at reverse-round index `k` (`k = 0 ↦ ri = 11`, `k = 10 ↦ ri = 1`, `k = 11 ↦ ri = 0`). -/
def bgsRoundRootC (h : Hash) (skSeed : Node) (tIdx : BitVec 64) : Nat → Nat → NodeC
  | 0, ow => bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) 3 0
  | k + 1, ow =>
    let ri := 11 - (k + 1)
    bgsSubtreeF h skSeed tIdx ri ow
      (fun lf => bgsRoundRootC h skSeed tIdx k ((ow % 16) * 16 + lf)) 4 0

/-- Round-0 owner root kept in full `NodeC` form (leaf of the five-level BGS top tree). -/
def bgsTopLeafC (h : Hash) (skSeed : Node) (tIdx : BitVec 64) (u : Nat) : NodeC :=
  bgsSubtreeF h skSeed tIdx 0 u (fun lf => bgsRoundRootC h skSeed tIdx 10 ((u % 16) * 16 + lf)) 4 0

/-- Internal `NodeM` nodes of the five-level binary BGS top tree (`k = 0 ↦ lvl = 4` merging two
    `NodeC` leaves via `reqBgsTopMerge4`, `k = 3 ↦ lvl = 1` root children). -/
def bgsTopNodeM (h : Hash) (skSeed : Node) (tIdx : BitVec 64) : Nat → Nat → NodeM
  | 0, p =>
    let l := bgsTopLeafC h skSeed tIdx (2 * p)
    let r := bgsTopLeafC h skSeed tIdx (2 * p + 1)
    loNodeM (h (reqBgsTopMerge4 p tIdx l r))
  | k + 1, p =>
    let l := bgsTopNodeM h skSeed tIdx k (2 * p)
    let r := bgsTopNodeM h skSeed tIdx k (2 * p + 1)
    loNodeM (h (reqBgsTopMerge (4 - (k + 1)) p tIdx l r))

/-- Full 256-bit BGS root (signed by Hypertree Layer 0). -/
def bgsRoot256F (h : Hash) (skSeed : Node) (tIdx : BitVec 64) : BitVec 256 :=
  h (reqBgsTopMerge 0 0 tIdx (bgsTopNodeM h skSeed tIdx 3 0) (bgsTopNodeM h skSeed tIdx 3 1))

def bgsSignUPath0F (h : Hash) (skSeed : Node) (tIdx : BitVec 64) (u : Nat) : NodeC :=
  bgsTopLeafC h skSeed tIdx (u ^^^ 1)

def bgsSignUPathF (h : Hash) (skSeed : Node) (tIdx : BitVec 64) (u : Nat) : Fin 4 → NodeM :=
  fun k => bgsTopNodeM h skSeed tIdx k.val ((u / 2 ^ (k.val + 1)) ^^^ 1)

def bgsSignRoundGL4F (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (ri ow lf : Nat) (digs : Fin 4 → Nat) (nextRoot : Nat → NodeC) : Fin 4 → NodeC :=
  fun d =>
    let k := 3 - d.val
    let sibIdx := (lf / 2 ^ k) ^^^ 1
    bgsEdgeChainF h ri ow d.val sibIdx tIdx 0
      (bgsSubtreeF h skSeed tIdx ri ow nextRoot k sibIdx) (rowCap ri d.val - digs d)

def bgsSignRoundG4F (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (ow lf : Nat) (digs : Fin 5 → Nat) (nextRoot : Nat → NodeC) : BgsRoundG4Sig :=
  { guard := bgsGuardChainF h 5 ow lf tIdx 0
      (loNodeC (h (reqPrfBgs 5 ow lf tIdx skSeed))) (capListG 4 - digs ⟨4, by decide⟩)
    edges := fun d =>
      let k := 3 - d.val
      let sibIdx := (lf / 2 ^ k) ^^^ 1
      bgsEdgeChainF h 5 ow d.val sibIdx tIdx 0
        (bgsSubtreeF h skSeed tIdx 5 ow nextRoot k sibIdx) (capListG d.val - digs ⟨d.val, by omega⟩) }

def bgsSignRoundG3F (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (ow lf : Nat) (digs : Fin 4 → Nat) : BgsRoundG3Sig :=
  { guard := bgsGuardChainF h 11 ow lf tIdx 0
      (loNodeC (h (reqPrfBgs 11 ow lf tIdx skSeed))) (capListL 3 - digs ⟨3, by decide⟩)
    edges := fun d =>
      let k := 2 - d.val
      let sibIdx := (lf / 2 ^ k) ^^^ 1
      bgsEdgeChainF h 11 ow d.val sibIdx tIdx 0
        (bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) k sibIdx) (capListL d.val - digs ⟨d.val, by omega⟩) }

/-! ### BGS-CC Verification Climbs -/

private def bgsClimbStepC (h : Hash) (tIdx : BitVec 64) (ri ow lf d dig : Nat)
    (sibNode cur : NodeC) (k : Nat) : NodeC :=
  let myIdx := lf / 2 ^ k
  let sibIdx := myIdx ^^^ 1
  let myEnd := bgsEdgeChainF h ri ow d myIdx tIdx 0 cur (rowCap ri d)
  let sibEnd := bgsEdgeChainF h ri ow d sibIdx tIdx (rowCap ri d - dig) sibNode dig
  let p := if myIdx % 2 = 0 then (myEnd, sibEnd) else (sibEnd, myEnd)
  loNodeC (h (reqBgsMerge ri ow d (myIdx / 2) tIdx p.1 p.2))

def bgsClimbGL4C (h : Hash) (tIdx : BitVec 64) (ri ow lf : Nat)
    (digs : Fin 4 → Nat) (edges : Fin 4 → NodeC) (childRoot : NodeC) : NodeC :=
  let cur0 := loNodeC (h (reqBgsLeaf ri ow lf tIdx zeroNodeC childRoot))
  let cur1 := bgsClimbStepC h tIdx ri ow lf 3 (digs ⟨3, by decide⟩) (edges ⟨3, by decide⟩) cur0 0
  let cur2 := bgsClimbStepC h tIdx ri ow lf 2 (digs ⟨2, by decide⟩) (edges ⟨2, by decide⟩) cur1 1
  let cur3 := bgsClimbStepC h tIdx ri ow lf 1 (digs ⟨1, by decide⟩) (edges ⟨1, by decide⟩) cur2 2
  bgsClimbStepC h tIdx ri ow lf 0 (digs ⟨0, by decide⟩) (edges ⟨0, by decide⟩) cur3 3

def bgsClimbG4C (h : Hash) (tIdx : BitVec 64) (ow lf : Nat)
    (digs : Fin 5 → Nat) (sig : BgsRoundG4Sig) (childRoot : NodeC) : NodeC :=
  let gTop := bgsGuardChainF h 5 ow lf tIdx (capListG 4 - digs ⟨4, by decide⟩) sig.guard (digs ⟨4, by decide⟩)
  let cur0 := loNodeC (h (reqBgsLeaf 5 ow lf tIdx gTop childRoot))
  let cur1 := bgsClimbStepC h tIdx 5 ow lf 3 (digs ⟨3, by decide⟩) (sig.edges ⟨3, by decide⟩) cur0 0
  let cur2 := bgsClimbStepC h tIdx 5 ow lf 2 (digs ⟨2, by decide⟩) (sig.edges ⟨2, by decide⟩) cur1 1
  let cur3 := bgsClimbStepC h tIdx 5 ow lf 1 (digs ⟨1, by decide⟩) (sig.edges ⟨1, by decide⟩) cur2 2
  bgsClimbStepC h tIdx 5 ow lf 0 (digs ⟨0, by decide⟩) (sig.edges ⟨0, by decide⟩) cur3 3

def bgsClimbG3C (h : Hash) (tIdx : BitVec 64) (ow lf : Nat)
    (digs : Fin 4 → Nat) (sig : BgsRoundG3Sig) : NodeC :=
  let gTop := bgsGuardChainF h 11 ow lf tIdx (capListL 3 - digs ⟨3, by decide⟩) sig.guard (digs ⟨3, by decide⟩)
  let cur0 := loNodeC (h (reqBgsLeaf 11 ow lf tIdx gTop zeroNodeC))
  let cur1 := bgsClimbStepC h tIdx 11 ow lf 2 (digs ⟨2, by decide⟩) (sig.edges ⟨2, by decide⟩) cur0 0
  let cur2 := bgsClimbStepC h tIdx 11 ow lf 1 (digs ⟨1, by decide⟩) (sig.edges ⟨1, by decide⟩) cur1 1
  bgsClimbStepC h tIdx 11 ow lf 0 (digs ⟨0, by decide⟩) (sig.edges ⟨0, by decide⟩) cur2 2

def bgsVerifyTopClimbF (h : Hash) (tIdx : BitVec 64) (u : Nat)
    (uPath0 : NodeC) (uPath : Fin 4 → NodeM) (leaf : NodeC) : BitVec 256 :=
  let p0 := if u % 2 = 0 then (leaf, uPath0) else (uPath0, leaf)
  let c0 := loNodeM (h (reqBgsTopMerge4 (u / 2) tIdx p0.1 p0.2))
  let climb (k : Nat) (hk : k < 4) (cur : NodeM) : NodeM :=
    let idx := u / 2 ^ (k + 1)
    let sib := uPath ⟨k, hk⟩
    let p := if idx % 2 = 0 then (cur, sib) else (sib, cur)
    loNodeM (h (reqBgsTopMerge (3 - k) (idx / 2) tIdx p.1 p.2))
  let c1 := climb 0 (by decide) c0
  let c2 := climb 1 (by decide) c1
  let c3 := climb 2 (by decide) c2
  let sib := uPath ⟨3, by decide⟩
  let p := if (u / 16) % 2 = 0 then (c3, sib) else (sib, c3)
  h (reqBgsTopMerge 0 0 tIdx p.1 p.2)

def bgsVerifyF (h : Hash) (d : HMsgDecoded) (uPath0 : NodeC) (uPath : Fin 4 → NodeM)
    (bgs0 : Fin 4 → NodeC) (bgsHi : Fin 4 → Fin 4 → NodeC)
    (bgs5 : BgsRoundG4Sig) (bgsLo : Fin 5 → Fin 4 → NodeC) (bgsL : BgsRoundG3Sig) : BitVec 256 :=
  let tIdx := BitVec.ofNat 64 d.pos.val
  let c11 := bgsClimbG3C h tIdx (bgsOwner d ⟨11, by decide⟩).addr d.edge11.val (rlDigit d.rkL) bgsL
  let c10 := bgsClimbGL4C h tIdx 10 (bgsOwner d ⟨10, by decide⟩).addr (d.edges11 ⟨10, by decide⟩).val (rglDigit (d.rkGL ⟨8, by decide⟩)) (bgsLo ⟨4, by decide⟩) c11
  let c9  := bgsClimbGL4C h tIdx 9  (bgsOwner d ⟨9, by decide⟩).addr  (d.edges11 ⟨9, by decide⟩).val  (rglDigit (d.rkGL ⟨7, by decide⟩)) (bgsLo ⟨3, by decide⟩) c10
  let c8  := bgsClimbGL4C h tIdx 8  (bgsOwner d ⟨8, by decide⟩).addr  (d.edges11 ⟨8, by decide⟩).val  (rglDigit (d.rkGL ⟨6, by decide⟩)) (bgsLo ⟨2, by decide⟩) c9
  let c7  := bgsClimbGL4C h tIdx 7  (bgsOwner d ⟨7, by decide⟩).addr  (d.edges11 ⟨7, by decide⟩).val  (rglDigit (d.rkGL ⟨5, by decide⟩)) (bgsLo ⟨1, by decide⟩) c8
  let c6  := bgsClimbGL4C h tIdx 6  (bgsOwner d ⟨6, by decide⟩).addr  (d.edges11 ⟨6, by decide⟩).val  (rglDigit (d.rkGL ⟨4, by decide⟩)) (bgsLo ⟨0, by decide⟩) c7
  let c5  := bgsClimbG4C  h tIdx    (bgsOwner d ⟨5, by decide⟩).addr  (d.edges11 ⟨5, by decide⟩).val  (rgDigit d.rkG5)                     bgs5                   c6
  let c4  := bgsClimbGL4C h tIdx 4  (bgsOwner d ⟨4, by decide⟩).addr  (d.edges11 ⟨4, by decide⟩).val  (rglDigit (d.rkGL ⟨3, by decide⟩)) (bgsHi ⟨3, by decide⟩) c5
  let c3  := bgsClimbGL4C h tIdx 3  (bgsOwner d ⟨3, by decide⟩).addr  (d.edges11 ⟨3, by decide⟩).val  (rglDigit (d.rkGL ⟨2, by decide⟩)) (bgsHi ⟨2, by decide⟩) c4
  let c2  := bgsClimbGL4C h tIdx 2  (bgsOwner d ⟨2, by decide⟩).addr  (d.edges11 ⟨2, by decide⟩).val  (rglDigit (d.rkGL ⟨1, by decide⟩)) (bgsHi ⟨1, by decide⟩) c3
  let c1  := bgsClimbGL4C h tIdx 1  (bgsOwner d ⟨1, by decide⟩).addr  (d.edges11 ⟨1, by decide⟩).val  (rglDigit (d.rkGL ⟨0, by decide⟩)) (bgsHi ⟨0, by decide⟩) c2
  let leaf0 := bgsClimbGL4C h tIdx 0 d.uInit.val (d.edges11 ⟨0, by decide⟩).val (r0Digit d.rk0) bgs0 c1
  bgsVerifyTopClimbF h tIdx d.uInit.val uPath0 uPath leaf0

def bgsSignF (h : Hash) (skSeed : Node) (dec : HMsgDecoded) : BgsSig :=
  let tIdx := BitVec.ofNat 64 dec.pos.val
  let uPath0 := bgsSignUPath0F h skSeed tIdx dec.uInit.val
  let uPath := bgsSignUPathF h skSeed tIdx dec.uInit.val
  let bgs0 := bgsSignRoundGL4F h skSeed tIdx 0 dec.uInit.val (dec.edges11 ⟨0, by decide⟩).val
    (r0Digit dec.rk0) (fun lf => bgsRoundRootC h skSeed tIdx 10 ((dec.uInit.val % 16) * 16 + lf))
  let bgsHi : Fin 4 → Fin 4 → NodeC := fun r =>
    let ri := r.val + 1
    let ow := (bgsOwner dec ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
    let lf := (dec.edges11 ⟨ri, by omega⟩).val
    let nextFn : Nat → NodeC := fun x => bgsRoundRootC h skSeed tIdx (9 - r.val) ((ow % 16) * 16 + x)
    bgsSignRoundGL4F h skSeed tIdx ri ow lf (rglDigit (dec.rkGL ⟨r.val, by omega⟩)) nextFn
  let ow5 := (bgsOwner dec ⟨5, by decide⟩).addr
  let bgs5 := bgsSignRoundG4F h skSeed tIdx ow5 (dec.edges11 ⟨5, by decide⟩).val
    (rgDigit dec.rkG5) (fun x => bgsRoundRootC h skSeed tIdx 5 ((ow5 % 16) * 16 + x))
  let bgsLo : Fin 5 → Fin 4 → NodeC := fun r =>
    let ri := r.val + 6
    let ow := (bgsOwner dec ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
    let lf := (dec.edges11 ⟨ri, by omega⟩).val
    let nextFn : Nat → NodeC := fun x => bgsRoundRootC h skSeed tIdx (4 - r.val) ((ow % 16) * 16 + x)
    bgsSignRoundGL4F h skSeed tIdx ri ow lf (rglDigit (dec.rkGL ⟨4 + r.val, by omega⟩)) nextFn
  let bgsL := bgsSignRoundG3F h skSeed tIdx (bgsOwner dec ⟨11, by decide⟩).addr dec.edge11.val
    (rlDigit dec.rkL)
  { uPath0, uPath, bgs0, bgsHi, bgs5, bgsLo, bgsL }

def bgsVerifySigF (h : Hash) (d : HMsgDecoded) (s : BgsSig) : BitVec 256 :=
  bgsVerifyF h d s.uPath0 s.uPath s.bgs0 s.bgsHi s.bgs5 s.bgsLo s.bgsL

/-! ### Hypertree signing and verification -/

def wotsSeedF (h : Hash) (skSeed : Node) (layer : Fin 4) (ta : BitVec 64) (lf chain : Nat) : NodeC :=
  seedNodeCFromPairExt (h (reqPrfWotsPair layer.val lf (chain / 2) ta skSeed))
    (h (reqPrfWotsExt layer.val lf ta skSeed)) chain

def wotsSeedPairsF (h : Hash) (skSeed : Node) (layer : Fin 4) (ta : BitVec 64) (lf : Nat) :
    Vector (BitVec 256) ((htL layer + 1) / 2) :=
  Vector.ofFn fun i => h (reqPrfWotsPair layer.val lf i.val ta skSeed)

private def wotsSeedAt (layer : Fin 4) (pairs : Vector (BitVec 256) ((htL layer + 1) / 2))
    (ext : BitVec 256) (chain : Fin (htL layer)) : NodeC :=
  seedNodeCFromPairExt (pairs[chain.val / 2]'(by have := chain.isLt; omega)) ext chain.val

@[simp] theorem wotsSeedAt_pairs (h : Hash) (skSeed : Node) (layer : Fin 4)
    (ta : BitVec 64) (lf : Nat) (c : Fin (htL layer)) :
    wotsSeedAt layer (wotsSeedPairsF h skSeed layer ta lf) (h (reqPrfWotsExt layer.val lf ta skSeed)) c =
      wotsSeedF h skSeed layer ta lf c.val := by
  simp [wotsSeedAt, wotsSeedPairsF, wotsSeedF]

def wotsLeafF (h : Hash) (skSeed : Node) (layer : Fin 4) (ta : BitVec 64) (lf : Nat) : NodeM :=
  let pairs := wotsSeedPairsF h skSeed layer ta lf
  let ext := h (reqPrfWotsExt layer.val lf ta skSeed)
  let ends : Fin (htL layer) → NodeC := fun c =>
    let sk0 := wotsSeedAt layer pairs ext c
    wotsChainF h layer lf c.val ta 0 sk0 (htW layer - 1)
  loNodeM (h (reqWotsCompress (htL layer) (htL_le_23 layer) layer.val lf ta ends))

theorem wotsLeafF_eq (h : Hash) (skSeed : Node) (l : Fin 4) (ta : BitVec 64) (lf : Nat) :
    wotsLeafF h skSeed l ta lf =
      loNodeM (h (reqWotsCompress (htL l) (htL_le_23 l) l.val lf ta fun c =>
        wotsChainF h l lf c.val ta 0 (wotsSeedF h skSeed l ta lf c.val) (htW l - 1))) := by
  unfold wotsLeafF
  dsimp only
  apply congrArg (fun f => loNodeM (h (reqWotsCompress (htL l) (htL_le_23 l) l.val lf ta f)))
  funext c
  rw [wotsSeedAt_pairs]

def xmssNodeMF (h : Hash) (skSeed : Node) (layer : Fin 4) (ta : BitVec 64) : Nat → Nat → NodeM
  | 0, p => wotsLeafF h skSeed layer ta p
  | k + 1, p =>
    let l := xmssNodeMF h skSeed layer ta k (2 * p)
    let r := xmssNodeMF h skSeed layer ta k (2 * p + 1)
    loNodeM (h (reqXmssNode layer.val (k + 1) p ta l r))

def xmssRoot256F (h : Hash) (skSeed : Node) (layer : Fin 4) (ta : BitVec 64) : BitVec 256 :=
  let h1 := htH layer - 1
  h (reqXmssNode layer.val (htH layer) 0 ta
    (xmssNodeMF h skSeed layer ta h1 0) (xmssNodeMF h skSeed layer ta h1 1))

def xmssAuthF (h : Hash) (skSeed : Node) (layer : Fin 4) (ta : BitVec 64) (lf : Nat) :
    Fin (htH layer) → NodeM :=
  fun k => xmssNodeMF h skSeed layer ta k.val ((lf / 2 ^ k.val) ^^^ 1)

def htTargetF (h : Hash) (skSeed : Node) (pos : Nat) (layer : Fin 4) : Nat :=
  carryTarget layer (xmssAuthF h skSeed layer (htTreeAddr pos layer) (htLeafIdx pos layer) (authZero layer))

theorem htTargetF_lt (h : Hash) (skSeed : Node) (pos : Nat) (layer : Fin 4) :
    htTargetF h skSeed pos layer < htT layer :=
  carryTarget_lt layer _

def xmssClimbMF (h : Hash) (layer : Fin 4) (lf : Nat) (ta : BitVec 64)
    (auth : Fin (htH layer) → NodeM) (leaf : NodeM) : (k : Nat) → k ≤ htH layer → NodeM
  | 0, _ => leaf
  | k + 1, hk =>
    let cur := xmssClimbMF h layer lf ta auth leaf k (by omega)
    let idx := lf / 2 ^ k
    let sib := auth ⟨k, by omega⟩
    let p := if idx % 2 = 0 then (cur, sib) else (sib, cur)
    loNodeM (h (reqXmssNode layer.val (k + 1) (idx / 2) ta p.1 p.2))

def findFtsCtrF (h : Hash) (baseSalt : Salt) (msg : Message) (t0 t1 : Fin BGS_T_MSG) : Option Nat :=
  findCtrAux (fun i => hmsgAcceptFor t0 t1 (h (reqHMsgFolded (foldSalt baseSalt i) msg)))
    (FTS_MAX_CTR + 1) 0

def findWotsCtrF (h : Hash) (layer : Fin 4) (lf : Nat) (ta : BitVec 64) (childRoot : BitVec 256)
    (target limit : Nat) : Option Nat :=
  findCtrAux (fun c => wotsAcceptAns layer (h (reqWotsDigest layer.val lf c ta childRoot)) target) limit 0

def signHtAtF (h : Hash) (skSeed : Node) (pos : Nat) (layer : Fin 4)
    (childRoot : BitVec 256) (ctr : Nat) : HtLayerSig layer :=
  let lf := htLeafIdx pos layer
  let ta := htTreeAddr pos layer
  let rawAuth := xmssAuthF h skSeed layer ta lf
  let a := h (reqWotsDigest layer.val lf ctr ta childRoot)
  let digs := unrankWots layer (wotsRank layer a)
  let pairs := wotsSeedPairsF h skSeed layer ta lf
  let ext := h (reqPrfWotsExt layer.val lf ta skSeed)
  { wots := fun c =>
      wotsChainF h layer lf c.val ta 0 (wotsSeedAt layer pairs ext c) (htW layer - 1 - digs c)
    auth := fun j => rawAuth ⟨j.val + 1, by
      have := j.isLt
      unfold authCount at *
      omega⟩
    authQuot := carryQuot layer (rawAuth (authZero layer))
    ctr := ctr }

def signHtLayerF (h : Hash) (skSeed : Node) (pos : Nat) (layer : Fin 4)
    (childRoot : BitVec 256) (used : Nat) : Option (HtLayerSig layer × BitVec 256) :=
  let lf := htLeafIdx pos layer
  let ta := htTreeAddr pos layer
  let limit := (Kq + 1 - used) * step layer
  (findWotsCtrF h layer lf ta childRoot (htTargetF h skSeed pos layer) limit).map
    (fun ctr => (signHtAtF h skSeed pos layer childRoot ctr, xmssRoot256F h skSeed layer ta))

def authFromFirst (l : Fin 4) (ls : HtLayerSig l) (auth0 : NodeM) (k : Fin (htH l)) : NodeM :=
  if hk : 1 ≤ k.val ∧ k.val ≤ authCount l then ls.auth ⟨k.val - 1, by omega⟩ else auth0

def verifyHtPrefixF (h : Hash) (pos : Nat) (layer : Fin 4) (childRoot : BitVec 256)
    (ls : HtLayerSig layer) : Option NodeM :=
  let lf := htLeafIdx pos layer
  let ta := htTreeAddr pos layer
  let a := h (reqWotsDigest layer.val lf ls.ctr ta childRoot)
  if !wotsValidAns layer a then none
  else do
    let auth0 ← carrySplice layer ls.authQuot (wotsPayload layer a)
    let digs := unrankWots layer (wotsRank layer a)
    let ends : Fin (htL layer) → NodeC := fun c =>
      wotsChainF h layer lf c.val ta (htW layer - 1 - digs c) (ls.wots c) (digs c)
    let leaf := loNodeM (h (reqWotsCompress (htL layer) (htL_le_23 layer) layer.val lf ta ends))
    pure (xmssClimbMF h layer lf ta (authFromFirst layer ls auth0) leaf
      (htH layer - 1) (Nat.sub_le ..))

def ordered {α : Type} (i : Nat) (cur sib : α) : α × α :=
  if i % 2 = 0 then (cur, sib) else (sib, cur)

def verifyHtLayer256F (h : Hash) (pos : Nat) (layer : Fin 4) (childRoot : BitVec 256)
    (ls : HtLayerSig layer) (hl : layer ≠ 3) : Option (BitVec 256) := do
  let cur ← verifyHtPrefixF h pos layer childRoot ls
  let idx := htLeafIdx pos layer / 2 ^ (htH layer - 1)
  let sib := ls.auth ⟨htH layer - 2, by unfold authCount; split <;> first | contradiction | have := htH_pos layer; fin_cases layer <;> decide⟩
  let p := ordered idx cur sib
  pure (h (reqXmssNode layer.val (htH layer) 0 (htTreeAddr pos layer) p.1 p.2))

def verifyTopCandidateF (h : Hash) (pk : PublicKey) (pos payload : Nat)
    (q : Fin qTopCap) (cur : NodeM) (b : Fin K_bf) : Bool :=
  let full := topCandidateNat q b payload
  let sibling := nodeMOfNat (if full < M_A then full else 0)
  let p := ordered (pos / 2 ^ 36) cur sibling
  let root := loNode (h (reqXmssNode 3 8 0 0#64 p.1 p.2))
  decide (full < M_A) && decide (packNode16 root = pk)

def verifyTopF (h : Hash) (pk : PublicKey) (pos payload : Nat) (q : Fin qTopCap) (cur : NodeM) : Bool :=
  ((List.finRange K_bf).map (verifyTopCandidateF h pk pos payload q cur)).any id

/-- An accepted top merge provides an in-range sibling candidate for the extraction proof. -/
theorem verifyTopF_witness (h : Hash) (pk : PublicKey) (pos payload : Nat)
    (q : Fin qTopCap) (cur : NodeM) (accept : verifyTopF h pk pos payload q cur = true) :
    ∃ b : Fin K_bf, topCandidateNat q b payload < M_A ∧
      let pair := ordered (pos / 2 ^ 36) cur (nodeMOfNat (topCandidateNat q b payload))
      packNode16 (loNode (h (reqXmssNode 3 8 0 0#64 pair.1 pair.2))) = pk := by
  unfold verifyTopF at accept
  obtain ⟨result, mem, hit⟩ := List.any_eq_true.mp accept
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
  change verifyTopCandidateF h pk pos payload q cur b = true at hit
  unfold verifyTopCandidateF at hit
  obtain ⟨hr, hm⟩ := (Bool.and_eq_true _ _).mp hit
  have inRange : topCandidateNat q b payload < M_A := of_decide_eq_true hr
  refine ⟨b, inRange, ?_⟩
  let root (n : Nat) :=
    let pair := ordered (pos / 2 ^ 36) cur (nodeMOfNat n)
    packNode16 (loNode (h (reqXmssNode 3 8 0 0#64 pair.1 pair.2)))
  have hr : root (if topCandidateNat q b payload < M_A then topCandidateNat q b payload else 0) = pk :=
    of_decide_eq_true hm
  exact (congrArg root (if_pos inRange)).symm.trans hr

def keygenF (h : Hash) (sk : SecretKey) : PublicKey :=
  packNode16 (loNode (xmssRoot256F h (skSeedOf sk) 3 0#64))

def topHalfF (h : Hash) (skSeed : Node) (side : Nat) : NodeM :=
  xmssNodeMF h skSeed 3 0#64 7 side

def signStructF (h : Hash) (sk : SecretKey) (msg : Message) : Option Sig :=
  let skSeed := skSeedOf sk
  let baseSalt := saltOf (h (reqPrfMsg (skPrfOf sk) msg))
  let left := topHalfF h skSeed 0
  let right := topHalfF h skSeed 1
  do
    let walkIdx ← findFtsCtrF h baseSalt msg (topTarget right) (topTarget left)
    let salt := foldSalt baseSalt walkIdx
    let d := decodeHMsg (h (reqHMsgFolded salt msg))
    let rBgs := bgsRoot256F h skSeed (BitVec.ofNat 64 d.pos.val)
    let (ls0, r0) ← signHtLayerF h skSeed d.pos.val 0 rBgs 0
    let q0 := ls0.ctr / step 0
    let (ls1, r1) ← signHtLayerF h skSeed d.pos.val 1 r0 q0
    let q01 := q0 + ls1.ctr / step 1
    let (ls2, r2) ← signHtLayerF h skSeed d.pos.val 2 r1 q01
    let q012 := q01 + ls2.ctr / step 2
    let (ls3, _) ← signHtLayerF h skSeed d.pos.val 3 r2 q012
    let ht : (l : Fin 4) → HtLayerSig l
      | ⟨0, _⟩ => ls0
      | ⟨1, _⟩ => ls1
      | ⟨2, _⟩ => ls2
      | ⟨3, _⟩ => ls3
    let sibling := if d.pos.val / 2 ^ 36 % 2 = 0 then right else left
    pure { toBgsSig := bgsSignF h skSeed d, salt, ht, topQuot := topQuot sibling }

def verifyStructF (h : Hash) (pk : PublicKey) (msg : Message) (s : Sig) : Bool := Id.run do
  if !s.validTail then return false
  let a := h (reqHMsgFolded s.salt msg)
  if !hmsgValid a then return false
  let d := decodeHMsg a
  let rBgs := bgsVerifySigF h d s.toBgsSig
  let some r0 := verifyHtLayer256F h d.pos.val 0 rBgs (s.ht 0) (by decide) | return false
  let some r1 := verifyHtLayer256F h d.pos.val 1 r0 (s.ht 1) (by decide) | return false
  let some r2 := verifyHtLayer256F h d.pos.val 2 r1 (s.ht 2) (by decide) | return false
  let some cur := verifyHtPrefixF h d.pos.val 3 r2 (s.ht 3) | return false
  return verifyTopF h pk d.pos.val (hmsgPayload a) s.topQuot cur

def signWireF [WireCodec] (h : Hash) (sk : SecretKey) (msg : Message) : Option (Bytes SIG_BYTES) :=
  (signStructF h sk msg).map WireCodec.encodeSig

def verifyWireF [WireCodec] (h : Hash) (pk : PublicKey) (msg : Message) (raw : Bytes SIG_BYTES) : Bool :=
  verifyStructF h pk msg (WireCodec.decodeSig raw)

/-! ### Deterministic Correctness (`verify_sign_eq_true`, `signStructF_wellFormed`) -/

private theorem xor_one_pair (a : Nat) :
    (if a % 2 = 0 then (a, a ^^^ 1) else (a ^^^ 1, a)) = (2 * (a / 2), 2 * (a / 2) + 1) := by
  have hx0 : ∀ k, (2 * k) ^^^ 1 = 2 * k + 1 := by
    intro k; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_xor]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ m =>
      have h1 : Nat.testBit 1 (m + 1) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have : 1 < 2 ^ (m + 1) := by
          have : 2 ≤ 2 ^ (m + 1) := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos m)
          omega
        simp [Nat.div_eq_of_lt this]
      have heq : (2 * k + 1) / 2 ^ (m + 1) = (2 * k) / 2 ^ (m + 1) := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        congr 1; omega
      rw [h1, Bool.xor_false]
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, heq]
  have hx1 : ∀ k, (2 * k + 1) ^^^ 1 = 2 * k := by
    intro k
    have := congrArg (· ^^^ 1) (hx0 k)
    simpa [Nat.xor_assoc] using this.symm
  have hdm := Nat.div_add_mod a 2
  by_cases h : a % 2 = 0
  · have ha : a = 2 * (a / 2) := by omega
    simp only [h, ↓reduceIte]; conv_lhs => rw [ha]; rw [hx0]
  · have ha : a = 2 * (a / 2) + 1 := by omega
    simp only [h, ↓reduceIte]; conv_lhs => rw [ha]; rw [hx1]

private theorem merge_pair_eq {α : Type} (f : Nat → α) (a : Nat) :
    (if a % 2 = 0 then (f a, f (a ^^^ 1)) else (f (a ^^^ 1), f a)) =
    (f (2 * (a / 2)), f (2 * (a / 2) + 1)) := by
  have hpair := xor_one_pair a
  by_cases h : a % 2 = 0
  · simp only [h, ↓reduceIte] at hpair ⊢
    exact Prod.ext (congrArg f (Prod.mk.inj hpair).1) (congrArg f (Prod.mk.inj hpair).2)
  · simp only [h, ↓reduceIte] at hpair ⊢
    exact Prod.ext (congrArg f (Prod.mk.inj hpair).1) (congrArg f (Prod.mk.inj hpair).2)

private theorem bgsSubtreeF_climbGL4 (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (ri ow lf : Nat) (hri11 : ri ≠ 11) (hri5 : ri ≠ 5) (hlf : lf < 16)
    (digs : Fin 4 → Nat) (hle : ∀ j : Fin 4, digs j ≤ rowCap ri j.val)
    (nextRoot : Nat → NodeC) :
    bgsClimbGL4C h tIdx ri ow lf digs (bgsSignRoundGL4F h skSeed tIdx ri ow lf digs nextRoot) (nextRoot lf) =
    bgsSubtreeF h skSeed tIdx ri ow nextRoot 4 0 := by
  unfold bgsClimbGL4C bgsSignRoundGL4F
  dsimp only
  have hr4 : rowDepth ri = 4 := by simp [rowDepth, hri11]
  have hgF : rowHasGuard ri = false := by simp [rowHasGuard, hri5, hri11]
  have hleaf : loNodeC (h (reqBgsLeaf ri ow lf tIdx zeroNodeC (nextRoot lf))) =
      bgsSubtreeF h skSeed tIdx ri ow nextRoot 0 (lf / 2 ^ 0) := by
    rw [show lf / 2 ^ 0 = lf by simp]
    unfold bgsSubtreeF
    rw [hgF]
    rfl
  rw [hleaf]
  have hstep (k : Nat) (hk : k < 4) :
      bgsClimbStepC h tIdx ri ow lf (3 - k) (digs ⟨3 - k, by omega⟩)
        (bgsEdgeChainF h ri ow (3 - k) ((lf / 2 ^ (3 - (3 - k))) ^^^ 1) tIdx 0
          (bgsSubtreeF h skSeed tIdx ri ow nextRoot (3 - (3 - k)) ((lf / 2 ^ (3 - (3 - k))) ^^^ 1))
          (rowCap ri (3 - k) - digs ⟨3 - k, by omega⟩))
        (bgsSubtreeF h skSeed tIdx ri ow nextRoot k (lf / 2 ^ k)) k =
      bgsSubtreeF h skSeed tIdx ri ow nextRoot (k + 1) ((lf / 2 ^ k) / 2) := by
    unfold bgsClimbStepC; dsimp only
    have hk' : 3 - (3 - k) = k := by omega
    rw [hk']
    have hadd := bgsEdgeChainF_add h ri ow (3 - k) ((lf / 2 ^ k) ^^^ 1) tIdx 0
      (bgsSubtreeF h skSeed tIdx ri ow nextRoot k ((lf / 2 ^ k) ^^^ 1))
      (rowCap ri (3 - k) - digs ⟨3 - k, by omega⟩) (digs ⟨3 - k, by omega⟩)
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨3 - k, by omega⟩)] at hadd
    rw [hadd, merge_pair_eq (fun x => bgsEdgeChainF h ri ow (3 - k) x tIdx 0
      (bgsSubtreeF h skSeed tIdx ri ow nextRoot k x) (rowCap ri (3 - k))) (lf / 2 ^ k)]
    have hsub : 4 - (k + 1) = 3 - k := by omega
    conv_rhs => unfold bgsSubtreeF; dsimp only
    rw [hr4, hsub]
  have h0 := hstep 0 (by decide)
  have h1 := hstep 1 (by decide)
  have h2 := hstep 2 (by decide)
  have h3 := hstep 3 (by decide)
  have hd1 : lf / 2 ^ 0 / 2 = lf / 2 ^ 1 := by simp
  have hd2 : lf / 2 ^ 1 / 2 = lf / 2 ^ 2 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd3 : lf / 2 ^ 2 / 2 = lf / 2 ^ 3 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd4 : lf / 2 ^ 3 / 2 = 0 := by rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hlf
  rw [h0, hd1, h1, hd2, h2, hd3, h3, hd4]

private theorem bgsSubtreeF_climbG4 (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (ow lf : Nat) (hlf : lf < 16)
    (digs : Fin 5 → Nat) (hle : ∀ j : Fin 5, digs j ≤ capListG j.val)
    (nextRoot : Nat → NodeC) :
    bgsClimbG4C h tIdx ow lf digs (bgsSignRoundG4F h skSeed tIdx ow lf digs nextRoot) (nextRoot lf) =
    bgsSubtreeF h skSeed tIdx 5 ow nextRoot 4 0 := by
  unfold bgsClimbG4C bgsSignRoundG4F
  have hrc5 : rowCap 5 = capListG := funext fun _ => rfl
  dsimp only
  have hg := bgsGuardChainF_add h 5 ow lf tIdx 0
    (loNodeC (h (reqPrfBgs 5 ow lf tIdx skSeed)))
    (capListG 4 - digs ⟨4, by decide⟩) (digs ⟨4, by decide⟩)
  rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨4, by decide⟩)] at hg
  rw [hg]
  have hleaf : loNodeC (h (reqBgsLeaf 5 ow lf tIdx
      (bgsGuardChainF h 5 ow lf tIdx 0 (loNodeC (h (reqPrfBgs 5 ow lf tIdx skSeed))) (capListG 4))
      (nextRoot lf))) = bgsSubtreeF h skSeed tIdx 5 ow nextRoot 0 (lf / 2 ^ 0) := by
    rw [show lf / 2 ^ 0 = lf by simp]
    simp [bgsSubtreeF, rowHasGuard, rowDepth, rowCap]
  rw [hleaf]
  have hstep (k : Nat) (hk : k < 4) :
      bgsClimbStepC h tIdx 5 ow lf (3 - k) (digs ⟨3 - k, by omega⟩)
        (bgsEdgeChainF h 5 ow (3 - k) ((lf / 2 ^ (3 - (3 - k))) ^^^ 1) tIdx 0
          (bgsSubtreeF h skSeed tIdx 5 ow nextRoot (3 - (3 - k)) ((lf / 2 ^ (3 - (3 - k))) ^^^ 1))
          (capListG (3 - k) - digs ⟨3 - k, by omega⟩))
        (bgsSubtreeF h skSeed tIdx 5 ow nextRoot k (lf / 2 ^ k)) k =
      bgsSubtreeF h skSeed tIdx 5 ow nextRoot (k + 1) ((lf / 2 ^ k) / 2) := by
    unfold bgsClimbStepC; dsimp only
    have hk' : 3 - (3 - k) = k := by omega
    rw [hk', hrc5]
    have hadd := bgsEdgeChainF_add h 5 ow (3 - k) ((lf / 2 ^ k) ^^^ 1) tIdx 0
      (bgsSubtreeF h skSeed tIdx 5 ow nextRoot k ((lf / 2 ^ k) ^^^ 1))
      (capListG (3 - k) - digs ⟨3 - k, by omega⟩) (digs ⟨3 - k, by omega⟩)
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨3 - k, by omega⟩)] at hadd
    rw [hadd, merge_pair_eq (fun x => bgsEdgeChainF h 5 ow (3 - k) x tIdx 0
      (bgsSubtreeF h skSeed tIdx 5 ow nextRoot k x) (capListG (3 - k))) (lf / 2 ^ k)]
    have hsub : 4 - (k + 1) = 3 - k := by omega
    have hrd5 : rowDepth 5 = 4 := rfl
    conv_rhs => unfold bgsSubtreeF; dsimp only
    rw [hrd5, hsub, hrc5]
  have h0 := hstep 0 (by decide)
  have h1 := hstep 1 (by decide)
  have h2 := hstep 2 (by decide)
  have h3 := hstep 3 (by decide)
  have hd1 : lf / 2 ^ 0 / 2 = lf / 2 ^ 1 := by simp
  have hd2 : lf / 2 ^ 1 / 2 = lf / 2 ^ 2 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd3 : lf / 2 ^ 2 / 2 = lf / 2 ^ 3 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd4 : lf / 2 ^ 3 / 2 = 0 := by rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hlf
  rw [h0, hd1, h1, hd2, h2, hd3, h3, hd4]

private theorem bgsSubtreeF_climbG3 (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (ow lf : Nat) (hlf : lf < 8)
    (digs : Fin 4 → Nat) (hle : ∀ j : Fin 4, digs j ≤ capListL j.val) :
    bgsClimbG3C h tIdx ow lf digs (bgsSignRoundG3F h skSeed tIdx ow lf digs) =
    bgsRoundRootC h skSeed tIdx 0 ow := by
  unfold bgsClimbG3C bgsSignRoundG3F bgsRoundRootC
  have hrc11 : rowCap 11 = capListL := funext fun _ => rfl
  dsimp only
  have hg := bgsGuardChainF_add h 11 ow lf tIdx 0
    (loNodeC (h (reqPrfBgs 11 ow lf tIdx skSeed)))
    (capListL 3 - digs ⟨3, by decide⟩) (digs ⟨3, by decide⟩)
  rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨3, by decide⟩)] at hg
  rw [hg]
  have hleaf : loNodeC (h (reqBgsLeaf 11 ow lf tIdx
      (bgsGuardChainF h 11 ow lf tIdx 0 (loNodeC (h (reqPrfBgs 11 ow lf tIdx skSeed))) (capListL 3))
      zeroNodeC)) = bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) 0 (lf / 2 ^ 0) := by
    rw [show lf / 2 ^ 0 = lf by simp]
    simp [bgsSubtreeF, rowHasGuard, rowDepth, rowCap]
  rw [hleaf]
  have hstep (k : Nat) (hk : k < 3) :
      bgsClimbStepC h tIdx 11 ow lf (2 - k) (digs ⟨2 - k, by omega⟩)
        (bgsEdgeChainF h 11 ow (2 - k) ((lf / 2 ^ (2 - (2 - k))) ^^^ 1) tIdx 0
          (bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) (2 - (2 - k)) ((lf / 2 ^ (2 - (2 - k))) ^^^ 1))
          (capListL (2 - k) - digs ⟨2 - k, by omega⟩))
        (bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) k (lf / 2 ^ k)) k =
      bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) (k + 1) ((lf / 2 ^ k) / 2) := by
    unfold bgsClimbStepC; dsimp only
    have hk' : 2 - (2 - k) = k := by omega
    rw [hk', hrc11]
    have hadd := bgsEdgeChainF_add h 11 ow (2 - k) ((lf / 2 ^ k) ^^^ 1) tIdx 0
      (bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) k ((lf / 2 ^ k) ^^^ 1))
      (capListL (2 - k) - digs ⟨2 - k, by omega⟩) (digs ⟨2 - k, by omega⟩)
    rw [Nat.zero_add, Nat.sub_add_cancel (hle ⟨2 - k, by omega⟩)] at hadd
    rw [hadd, merge_pair_eq (fun x => bgsEdgeChainF h 11 ow (2 - k) x tIdx 0
      (bgsSubtreeF h skSeed tIdx 11 ow (fun _ => zeroNodeC) k x) (capListL (2 - k))) (lf / 2 ^ k)]
    have hsub : 3 - (k + 1) = 2 - k := by omega
    have hrd11 : rowDepth 11 = 3 := rfl
    conv_rhs => unfold bgsSubtreeF; dsimp only
    rw [hrd11, hsub, hrc11]
  have h0 := hstep 0 (by decide)
  have h1 := hstep 1 (by decide)
  have h2 := hstep 2 (by decide)
  have hd1 : lf / 2 ^ 0 / 2 = lf / 2 ^ 1 := by simp
  have hd2 : lf / 2 ^ 1 / 2 = lf / 2 ^ 2 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd3 : lf / 2 ^ 2 / 2 = 0 := by rw [Nat.div_div_eq_div_mul]; exact Nat.div_eq_of_lt hlf
  rw [h0, hd1, h1, hd2, h2, hd3]

private theorem bgsVerifyTopClimbF_eq (h : Hash) (skSeed : Node) (tIdx : BitVec 64)
    (u : Nat) (hu : u < 32) :
    bgsVerifyTopClimbF h tIdx u (bgsSignUPath0F h skSeed tIdx u)
      (bgsSignUPathF h skSeed tIdx u) (bgsTopLeafC h skSeed tIdx u) =
    bgsRoot256F h skSeed tIdx := by
  unfold bgsVerifyTopClimbF bgsSignUPath0F bgsSignUPathF bgsRoot256F
  have h0 :
      let p0 := if u % 2 = 0 then (bgsTopLeafC h skSeed tIdx u, bgsTopLeafC h skSeed tIdx (u ^^^ 1))
                else (bgsTopLeafC h skSeed tIdx (u ^^^ 1), bgsTopLeafC h skSeed tIdx u)
      loNodeM (h (reqBgsTopMerge4 (u / 2) tIdx p0.1 p0.2)) =
      bgsTopNodeM h skSeed tIdx 0 (u / 2) := by
    dsimp only
    rw [merge_pair_eq (fun x => bgsTopLeafC h skSeed tIdx x) u]
    rfl
  have hstep (k : Nat) (hk : k < 3) :
      let idx := u / 2 ^ (k + 1)
      let cur := bgsTopNodeM h skSeed tIdx k idx
      let sib := bgsTopNodeM h skSeed tIdx k (idx ^^^ 1)
      let p := if idx % 2 = 0 then (cur, sib) else (sib, cur)
      loNodeM (h (reqBgsTopMerge (3 - k) (idx / 2) tIdx p.1 p.2)) =
      bgsTopNodeM h skSeed tIdx (k + 1) (idx / 2) := by
    dsimp only
    rw [merge_pair_eq (fun x => bgsTopNodeM h skSeed tIdx k x) (u / 2 ^ (k + 1))]
    have hsub : 4 - (k + 1) = 3 - k := by omega
    simp only [bgsTopNodeM]; rw [hsub]
  have h1 := hstep 0 (by decide)
  have h2 := hstep 1 (by decide)
  have h3 := hstep 2 (by decide)
  dsimp only
  rw [h0]
  have hd1 : u / 2 ^ 1 = u / 2 := by simp
  have hd2 : u / 2 / 2 = u / 2 ^ 2 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd3 : u / 2 ^ 2 / 2 = u / 2 ^ 3 := by rw [Nat.div_div_eq_div_mul]; rfl
  have hd4 : u / 2 ^ 3 / 2 = u / 16 := by rw [Nat.div_div_eq_div_mul]; rfl
  rw [← hd1, h1, hd1, hd2, h2, hd3, h3, hd4]
  have hmp := merge_pair_eq (fun x => bgsTopNodeM h skSeed tIdx 3 x) (u / 16)
  have hd5 : (u / 16) / 2 = 0 := by omega
  rw [hd5] at hmp
  rw [show (2 + 1 : Nat) = 3 by decide, show (2 ^ 4 : Nat) = 16 by decide]
  rw [hmp]

private theorem xmssClimbMF_eq (h : Hash) (skSeed : Node) (layer : Fin 4) (ta : BitVec 64)
    (lf : Nat) (k : Nat) (hk : k ≤ htH layer) :
    xmssClimbMF h layer lf ta (xmssAuthF h skSeed layer ta lf)
      (wotsLeafF h skSeed layer ta lf) k hk =
    xmssNodeMF h skSeed layer ta k (lf / 2 ^ k) := by
  induction k with
  | zero => simp [xmssClimbMF, xmssNodeMF]
  | succ k ih =>
    unfold xmssClimbMF
    dsimp only
    rw [ih (by omega)]
    unfold xmssAuthF
    rw [merge_pair_eq (fun x => xmssNodeMF h skSeed layer ta k x) (lf / 2 ^ k)]
    have hdiv : (lf / 2 ^ k) / 2 = lf / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hdiv]
    rfl

theorem bgsVerify_sign (h : Hash) (skSeed : Node) (dec : HMsgDecoded) :
    bgsVerifySigF h dec (bgsSignF h skSeed dec) =
      bgsRoot256F h skSeed (BitVec.ofNat 64 dec.pos.val) := by
  unfold bgsVerifySigF bgsSignF
  dsimp only
  set tIdx := BitVec.ofNat 64 dec.pos.val
  unfold bgsVerifyF
  have hr11 : bgsClimbG3C h tIdx (bgsOwner dec ⟨11, by decide⟩).addr dec.edge11.val (rlDigit dec.rkL)
      (bgsSignRoundG3F h skSeed tIdx (bgsOwner dec ⟨11, by decide⟩).addr dec.edge11.val (rlDigit dec.rkL)) =
      bgsRoundRootC h skSeed tIdx 0 (bgsOwner dec ⟨11, by decide⟩).addr :=
    bgsSubtreeF_climbG3 h skSeed tIdx _ _ dec.edge11.isLt _ (fun j => by
      have := rlDigit_le dec.rkL j
      fin_cases j <;> simpa [capListL, rlCaps] using this)
  have hstepLo (r : Fin 5) :
      let ri := r.val + 6
      let ow := (bgsOwner dec ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
      let lf := (dec.edges11 ⟨ri, by omega⟩).val
      let nextFn : Nat → NodeC := fun x => bgsRoundRootC h skSeed tIdx (4 - r.val) ((ow % 16) * 16 + x)
      bgsClimbGL4C h tIdx ri ow lf (rglDigit (dec.rkGL ⟨4 + r.val, by omega⟩))
        (bgsSignRoundGL4F h skSeed tIdx ri ow lf (rglDigit (dec.rkGL ⟨4 + r.val, by omega⟩)) nextFn)
        (bgsRoundRootC h skSeed tIdx (4 - r.val) (bgsOwner dec ⟨ri + 1, by unfold BGS_ROUNDS; omega⟩).addr) =
      bgsRoundRootC h skSeed tIdx (5 - r.val) ow := by
    dsimp only
    have hsh : (bgsOwner dec ⟨r.val + 7, by unfold BGS_ROUNDS; omega⟩).addr =
        ((bgsOwner dec ⟨r.val + 6, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 +
          (dec.edges11 ⟨r.val + 6, by omega⟩).val := by
      rw [bgsOwner_succ dec ⟨r.val + 6, by omega⟩, Owner.shift_addr]
    rw [hsh]
    have hcl := bgsSubtreeF_climbGL4 h skSeed tIdx (r.val + 6)
      (bgsOwner dec ⟨r.val + 6, by unfold BGS_ROUNDS; omega⟩).addr
      (dec.edges11 ⟨r.val + 6, by omega⟩).val (by omega) (by omega)
      (dec.edges11 ⟨r.val + 6, by omega⟩).isLt (rglDigit (dec.rkGL ⟨4 + r.val, by omega⟩))
      (fun j => by
        have := rglDigit_le (dec.rkGL ⟨4 + r.val, by omega⟩) j
        unfold rowCap
        simp only [show r.val + 6 ≠ 0 by omega, show r.val + 6 ≠ 5 by omega,
          show r.val + 6 ≠ 11 by omega, ↓reduceIte]
        fin_cases j <;> simpa [capListGL, rglCaps] using this)
      (fun x => bgsRoundRootC h skSeed tIdx (4 - r.val)
        (((bgsOwner dec ⟨r.val + 6, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 + x))
    rw [hcl]
    have h5 : 5 - r.val = (4 - r.val) + 1 := by omega
    rw [h5]; conv_rhs => unfold bgsRoundRootC
    have h11 : 11 - ((4 - r.val) + 1) = r.val + 6 := by omega
    simp only [h11]
  have hr5 : bgsClimbG4C h tIdx (bgsOwner dec ⟨5, by decide⟩).addr
      (dec.edges11 ⟨5, by decide⟩).val (rgDigit dec.rkG5)
      (bgsSignRoundG4F h skSeed tIdx (bgsOwner dec ⟨5, by decide⟩).addr
        (dec.edges11 ⟨5, by decide⟩).val (rgDigit dec.rkG5)
        (fun x => bgsRoundRootC h skSeed tIdx 5 (((bgsOwner dec ⟨5, by decide⟩).addr % 16) * 16 + x)))
      (bgsRoundRootC h skSeed tIdx 5 (bgsOwner dec ⟨6, by decide⟩).addr) =
      bgsRoundRootC h skSeed tIdx 6 (bgsOwner dec ⟨5, by decide⟩).addr := by
    have hsh : (bgsOwner dec ⟨6, by decide⟩).addr =
        ((bgsOwner dec ⟨5, by decide⟩).addr % 16) * 16 + (dec.edges11 ⟨5, by decide⟩).val := by
      rw [bgsOwner_succ dec ⟨5, by decide⟩, Owner.shift_addr]
    rw [hsh]
    have hcl := bgsSubtreeF_climbG4 h skSeed tIdx (bgsOwner dec ⟨5, by decide⟩).addr
      (dec.edges11 ⟨5, by decide⟩).val (dec.edges11 ⟨5, by decide⟩).isLt (rgDigit dec.rkG5)
      (fun j => by
        have := rgDigit_le dec.rkG5 j
        fin_cases j <;> simpa [capListG, rgCaps] using this)
      (fun x => bgsRoundRootC h skSeed tIdx 5 (((bgsOwner dec ⟨5, by decide⟩).addr % 16) * 16 + x))
    rw [hcl]; rfl
  have hstepHi (r : Fin 4) :
      let ri := r.val + 1
      let ow := (bgsOwner dec ⟨ri, by unfold BGS_ROUNDS; omega⟩).addr
      let lf := (dec.edges11 ⟨ri, by omega⟩).val
      let nextFn : Nat → NodeC := fun x => bgsRoundRootC h skSeed tIdx (9 - r.val) ((ow % 16) * 16 + x)
      bgsClimbGL4C h tIdx ri ow lf (rglDigit (dec.rkGL ⟨r.val, by omega⟩))
        (bgsSignRoundGL4F h skSeed tIdx ri ow lf (rglDigit (dec.rkGL ⟨r.val, by omega⟩)) nextFn)
        (bgsRoundRootC h skSeed tIdx (9 - r.val) (bgsOwner dec ⟨ri + 1, by unfold BGS_ROUNDS; omega⟩).addr) =
      bgsRoundRootC h skSeed tIdx (10 - r.val) ow := by
    dsimp only
    have hsh : (bgsOwner dec ⟨r.val + 2, by unfold BGS_ROUNDS; omega⟩).addr =
        ((bgsOwner dec ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 +
          (dec.edges11 ⟨r.val + 1, by omega⟩).val := by
      rw [bgsOwner_succ dec ⟨r.val + 1, by omega⟩, Owner.shift_addr]
    rw [hsh]
    have hcl := bgsSubtreeF_climbGL4 h skSeed tIdx (r.val + 1)
      (bgsOwner dec ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr
      (dec.edges11 ⟨r.val + 1, by omega⟩).val (by omega) (by omega)
      (dec.edges11 ⟨r.val + 1, by omega⟩).isLt (rglDigit (dec.rkGL ⟨r.val, by omega⟩))
      (fun j => by
        have := rglDigit_le (dec.rkGL ⟨r.val, by omega⟩) j
        unfold rowCap
        simp only [show r.val + 1 ≠ 0 by omega, show r.val + 1 ≠ 5 by omega,
          show r.val + 1 ≠ 11 by omega, ↓reduceIte]
        fin_cases j <;> simpa [capListGL, rglCaps] using this)
      (fun x => bgsRoundRootC h skSeed tIdx (9 - r.val)
        (((bgsOwner dec ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩).addr % 16) * 16 + x))
    rw [hcl]
    have h10 : 10 - r.val = (9 - r.val) + 1 := by omega
    rw [h10]; conv_rhs => unfold bgsRoundRootC
    have h11 : 11 - ((9 - r.val) + 1) = r.val + 1 := by omega
    simp only [h11]
  have hr10 := hstepLo ⟨4, by decide⟩
  have hr9  := hstepLo ⟨3, by decide⟩
  have hr8  := hstepLo ⟨2, by decide⟩
  have hr7  := hstepLo ⟨1, by decide⟩
  have hr6  := hstepLo ⟨0, by decide⟩
  have hr4  := hstepHi ⟨3, by decide⟩
  have hr3  := hstepHi ⟨2, by decide⟩
  have hr2  := hstepHi ⟨1, by decide⟩
  have hr1  := hstepHi ⟨0, by decide⟩
  dsimp only at hr10 hr9 hr8 hr7 hr6 hr4 hr3 hr2 hr1 ⊢
  rw [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
  have hsh0 : (bgsOwner dec ⟨1, by decide⟩).addr =
      (dec.uInit.val % 16) * 16 + (dec.edges11 ⟨0, by decide⟩).val := by
    rw [bgsOwner_succ dec ⟨0, by decide⟩, bgsOwner_zero, Owner.shift_addr, initOwner_addr]
  rw [hsh0]
  have hr0 := bgsSubtreeF_climbGL4 h skSeed tIdx 0 dec.uInit.val (dec.edges11 ⟨0, by decide⟩).val
    (by decide) (by decide)
    (dec.edges11 ⟨0, by decide⟩).isLt (r0Digit dec.rk0) (fun j => by
      have := r0Digit_le dec.rk0 j
      fin_cases j <;> simpa [rowCap, capList0, r0Caps] using this)
    (fun lf => bgsRoundRootC h skSeed tIdx 10 ((dec.uInit.val % 16) * 16 + lf))
  rw [hr0]
  exact bgsVerifyTopClimbF_eq h skSeed tIdx dec.uInit.val dec.uInit.isLt

private theorem xmssClimbMF_congr (h : Hash) (l : Fin 4) (lf : Nat) (ta : BitVec 64)
    (a b : Fin (htH l) → NodeM) (leaf : NodeM) (k : Nat) (hk : k ≤ htH l)
    (he : ∀ i, i.val < k → a i = b i) :
    xmssClimbMF h l lf ta a leaf k hk = xmssClimbMF h l lf ta b leaf k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold xmssClimbMF
    dsimp only
    rw [ih (by omega) (fun i hi => he i (by omega)), he ⟨k, by omega⟩ (by simp)]

private theorem authCount_lower (l : Fin 4) : htH l - 2 ≤ authCount l := by
  fin_cases l <;> decide

private theorem authCount_full (l : Fin 4) (hl : l ≠ 3) : authCount l = htH l - 1 := by
  simp [authCount, hl]

private theorem verifyHtPrefixF_signAt (h : Hash) (skSeed : Node) (pos : Nat) (l : Fin 4)
    (child : BitVec 256) (ctr : Nat)
    (ha : wotsAcceptAns l (h (reqWotsDigest l.val (htLeafIdx pos l) ctr (htTreeAddr pos l) child))
      (htTargetF h skSeed pos l) = true) :
    verifyHtPrefixF h pos l child (signHtAtF h skSeed pos l child ctr) =
      some (xmssNodeMF h skSeed l (htTreeAddr pos l) (htH l - 1)
        (htLeafIdx pos l / 2 ^ (htH l - 1))) := by
  set lf := htLeafIdx pos l
  set ta := htTreeAddr pos l
  set raw := xmssAuthF h skSeed l ta lf
  set a := h (reqWotsDigest l.val lf ctr ta child)
  set ds := unrankWots l (wotsRank l a)
  have he := (wotsAcceptAns_iff ..).mp ha
  change wotsValidAns l a = true ∧ wotsPayload l a = carryTarget l (raw (authZero l)) at he
  have hc : carrySplice l (carryQuot l (raw (authZero l))) (wotsPayload l a) =
      some (raw (authZero l)) := by
    rw [he.2, carrySplice_eq]
  have hw (c : Fin (htL l)) :
      wotsChainF h l lf c.val ta (htW l - 1 - ds c)
        (wotsChainF h l lf c.val ta 0 (wotsSeedF h skSeed l ta lf c.val) (htW l - 1 - ds c)) (ds c) =
      wotsChainF h l lf c.val ta 0 (wotsSeedF h skSeed l ta lf c.val) (htW l - 1) := by
    have hd : ds c < htW l := unrankWots_lt l _ c
    have hh := wotsChainF_add h l lf c.val ta 0 (wotsSeedF h skSeed l ta lf c.val)
      (htW l - 1 - ds c) (ds c)
    simpa only [Nat.zero_add, Nat.sub_add_cancel (by omega : ds c ≤ htW l - 1)] using hh
  have hauth (i : Fin (htH l)) (hi : i.val < htH l - 1) :
      authFromFirst l (signHtAtF h skSeed pos l child ctr) (raw (authZero l)) i = raw i := by
    by_cases h0 : i.val = 0
    · have hEq : i = authZero l := Fin.ext h0
      subst i
      simp [authFromFirst, authZero]
    · have hb := authCount_lower l
      have hgood : 1 ≤ i.val ∧ i.val ≤ authCount l := by omega
      unfold authFromFirst
      rw [dif_pos hgood]
      change raw ⟨i.val - 1 + 1, _⟩ = raw i
      exact congrArg raw (Fin.ext (by dsimp only; omega))
  unfold verifyHtPrefixF
  change (if !wotsValidAns l a then none else
    (carrySplice l (carryQuot l (raw (authZero l))) (wotsPayload l a)).bind _) = _
  rw [he.1]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc, Option.bind_some, Pure.pure]
  change some (xmssClimbMF h l lf ta (authFromFirst l (signHtAtF h skSeed pos l child ctr) (raw (authZero l)))
    (loNodeM (h (reqWotsCompress (htL l) (htL_le_23 l) l.val lf ta
      (fun c => wotsChainF h l lf c.val ta (htW l - 1 - ds c)
        ((signHtAtF h skSeed pos l child ctr).wots c) (ds c))))) (htH l - 1) _) = _
  have hends : (fun c : Fin (htL l) =>
      wotsChainF h l lf c.val ta (htW l - 1 - ds c) ((signHtAtF h skSeed pos l child ctr).wots c) (ds c)) =
      (fun c : Fin (htL l) => wotsChainF h l lf c.val ta 0 (wotsSeedF h skSeed l ta lf c.val) (htW l - 1)) := by
    funext c
    simpa only [signHtAtF, wotsSeedAt_pairs] using hw c
  rw [hends]
  have hleaf : loNodeM (h (reqWotsCompress (htL l) (htL_le_23 l) l.val lf ta
      (fun c => wotsChainF h l lf c.val ta 0 (wotsSeedF h skSeed l ta lf c.val) (htW l - 1)))) =
      wotsLeafF h skSeed l ta lf := by
    have hen : (fun c : Fin (htL l) =>
        wotsChainF h l lf c.val ta 0 (wotsSeedAt l (wotsSeedPairsF h skSeed l ta lf)
          (h (reqPrfWotsExt l.val lf ta skSeed)) c) (htW l - 1)) =
        (fun c : Fin (htL l) =>
          wotsChainF h l lf c.val ta 0 (wotsSeedF h skSeed l ta lf c.val) (htW l - 1)) := by
      funext c
      rw [wotsSeedAt_pairs]
    unfold wotsLeafF
    dsimp only
    rw [hen]
  rw [hleaf]
  rw [xmssClimbMF_congr h l lf ta _ raw _ _ _ hauth]
  rw [xmssClimbMF_eq]

private theorem verifyHtLayer256F_signAt (h : Hash) (skSeed : Node) (pos : Nat) (l : Fin 4)
    (child : BitVec 256) (ctr : Nat) (hl : l ≠ 3)
    (ha : wotsAcceptAns l (h (reqWotsDigest l.val (htLeafIdx pos l) ctr (htTreeAddr pos l) child))
      (htTargetF h skSeed pos l) = true) :
    verifyHtLayer256F h pos l child (signHtAtF h skSeed pos l child ctr) hl =
      some (xmssRoot256F h skSeed l (htTreeAddr pos l)) := by
  have hp := verifyHtPrefixF_signAt h skSeed pos l child ctr ha
  unfold verifyHtLayer256F
  rw [hp]
  dsimp only [Bind.bind, Option.bind, Pure.pure]
  set lf := htLeafIdx pos l
  set ta := htTreeAddr pos l
  set height := htH l - 1
  have hidx : lf / 2 ^ height < 2 := by
    have hpos := htH_pos l
    have hh : height + 1 = htH l := by dsimp [height]; omega
    apply Nat.div_lt_of_lt_mul
    rw [← pow_succ, hh]
    exact Nat.mod_lt _ (by positivity)
  have hdiv : lf / 2 ^ height / 2 = 0 := Nat.div_eq_of_lt hidx
  have hAuth :
      (signHtAtF h skSeed pos l child ctr).auth
        ⟨htH l - 2, by rw [authCount_full l hl]; have := htH_pos l; fin_cases l <;> decide⟩ =
      xmssNodeMF h skSeed l ta height ((lf / 2 ^ height) ^^^ 1) := by
    simp only [signHtAtF, xmssAuthF]
    have hheight : htH l - 2 + 1 = height := by fin_cases l <;> decide
    rw [hheight]
  rw [hAuth]
  unfold ordered xmssRoot256F
  rw [merge_pair_eq (xmssNodeMF h skSeed l ta height), hdiv]

private theorem signHtLayerF_spec (h : Hash) (skSeed : Node) (pos : Nat) (l : Fin 4)
    (child : BitVec 256) (used : Nat) (ls : HtLayerSig l) (root : BitVec 256)
    (hs : signHtLayerF h skSeed pos l child used = some (ls, root)) :
    ls = signHtAtF h skSeed pos l child ls.ctr ∧
    root = xmssRoot256F h skSeed l (htTreeAddr pos l) ∧
    used + ls.ctr / step l ≤ 265 ∧
    wotsAcceptAns l (h (reqWotsDigest l.val (htLeafIdx pos l) ls.ctr (htTreeAddr pos l) child))
      (htTargetF h skSeed pos l) = true := by
  unfold signHtLayerF findWotsCtrF at hs
  cases hf : findCtrAux (fun c =>
      wotsAcceptAns l (h (reqWotsDigest l.val (htLeafIdx pos l) c (htTreeAddr pos l) child))
        (htTargetF h skSeed pos l)) ((266 - used) * step l) 0 with
  | none => simp [hf] at hs
  | some ctr =>
    simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨_, hb, ha, _⟩ := findCtrAux_spec _ _ 0 ctr hf
    have hq : ctr / step l < 266 - used :=
      Nat.div_lt_of_lt_mul (by simpa only [Nat.zero_add, Nat.mul_comm] using hb)
    have hused : used < 266 := Nat.sub_pos_iff_lt.mp (Nat.zero_lt_of_lt hq)
    have hnonneg : 0 ≤ ctr / step l := Nat.zero_le _
    exact ⟨rfl, rfl, by change used + ctr / step l ≤ 265; omega, ha⟩

private theorem verifyTopF_sign (h : Hash) (sk : SecretKey) (pos : Fin BGS_POS) :
    let left := topHalfF h (skSeedOf sk) 0
    let right := topHalfF h (skSeedOf sk) 1
    let side := pos.val / 2 ^ 36
    let sib := if side % 2 = 0 then right else left
    let cur := topHalfF h (skSeedOf sk) side
    verifyTopF h (keygenF h sk) pos.val (topTarget sib).val (topQuot sib) cur = true := by
  dsimp only
  set left := topHalfF h (skSeedOf sk) 0
  set right := topHalfF h (skSeedOf sk) 1
  set side := pos.val / 2 ^ 36
  set sib := if side % 2 = 0 then right else left
  have hside : side < 2 := by
    have hp : pos.val < 2 ^ 37 := pos.isLt
    dsimp [side]
    omega
  have hp : ordered side (topHalfF h (skSeedOf sk) side) sib = (left, right) := by
    have hs : side = 0 ∨ side = 1 := by omega
    rcases hs with e | e <;> simp [e, ordered, sib, left, right]
  unfold verifyTopF
  apply List.any_eq_true.mpr
  let check := verifyTopCandidateF h (keygenF h sk) pos.val (topTarget sib).val (topQuot sib)
    (topHalfF h (skSeedOf sk) side)
  refine ⟨check (topBrute sib), List.mem_map.mpr ⟨topBrute sib, List.mem_finRange _, rfl⟩, ?_⟩
  change check (topBrute sib) = true
  dsimp only [check, verifyTopCandidateF]
  rw [topCandidateNat_eq]
  have hlt : nodeMToNat sib < M_A := nodeMToNat_lt sib
  rw [Bool.and_eq_true]
  refine ⟨decide_eq_true hlt, decide_eq_true ?_⟩
  let pair := ordered side (topHalfF h (skSeedOf sk) side)
    (nodeMOfNat (if nodeMToNat sib < M_A then nodeMToNat sib else 0))
  change packNode16 (loNode (h (reqXmssNode 3 8 0 0#64 pair.1 pair.2))) = keygenF h sk
  have he : pair = (left, right) := by
    dsimp only [pair]
    rw [if_pos hlt, nodeMOfNat_toNat]
    exact hp
  rw [he]
  show packNode16 (loNode (h (reqXmssNode 3 8 0 0#64 left right))) =
    packNode16 (loNode (xmssRoot256F h (skSeedOf sk) 3 0#64))
  unfold xmssRoot256F
  rfl

private theorem topPosition (p : Fin BGS_POS) :
    htLeafIdx p.val 3 / 2 ^ (htH 3 - 1) = p.val / 2 ^ 36 := by
  have hp : p.val < 2 ^ 37 := p.isLt
  simp only [htLeafIdx, htShift, htH]
  omega

private theorem signStructF_open (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : signStructF h sk msg = some sig) :
    let seed := skSeedOf sk
    let left := topHalfF h seed 0
    let right := topHalfF h seed 1
    let a := h (reqHMsgFolded sig.salt msg)
    let d := decodeHMsg a
    let sib := if (d.pos.val / 2 ^ 36) % 2 = 0 then right else left
    ∃ r0 r1 r2 r3 : BitVec 256,
      let rBgs := bgsRoot256F h seed (BitVec.ofNat 64 d.pos.val)
      let used0 := (sig.ht 0).ctr / step 0
      let used1 := used0 + (sig.ht 1).ctr / step 1
      let used2 := used1 + (sig.ht 2).ctr / step 2
      sig.validTail = true ∧ sig.toBgsSig = bgsSignF h seed d ∧
      sig.topQuot = topQuot sib ∧ hmsgAcceptFor (topTarget right) (topTarget left) a = true ∧
      signHtLayerF h seed d.pos.val 0 rBgs 0 = some (sig.ht 0, r0) ∧
      signHtLayerF h seed d.pos.val 1 r0 used0 = some (sig.ht 1, r1) ∧
      signHtLayerF h seed d.pos.val 2 r1 used1 = some (sig.ht 2, r2) ∧
      signHtLayerF h seed d.pos.val 3 r2 used2 = some (sig.ht 3, r3) := by
  unfold signStructF at hs
  dsimp only [Bind.bind, Option.bind, Pure.pure] at hs
  set seed := skSeedOf sk
  set left := topHalfF h seed 0
  set right := topHalfF h seed 1
  set base := saltOf (h (reqPrfMsg (skPrfOf sk) msg))
  cases hWalk : findFtsCtrF h base msg (topTarget right) (topTarget left) with
  | none => simp [hWalk] at hs
  | some walk =>
    rw [hWalk] at hs
    dsimp only at hs
    set salt := foldSalt base walk
    set d := decodeHMsg (h (reqHMsgFolded salt msg))
    set rBgs := bgsRoot256F h seed (BitVec.ofNat 64 d.pos.val)
    cases h0 : signHtLayerF h seed d.pos.val 0 rBgs 0 with
    | none => simp [h0] at hs
    | some p0 =>
      rcases p0 with ⟨ls0, r0⟩
      rw [h0] at hs
      dsimp only at hs
      set used0 := ls0.ctr / step 0
      cases h1 : signHtLayerF h seed d.pos.val 1 r0 used0 with
      | none => simp [h1] at hs
      | some p1 =>
        rcases p1 with ⟨ls1, r1⟩
        rw [h1] at hs
        dsimp only at hs
        set used1 := used0 + ls1.ctr / step 1
        cases h2 : signHtLayerF h seed d.pos.val 2 r1 used1 with
        | none => simp [h2] at hs
        | some p2 =>
          rcases p2 with ⟨ls2, r2⟩
          rw [h2] at hs
          dsimp only at hs
          set used2 := used1 + ls2.ctr / step 2
          cases h3 : signHtLayerF h seed d.pos.val 3 r2 used2 with
          | none => simp [h3] at hs
          | some p3 =>
            rcases p3 with ⟨ls3, r3⟩
            rw [h3] at hs
            dsimp only at hs
            injection hs with hsig
            subst sig
            have ha := (findCtrAux_spec _ _ _ _ hWalk).2.2.1
            exact ⟨r0, r1, r2, r3, rfl, rfl, rfl, ha, h0, h1, h2, h3⟩

theorem signStructF_wellFormed (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : signStructF h sk msg = some sig) : sig.validTail = true ∧ CtrInBounds sig := by
  obtain ⟨_, _, r2, r3, hv, _, _, _, _, _, _, h3⟩ := signStructF_open h sk msg sig hs
  exact ⟨hv, (signHtLayerF_spec _ _ _ _ r2 _ _ r3 h3).2.2.1⟩

theorem verify_sign_eq_true (h : Hash) (sk : SecretKey) (msg : Message) (sig : Sig)
    (hs : signStructF h sk msg = some sig) : verifyStructF h (keygenF h sk) msg sig = true := by
  obtain ⟨r0, r1, r2, r3, hv, hb, hq, ha, h0, h1, h2, h3⟩ := signStructF_open h sk msg sig hs
  set seed := skSeedOf sk
  set a := h (reqHMsgFolded sig.salt msg)
  set d := decodeHMsg a
  set rBgs := bgsRoot256F h seed (BitVec.ofNat 64 d.pos.val)
  set left := topHalfF h seed 0
  set right := topHalfF h seed 1
  set sib := if d.pos.val / 2 ^ 36 % 2 = 0 then right else left
  have hh := (hmsgAcceptFor_iff (topTarget right) (topTarget left) a).mp ha
  have ht : hmsgPayload a = (topTarget sib).val := by
    rw [hh.2]
    simp only [hmsgTarget, sib]
    split <;> rfl
  have hvLayer (l : Fin 4) (hl : l ≠ 3) (child root : BitVec 256) (used : Nat)
      (he : signHtLayerF h seed d.pos.val l child used = some (sig.ht l, root)) :
      verifyHtLayer256F h d.pos.val l child (sig.ht l) hl = some root := by
    obtain ⟨heq, hr, _, hacc⟩ := signHtLayerF_spec _ _ _ _ _ _ _ _ he
    conv_lhs => rw [heq]
    rw [verifyHtLayer256F_signAt _ _ _ _ _ _ _ hacc, hr]
  have htop : verifyHtPrefixF h d.pos.val 3 r2 (sig.ht 3) =
      some (topHalfF h seed (d.pos.val / 2 ^ 36)) := by
    obtain ⟨heq, _, _, hacc⟩ := signHtLayerF_spec _ _ _ _ _ _ _ _ h3
    conv_lhs => rw [heq]
    rw [verifyHtPrefixF_signAt _ _ _ _ _ _ hacc, topPosition d.pos, htTreeAddr_top_zero _ d.pos.isLt]
    rfl
  unfold verifyStructF
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hag : hmsgValid (h (reqHMsgFolded sig.salt msg)) = true := hh.1
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hag]
  rw [hb, bgsVerify_sign]
  have hDec : decodeHMsg (h (reqHMsgFolded sig.salt msg)) = d := rfl
  have hRoot : bgsRoot256F h seed (BitVec.ofNat 64 d.pos.val) = rBgs := rfl
  rw [hDec, hRoot]
  rw [hvLayer 0 (by decide) rBgs r0 0 h0]
  dsimp only
  rw [hvLayer 1 (by decide) r0 r1 _ h1]
  dsimp only
  rw [hvLayer 2 (by decide) r1 r2 _ h2]
  dsimp only
  rw [htop]
  dsimp only
  have hPayload : hmsgPayload (h (reqHMsgFolded sig.salt msg)) = (topTarget sib).val := ht
  rw [hPayload, hq]
  exact verifyTopF_sign h sk d.pos

theorem verifyWireF_signWireF [WireCodec] (h : Hash) (sk : SecretKey) (msg : Message)
    (raw : Bytes SIG_BYTES) (hs : signWireF h sk msg = some raw) :
    verifyWireF h (keygenF h sk) msg raw = true := by
  unfold signWireF at hs
  cases hsig : signStructF h sk msg with
  | none => simp [hsig] at hs
  | some sig =>
    simp only [hsig, Option.map_some, Option.some.injEq] at hs
    obtain ⟨hv, hc⟩ := signStructF_wellFormed h sk msg sig hsig
    rw [← hs]
    unfold verifyWireF
    rw [WireCodec.decode_encode sig hv hc]
    exact verify_sign_eq_true h sk msg sig hsig

abbrev KEYGEN_COMPS : Nat := 357887
abbrev KEYGEN_CALLS : Nat := 356607
abbrev VERIFY_COMPS : Nat := 2334
abbrev VERIFY_MAX_CYCLES : Nat := 569200
abbrev BGS_SIGN_COMPS : Nat := 655807
abbrev SIGN_DET_COMPS : Nat := 3404593

/-- Bill the successful trial, or all allowed trials if the search is exhausted. -/
def searchCalls (limit : Nat) (found : Option Nat) : Nat :=
  (found.map (· + 1)).getD limit

theorem findCtrSteps_eq_searchCalls (pred : Nat → Bool) (n start : Nat) :
    findCtrSteps pred n start =
      ((findCtrAux pred n start).map (fun c => c + 1 - start)).getD n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    by_cases hp : pred start = true
    · simp [findCtrSteps, findCtrAux, hp]
    · simp only [findCtrSteps, findCtrAux, hp, Bool.false_eq_true, if_false, ih]
      cases hc : findCtrAux pred n (start + 1) with
      | none => simp [Nat.add_comm]
      | some c =>
        have h := (findCtrAux_spec pred n (start + 1) c hc).1
        simp only [Option.map_some, Option.getD_some]
        omega

theorem findCtrSteps_zero (pred : Nat → Bool) (n : Nat) :
    findCtrSteps pred n 0 = searchCalls n (findCtrAux pred n 0) := by
  simp only [findCtrSteps_eq_searchCalls, Nat.sub_zero, searchCalls]

/-- The WOTS digest trial bill with the same early exits and quotient limits as signing. -/
def signWotsCallsF (h : Hash) (skSeed : Node) (pos : Nat) : Nat :=
  let stop (l : Fin 4) (child : BitVec 256) (used : Nat) :=
    let limit := (Kq + 1 - used) * step l
    let found := findWotsCtrF h l (htLeafIdx pos l) (htTreeAddr pos l) child
      (htTargetF h skSeed pos l) limit
    (searchCalls limit found, found)
  let w0 := stop 0 (bgsRoot256F h skSeed (BitVec.ofNat 64 pos)) 0
  w0.1 + (match w0.2 with
    | none => 0
    | some c0 =>
      let q0 := c0 / step 0
      let w1 := stop 1 (xmssRoot256F h skSeed 0 (htTreeAddr pos 0)) q0
      w1.1 + (match w1.2 with
        | none => 0
        | some c1 =>
          let q01 := q0 + c1 / step 1
          let w2 := stop 2 (xmssRoot256F h skSeed 1 (htTreeAddr pos 1)) q01
          w2.1 + (match w2.2 with
            | none => 0
            | some c2 =>
              let q012 := q01 + c2 / step 2
              (stop 3 (xmssRoot256F h skSeed 2 (htTreeAddr pos 2)) q012).1)))

/-- Signing charges determined by the folded message search and its selected position. -/
def signSearchCostsF (h : Hash) (sk : SecretKey) (msg : Message) : Nat × Option Nat :=
  let seed := skSeedOf sk
  let salt := saltOf (h (reqPrfMsg (skPrfOf sk) msg))
  let found := findFtsCtrF h salt msg (topTarget (topHalfF h seed 1)) (topTarget (topHalfF h seed 0))
  (searchCalls (FTS_MAX_CTR + 1) found,
    found.map fun c =>
      let pos := (decodeHMsg (h (reqHMsgFolded (foldSalt salt c) msg))).pos.val
      signWotsCallsF h seed pos)

/-- Upper bound on signing compressions, including the upfront layer-3 tree and
the fresh layer-3 leaf's 884 signing compressions on the successful path. -/
def signCompBoundF (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let costs := signSearchCostsF h sk msg
  match costs.2 with
  | none => KEYGEN_COMPS + 1 + costs.1
  | some wots => SIGN_DET_COMPS + costs.1 + wots

/-- Lower bound on signing hash calls, counting PRF_MSG and each digest trial executed. -/
def signCallsF (h : Hash) (sk : SecretKey) (msg : Message) : Nat :=
  let costs := signSearchCostsF h sk msg
  1 + costs.1 + costs.2.getD 0

/-- Calls charged for one WOTS verification, including the final merge below layer 3. -/
def verifyHtCallsF (h : Hash) (pos : Nat) (l : Fin 4) (child : BitVec 256)
    (s : HtLayerSig l) : Nat :=
  let a := h (reqWotsDigest l.val (htLeafIdx pos l) s.ctr (htTreeAddr pos l) child)
  let passed := wotsValidAns l a && (carrySplice l s.authQuot (wotsPayload l a)).isSome
  1 + (if passed then htVerifyChains l + 1 + (htH l - 1) + (if l = 3 then 0 else 1) else 0)

/-- Verifier call bill, including all twelve top-root candidates when the prefix succeeds. -/
def verifyCallsF (h : Hash) (msg : Message) (s : Sig) : Nat := Id.run do
  if !s.validTail then return 0
  let a := h (reqHMsgFolded s.salt msg)
  if !hmsgValid a then return 1
  let d := decodeHMsg a
  let pos := d.pos.val
  let rBgs := bgsVerifySigF h d s.toBgsSig
  let bill := 1 + 540 + verifyHtCallsF h pos 0 rBgs (s.ht 0)
  let some r0 := verifyHtLayer256F h pos 0 rBgs (s.ht 0) (by decide) | return bill
  let bill := bill + verifyHtCallsF h pos 1 r0 (s.ht 1)
  let some r1 := verifyHtLayer256F h pos 1 r0 (s.ht 1) (by decide) | return bill
  let bill := bill + verifyHtCallsF h pos 2 r1 (s.ht 2)
  let some r2 := verifyHtLayer256F h pos 2 r1 (s.ht 2) (by decide) | return bill
  let bill := bill + verifyHtCallsF h pos 3 r2 (s.ht 3)
  let some _ := verifyHtPrefixF h pos 3 r2 (s.ht 3) | return bill
  return bill + K_bf

def verifyWireCallsF [WireCodec] (h : Hash) (msg : Message) (raw : Bytes SIG_BYTES) : Nat :=
  verifyCallsF h msg (WireCodec.decodeSig raw)

/-- Count each hash call made during the execution with answers from `h`. -/
def hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
  OracleComp.construct (fun _ => 0) (fun q _ next => 1 + next (h q)) p

theorem hashCalls_pure {α : Type} (h : Hash) (a : α) :
    hashCalls h (pure a : OracleComp HashSpec α) = 0 := rfl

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

/-- Every oracle query along every branch fits in six compression blocks. -/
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

theorem keygen_comps_le_budget : KEYGEN_COMPS ≤ BUDGET_KEYGEN := by decide

theorem verify_comps_le_budget :
    VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR * VERIFY_COMPS ≤
      VERIFICATION_COMPRESSIONS_PER_BYTE_NUMERATOR * SIG_BYTES := by decide

end ShrincsGolfCandidate.F139_2846.Spec
