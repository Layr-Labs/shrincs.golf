import ShrincsGolfCandidate.Bgs4.TopCacheRowsCost
import ShrincsGolfCandidate.Bgs4.HMsgCarry
import ShrincsGolfCandidate.Bgs4.CarryWire

/-! Eight-bit H_MSG carry with the full top tree computed once per signing call.
The internal wire is a canonical skeleton; verification restores its missing
byte from the one existing H_MSG answer before checking the full root. -/
namespace ShrincsGolfCandidate.Bgs4.CarryScheme

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire Codebook

/-- Only the top step uses the upfront cache. -/
def layerSignM (cache : TopCache.Table) (seed : BitVec 128) (l tree leaf : Nat)
    (vf : Nat → Nat) : OracleComp HashSpec ((Node × Node) × List Node × List Node) :=
  if l = 3 ∧ tree = 0 ∧ leaf < 512 then TopCacheScheme.cachedLayerM seed cache leaf vf
  else htLayerSignM seed l tree leaf vf

def signHtLoop (cache : TopCache.Table) (skSeed : BitVec 128) :
    Nat → Nat → Node × Node → List Node → List Node → List Node → List Nat →
    OracleComp HashSpec (Option (List Node × List Node × List Node × List Nat))
  | 0, _, _, s1s, oths, auths, ctrs => pure (some (s1s, oths, auths, ctrs.reverse))
  | rem + 1, remPos, cur, s1s, oths, auths, ctrs => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let sibAns ← sibLeafM skSeed l tree (leaf ^^^ 1)
      let targetCarry := auth0Carry l (merkleNodeOf sibAns.1)
      let found ← resSearch (fun c => wireHWots l tree leaf c cur.1 cur.2)
        (decodeHWotsCarry l) targetCarry (htWireRadix l) HT_CANDS (htMaxCtr l) 0 0
      match found with
      | none => pure none
      | some (ctrL, vHt) => do
          let (next, authL, chainsL) ← layerSignM cache skSeed l tree leaf (htVf vHt)
          let i1 := step1Idx l vHt
          signHtLoop cache skSeed rem tree next (s1s ++ [chainsL.getD i1 0]) (oths ++ removeAt i1 chainsL)
            (auths ++ htAuthStrip l authL) (ctrL :: ctrs)

def signHtLoopE (cache : TopCache.Table) (skSeed : BitVec 128) :
    Nat → Nat → Node × Node → List Node → List Node → List Node → List Nat →
    OracleComp HashSpec (Sum Nat (List Node × List Node × List Node × List Nat))
  | 0, _, _, s1s, oths, auths, ctrs => pure (Sum.inr (s1s, oths, auths, ctrs.reverse))
  | rem + 1, remPos, cur, s1s, oths, auths, ctrs => do
      let l := D_LAYERS - (rem + 1)
      let hl := htHeight l
      let leaf := remPos % 2 ^ hl
      let tree := remPos / 2 ^ hl
      let sibAns ← sibLeafM skSeed l tree (leaf ^^^ 1)
      let targetCarry := auth0Carry l (merkleNodeOf sibAns.1)
      let found ← resSearch (fun c => wireHWots l tree leaf c cur.1 cur.2)
        (decodeHWotsCarry l) targetCarry (htWireRadix l) HT_CANDS (htMaxCtr l) 0 0
      match found with
      | none => pure (Sum.inl l)
      | some (ctrL, vHt) => do
          let (next, authL, chainsL) ← layerSignM cache skSeed l tree leaf (htVf vHt)
          let i1 := step1Idx l vHt
          signHtLoopE cache skSeed rem tree next (s1s ++ [chainsL.getD i1 0]) (oths ++ removeAt i1 chainsL)
            (auths ++ htAuthStrip l authL) (ctrL :: ctrs)

def signTryLoop (cache : TopCache.Table) (skSeed : BitVec 128) (r0 : RVal) (msg : Message) :
    Nat → Nat → OracleComp HashSpec (Option SignRes)
  | 0, _ => pure none
  | fuel + 1, i => do
      let ans ← hQuery (wireHMsg (rAt r0 i) msg)
      match HMsgCarry.strict (TopCache.halves cache) ans with
      | none => signTryLoop cache skSeed r0 msg fuel (i + 1)
      | some gd => do
          let (children, fts) ← bgsSignFtsM skSeed gd
          let htRes ← signHtLoop cache skSeed D_LAYERS gd.pos.toNat children [] [] [] []
          match htRes with
          | none => signTryLoop cache skSeed r0 msg fuel (i + 1)
          | some res => pure (some (rAt r0 i, fts, res))

def signTryLoopMemo (cache : TopCache.Table) (skSeed : BitVec 128) (r0 : RVal) (msg : Message) :
    Nat → Nat → MemoPR → Nat → OracleComp HashSpec (Option SignRes)
  | 0, _, _, _ => pure none
  | fuel + 1, i, m, k => do
      let ans ← hQuery (wireHMsg (rAt r0 i) msg)
      match HMsgCarry.strict (TopCache.halves cache) ans with
      | none => signTryLoopMemo cache skSeed r0 msg fuel (i + 1) m k
      | some gd =>
          if memoSkip m gd.pos.toNat then signTryLoopMemo cache skSeed r0 msg fuel (i + 1) m k
          else do
            let (children, fts) ← bgsSignFtsM skSeed gd
            let htRes ← signHtLoopE cache skSeed D_LAYERS gd.pos.toNat children [] [] [] []
            match htRes with
            | Sum.inl l =>
                if k = REJ_CAP then pure none
                else signTryLoopMemo cache skSeed r0 msg fuel (i + 1) (memoAdd m l gd.pos.toNat) (k + 1)
            | Sum.inr res => pure (some (rAt r0 i, fts, res))


/-- Cached-tree signer with memoized path rejection and the unchanged rejection cap. -/
def signIdeal (input : SecretKey × Message) : OracleComp HashSpec (Option (Bytes S_BYTES)) := do
  let (sk, msg) := input
  let rAns ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let cache ← TopCacheScheme.buildTopRowsM (skSeedOf sk)
  let res ← signTryLoopMemo cache (skSeedOf sk) (rOfAns rAns) msg M_FTS 0 MemoPR.empty 0
  match res with
  | none => pure none
  | some (r, fts, (s1s, oths, auths, ctrsHt)) =>
      pure (some (CarryWire.skeleton (encodeSig (mkParsedSig r fts s1s oths auths ctrsHt))))

/-- Uncapped plain reference, with the same strict decoder and upfront tree. -/
def signIdealPlain (input : SecretKey × Message) : OracleComp HashSpec (Option (Bytes S_BYTES)) := do
  let (sk, msg) := input
  let rAns ← hQuery (wirePrfMsg (skPrfOf sk) msg)
  let cache ← TopCacheScheme.buildTopRowsM (skSeedOf sk)
  let res ← signTryLoop cache (skSeedOf sk) (rOfAns rAns) msg M_FTS 0
  match res with
  | none => pure none
  | some (r, fts, (s1s, oths, auths, ctrsHt)) =>
      pure (some (CarryWire.skeleton (encodeSig (mkParsedSig r fts s1s oths auths ctrsHt))))

/-- Every received bit is checked. In particular, the internal carry field is zero,
then the answer byte restores it before the old canonical decoder and root check. -/
def verifyIdeal (input : Message × PublicKey × Bytes S_BYTES) : OracleComp HashSpec (Option Unit) := do
  let (msg, pk, sig) := input
  if CarryWire.carry sig ≠ 0 then return none
  match decodeSig sig with
  | none => pure none
  | some skeleton => do
      let ans ← hQuery (wireHMsg skeleton.r msg)
      match HMsgCarry.weak ans with
      | none => pure none
      | some gd =>
          match decodeSig (CarryWire.restore (HMsgCarry.answerByte ans) sig) with
          | none => pure none
          | some p => do
              let children ← bgsVerifyFtsM gd (bgsNodesOf p)
              let topRes ← verifyHtLoop p D_LAYERS gd.pos.toNat children
              match topRes with
              | none => pure none
              | some topRoot => if pkRootOf topRoot = pk then pure (some ()) else pure none

def idealProgram : (p : Program) → Input bgs4Sizes p → OracleComp HashSpec (Option (Output bgs4Sizes p))
  | .keygen, sk => keygenIdeal sk
  | .sign, input => signIdeal input
  | .verify, input => verifyIdeal input

end ShrincsGolfCandidate.Bgs4.CarryScheme
