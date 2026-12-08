import ShrincsGolfCandidate.M167_2832.Machine.Base

/-! 580-byte depth-first key generation: entry #622 with the node radices `141`, `134` and `67`, 422 leaves and doubled nodes. -/

namespace ShrincsGolfCandidate.M167_2832.SmallKeygen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832 ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Scheme (hQuery)

def chainRed (start : Nat) (ans : BitVec 256) : Node :=
  if start = 0 then step1NodeOf ans else chainNodeOf ans

def chainM (layer tree leaf chain : Nat) :
    Nat → Nat → Node → OracleComp HashSpec Node
  | _, 0, nd => pure nd
  | start, steps + 1, nd => do
      let ans ← hQuery (wireF layer tree leaf chain start nd)
      chainM layer tree leaf chain (start + 1) steps (chainRed start ans)

def chainWithSave (layer tree leaf ci maxStep : Nat)
    (saveV : Option (Nat → Nat)) (s : Node) : OracleComp HashSpec (Node × Option Node) :=
  match saveV with
  | none => do
      let e ← chainM layer tree leaf ci 0 maxStep s
      pure (e, none)
  | some vf => do
      let v := vf ci
      let st := maxStep - v
      let mid ← chainM layer tree leaf ci 0 st s
      let e ← chainM layer tree leaf ci st v mid
      pure (e, some mid)

def leafChainsM (layer tree leaf : Nat) (a0 a1 a2 a3 : BitVec 128) (maxStep : Nat)
    (saveV : Option (Nat → Nat)) :
    Nat → Nat → List Node → List Node → OracleComp HashSpec (List Node × List Node)
  | _, 0, ends, saved => pure (ends.reverse, saved.reverse)
  | c, rem + 1, ends, saved => do
      let s0 := seedNode (pisStart a0 a1 a2 a3 c)
      let (e0, sv0) ← chainWithSave layer tree leaf c maxStep saveV s0
      let saved1 := match sv0 with | some nd => nd :: saved | none => saved
      leafChainsM layer tree leaf a0 a1 a2 a3 maxStep saveV (c + 1) rem (e0 :: ends) saved1

def leafM (skSeed : BitVec 128) (layer tree leaf : Nat)
    (saveV : Option (Nat → Nat)) : OracleComp HashSpec (BitVec 256 × List Node) := do
  let L := htL layer
  let maxStep := htW layer - 1
  let prf0 ← hQuery (wirePrfHt layer tree leaf 0 skSeed)
  let prf1 ← hQuery (wirePrfHt layer tree leaf 1 skSeed)
  let (endpoints, saved) ← leafChainsM layer tree leaf
    (prf0.extractLsb' 0 128) (prf0.extractLsb' 128 128)
    (prf1.extractLsb' 0 128) (prf1.extractLsb' 128 128) maxStep saveV 0 L [] []
  let leafAns ← hQuery (wireWotsLeaf layer tree leaf endpoints)
  pure (leafAns, saved)

def padLeafM (skSeed : BitVec 128) (layer tree leaf : Nat) : OracleComp HashSpec (BitVec 256) := do
  let ans ← hQuery (wirePrfHt layer tree leaf 0 skSeed)
  hQuery (wireWotsLeaf layer tree leaf [seedNode (ans.extractLsb' 0 128), seedNode (ans.extractLsb' 128 128)])

/-- Extra calls of the layer-3 nodes at height `h`: none for leaf nodes and for the public root. -/
def nodeE : Nat → Nat
  | 0 => 0
  | h + 1 => htNodeExtra 3 h

def treehashM (skSeed : BitVec 128) (layer tree : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) :
    Nat → Nat → OracleComp HashSpec (BitVec 256 × List Node × List Node)
  | 0, base => do
      if base < htN layer then do
        let sv := match targetLeaf with
          | some tl => if tl = base then saveV else none
          | none => none
        let (nd, saved) ← leafM skSeed layer tree base sv
        pure (nd, [], saved)
      else do
        let nd ← padLeafM skSeed layer tree base
        pure (nd, [], [])
  | h + 1, base => do
      let (left, authL, svL) ← treehashM skSeed layer tree targetLeaf saveV h (2 * base)
      let (right, authR, svR) ← treehashM skSeed layer tree targetLeaf saveV h (2 * base + 1)
      let ans ← Scheme.htNodeHashM layer tree base h (merkleNodeOf (nodeE h) left) (merkleNodeOf (nodeE h) right)
      let root := ans
      match targetLeaf with
      | none => pure (root, [], [])
      | some tl =>
          if tl / 2 ^ h = 2 * base then
            pure (root, authL ++ [merkleNodeOf (nodeE h) right], svL)
          else if tl / 2 ^ h = 2 * base + 1 then
            pure (root, authR ++ [merkleNodeOf (nodeE h) left], svR)
          else
            pure (root, [], [])

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec (Option PublicKey) := do
  let (root, _, _) ← treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0
  pure (some (pkRootOf root))

def compactCode : List (BitVec 32) := [
  0x000031b7#32, 0x00900913#32, 0x00003423#32, 0x20018613#32, 0x04000593#32, 0x014000ef#32,
  0x02e03023#32, 0x03c03423#32, 0x00100293#32, 0x0b40006f#32, 0x08090463#32, 0xfe810113#32,
  0x00113023#32, 0xfff90913#32, 0xff1ff0ef#32, 0x00e13423#32, 0x00f13823#32, 0x00198993#32,
  0xfe1ff0ef#32, 0x00013083#32, 0x01c91393#32, 0x00190913#32, 0x0129d333#32, 0x01031313#32,
  0x00c36333#32, 0x00736333#32, 0x00813e83#32, 0x01013f03#32, 0x6061b023#32, 0x61d1b823#32,
  0x61e1bc23#32, 0x62e1b023#32, 0x62f1b423#32, 0x60018513#32, 0x01810113#32, 0x00900e93#32,
  0x0fd90863#32, 0x00000073#32, 0x40030313#32, 0x40030313#32, 0xfe663823#32, 0xff060513#32,
  0x04300f93#32, 0x0d40006f#32, 0x01099c13#32, 0x003c6c33#32, 0x00000b13#32, 0x100c6c93#32,
  0x001c6313#32, 0x00603023#32, 0x1a600313#32, 0x0069b3b3#32, 0x00939393#32, 0x00760633#32,
  0x00000513#32, 0x00000073#32, 0x0c69f263#32, 0x10000337#32, 0x01836333#32, 0x00136313#32,
  0x00603023#32, 0x02060613#32, 0x00000073#32, 0x20018613#32, 0x4301b703#32, 0x4381b783#32,
  0x42018a13#32, 0x40018a93#32, 0x00000313#32, 0x00000393#32, 0x000b0e13#32, 0x00500e93#32,
  0x001e7f13#32, 0x000f0663#32, 0x00e34333#32, 0x00f3c3b3#32, 0x43f7df13#32, 0x087f7f13#32,
  0x03f75f93#32, 0x00179793#32, 0x01f7e7b3#32, 0x00171713#32, 0x01e74733#32, 0x001e5e13#32,
  0xfffe8e93#32, 0xfc0e96e3#32, 0x000a3703#32, 0x008a3783#32, 0x00674733#32, 0x0077c7b3#32,
  0xff0a0a13#32, 0xfb5a72e3#32, 0x0400046f#32, 0xf86b16e3#32, 0x01953023#32, 0x18000593#32,
  0x00000073#32, 0x00063703#32, 0x00863e03#32, 0x01063303#32, 0x03f37333#32, 0x006607a3#32,
  0x00863783#32, 0x04000593#32, 0x00008067#32, 0x08600f93#32, 0xff060513#32, 0xfcdff06f#32,
  0x01cb1e13#32, 0x018e6e33#32, 0x00000813#32, 0x00000e93#32, 0x00018513#32, 0x02a00f13#32,
  0x08d00f93#32, 0x021e9313#32, 0x01c36333#32, 0x02881393#32, 0x00736333#32, 0x0061b023#32,
  0x00e1b823#32, 0x00f1bc23#32, 0x00000073#32, 0x00063703#32, 0x00863783#32, 0x01063803#32,
  0x03f87833#32, 0x00779793#32, 0x0077d793#32, 0x03981313#32, 0x0067e7b3#32, 0x00785813#32,
  0x08600f93#32, 0x001e8e93#32, 0xfbee9ae3#32, 0x028b0313#32, 0x00681333#32, 0x006cecb3#32,
  0x004b1313#32, 0x40e33823#32, 0x40f33c23#32, 0x40000513#32, 0x001b0b13#32, 0x01600313#32,
  0x00040067#32]

def compactImage : Image := ⟨compactCode, []⟩
def compactImages : Program → Image
  | .keygen => compactImage
  | .sign => Machine.Images.signImage
  | .verify => Machine.Images.verifyImage

def compactSubmission : Submission := ⟨m167Sizes, Machine.Images.m167Layout, compactImages⟩

end ShrincsGolfCandidate.M167_2832.SmallKeygen
