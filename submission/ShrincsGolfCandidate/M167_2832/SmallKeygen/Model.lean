import ShrincsGolfCandidate.M167_2832.Machine.Base
import ShrincsGolfCandidate.M167_2832.Scheme

/-! 608-byte depth-first key generation for S 2802: radices `143`, `135`, real leaves with one repeat call, Method P2 pad nodes,
    node repeat calls `htNodeExtra`, nodes reduced by `merkleNodeOf`. -/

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

def leafM (skSeed : BitVec 128) (leaf : Nat) : OracleComp HashSpec (BitVec 256) := do
  let prf0 ← hQuery (wirePrfHt 3 0 leaf 0 skSeed)
  let prf1 ← hQuery (wirePrfHt 3 0 leaf 1 skSeed)
  let (endpoints, _) ← leafChainsM 3 0 leaf
    (prf0.extractLsb' 0 128) (prf0.extractLsb' 128 128)
    (prf1.extractLsb' 0 128) (prf1.extractLsb' 128 128) 42 none 0 22 [] []
  Scheme.htLeafHashM 3 0 leaf endpoints

/-- Extra calls of the layer-3 nodes at height `h`: one for leaves, `htNodeExtra` above. -/
def nodeE : Nat → Nat
  | 0 => 1
  | h + 1 => htNodeExtra 3 h

/-- Depth-first layer-3 tree: real leaves, Method P2 pad nodes as soon as the first leaf is `≥ 422`. -/
def treehashM (skSeed : BitVec 128) : Nat → Nat → OracleComp HashSpec (BitVec 256)
  | 0, b => leafM skSeed b
  | h + 1, b =>
      if b * 2 ^ (h + 1) < 422 then do
        let left ← treehashM skSeed h (2 * b)
        let right ← treehashM skSeed h (2 * b + 1)
        Scheme.htNodeHashM 3 0 b h (merkleNodeOf (nodeE h) left) (merkleNodeOf (nodeE h) right)
      else Scheme.htPadSubtreeM skSeed 3 0 h b

def keygenIdeal (sk : SecretKey) : OracleComp HashSpec (Option PublicKey) := do
  let root ← treehashM (skSeedOf sk) 9 0
  pure (some (pkRootOf root))

def compactCode : List (BitVec 32) := [
  0x000031b7#32, 0x00900913#32, 0x00003423#32, 0x20018613#32, 0x04000593#32, 0x0a090663#32,
  0x1a69b313#32, 0x06030463#32, 0xfc010113#32, 0x00113023#32, 0xfff90913#32, 0xfe9ff0ef#32,
  0x00e13823#32, 0x00f13c23#32, 0x00198993#32, 0xfd9ff0ef#32, 0x00013083#32, 0x02e13023#32,
  0x02f13423#32, 0x01c91393#32, 0x00190913#32, 0x0129d333#32, 0x01031313#32, 0x00c36333#32,
  0x00736333#32, 0x00613023#32, 0x00010513#32, 0x04010113#32, 0x1e008063#32, 0x00000073#32,
  0x00990f13#32, 0x003f5f13#32, 0x17c0006f#32, 0xfc010113#32, 0x01099313#32, 0x00336333#32,
  0x00136313#32, 0x00603023#32, 0x01010613#32, 0x00000513#32, 0x00000073#32, 0x20018613#32,
  0xfff00393#32, 0x012393b3#32, 0xfff3c393#32, 0x0079e9b3#32, 0xfff90913#32, 0xf91ff06f#32,
  0x01099c13#32, 0x003c6c33#32, 0x00000b13#32, 0x100c6c93#32, 0x001c6693#32, 0x00d03023#32,
  0x40018613#32, 0x00000513#32, 0x00000073#32, 0x10000337#32, 0x00d36333#32, 0x00603023#32,
  0x02060613#32, 0x00000073#32, 0x20018613#32, 0x4301b703#32, 0x4381b783#32, 0x42018a13#32,
  0x40018a93#32, 0x000a3303#32, 0x008a3383#32, 0x000b0e13#32, 0x001e7f13#32, 0x000f0663#32,
  0x00e34333#32, 0x00f3c3b3#32, 0x43f7df13#32, 0x087f7f13#32, 0x03f75f93#32, 0x00179793#32,
  0x01f7e7b3#32, 0x00171713#32, 0x01e74733#32, 0x001e5e13#32, 0xfc0e18e3#32, 0x00030713#32,
  0x00038793#32, 0xff0a0a13#32, 0xfb5a7ae3#32, 0x01cb1e93#32, 0x018eeeb3#32, 0x00018513#32,
  0x02a00f13#32, 0x08f00f93#32, 0x021e1313#32, 0x01d36333#32, 0x02881393#32, 0x00736333#32,
  0x0061b023#32, 0x00e1b823#32, 0x00f1bc23#32, 0x00000073#32, 0x00063703#32, 0x00863783#32,
  0x01063803#32, 0x03f87833#32, 0x00779793#32, 0x0077d793#32, 0x03981313#32, 0x0067e7b3#32,
  0x00785813#32, 0x08700f93#32, 0x001e0e13#32, 0xfbee1ae3#32, 0x028b0313#32, 0x00681833#32,
  0x010cecb3#32, 0x004b1313#32, 0x40e33823#32, 0x40f33c23#32, 0x40000513#32, 0x001b0b13#32,
  0x01600313#32, 0xf06b1ce3#32, 0x18000593#32, 0x01953023#32, 0x00000073#32, 0x100c6313#32,
  0x00100f13#32, 0x40030313#32, 0x40030313#32, 0xff060513#32, 0x04000593#32, 0x001f0e13#32,
  0x00008fb7#32, 0x700f8f93#32, 0x03cfdfb3#32, 0x00100e13#32, 0x021e1e13#32, 0x00653023#32,
  0x00000073#32, 0x01c30333#32, 0xffff0f13#32, 0xfe0f18e3#32, 0x00063703#32, 0x01063303#32,
  0x03f37333#32, 0x00661723#32, 0x00863783#32, 0x00008067#32, 0x02000613#32, 0x00000073#32,
  0x00100293#32, 0xe81ff06f#32]

def compactImage : Image := ⟨compactCode, []⟩
def compactImages : Program → Image
  | .keygen => compactImage
  | .sign => Machine.Images.signImage
  | .verify => Machine.Images.verifyImage

def compactSubmission : Submission := ⟨m167Sizes, Machine.Images.m167Layout, compactImages⟩

end ShrincsGolfCandidate.M167_2832.SmallKeygen
